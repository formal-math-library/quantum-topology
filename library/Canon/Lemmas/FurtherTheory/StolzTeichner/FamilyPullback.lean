import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreProduct
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneGroup

/-!
# Pullbacks of families of super Euclidean surfaces

## Main definitions

* `FurtherTheory.EuclideanFamily.Isometry.IsPullback φ`: the isometry `φ` is the projection of a
  pullback, the fibre product with the pullbacks of the charts.

## Main results

* `FurtherTheory.EuclideanFamily.exists_pullback`: a family over `S` has a pullback along every
  morphism to `S`.
* `FurtherTheory.EuclideanFamily.Isometry.IsPullback.existsUnique_germ`: germs of isometries factor
  uniquely through a pullback.
* `FurtherTheory.EuclideanFamily.Isometry.IsPullback.exists_isometry`: isometries over one parameter
  space have pullbacks.
-/

open TopologicalSpace Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

variable {M S' S : CSManifold.{0}} {n q : ℕ}

/-- Over a trivialised open set of parameters the domain of a chart has a pullback. -/
theorem PlaneChart.IsOpenEmbedding.exists_isProductOn {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) (f : Hom S' S) (t : S'.Trivialization n q) :
    ∃ (D : Opens (EuclideanSpace ℝ (Fin n) × ℂ)) (a : Hom (planeDomain q D) S')
      (b : Hom (planeDomain q D) M) (U : Opens (FibrePoints f p)),
        (∀ x, x ∈ U ↔ x.1.1 ∈ t.domain ∧ x.1.2 ∈ c.domain) ∧ IsProductOn f p U a b := by
  have hu := hc
  obtain ⟨O, hO, hcO, huniv⟩ := hu
  let D : Opens (EuclideanSpace ℝ (Fin n) × ℂ) :=
    ⟨(fun x : t.image × ℂ => (x.1.1, x.2)) '' {x | (f (t.ofDomain x.1), x.2) ∈ O},
      (t.image.isOpenEmbedding'.isOpenMap.prodMap IsOpenMap.id) _
        (hO.preimage ((f.toContinuousMap.continuous.comp
          (t.ofDomain.toContinuousMap.continuous.comp continuous_fst)).prodMk continuous_snd))⟩
  have hD : ∀ x ∈ D, x.1 ∈ t.image := by
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2
  have hDO : ∀ x (hx : x ∈ D), (f (t.ofDomain ⟨x.1, hD x hx⟩), x.2) ∈ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let a := t.ofDomain.comp (planeProj q hD)
  obtain ⟨b, ⟨hbc, hbp, hbz⟩, -⟩ := huniv (planeDomain q D) (f.comp a) (standardPoint q D)
    fun x => ⟨_, hasValue_zCoord x, hDO _ x.2⟩
  let U : Opens (FibrePoints f p) := ⟨{x | x.1.1 ∈ t.domain ∧ x.1.2 ∈ c.domain},
    (t.domain.2.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (c.domain.2.preimage (continuous_snd.comp continuous_subtype_val))⟩
  choose v hv using fun y : c.domain => exists_hasValue y.2 c.coords.z
  have hvb : ∀ x, v ⟨b x, hbc x⟩ = (splitPlane n x.1).2 := fun x => by
    have h := (hv ⟨b x, hbc x⟩).pullback b
    rw [show b.pullback c.domain c.coords.z = _ from congrArg PlanePoint.z hbz] at h
    have hx : x ∈ Opens.comap b.toContinuousMap c.domain := hbc x
    exact h.unique hx ((hasValue_zCoord x).restrict le_top hx)
  have heU : ∀ x, toPoints hbp.symm x ∈ U := fun x => ⟨t.isIsoOnto_ofDomain.1 _, hbc x⟩
  let e (x : joinOpens D) : U := ⟨toPoints hbp.symm x, heU x⟩
  let h (y : U) : EuclideanSpace ℝ (Fin n) × ℂ :=
    ((t.chart ⟨y.1.1.1, y.2.1⟩).1, v ⟨y.1.1.2, y.2.2⟩)
  have he : IsEmbedding e := by
    refine .of_comp (g := h) ((toPoints hbp.symm).continuous.subtype_mk heU)
      ((continuous_subtype_val.comp (t.chart.continuous.comp (Continuous.subtype_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _))).prodMk
        ((continuous_value hv).comp (Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))) ?_
    have e' : h ∘ e = splitPlane n ∘ Subtype.val := funext fun x => Prod.ext
      (congrArg Subtype.val (t.chart.apply_symm_apply (planeProj q hD x))) (hvb x)
    exact e' ▸ (splitPlane n).toHomeomorph.isEmbedding.comp .subtypeVal
  have hs : Function.Surjective e := fun y => by
    let s := t.chart ⟨y.1.1.1, y.2.1⟩
    have hts : t.ofDomain s = y.1.1.1 := congrArg Subtype.val (t.chart.symm_apply_apply _)
    have hy : (s.1, v ⟨y.1.1.2, y.2.2⟩) ∈ D := ⟨(s, _), by
      obtain ⟨w, hw, hwO⟩ := hcO y.1.1.2 y.2.2
      change (f (t.ofDomain s), _) ∈ O
      rwa [hts, y.1.2, (hv ⟨y.1.1.2, y.2.2⟩).unique y.2.2 hw], rfl⟩
    let x : joinOpens D := ⟨_, symm_mem_joinOpens hy⟩
    have hx : splitPlane n x.1 = (s.1, v ⟨y.1.1.2, y.2.2⟩) := (splitPlane n).apply_symm_apply _
    have hax : a x = y.1.1.1 :=
      (congrArg t.ofDomain (Subtype.ext (congrArg Prod.fst hx))).trans hts
    refine ⟨x, Subtype.ext (Subtype.ext (Prod.ext hax ?_))⟩
    refine hc.eq_of_hasValue (hbc x) y.2.2 ?_ (hv ⟨b x, hbc x⟩) ?_
    · exact (congrArg (fun k : Hom _ S => k x) hbp).trans ((congrArg f hax).trans y.1.2)
    · exact (hvb x).trans (congrArg Prod.snd hx) ▸ hv ⟨y.1.1.2, y.2.2⟩
  refine ⟨D, a, b, U, fun _ => .rfl, hbp.symm, ?_, ?_, ?_⟩
  · exact U.isOpenEmbedding'.comp ⟨he, by rw [hs.range_eq]; exact isOpen_univ⟩
  · exact (range_comp Subtype.val e).trans (by rw [hs.range_eq, image_univ, Subtype.range_coe])
  intro T a' b' hab hU
  have hfc : ∀ s, b' s ∈ c.domain := fun s => (hU s).2
  obtain ⟨α, rfl, hα⟩ := t.isIsoOnto_ofDomain.2 T a' fun s => (hU s).1
  have hm : ∀ s, ∃ w, T.HasValue ((c.coords.pullback b').restrict (top_le_comap hfc)).z s w ∧
      ((α s).1, w) ∈ D := fun s => by
    obtain ⟨w, hw, hwO⟩ := hcO (b' s) (hfc s)
    refine ⟨w, (hw.pullback b').restrict _ trivial, (α s, w), ?_, rfl⟩
    rwa [← show f (t.ofDomain (α s)) = p (b' s) from congrArg (fun k : Hom _ _ => k s) hab] at hwO
  have hz := (pullback_eq_restrict_iff c.coords b hbc (standardPoint q D)).1 hbz
  have e' : ∀ (g : Hom T (planeDomain q D)) x, (b.comp g).onOpen c.domain (fun s => hbc (g s)) x =
      g.onGlobal (b.onOpen c.domain hbc x) := fun g x => b.onOpen_comp c.domain hbc g x
  refine (existsUnique_congr fun g => ⟨?_, ?_⟩).1 (existsUnique_toPlane hD α _ hm)
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨congrArg t.ofDomain.comp h₁, (huniv T (p.comp b')
      ((c.coords.pullback b').restrict (top_le_comap hfc)) fun s => ?_).unique
        ⟨fun s => hbc (g s), ?_, ?_⟩ ⟨hfc, rfl, ?_⟩⟩
    · obtain ⟨w, hw, hwO⟩ := hcO (b' s) (hfc s)
      exact ⟨w, (hw.pullback b').restrict _ trivial, hwO⟩
    · exact (congrArg (Hom.comp · g) hbp).trans
        ((congrArg (fun k => f.comp (t.ofDomain.comp k)) h₁).trans hab)
    · refine (pullback_eq_restrict_iff c.coords (b.comp g) (fun s => hbc (g s)) _).2 ?_
      rw [e', e', e', hz.1, hz.2.1, hz.2.2]
      exact ⟨h₂, h₃, h₄⟩
    · exact (pullback_eq_restrict_iff c.coords b' hfc _).2 ⟨rfl, rfl, rfl⟩
  · rintro ⟨h₁, rfl⟩
    refine ⟨hα _ h₁, ?_, ?_, ?_⟩
    · exact (congrArg g.onGlobal.toAlgHom hz.1).symm.trans (e' g _).symm
    · exact (congrArg g.onGlobal.toAlgHom hz.2.1).symm.trans (e' g _).symm
    · exact (congrArg g.onGlobal.toAlgHom hz.2.2).symm.trans (e' g _).symm

/-- The pullback of a chart is a chart of the pullback. -/
theorem PlaneChart.IsOpenEmbedding.of_isProductOn {N : CSManifold.{0}} {p : Hom M S}
    {c : PlaneChart M} (hc : c.IsOpenEmbedding p) {f : Hom S' S} {a : Hom N S'} {b : Hom N M}
    (h : IsProductOn f p ⊤ a b) : (c.pullback b).IsOpenEmbedding a := by
  obtain ⟨O, hO, hcO, huniv⟩ := hc
  refine ⟨{x | (f x.1, x.2) ∈ O}, hO.preimage
    ((f.toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd), fun y hy => ?_,
    fun T k m hm => ?_⟩
  · obtain ⟨w, hw, hwO⟩ := hcO (b y) hy
    exact ⟨w, hw.pullback b, (congrArg (fun k : Hom N S => (k y, w) ∈ O) h.comm).mpr hwO⟩
  · obtain ⟨g, ⟨hgc, hgp, hgz⟩, hg⟩ := huniv T (f.comp k) m hm
    obtain ⟨l, ⟨rfl, rfl⟩, -⟩ := h.existsUnique T k g hgp.symm fun _ => trivial
    exact ⟨l, ⟨hgc, rfl, hgz⟩, fun l' hl' => h.ext hl'.2.1 (hg (b.comp l') ⟨hl'.1,
      (congrArg (Hom.comp · l') h.comm).symm.trans (congrArg f.comp hl'.2.1), hl'.2.2⟩)⟩

namespace EuclideanFamily

variable (f : Hom S' S) (Y : EuclideanFamily S)

theorem nonempty_productAtlas :
    Nonempty (ProductAtlas f Y.proj (S'.evenDim + 2) (S'.oddDim + 1)) := by
  choose c hc hy using Y.exists_chart
  choose t ht using S'.locallyTrivial
  choose D a b U hU h using fun x : FibrePoints f Y.proj =>
    (Y.isOpenEmbedding (c x.1.2) (hc x.1.2)).exists_isProductOn f (t x.1.1)
  exact ⟨⟨fun x => planeDomain S'.oddDim (D x), a, b, U, h, fun x => (hU x x).2 ⟨ht _, hy _⟩,
    fun x d => (planeDomain S'.oddDim (D x)).locallyTrivial d⟩⟩

/-- The isometry `φ` makes the family `Y'` a pullback of `Y`: its total space is the fibre product
and its charts are the pullbacks of those of `Y`. -/
structure Isometry.IsPullback {f : Hom S' S} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}
    (φ : Isometry f Y' Y) : Prop where
  isProductOn : IsProductOn f Y.proj ⊤ Y'.proj φ.map
  atlas_eq : Y'.atlas = (fun c => c.pullback φ.map) '' Y.atlas

/-- **Families of super Euclidean surfaces have pullbacks.** -/
theorem exists_pullback : ∃ (Y' : EuclideanFamily S') (φ : Isometry f Y' Y), φ.IsPullback := by
  obtain ⟨P⟩ := Y.nonempty_productAtlas f
  have h := P.isProductOn_glued
  let Y' : EuclideanFamily S' :=
    { total := P.glued
      proj := P.left
      atlas := (fun c => c.pullback P.right) '' Y.atlas
      isOpenEmbedding := by
        rintro _ ⟨c, hc, rfl⟩
        exact (Y.isOpenEmbedding c hc).of_isProductOn h
      exists_chart := fun y => by
        obtain ⟨c, hc, hy⟩ := Y.exists_chart (P.right y)
        exact ⟨_, ⟨c, hc, rfl⟩, hy⟩
      isometricAt := by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hy'
        exact PlaneChart.IsometricAt.pullback (φ := P.right) h.comm.symm
          (Y.isometricAt c hc c' hc' _ hy hy') }
  refine ⟨Y', ⟨P.right, h.comm.symm, ?_⟩, h, rfl⟩
  rintro _ ⟨c, hc, rfl⟩ c' hc' y hy hy'
  exact PlaneChart.IsometricAt.pullback (φ := P.right) h.comm.symm
    (Y.isometricAt c hc c' hc' _ hy hy')

end EuclideanFamily

/-- The germ of a morphism along a subset. -/
def CSManifold.Germ.ofHom {M N : CSManifold.{0}} (a : Hom M N) {A : Set M.space} {B : Set N.space}
    (h : MapsTo a A B) : Germ A B :=
  Quot.mk _ ⟨.ofHom a, fun _ _ => trivial, by
    rintro _ ⟨x, hx, rfl⟩
    exact h hx⟩

theorem CSManifold.LocalHom.ofHom_comp_map_comp_inclusion {L M N : CSManifold.{0}} (a : Hom M N)
    (χ : LocalHom L M) {U : Opens L.space} (h : U ≤ ((ofHom a).comp χ).domain)
    (h' : U ≤ χ.domain) :
    ((ofHom a).comp χ).map.comp (L.inclusion h) = a.comp (χ.map.comp (L.inclusion h')) :=
  (comp_map_comp_inclusion (ofHom a) χ h h' fun _ => trivial).trans
    (congrArg a.comp (incl_comp_lift (χ.map.comp (L.inclusion h')) (U := ⊤) fun _ => trivial))

namespace EuclideanFamily.Isometry.IsPullback

variable {S'' : CSManifold.{0}} {f : Hom S' S} {g : Hom S'' S'} {Y'' : EuclideanFamily S''}
  {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} {φ : Isometry f Y' Y} {A : Set Y''.total.space}
  {C' : Set Y'.total.space} {C : Set Y.total.space}

/-- An isometry over a composite of morphisms factors through the pullback. -/
theorem exists_lift (h : φ.IsPullback) {ψ : LocalHom Y''.total Y.total}
    (hψ : IsIsometry (f.comp g) Y'' Y ψ) : ∃ k : Hom (Y''.total.sub ψ.domain) Y'.total,
      IsIsometry g Y'' Y' ⟨ψ.domain, k⟩ ∧ φ.map.comp k = ψ.map ∧ ∀ {A : Set Y''.total.space},
        A ⊆ ψ.domain → ((LocalHom.ofHom φ.map).comp ⟨ψ.domain, k⟩).AgreeNear A ψ := by
  obtain ⟨k, ⟨hk, e⟩, -⟩ := h.isProductOn.existsUnique _
    (g.comp (Y''.proj.comp (Y''.total.incl ψ.domain))) ψ.map hψ.toIsometry.proj_comp.symm
      fun _ => trivial
  refine ⟨k, ⟨⟨k, hk, ?_⟩, rfl⟩, e, fun hA => ⟨ψ.domain, fun x hx =>
    LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, le_rfl, hA,
      (LocalHom.ofHom_comp_map_comp_inclusion φ.map ⟨ψ.domain, k⟩ _ le_rfl).trans
        (congrArg (Hom.comp · (Y''.total.inclusion le_rfl)) e)⟩⟩
  rw [h.atlas_eq]
  rintro c'' hc'' _ ⟨c, hc, rfl⟩ y hy hy'
  have he : φ.map (k y) = ψ.map y := congrArg (fun q : Hom _ Y.total => q y) e
  exact (congrArg (fun q : Hom _ Y.total => PlaneChart.IsometricAt (Y''.sub ψ.domain).proj c''
    (c.pullback q) y) e).mpr
      (hψ.toIsometry.isometricAt c'' hc'' c hc y hy (he ▸ hy' : ψ.map y ∈ c.domain))

/-- Isometries to the pullback agree if their composites with the projection do. -/
theorem agreeNear (h : φ.IsPullback) {χ χ' : LocalHom Y''.total Y'.total}
    (hχ : IsIsometry g Y'' Y' χ) (hχ' : IsIsometry g Y'' Y' χ')
    (e : ((LocalHom.ofHom φ.map).comp χ).AgreeNear A ((LocalHom.ofHom φ.map).comp χ')) :
    χ.AgreeNear A χ' := by
  obtain ⟨U, h₁, h₂, hA, e⟩ := e
  have hU {χ : LocalHom Y''.total Y'.total} (h : U ≤ ((LocalHom.ofHom φ.map).comp χ).domain) :
      U ≤ χ.domain := fun x hx => (LocalHom.mem_domain_comp.1 (h hx)).1
  have hp {χ : LocalHom Y''.total Y'.total} (h : U ≤ χ.domain) (hχ : IsIsometry g Y'' Y' χ) :
      Y'.proj.comp (χ.map.comp (Y''.total.inclusion h)) =
        g.comp (Y''.proj.comp (Y''.total.incl U)) :=
    (congrArg (Hom.comp · (Y''.total.inclusion h)) hχ.toIsometry.proj_comp).trans
      (congrArg (fun q => g.comp (Y''.proj.comp q)) (incl_comp_inclusion h))
  exact ⟨U, hU h₁, hU h₂, hA, h.isProductOn.ext ((hp _ hχ).trans (hp _ hχ').symm)
    ((LocalHom.ofHom_comp_map_comp_inclusion _ _ h₁ _).symm.trans
      (e.trans (LocalHom.ofHom_comp_map_comp_inclusion _ _ h₂ _)))⟩

/-- Germs of isometries to the pullback are equal if their composites with the projection are. -/
theorem germ_ext (h : φ.IsPullback) (hC : φ.map ⁻¹' C = C') {χ χ' : Germ A C'}
    (hχ : IsIsometricGerm g Y'' Y' χ) (hχ' : IsIsometricGerm g Y'' Y' χ')
    (e : (Germ.ofHom φ.map hC.superset).comp χ = (Germ.ofHom φ.map hC.superset).comp χ') :
    χ = χ' := by
  obtain ⟨χ, rfl, hχ⟩ := hχ
  obtain ⟨χ', rfl, hχ'⟩ := hχ'
  exact Quot.sound (h.agreeNear hχ hχ' (Germ.mk_eq_mk_iff.1 e))

/-- The germ of an isometry over a composite of morphisms factors uniquely through the pullback. -/
theorem existsUnique_germ (h : φ.IsPullback) (hC : φ.map ⁻¹' C = C') {ψ : Germ A C}
    (hψ : IsIsometricGerm (f.comp g) Y'' Y ψ) : ∃! χ : Germ A C', IsIsometricGerm g Y'' Y' χ ∧
      (Germ.ofHom φ.map hC.superset).comp χ = ψ := by
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' hχ hχ' =>
    h.germ_ext hC hχ.1 hχ'.1 (hχ.2.trans hχ'.2.symm)
  subst hC
  obtain ⟨ψ, rfl, hψ⟩ := hψ
  obtain ⟨k, hk, e, hk'⟩ := h.exists_lift hψ
  refine ⟨Quot.mk _ ⟨⟨ψ.1.domain, k⟩, ψ.2.1, ?_⟩, ⟨_, rfl, hk⟩, Quot.sound (hk' ψ.2.1)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ψ.2.2 ⟨x, hx, (congrArg (fun q : Hom _ Y.total => q x) e).symm⟩

/-- The projection of the pullback is fibrewise invertible. -/
theorem isFibrewise (h : φ.IsPullback) (hC : φ.map ⁻¹' C = C') :
    (Germ.ofHom φ.map hC.superset).IsFibrewise Y'.proj Y.proj f := fun s => by
  subst hC
  have h := h.isProductOn.bijOn_fibre s
  refine ⟨fun x hx => h.mapsTo hx, fun x hx y hy e => Subtype.ext (h.injOn hx hy
    (congrArg Subtype.val e)), fun y hy => ?_⟩
  obtain ⟨x, hx, e⟩ := h.surjOn hy
  exact ⟨⟨x, (e ▸ y.2 : φ.map x ∈ C)⟩, hx, Subtype.ext e⟩

/-- An isometry `κ` of families over one parameter space has a pullback `κ'`. -/
theorem exists_isometry (h : φ.IsPullback) {Z' : EuclideanFamily S'} {Z : EuclideanFamily S}
    {ψ : Isometry f Z' Z} (h' : ψ.IsPullback) {κ : LocalHom Y.total Z.total}
    (hκ : IsIsometry (.id S) Y Z κ) : ∃ κ' : LocalHom Y'.total Z'.total,
      IsIsometry (.id S') Y' Z' κ' ∧
      (∀ A ⊆ φ.map ⁻¹' κ.domain, A ⊆ κ'.domain ∧
        ((LocalHom.ofHom ψ.map).comp κ').AgreeNear A (κ.comp (.ofHom φ.map))) ∧
      (∀ P, κ'.image (φ.map ⁻¹' P) = ψ.map ⁻¹' κ.image P) ∧
      ∀ P, InjOn κ.map (Subtype.val ⁻¹' P) →
        InjOn κ'.map (Subtype.val ⁻¹' (φ.map ⁻¹' P)) := by
  obtain ⟨k, hk, e, hk'⟩ := h'.exists_lift (g := .id S') (hκ.comp φ.isIsometry)
  let D := (κ.comp (.ofHom φ.map)).domain
  have hD (x) : x ∈ D ↔ φ.map x ∈ κ.domain :=
    LocalHom.mem_domain_comp.trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have he (x : D) : ψ.map (k x) = κ.map ⟨φ.map x.1, (hD x.1).1 x.2⟩ :=
    congrArg (fun q : Hom _ Z.total => q x) e
  have hp (x : D) : Z'.proj (k x) = Y'.proj x.1 := hk.proj_apply x
  refine ⟨⟨D, k⟩, hk, fun A hA => ?_, fun P => ?_, fun P hP => ?_⟩
  · have hA : A ⊆ D := fun x hx => (hD x).2 (hA hx)
    exact ⟨hA, hk' hA⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (he x).symm⟩
    · rintro ⟨y, hy, hyz⟩
      have hz : Y.proj y.1 = f (Z'.proj z) := (hκ.proj_apply y).symm.trans
        ((congrArg Z.proj hyz).trans (congrArg (fun q : Hom _ S => q z) ψ.proj_comp))
      obtain ⟨x, hx, hxy⟩ := (h.isProductOn.bijOn_fibre (Z'.proj z)).surjOn hz
      let x' : D := ⟨x, (hD x).2 (hxy ▸ y.2)⟩
      refine ⟨x', (hxy ▸ hy : φ.map x ∈ P), (h'.isProductOn.bijOn_fibre (Z'.proj z)).injOn
        ((hp x').trans hx) rfl ((he x').trans (Eq.trans ?_ hyz))⟩
      exact congrArg κ.map (Subtype.ext hxy)
  · intro x hx y hy hxy
    have hxy' := hP hx hy ((he x).symm.trans ((congrArg ψ.map hxy).trans (he y)))
    exact Subtype.ext ((h.isProductOn.bijOn_fibre (Y'.proj y.1)).injOn
      ((hp x).symm.trans ((congrArg Z'.proj hxy).trans (hp y))) rfl (congrArg Subtype.val hxy'))

end EuclideanFamily.Isometry.IsPullback

end FurtherTheory

end
