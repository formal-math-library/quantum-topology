import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatio
import Canon.Lemmas.RingTheory.BaseChangeMapLocalization

/-!
# Classes of a modification over smaller opens of the base

On a disc square over a product with an affine base the lattice over an affine open of the base
is spanned by the restrictions of that over a larger one, on the disc and on boxes.  So the classes
change base along restriction: over the open of a function they are the classes with the function
inverted.

## Main results

* `LanglandsTheory.image_eq_span_res`, `LanglandsTheory.latticeBox_eq_span_res`
* `LanglandsTheory.isBaseChangeMap_classRes`, `LanglandsTheory.IsClassReading.isBaseChangeMap`
* `LanglandsTheory.exists_classRes_eq_pow_smul`, `LanglandsTheory.classRes_eq_zero_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- A map of rings is a base change map of the first along itself. -/
theorem isBaseChangeMap_ringHom {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    f.IsBaseChangeMap (f : A →+ B) where
  map_smul r x := map_mul f r x
  existsUnique P _ _ v hv := ⟨LinearMap.toSpanSingleton B P (v 1), fun x => by
    show f x • v 1 = v x
    rw [← hv, smul_eq_mul, mul_one], fun w hw => LinearMap.ext_ring (by
    rw [LinearMap.toSpanSingleton_apply, one_smul, ← hw 1]
    exact congrArg w (map_one f).symm)⟩

/-- In a pushout of rings, a span over the corner of restrictions of a submodule lies in every
subgroup with them that is stable under the second ring. -/
theorem mem_of_mem_span_of_isPushout {R S R' S' : CommRingCat.{u}} {φ : R ⟶ S} {θ : R ⟶ R'}
    {ι : S ⟶ S'} {ψ : R' ⟶ S'} (h : IsPushout φ θ ι ψ) {M N : Type u} [AddCommGroup M]
    [AddCommGroup N] [Module R' M] [Module S' N] {u : M →+ N}
    (hu : ∀ (r : R') x, u (r • x) = ψ r • u x) (K : Submodule R' M) (G : AddSubgroup N)
    (hG : ∀ (s : S), ∀ x ∈ G, ι s • x ∈ G) (hK : ∀ x ∈ K, u x ∈ G) {n : N}
    (hn : n ∈ Submodule.span S' (u '' K)) : n ∈ G := by
  let := Module.compHom R' θ.hom
  let := Module.compHom S' ι.hom
  have hbc := (CommRingCat.isBaseChangeMap_comp_of_isPushout h
    (isBaseChangeMap_ringHom ψ.hom)).span_range
  suffices ∀ d : S', d • n ∈ G by simpa using this 1
  induction hn using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    intro d
    have hd : d ∈ Submodule.span S (Set.range (ψ.hom : R' →+ S')) := hbc.ge trivial
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨r, rfl⟩ := hd
      exact hu r x ▸ hK _ (K.smul_mem r hx)
    | zero =>
      rw [zero_smul]
      exact G.zero_mem
    | add a b _ _ ha hb =>
      rw [add_smul]
      exact G.add_mem ha hb
    | smul s a _ ha =>
      rw [show s • a = ι s * a from rfl, mul_smul]
      exact hG s _ ha
  | zero => simp
  | add a b _ _ ha hb => exact fun d => by simpa [smul_add] using G.add_mem (ha d) (hb d)
  | smul a x _ hx => exact fun d => by simpa [smul_smul] using hx (d * a)

/-- A bijective semilinear map over a surjective map of rings is a base change map. -/
theorem isBaseChangeMap_of_bijective {A B M N : Type u} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module B N] {f : A →+* B} (hf : Function.Surjective f)
    (u : M →ₛₗ[f] N) (hu : Function.Bijective u) : f.IsBaseChangeMap u.toAddMonoidHom := by
  refine ⟨u.map_smulₛₗ, fun P _ _ v hv => ?_⟩
  have e : ∀ x, u ((Equiv.ofBijective u hu).symm x) = x := (Equiv.ofBijective u hu).apply_symm_apply
  refine ⟨⟨⟨fun x => v ((Equiv.ofBijective u hu).symm x), fun x y => ?_⟩, fun r x => ?_⟩,
    fun x => congrArg v ((Equiv.ofBijective u hu).symm_apply_apply x), fun z hz => ?_⟩
  · rw [← map_add]
    exact congrArg v (hu.1 (by rw [e, map_add, e, e]))
  · obtain ⟨a, rfl⟩ := hf r
    show v _ = f a • v _
    rw [← hv]
    exact congrArg v (hu.1 (by rw [e, u.map_smulₛₗ, e]))
  · refine LinearMap.ext fun x => ?_
    exact (congrArg z (e x).symm).trans (hz _)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The multiples by an ideal sheaf on a smaller affine open are spanned by the restrictions. -/
theorem smul_top_eq_span_res {Y : Scheme.{u}} (E : Y.Modules) [E.IsQuasicoherent]
    (J : Y.IdealSheafData) {A B : Y.affineOpens} (h : B.1 ≤ A.1) :
    J.ideal B • (⊤ : Submodule Γ(Y, B.1) Γ(E, B.1)) =
      Submodule.span Γ(Y, B.1)
        (E.res h '' (J.ideal A • (⊤ : Submodule Γ(Y, A.1) Γ(E, A.1)) :)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · have hbc := Scheme.Modules.isBaseChangeMap_res E A.2 B.2 h
    rw [← Scheme.IdealSheafData.map_ideal J (U := B) (V := A) h, Ideal.map, ← hbc.span_range,
      Submodule.span_smul_span]
    refine Submodule.span_mono ?_
    intro x hx
    obtain ⟨_, ⟨r, hr, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
    exact ⟨r • y, Submodule.smul_mem_smul hr trivial, Scheme.Modules.res_smul ..⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y z hy hz => ?_
    · rw [Scheme.Modules.res_smul]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [← Scheme.IdealSheafData.map_ideal J (U := B) (V := A) h]
      exact Ideal.mem_map_of_mem _ hr
    · rw [SetLike.mem_coe, res_add]
      exact add_mem hy hz

/-- **The image on a smaller affine open of the disc over one of the space is spanned by the
restrictions.** -/
theorem image_eq_span_res {Y : Over (Spec (CommRingCat.of k))} {c : DiscSquare H Y} {F F' : c.Side}
    {V : FDComod.{u, u} k H} {M M' : ℕ} (hL : F.IsLattice F' V M M') {A : c.D.left.affineOpens}
    {U : Y.left.Opens} (hU : IsAffineOpen (c.j.left ⁻¹ᵁ U)) (h : c.j.left ⁻¹ᵁ U ≤ A.1) :
    F.image F' V M ⟨_, hU⟩ =
      Submodule.span Γ(c.D.left, c.j.left ⁻¹ᵁ U)
        ((F'.Q.associatedBundle V).res h '' (F.image F' V M A :)) := by
  refine le_antisymm (fun n' hn' => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨n, hn, hp⟩ := mem_discImage.1 hn'
    have := F.Q.isQuasicoherent_associatedBundle V
    rw [smul_top_eq_span_res (F.Q.associatedBundle V) _ (A := A) (B := ⟨_, hU⟩) h] at hn
    have key : ∃ n'' ∈ Submodule.span Γ(c.D.left, c.j.left ⁻¹ᵁ U)
        ((F'.Q.associatedBundle V).res h '' (F.image F' V M A :)),
        (n, n'') ∈ partners F.d F'.d V (c.j.left ⁻¹ᵁ U) := by
      clear hp hn'
      induction hn using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨y', hy'⟩ := exists_partner_of_top hL.partner hy
        exact ⟨_, Submodule.subset_span ⟨y', mem_discImage.2 ⟨y, hy, hy'⟩, rfl⟩,
          partners_res V h hy'⟩
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        exact (partners F.d F'.d V (c.j.left ⁻¹ᵁ U)).zero_mem
      | add a b _ _ ha hb =>
        obtain ⟨a', ha', hpa⟩ := ha
        obtain ⟨b', hb', hpb⟩ := hb
        refine ⟨a' + b', Submodule.add_mem _ ha' hb', ?_⟩
        rw [← Prod.mk_add_mk]
        exact Submodule.add_mem _ hpa hpb
      | smul r a _ ha =>
        obtain ⟨a', ha', hpa⟩ := ha
        refine ⟨r • a', Submodule.smul_mem _ r ha', ?_⟩
        rw [← Prod.smul_mk]
        exact Submodule.smul_mem _ r hpa
    obtain ⟨n'', h'', hp''⟩ := key
    have e : n' = n'' := c.isDiscAlong.injective_on_punctured V c.opensRange_κ F'.d (W := U)
      (((mem_partners (V := V)).1 hp).symm.trans ((mem_partners (V := V)).1 hp''))
    exact e ▸ h''
  · rintro _ ⟨x, hx, rfl⟩
    exact res_mem_discImage (B := ⟨_, hU⟩) h hx

section Product

variable {C S : Over (Spec (CommRingCat.of k))} {c : DiscSquare H (C ⊗ S)}
  {V : FDComod.{u, u} k H} {M : ℕ} {W W' : S.left.affineOpens} (h : W'.1 ≤ W.1)

/-- **The multiples on the box over a smaller open of the base are spanned by the restrictions.** -/
theorem latticeBox_eq_span_res (F : c.Side) (U : C.left.affineOpens) :
    latticeBox c F V M W' U =
      Submodule.span Γ(S.left, W'.1)
        (resSec (bundle F V) (box_mono (f := C.hom) (S := S) (U' := U.1) le_rfl h) ''
          (latticeBox c F V M W U :)) := by
  have := F.P.isQuasicoherent_associatedBundle V
  have e := smul_top_eq_span_res (F.P.associatedBundle V) (c.I ^ M)
    (A := boxOpen U W) (B := boxOpen U W') (box_mono le_rfl h)
  let G := (Submodule.span Γ(S.left, W'.1)
    (resSec (bundle F V) (box_mono (f := C.hom) (S := S) (U' := U.1) le_rfl h) ''
      (latticeBox c F V M W U :))).toAddSubgroup
  have hG : ∀ (s : Γ(S.left, W'.1)) (x : Γ(bundle F V, box C.hom S U.1 W'.1)),
      x ∈ G → s • x ∈ G := fun s _ hx => Submodule.smul_mem _ s hx
  have hK : ∀ x ∈ latticeBox c F V M W U,
      resSec (bundle F V) (box_mono (f := C.hom) (S := S) (U' := U.1) le_rfl h) x ∈ G :=
    fun x hx => Submodule.subset_span (Set.mem_image_of_mem _ hx)
  refine le_antisymm (fun n hn => ?_) (Submodule.span_le.2 ?_)
  · exact mem_of_mem_span_of_isPushout (N := Γ(F.P.associatedBundle V, (boxOpen U W').1))
      (isPushout_box_res (f := C.hom) (S := S) U.2 W.2 W'.2 h).flip
      (u := resSec (bundle F V) (box_mono (f := C.hom) (S := S) (U' := U.1) le_rfl h))
      (fun r x => Scheme.Modules.res_smul ..) (boxMultiples c F V M W U) G
      (fun s x hx => hG s x hx) (fun x hx => hK x hx)
      (e.le hn)
  · rintro _ ⟨x, hx, rfl⟩
    exact e.ge (Submodule.subset_span ⟨x, hx, rfl⟩)

variable [IsAffine S.left]

/-- The functions on the disc over opens of the base change base along restriction. -/
theorem isPushout_discBase :
    IsPushout (S.left.presheaf.map (homOfLE h).op)
      (CommRingCat.ofHom (discBaseHom c W)) (CommRingCat.ofHom (discBaseHom c W'))
      (c.D.left.presheaf.map (homOfLE (fun _ hx => h hx :
        (discBase c W').1 ≤ (discBase c W).1)).op) := by
  have H : IsPullback (𝟙 c.D.left) (c.j.left ≫ pullback.snd C.hom S.hom)
      (c.j.left ≫ pullback.snd C.hom S.hom) (𝟙 S.left) := .of_horiz_isIso ⟨by simp⟩
  have hUY : (discBase c W').1 =
      𝟙 c.D.left ⁻¹ᵁ (discBase c W).1 ⊓ (c.j.left ≫ pullback.snd C.hom S.hom) ⁻¹ᵁ W'.1 :=
    le_antisymm (le_inf (fun x hx => h hx) le_rfl) inf_le_right
  have e := ((isIso_pushoutSection_iff H h le_rfl hUY).1
    (isIso_pushoutSection_of_isAffineOpen H h le_rfl hUY W.2 W'.2 (discBase c W).2)).flip
  simp only [Scheme.Modules.id_appLE] at e
  exact e

variable {F F' : c.Side} {M' : ℕ} (hL : F.IsLattice F' V M M')

include hL in
/-- **Restriction of classes changes base along the restriction of functions.** -/
theorem isBaseChangeMap_of_classMk
    (u : ClassModule c F F' V M W →+ ClassModule c F F' V M W')
    (hu : ∀ x, u (classMk c F F' V M W x) = classMk c F F' V M W'
      ((F'.Q.associatedBundle V).res (fun _ hx => h hx) x)) :
    (S.left.presheaf.map (homOfLE h).op).hom.IsBaseChangeMap u := by
  have := F'.Q.isQuasicoherent_associatedBundle V
  let := Module.compHom Γ(F'.Q.associatedBundle V, (discBase c W).1) (discBaseHom c W)
  let := Module.compHom Γ(F'.Q.associatedBundle V, (discBase c W').1) (discBaseHom c W')
  have hbc : (S.left.presheaf.map (homOfLE h).op).hom.IsBaseChangeMap
      ((F'.Q.associatedBundle V).presheaf.map (homOfLE (fun _ hx => h hx :
        (discBase c W').1 ≤ (discBase c W).1)).op).hom :=
    CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_discBase h)
      (Scheme.Modules.isBaseChangeMap_res _ (discBase c W).2 (discBase c W').2 fun _ hx => h hx)
  refine ⟨fun r t => ?_, fun P _ _ v hv => ?_⟩
  · obtain ⟨x, rfl⟩ := classMk_surjective t
    rw [smul_classMk, hu, hu, smul_classMk]
    exact congrArg (classMk c F F' V M W') (hbc.map_smul r x)
  obtain ⟨w, hw, huniq⟩ := hbc.existsUnique P (v.comp (classMk c F F' V M W)) fun r x =>
    (congrArg v (smul_classMk V r x).symm).trans (hv r _)
  have hker : (F.image F' V M (discBase c W')).toAddSubgroup ≤ w.toAddMonoidHom.ker := by
    intro n hn
    rw [Submodule.mem_toAddSubgroup,
      image_eq_span_res hL (A := discBase c W) (discBase c W').2 (fun _ hx => h hx)] at hn
    refine mem_of_mem_span_of_isPushout (N := Γ(F'.Q.associatedBundle V, (discBase c W').1))
      (isPushout_discBase h)
      (u := ((F'.Q.associatedBundle V).presheaf.map (homOfLE (fun _ hx => h hx :
        (discBase c W').1 ≤ (discBase c W).1)).op).hom)
      (fun r x => Scheme.Modules.res_smul ..) (F.image F' V M (discBase c W)) _
      (fun s x hx => ?_) (fun x hx => ?_) hn
    · show w (s • x) = 0
      rw [map_smul, show w x = 0 from hx, smul_zero]
    · show w _ = 0
      rw [hw, AddMonoidHom.comp_apply, classMk_eq_zero.2 hx, map_zero]
  let w' : ClassModule c F F' V M W' →+ P :=
    QuotientAddGroup.lift (F.image F' V M (discBase c W')).toAddSubgroup w.toAddMonoidHom hker
  refine ⟨⟨w'.toAddHom, fun r t => ?_⟩, fun t => ?_, fun z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := classMk_surjective t
    exact w.map_smul r x
  · obtain ⟨x, rfl⟩ := classMk_surjective t
    rw [hu]
    exact hw x
  · let zw : Γ(F'.Q.associatedBundle V, (discBase c W').1) →ₗ[Γ(S.left, W'.1)] P :=
      { toFun := fun x => z (classMk c F F' V M W' x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun r x => z.map_smul r (classMk c F F' V M W' x) }
    have e : zw = w := huniq zw fun x => (congrArg z (hu x).symm).trans (hz _)
    refine LinearMap.ext fun t => ?_
    obtain ⟨x, rfl⟩ := classMk_surjective t
    exact LinearMap.congr_fun e x

end Product

section Reading

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {E F : c.Side} {M M' : ℕ}
  (hL : E.IsLattice F (adjointComodule k H) M M')

include hL in
omit [IsSeparated X.hom] in
/-- **The classes over a smaller open of the base are those over a larger with the functions
there.** -/
theorem isBaseChangeMap_classRes {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) :
    ((testScheme R).left.presheaf.map (homOfLE h).op).hom.IsBaseChangeMap (classRes E F M h) :=
  isBaseChangeMap_of_classMk h hL _ (classRes_classMk E F M h)

variable {W W' : (testScheme R).left.affineOpens} (g : Γ((testScheme R).left, W.1))
  (hW' : W'.1 = (testScheme R).left.basicOpen g)

include hW' in
omit [Algebra.FiniteType k H] [IsSeparated X.hom] in
/-- The functions on the open of a function are those around it with the function inverted. -/
theorem isLocalization_away_res (h : W'.1 ≤ W.1) :
    letI := ((testScheme R).left.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsLocalization.Away g Γ((testScheme R).left, W'.1) := by
  obtain ⟨W', hW''⟩ := W'
  obtain rfl : W' = (testScheme R).left.basicOpen g := hW'
  exact W.2.isLocalization_basicOpen g

include hL hW' in
omit [IsSeparated X.hom] in
/-- Classes over the open of a function extend up to a power of it. -/
theorem exists_classRes_eq_pow_smul (h : W'.1 ≤ W.1)
    (y : ClassModule c E F (adjointComodule k H) M W') :
    ∃ (n : ℕ) (x : ClassModule c E F (adjointComodule k H) M W),
      classRes E F M h x = (testScheme R).left.presheaf.map (homOfLE h).op g ^ n • y :=
  have hbc := isBaseChangeMap_classRes hL h
  ((RingHom.isBaseChangeMap_iff_of_away g (isLocalization_away_res g hW' h)
    hbc.map_smul).1 hbc).1 y

include hL hW' in
omit [IsSeparated X.hom] in
/-- A class vanishes over the open of a function exactly when a power of it kills the class. -/
theorem classRes_eq_zero_iff (h : W'.1 ≤ W.1) (x : ClassModule c E F (adjointComodule k H) M W) :
    classRes E F M h x = 0 ↔ ∃ n : ℕ, g ^ n • x = 0 := by
  have hbc := isBaseChangeMap_classRes hL h
  refine ⟨((RingHom.isBaseChangeMap_iff_of_away g (isLocalization_away_res g hW' h)
    hbc.map_smul).1 hbc).2 x, fun ⟨n, hn⟩ => ?_⟩
  let := ((testScheme R).left.presheaf.map (homOfLE h).op).hom.toAlgebra
  have := isLocalization_away_res g hW' h
  have hu : IsUnit ((testScheme R).left.presheaf.map (homOfLE h).op g) :=
    IsLocalization.Away.algebraMap_isUnit g
  have e := hbc.map_smul (g ^ n) x
  rw [hn, map_zero, map_pow] at e
  exact (hu.pow n).smul_left_cancel.1 (e.symm.trans (smul_zero _).symm)

include hL in
omit [IsSeparated X.hom] in
/-- **A module read in the classes has as classes over every open its base change.** -/
theorem IsClassReading.isBaseChangeMap {T : Type u} [AddCommGroup T] [Module R T]
    {q : ∀ W : (testScheme R).left.affineOpens,
      T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
    (hq : IsClassReading q) (W : (testScheme R).left.affineOpens) :
    (openParam R W).IsBaseChangeMap (q W).toAddMonoidHom := by
  have hs : Function.Surjective (openParam R ⟨⊤, isAffineOpen_top _⟩) := fun r => by
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 r
    exact ⟨a, (congrArg _ ha).trans
      (ConcreteCategory.congr_hom ((testScheme R).left.presheaf.map_id _) r)⟩
  suffices key : ∀ W₀ : (testScheme R).left.affineOpens, Function.Surjective (openParam R W₀) →
      Function.Bijective (q W₀) → W.1 ≤ W₀.1 →
      (openParam R W).IsBaseChangeMap (q W).toAddMonoidHom from
    key _ hs hq.bijective le_top
  intro W₀ hs hb h
  have e := (isBaseChangeMap_of_bijective hs (q W₀) hb).comp (isBaseChangeMap_classRes hL h)
  rw [show (classRes E F M h).comp (q W₀).toAddMonoidHom = (q W).toAddMonoidHom from
      AddMonoidHom.ext fun t => hq.classRes_apply h t,
    show ((testScheme R).left.presheaf.map (homOfLE h).op).hom.comp (openParam R W₀) =
      openParam R W by rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp]; rfl]
    at e
  exact e

end Reading

end LanglandsTheory

end
