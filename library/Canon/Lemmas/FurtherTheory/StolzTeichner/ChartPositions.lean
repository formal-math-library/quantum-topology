import Canon.Lemmas.FurtherTheory.StolzTeichner.IsoOnto
import Canon.Lemmas.FurtherTheory.StolzTeichner.UniverseLift

/-!
# Positions in charts

The position of a point in a chart with values in the super Euclidean plane consists of its
parameter and the value of its coordinate `z`.

## Main results

* `FurtherTheory.PlaneChart.IsOpenEmbedding.isOpenEmbedding_position`: a chart that is an open
  embedding identifies its points with their positions.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {L M N S : CSManifold.{u}}

theorem CSManifold.Hom.onOpen_restrict' {g : Hom L M} {U V : Opens M.space} (h : V ≤ U)
    (hg : ∀ x, g x ∈ V) (a : M.functions U) :
    g.onOpen V hg (M.restrict h a) = g.onOpen U (fun x => h (hg x)) a :=
  g.restrict_pullback h (top_le_comap hg) a

/-- There is a constant morphism with a given value. -/
theorem CSManifold.exists_const (M : CSManifold.{u}) (x : N.space) :
    ∃ f : Hom M N, (∀ t, f t = x) ∧ ∀ (U : Opens N.space) (hU : ∀ t, f t ∈ U) (a : N.functions U) c,
      x ∈ U → N.HasValue a x c → f.onOpen U hU a = algebraMap ℂ _ c := by
  obtain ⟨φ, hφ⟩ := N.exists_value (U := ⊤) (x := x) trivial
  let F : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤) :=
    { toAlgHom := (Algebra.ofId ℂ (M.functions ⊤)).comp φ
      map_parity := fun a => by
        have h : φ ((N.functions ⊤).parity a) = φ a :=
          (hφ _ _).1 (((hφ a _).2 rfl).pullback N.flip)
        change algebraMap ℂ _ (φ _) = (M.functions ⊤).parity (algebraMap ℂ _ (φ a))
        rw [h, ComplexSuperalgebra.parity_algebraMap] }
  obtain ⟨f, hf, hF⟩ := exists_onGlobal_eq F (fun _ => x) fun a t c h => by
    rw [hφ] at h
    subst h
    exact M.hasValue_algebraMap (U := ⊤) trivial _
  refine ⟨f, hf, fun U hU a c hx h => ?_⟩
  obtain ⟨b, V, hV, hxV, e⟩ := N.exists_restrict_eq hx a
  have hfV : ∀ t, f t ∈ V := fun t => (hf t).symm ▸ hxV
  have hb : φ b = c := (hφ b c).1 fun d hd => by
    obtain ⟨W, hW, hxW, hu⟩ := (e ▸ h.restrict hV hxV : N.HasValue (N.restrict le_top b) x c) d hd
    rw [N.restrict_restrict] at hu
    exact ⟨W, _, hxW, hu⟩
  rw [← Hom.onOpen_restrict' hV hfV, ← e, Hom.onOpen_restrict, hF, ← hb]
  rfl

/-- The value of a function depends continuously on the point. -/
theorem CSManifold.continuous_value {U : Opens M.space} {a : M.functions U} {v : U → ℂ}
    (h : ∀ x : U, M.HasValue a x (v x)) : Continuous v := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨t, ht⟩ := M.locallyTrivial x.1
  have hf : Continuous fun y => ExteriorAlgebra.algebraMapInv ((t.onCoords U a).1 y) :=
    (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (t.onCoords U a)).2.continuous
  let j : (t.domain ⊓ U : Opens M.space) → U := fun y => ⟨y.1, y.2.2⟩
  have hj : Topology.IsOpenEmbedding j := Opens.isOpenEmbedding_of_le inf_le_right
  let k : (t.domain ⊓ U : Opens M.space) → t.coords U := fun y => t.point y.2.1 y.2.2
  have hk : Continuous k := Continuous.subtype_mk (continuous_subtype_val.comp
    (t.chart.continuous.comp (continuous_subtype_val.subtype_mk _))) _
  refine (hj.continuousAt_iff (x := ⟨x.1, ht, x.2⟩)).1 ?_
  have e : v ∘ j = fun y => ExteriorAlgebra.algebraMapInv ((t.onCoords U a).1 (k y)) :=
    funext fun y => ((hasValue_iff t y.2.1 y.2.2).1 (h (j y))).symm
  rw [e]
  exact (hf.comp hk).continuousAt

/-- The points of the domain of a chart are determined by their parameters and the coordinate
`z`. -/
theorem PlaneChart.IsOpenEmbedding.eq_of_hasValue {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {y y' : M.space} (hy : y ∈ c.domain) (hy' : y' ∈ c.domain)
    (h : p y = p y') {w : ℂ} (hw : M.HasValue c.coords.z y w) (hw' : M.HasValue c.coords.z y' w) :
    y = y' := by
  obtain ⟨O, -, hO, hu⟩ := hc
  obtain ⟨f, hf, hF⟩ := exists_const M y
  obtain ⟨f', hf', hF'⟩ := exists_const M y'
  have hfc : ∀ t, f t ∈ c.domain := fun t => (hf t).symm ▸ hy
  have hfc' : ∀ t, f' t ∈ c.domain := fun t => (hf' t).symm ▸ hy'
  have hθ : ∀ {x}, x ∈ c.domain → M.HasValue c.coords.θ x 0 := fun hx => by
    simpa using hasValue_mul_of_odd hx c.coords.parity_θ 1
  have hz : ∀ {x}, x ∈ c.domain → M.HasValue c.coords.z x w →
      M.HasValue c.coords.zbar x (starRingEnd ℂ w) := fun {x} hx h => by
    obtain ⟨v, hv, hv'⟩ := c.coords.conj x hx
    exact h.unique hx hv ▸ hv'
  let m : PlanePoint M ⊤ := (c.coords.pullback f).restrict (top_le_comap hfc)
  have e : p.comp f' = p.comp f := Hom.ext_onGlobal fun a => by
    obtain ⟨v, hv⟩ := exists_hasValue (U := ⊤) (x := p y) trivial a
    have k : ∀ (f : Hom M M) (y : M.space) (hf : ∀ t, f t = y) (hF : ∀ (U : Opens M.space)
        (hU : ∀ t, f t ∈ U) (a : M.functions U) c, y ∈ U → M.HasValue a y c →
          f.onOpen U hU a = algebraMap ℂ _ c) (h : S.HasValue a (p y) v),
        (p.comp f).onGlobal a = algebraMap ℂ _ v := fun f y hf hF h =>
      (p.onOpen_comp ⊤ (fun _ => trivial) f a).trans
        (hF ⊤ (fun _ => trivial) _ _ trivial
          ((h.pullback p).restrict (top_le_comap (g := p) (U := ⊤) fun _ => trivial) trivial))
    rw [k f y hf hF hv, k f' y' hf' hF' (h ▸ hv)]
  have hm : ∀ t, ∃ w, M.HasValue m.z t w ∧ ((p.comp f) t, w) ∈ O := fun t => by
    obtain ⟨v, hv, hvO⟩ := hO (f t) (hfc t)
    exact ⟨v, (hv.pullback f).restrict (top_le_comap hfc) trivial, hvO⟩
  obtain ⟨g, -, hg⟩ := hu M (p.comp f) m hm
  have h₁ := hg f ⟨hfc, rfl, (pullback_eq_restrict_iff _ f hfc m).2 ⟨rfl, rfl, rfl⟩⟩
  have h₂ := hg f' ⟨hfc', e, (pullback_eq_restrict_iff _ f' hfc' m).2
    ⟨(hF' _ hfc' _ _ hy' hw').trans (hF _ hfc _ _ hy hw).symm,
      (hF' _ hfc' _ _ hy' (hz hy' hw')).trans (hF _ hfc _ _ hy (hz hy hw)).symm,
      (hF' _ hfc' _ _ hy' (hθ hy')).trans (hF _ hfc _ _ hy (hθ hy)).symm⟩⟩
  rw [← hf y, ← hf' y, h₁, h₂]

/-- The position of a point in a chart: its parameter and the value of the coordinate `z`. -/
def PlaneChart.position (p : Hom M S) (c : PlaneChart M) (y : c.domain) : S.space × ℂ :=
  (p y.1, (exists_hasValue y.2 c.coords.z).choose)

theorem PlaneChart.position_eq {p : Hom M S} {c : PlaneChart M} (y : c.domain) {w : ℂ}
    (h : M.HasValue c.coords.z y w) : c.position p y = (p y.1, w) :=
  Prod.ext rfl ((exists_hasValue y.2 c.coords.z).choose_spec.unique y.2 h)

/-- A chart that is an open embedding identifies its points with their positions. -/
theorem PlaneChart.IsOpenEmbedding.isOpenEmbedding_position {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) : Topology.IsOpenEmbedding (c.position p) := by
  choose v hv using fun y : c.domain => exists_hasValue y.2 c.coords.z
  rw [show c.position p = fun y => (p y.1, v y) from funext fun y => c.position_eq y (hv y)]
  have hi : Function.Injective fun y : c.domain => (p y.1, v y) := fun y y' h => by
    rw [Prod.mk.injEq] at h
    exact Subtype.ext (hc.eq_of_hasValue y.2 y'.2 h.1 (hv y) (h.2 ▸ hv y'))
  refine .of_continuous_injective_isOpenMap ((p.toContinuousMap.continuous.comp
    continuous_subtype_val).prodMk (continuous_value hv)) hi
      (IsOpenMap.of_nhds_le fun y N hN => ?_)
  obtain ⟨t, ht⟩ := S.locallyTrivial (p y.1)
  obtain ⟨O, hO, hcO, hu⟩ := hc
  -- the part over `O` of the product of the image of `t` with the plane
  let D : Opens (EuclideanSpace ℝ (Fin S.evenDim) × ℂ) :=
    ⟨(fun x : t.image × ℂ => (x.1.1, x.2)) '' {x | ((t.chart.symm x.1).1, x.2) ∈ O},
      (t.image.isOpenEmbedding'.isOpenMap.prodMap IsOpenMap.id) _
        (hO.preimage (((continuous_subtype_val.comp t.chart.symm.continuous).comp
          continuous_fst).prodMk continuous_snd))⟩
  have hD : ∀ x ∈ D, x.1 ∈ t.image := by
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2
  have hDO : ∀ x (hx : x ∈ D), ((t.chart.symm ⟨x.1, hD x hx⟩).1, x.2) ∈ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨g, ⟨hgc, hgp, hgz⟩, -⟩ := hu (planeDomain S.oddDim D).uLift
    (t.ofLift.comp (planeProj S.oddDim hD).uLift) (standardPoint S.oddDim D).uLift
      fun x => ⟨_, (hasValue_zCoord x.down).uLift, hDO _ x.down.2⟩
  let G : joinOpens D → c.domain := fun x => ⟨g ⟨x⟩, hgc ⟨x⟩⟩
  let A : joinOpens D → t.image × ℂ := fun x =>
    (⟨(splitPlane _ x.1).1, hD _ x.2⟩, (splitPlane _ x.1).2)
  have hA : Topology.IsOpenEmbedding A := .of_comp A (t.image.isOpenEmbedding'.prodMap .id)
    ((splitPlane _).toHomeomorph.isOpenEmbedding.comp (joinOpens D).isOpenEmbedding')
  have hB := ((t.domain.isOpenEmbedding'.comp t.chart.symm.isOpenEmbedding).prodMap
    (.id (X := ℂ))).comp hA
  have hG : ∀ x, (p (G x).1, v (G x)) = ((t.chart.symm (A x).1).1, (A x).2) := fun x => by
    refine Prod.ext (congrArg (fun k : Hom (planeDomain S.oddDim D).uLift S => k ⟨x⟩) hgp) ?_
    have h := (hv (G x)).pullback g
    rw [show g.pullback c.domain c.coords.z = _ from congrArg PlanePoint.z hgz] at h
    have hx : ULift.up x ∈ Opens.comap g.toContinuousMap c.domain := hgc ⟨x⟩
    exact h.unique hx ((hasValue_zCoord x).uLift.restrict le_top hx)
  obtain ⟨w, hw, hwO⟩ := hcO y.1 y.2
  obtain rfl := (hv y).unique y.2 hw
  let a : t.image × ℂ := (t.chart ⟨p y.1, ht⟩, v y)
  have ha : ((t.chart.symm a.1).1, a.2) = (p y.1, v y) :=
    Prod.ext (congrArg Subtype.val (t.chart.symm_apply_apply _)) rfl
  have hx : splitPlane _ ((splitPlane _).symm (a.1.1, a.2)) = (a.1.1, a.2) :=
    (splitPlane _).apply_symm_apply _
  have haD : (a.1.1, a.2) ∈ D := ⟨a, show _ ∈ O by rwa [ha], rfl⟩
  let x : joinOpens D := ⟨(splitPlane _).symm (a.1.1, a.2), show splitPlane _ _ ∈ D by rwa [hx]⟩
  have hAx : A x = a :=
    Prod.ext (Subtype.ext (Prod.ext_iff.1 hx).1) (Prod.ext_iff.1 hx).2
  have hBx : (Prod.map (Subtype.val ∘ t.chart.symm) id ∘ A) x = (p y.1, v y) :=
    (congrArg _ hAx).trans ha
  have hy : G x = y := hi ((hG x).trans hBx)
  have hGc : ContinuousAt G x := (Continuous.subtype_mk (g.toContinuousMap.continuous.comp
    continuous_uliftUp) _).continuousAt
  have h := hB.isOpenMap.image_mem_nhds (hGc.preimage_mem_nhds (hy.symm ▸ hN))
  rw [hBx] at h
  refine Filter.mem_of_superset h ?_
  rintro _ ⟨x', hx', rfl⟩
  exact mem_of_eq_of_mem (s := N) (hG x').symm hx'

end FurtherTheory
