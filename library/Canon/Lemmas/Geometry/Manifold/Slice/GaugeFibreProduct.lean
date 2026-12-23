/-
The fibre product of a moment map with the invariant of a gauge action.
-/
import Canon.Lemmas.Analysis.FiniteCodimKernel
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeQuotient

/-!
# Fibre products with a gauge cover

For a gauge cover of `hol : V → G` and a smooth map `Φ₀ : X → G` the fibre product
`{(x, a) | Φ₀ x = hol a}` is, over each set of the cover, the fixed point set of the smooth
idempotent `(x, a) ↦ (x, g i a • σ i (Φ₀ x))`; so it has slices in `X × V`, whose tangent spaces are
the kernels of `dΦ₀ - d hol`, all isomorphic to one Banach space. The first projection presents `X`
as the space of orbits of `Ω`, and the second is proper when `X` is compact.

## Main definitions and statements

* `Manifold.fibreProduct`, `Manifold.fibreConstraint`: the set and `dΦ₀ - d hol`.
* `Manifold.IsGaugeCover.surjective_mfderiv_hol`: the invariant is a submersion.
* `Manifold.IsGaugeCover.range_mfderiv_fibreRetraction`: the differential of the retraction.
* `Manifold.IsGaugeCover.exists_sliceAt_fibreProduct`: the slices and their tangent spaces.
* `Manifold.IsGaugeCover.nonempty_ker_fibreConstraint_equiv`: the model is uniform.
* `Manifold.IsGaugeCover.fst_eq_iff`, `Manifold.IsGaugeCover.isOpenQuotientMap_fst`,
  `Manifold.IsGaugeCover.isProperMap_snd`: the two projections.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {IL : ModelWithCorners ℝ EL HL} {IG : ModelWithCorners ℝ EG HG} {Ω : Subgroup L}
  {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- The pairs with the same image. -/
def fibreProduct (Φ₀ : X → G) (hol : V → G) : Set (X × V) :=
  {p | Φ₀ p.1 = hol p.2}

/-- The difference of the differentials of the two maps at a pair. -/
def fibreConstraint (IX : ModelWithCorners ℝ EX HX) (IG : ModelWithCorners ℝ EG HG) (Φ₀ : X → G)
    (hol : V → G) (p : X × V) : EX × V →L[ℝ] EG :=
  let A : EX →L[ℝ] EG := mfderiv IX IG Φ₀ p.1
  let B : V →L[ℝ] EG := mfderiv 𝓘(ℝ, V) IG hol p.2
  A.comp (ContinuousLinearMap.fst ℝ EX V) - B.comp (ContinuousLinearMap.snd ℝ EX V)

namespace IsGaugeCover

variable (h : IsGaugeCover IL IG Ω hol U σ g)
  (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2)
include h

section Submersion

include hV

/-- The invariant is a submersion. -/
theorem surjective_mfderiv_hol (a : V) : Surjective (mfderiv 𝓘(ℝ, V) IG hol a) := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol a)
  intro w
  have hsd : MDifferentiableAt IG 𝓘(ℝ, V) (fun k => g i a • σ i k) (hol a) :=
    (hV.contMDiffAt.comp (hol a) (contMDiffAt_const.prodMk
      ((h.contMDiffOn_section i).contMDiffAt ((h.isOpen i).mem_nhds hi)))).mdifferentiableAt
      (by simp)
  have h1 := mfderiv_comp_apply_of_eq (g := hol) (f := fun k => g i a • σ i k) (hol a)
    ((h.contMDiff_hol.mdifferentiable (by simp)) a) hsd (h.gauge_smul i a hi) w
  have hev : hol ∘ (fun k => g i a • σ i k) =ᶠ[𝓝 (hol a)] id := by
    filter_upwards [(h.isOpen i).mem_nhds hi] with k hk
    exact (h.hol_smul _ (h.gauge_mem i a hi) _).trans (h.hol_section i k hk)
  rw [hev.mfderiv_eq, mfderiv_id] at h1
  exact ⟨_, h1.symm⟩

/-- The constraint of the fibre product is onto. -/
theorem surjective_fibreConstraint (Φ₀ : X → G) (p : X × V) :
    Surjective (fibreConstraint IX IG Φ₀ hol p) := by
  intro w
  obtain ⟨α', hα⟩ := h.surjective_mfderiv_hol hV p.2 w
  let α : V := α'
  refine ⟨((0 : EX), -α), ?_⟩
  let A : EX →L[ℝ] EG := mfderiv IX IG Φ₀ p.1
  let B : V →L[ℝ] EG := mfderiv 𝓘(ℝ, V) IG hol p.2
  show A 0 - B (-α) = w
  rw [map_zero, map_neg, zero_sub, neg_neg]
  exact hα

/-- The tangent spaces of the fibre product are isomorphic. -/
theorem nonempty_ker_fibreConstraint_equiv [FiniteDimensional ℝ EG] (Φ₀ : X → G) (p p' : X × V) :
    Nonempty (LinearMap.ker (fibreConstraint IX IG Φ₀ hol p).toLinearMap ≃L[ℝ]
      LinearMap.ker (fibreConstraint IX IG Φ₀ hol p').toLinearMap) :=
  ContinuousLinearMap.nonempty_ker_equiv_ker (h.surjective_fibreConstraint hV Φ₀ p)
    (h.surjective_fibreConstraint hV Φ₀ p')

end Submersion

/-- The fibre product is closed. -/
theorem isClosed_fibreProduct [T2Space G] {Φ₀ : X → G} (hΦ : Continuous Φ₀) :
    IsClosed (fibreProduct Φ₀ hol) :=
  isClosed_eq (hΦ.comp continuous_fst) (h.contMDiff_hol.continuous.comp continuous_snd)

/-- The second projection of the fibre product is proper when the base is compact. -/
theorem isProperMap_snd [CompactSpace X] [T2Space G] {Φ₀ : X → G} (hΦ : Continuous Φ₀) :
    IsProperMap fun p : fibreProduct Φ₀ hol => p.1.2 :=
  isProperMap_snd_of_compactSpace.comp
    (h.isClosed_fibreProduct hΦ).isClosedEmbedding_subtypeVal.isProperMap

omit [TopologicalSpace X] in
/-- The fibres of the first projection of the fibre product are the orbits of `Ω`. -/
theorem fst_eq_iff {Φ₀ : X → G} {p p' : X × V} (hp : p ∈ fibreProduct Φ₀ hol)
    (hp' : p' ∈ fibreProduct Φ₀ hol) :
    p.1 = p'.1 ↔ ∃ u ∈ Ω, (p.1, u • p.2) = p' := by
  refine ⟨fun he => ?_, fun ⟨u, _, hu⟩ => hu ▸ rfl⟩
  obtain ⟨u, hu, hua⟩ := h.exists_smul_eq (a := p.2) (b := p'.2)
    ((show Φ₀ p.1 = hol p.2 from hp).symm.trans ((congrArg Φ₀ he).trans hp'))
  exact ⟨u, hu, Prod.ext he hua⟩

include hV

/-- The first projection of the fibre product is an open quotient map. -/
theorem isOpenQuotientMap_fst {Φ₀ : X → G} (hΦ : Continuous Φ₀) :
    IsOpenQuotientMap fun p : fibreProduct Φ₀ hol => p.1.1 := by
  refine ⟨fun x => ?_, continuous_fst.comp continuous_subtype_val, ?_⟩
  · obtain ⟨i, hi⟩ := h.exists_mem (Φ₀ x)
    exact ⟨⟨(x, σ i (Φ₀ x)), (h.hol_section i _ hi).symm⟩, rfl⟩
  refine IsOpenMap.of_sections fun p => ?_
  obtain ⟨i, hi⟩ := h.exists_mem (hol p.1.2)
  have hp : Φ₀ p.1.1 = hol p.1.2 := p.2
  choose j hj using fun x => h.exists_mem (Φ₀ x)
  classical
  refine ⟨fun x => if hx : Φ₀ x ∈ U i then
    ⟨(x, g i p.1.2 • σ i (Φ₀ x)), ((h.hol_smul _ (h.gauge_mem i _ hi) _).trans
      (h.hol_section i _ hx)).symm⟩
    else ⟨(x, σ (j x) (Φ₀ x)), (h.hol_section _ _ (hj x)).symm⟩, ?_, ?_, ?_⟩
  · have hx : Φ₀ p.1.1 ∈ U i := by rw [hp]; exact hi
    rw [IsInducing.subtypeVal.continuousAt_iff]
    have hc : ContinuousAt (fun x => (x, g i p.1.2 • σ i (Φ₀ x))) p.1.1 :=
      continuousAt_id.prodMk ((hV.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt.comp
          (((h.contMDiffOn_section i).continuousOn.continuousAt ((h.isOpen i).mem_nhds hx)).comp
            hΦ.continuousAt))
    refine hc.congr ?_
    filter_upwards [hΦ.continuousAt.preimage_mem_nhds ((h.isOpen i).mem_nhds hx)] with y hy
    simp only [comp_apply, dif_pos (show Φ₀ y ∈ U i from hy)]
  · simp only [dif_pos (show Φ₀ p.1.1 ∈ U i by rw [hp]; exact hi)]
    refine Subtype.ext (Prod.ext rfl ?_)
    show g i p.1.2 • σ i (Φ₀ p.1.1) = p.1.2
    rw [hp, h.gauge_smul i _ hi]
  · intro x
    by_cases hx : Φ₀ x ∈ U i
    · simp only [dif_pos hx]
    · simp only [dif_neg hx]

variable [IX.Boundaryless] [IsManifold IX ∞ X] [CompleteSpace EX] [CompleteSpace V]

omit [IX.Boundaryless] [IsManifold IX ∞ X] [CompleteSpace EX] [CompleteSpace V] in
/-- On the fibre product the range of the differential of the retraction
`(x, a) ↦ (x, g i a • σ i (Φ₀ x))` is the kernel of the constraint. -/
theorem range_mfderiv_fibreRetraction {Φ₀ : X → G} (hΦ : ContMDiff IX IG ∞ Φ₀) {i : ι}
    {z : X × V} (hz : z ∈ fibreProduct Φ₀ hol) (hi : hol z.2 ∈ U i) :
    LinearMap.range (mfderiv (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V))
      (fun w : X × V => (w.1, g i w.2 • σ i (Φ₀ w.1))) z : EX × V →L[ℝ] EX × V).toLinearMap =
        LinearMap.ker (fibreConstraint IX IG Φ₀ hol z).toLinearMap := by
  obtain ⟨x, a⟩ := z
  have hxa : (x, a) ∈ fibreProduct Φ₀ hol := hz
  set W : Set (X × V) := {w | Φ₀ w.1 ∈ U i ∧ hol w.2 ∈ U i}
  set r : X × V → X × V := fun w => (w.1, g i w.2 • σ i (Φ₀ w.1))
  have hzW : (x, a) ∈ W := ⟨(show Φ₀ x = hol a from hxa).symm ▸ hi, hi⟩
  have hWo : IsOpen W := ((h.isOpen i).preimage (hΦ.continuous.comp continuous_fst)).inter
    ((h.isOpen i).preimage (h.contMDiff_hol.continuous.comp continuous_snd))
  have hr : ContMDiffOn (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V)) ∞ r W :=
    contMDiffOn_fst.prodMk (hV.comp_contMDiffOn
      (((h.contMDiffOn_gauge i).comp contMDiffOn_snd fun z hz => hz.2).prodMk
        ((h.contMDiffOn_section i).comp (hΦ.comp_contMDiffOn contMDiffOn_fst) fun z hz => hz.1)))
  have hrhol : ∀ w ∈ W, hol (r w).2 = Φ₀ w.1 := fun w hw =>
    (h.hol_smul _ (h.gauge_mem i _ hw.2) _).trans (h.hol_section i _ hw.1)
  have hxa' : Φ₀ x = hol a := hxa
  set Λ : V × G → V := fun w => g i w.1 • σ i w.2
  have hΛ : ContMDiffOn (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) ∞ Λ ((hol ⁻¹' U i) ×ˢ U i) :=
    hV.comp_contMDiffOn (((h.contMDiffOn_gauge i).comp contMDiffOn_fst fun w hw => hw.1).prodMk
      ((h.contMDiffOn_section i).comp contMDiffOn_snd fun w hw => hw.2))
  have hUa : hol ⁻¹' U i ∈ 𝓝 a :=
    ((h.isOpen i).preimage h.contMDiff_hol.continuous).mem_nhds hzW.2
  have hΛd : MDifferentiableAt (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) Λ (a, hol a) :=
    (hΛ.contMDiffAt (prod_mem_nhds hUa ((h.isOpen i).mem_nhds hzW.2))).mdifferentiableAt (by simp)
  have hold : MDifferentiableAt 𝓘(ℝ, V) IG hol a :=
    (h.contMDiff_hol.mdifferentiable (by simp)) a
  have hΦd : MDifferentiableAt IX IG Φ₀ x := (hΦ.mdifferentiable (by simp)) x
  have hΛid : ∀ α : V, mfderiv (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) Λ (a, hol a)
      (α, mfderiv 𝓘(ℝ, V) IG hol a α) = α := fun α => by
    have h1 := mfderiv_comp_apply a (g := Λ) hΛd (mdifferentiableAt_id.prodMk hold) α
    have hev : Λ ∘ (fun b => (b, hol b)) =ᶠ[𝓝 a] id := by
      filter_upwards [hUa] with b hb
      exact h.gauge_smul i b hb
    rw [mdifferentiableAt_id.mfderiv_prod hold] at h1
    erw [hev.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  set pr : X × V → V × G := fun w => (w.2, Φ₀ w.1)
  have hprd : MDifferentiableAt (IX.prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod IG) pr (x, a) :=
    mdifferentiableAt_snd.prodMk (hΦd.comp (x, a) mdifferentiableAt_fst)
  have hpr : pr (x, a) = (a, hol a) := Prod.ext rfl hxa'
  have hrd : ∀ v : EX × V, mfderiv (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V)) r (x, a) v =
      (v.1, mfderiv (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) Λ (a, hol a)
        (v.2, mfderiv IX IG Φ₀ x v.1)) := fun v => by
    have h1 := mfderiv_comp_apply_of_eq (g := Λ) (f := pr) (x, a) hΛd hprd hpr v
    show mfderiv (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V)) (fun w => (w.1, (Λ ∘ pr) w)) (x, a) v = _
    rw [mdifferentiableAt_fst.mfderiv_prod (MDifferentiableAt.comp (x, a) (hpr.symm ▸ hΛd) hprd),
      mfderiv_fst]
    refine Prod.ext rfl (h1.trans ?_)
    have hpd : mfderiv (IX.prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod IG) pr (x, a) v =
        (v.2, mfderiv IX IG Φ₀ x v.1) := by
      show mfderiv (IX.prod 𝓘(ℝ, V)) (𝓘(ℝ, V).prod IG)
        (fun w => (Prod.snd w, (Φ₀ ∘ Prod.fst) w)) (x, a) v = _
      rw [mdifferentiableAt_snd.mfderiv_prod (hΦd.comp (x, a) mdifferentiableAt_fst), mfderiv_snd,
        mfderiv_comp (x, a) hΦd mdifferentiableAt_fst, mfderiv_fst]
      rfl
    exact congrArg (mfderiv (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) Λ (a, hol a)) hpd
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    have hrz : r (x, a) = (x, a) := Prod.ext rfl (by
      show g i a • σ i (Φ₀ x) = a
      rw [show Φ₀ x = hol a from hxa, h.gauge_smul i a hi])
    have hrd' : MDifferentiableAt (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V)) r (x, a) :=
      (hr.contMDiffAt (hWo.mem_nhds hzW)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply_of_eq (g := hol ∘ Prod.snd) (f := r) (x, a)
      (hold.comp (x, a) mdifferentiableAt_snd) hrd' hrz v
    have hev : (hol ∘ Prod.snd) ∘ r =ᶠ[𝓝 (x, a)] Φ₀ ∘ Prod.fst :=
      eventually_of_mem (hWo.mem_nhds hzW) hrhol
    rw [hev.mfderiv_eq, mfderiv_comp (x, a) hΦd mdifferentiableAt_fst, mfderiv_fst,
      mfderiv_comp (x, a) hold mdifferentiableAt_snd, mfderiv_snd] at h1
    show (fibreConstraint IX IG Φ₀ hol (x, a)) _ = 0
    let A : EX →L[ℝ] EG := mfderiv IX IG Φ₀ x
    let B : V →L[ℝ] EG := mfderiv 𝓘(ℝ, V) IG hol a
    show A _ - B _ = 0
    rw [sub_eq_zero]
    have h2 := congrArg Prod.fst (hrd v)
    exact (congrArg (mfderiv IX IG Φ₀ x) h2).trans h1
  · have hv' : mfderiv IX IG Φ₀ x v.1 = mfderiv 𝓘(ℝ, V) IG hol a v.2 := sub_eq_zero.1 hv
    refine ⟨v, (hrd v).trans (Prod.ext rfl ?_)⟩
    exact (congrArg (fun w => mfderiv (𝓘(ℝ, V).prod IG) 𝓘(ℝ, V) Λ (a, hol a) (v.2, w)) hv').trans
      (hΛid v.2)

/-- **The fibre product has slices.** They have any model space isomorphic to the kernel of the
constraint at the point, and their tangent space at each of their points is the kernel there. -/
theorem exists_sliceAt_fibreProduct {Φ₀ : X → G} (hΦ : ContMDiff IX IG ∞ Φ₀) {p : X × V}
    (hp : p ∈ fibreProduct Φ₀ hol) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] LinearMap.ker (fibreConstraint IX IG Φ₀ hol p).toLinearMap) :
    ∃ d : SliceAt (IX.prod 𝓘(ℝ, V)) F (fibreProduct Φ₀ hol) p,
      ∀ z ∈ fibreProduct Φ₀ hol ∩ d.U,
        LinearMap.range (mfderiv 𝓘(ℝ, F) (IX.prod 𝓘(ℝ, V)) d.param (d.proj z) :
          F →L[ℝ] EX × V).toLinearMap =
            LinearMap.ker (fibreConstraint IX IG Φ₀ hol z).toLinearMap ∧
        Injective (mfderiv 𝓘(ℝ, F) (IX.prod 𝓘(ℝ, V)) d.param (d.proj z) : F →L[ℝ] EX × V) := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol p.2)
  set W : Set (X × V) := {z | Φ₀ z.1 ∈ U i ∧ hol z.2 ∈ U i}
  set r : X × V → X × V := fun z => (z.1, g i z.2 • σ i (Φ₀ z.1))
  have hWo : IsOpen W := ((h.isOpen i).preimage (hΦ.continuous.comp continuous_fst)).inter
    ((h.isOpen i).preimage (h.contMDiff_hol.continuous.comp continuous_snd))
  have hr : ContMDiffOn (IX.prod 𝓘(ℝ, V)) (IX.prod 𝓘(ℝ, V)) ∞ r W :=
    contMDiffOn_fst.prodMk (hV.comp_contMDiffOn
      (((h.contMDiffOn_gauge i).comp contMDiffOn_snd fun z hz => hz.2).prodMk
        ((h.contMDiffOn_section i).comp (hΦ.comp_contMDiffOn contMDiffOn_fst) fun z hz => hz.1)))
  have hrhol : ∀ z ∈ W, hol (r z).2 = Φ₀ z.1 := fun z hz =>
    (h.hol_smul _ (h.gauge_mem i _ hz.2) _).trans (h.hol_section i _ hz.1)
  have hrW : MapsTo r W W := fun z hz => ⟨hz.1, (hrhol z hz).symm ▸ hz.1⟩
  have hrr : ∀ z ∈ W, r (r z) = r z := fun z hz => by
    refine Prod.ext rfl ?_
    show g i (g i z.2 • σ i (Φ₀ z.1)) • σ i (Φ₀ z.1) = g i z.2 • σ i (Φ₀ z.1)
    rw [h.gauge_translate (h.gauge_mem i _ hz.2) ((h.hol_section i _ hz.1).symm ▸ hz.1),
      h.gauge_section hz.1, mul_one]
  have hfix : {z | z ∈ W ∧ r z = z} = fibreProduct Φ₀ hol ∩ W := by
    ext z
    refine ⟨fun ⟨hz, hrz⟩ => ⟨?_, hz⟩, fun ⟨hz, hzW⟩ => ⟨hzW, Prod.ext rfl ?_⟩⟩
    · have h1 := hrhol z hz
      rw [hrz] at h1
      exact h1.symm
    · show g i z.2 • σ i (Φ₀ z.1) = z.2
      rw [show Φ₀ z.1 = hol z.2 from hz, h.gauge_smul i _ hzW.2]
  -- the slice
  have hpW : p ∈ W := ⟨(show Φ₀ p.1 = hol p.2 from hp).symm ▸ hi, hi⟩
  have hrp : r p = p := (hfix.symm.subset ⟨hp, hpW⟩).2
  obtain ⟨d⟩ := nonempty_sliceAt_fixedPoints (I := IX.prod 𝓘(ℝ, V)) hWo hr hrW hrr hpW hrp
    (e.trans (ContinuousLinearEquiv.ofEq _ _ (h.range_mfderiv_fibreRetraction hV hΦ hp hi).symm))
  refine ⟨{ d with
    U := d.U ∩ W
    isOpen_U := d.isOpen_U.inter hWo
    mem_U := ⟨d.mem_U, hpW⟩
    contMDiffOn_proj := d.contMDiffOn_proj.mono inter_subset_left
    proj_param := fun v hv => ?_
    param_proj := fun z hz => d.param_proj z ⟨hfix.symm.subset ⟨hz.1, hz.2.2⟩, hz.2.1⟩ }, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := d.proj_param v hv
    exact ⟨⟨(hfix.subset h1).1, h2, h1.1⟩, h3⟩
  · rintro z ⟨hz, hzd, hzW⟩
    have hmem := hfix.symm.subset ⟨hz, hzW⟩
    obtain ⟨h1, h2⟩ := range_mfderiv_eq_range_param hWo hr hrW hrr d hmem.1 hmem.2 hzd
    exact ⟨h1.trans (h.range_mfderiv_fibreRetraction hV hΦ hz hzW.2), h2⟩

end IsGaugeCover

end Manifold
