/-
The manifold structure of a fibre product with a gauge cover.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeFibreProduct

/-!
# The fibre product as a manifold and as a gauge quotient

For a gauge cover of `hol : V → G` and a smooth map `Φ₀ : X → G` the fibre product
`{(x, a) | Φ₀ x = hol a}` is a manifold modelled on the kernel of the constraint at any of its
points, on which a map is smooth when its two components are, and whose first projection is a
submersion presenting `X` as the orbit space of `Ω`.

## Main results

* `Manifold.IsGaugeCover.nonempty_slices_fibreProduct`: the structure.
* `Manifold.IsGaugeCover.isGaugeQuotient_fibreProduct`: the quotient.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IX.Boundaryless] [IsManifold IX ∞ X] [CompleteSpace EX] [CompleteSpace V]
  (h : IsGaugeCover IL IG Ω hol U σ g)
  (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2)
include h hV

/-- **The structure.** Slice data at every point, with one model, give it by
`Manifold.sliceChartedSpace`. -/
theorem IsGaugeCover.nonempty_slices_fibreProduct [FiniteDimensional ℝ EG] {Φ₀ : X → G}
    (hΦ : ContMDiff IX IG ∞ Φ₀) (p₀ : fibreProduct Φ₀ hol) :
    Nonempty (∀ p : fibreProduct Φ₀ hol, SliceAt (IX.prod 𝓘(ℝ, V))
      (LinearMap.ker (fibreConstraint IX IG Φ₀ hol p₀.1).toLinearMap) (fibreProduct Φ₀ hol)
        (p : X × V)) := by
  refine ⟨fun p => Nonempty.some ?_⟩
  obtain ⟨e⟩ := h.nonempty_ker_fibreConstraint_equiv (IX := IX) hV Φ₀ p₀.1 p.1
  obtain ⟨d, -⟩ := h.exists_sliceAt_fibreProduct hV hΦ p.2 e
  exact ⟨d⟩

omit [IX.Boundaryless] [IsManifold IX ∞ X] [CompleteSpace EX] [CompleteSpace V] in
/-- **The quotient.** -/
theorem IsGaugeCover.isGaugeQuotient_fibreProduct [T2Space G] [CompactSpace X] {Φ₀ : X → G}
    (hΦ : Continuous Φ₀) {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN (fibreProduct Φ₀ hol)] [MulAction L (fibreProduct Φ₀ hol)]
    (hsmooth : ContMDiff (IL.prod IN) IN ∞ fun x : L × fibreProduct Φ₀ hol => x.1 • x.2)
    (hval : ContMDiff IN (IX.prod 𝓘(ℝ, V)) ∞ (Subtype.val : fibreProduct Φ₀ hol → X × V))
    (hsnd : ∀ (u : L) (z : fibreProduct Φ₀ hol), (u • z).1.2 = u • z.1.2)
    (hfst : ∀ u ∈ Ω, ∀ z : fibreProduct Φ₀ hol, (u • z).1.1 = z.1.1) :
    IsGaugeQuotient IL IN Ω hol (fun z : fibreProduct Φ₀ hol => z.1.2)
      (fun z : fibreProduct Φ₀ hol => z.1.1) Φ₀ where
  contMDiff_smul := hsmooth
  contMDiff := contMDiff_snd.comp hval
  isProperMap := h.isProperMap_snd hΦ
  map_smul u _ z := hsnd u z
  isOpenQuotientMap := h.isOpenQuotientMap_fst hV hΦ
  apply_eq_iff z z' := by
    rw [h.fst_eq_iff z.2 z'.2]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [Subtype.ext_iff, show ((u • z : fibreProduct Φ₀ hol) : X × V) = (z.1.1, u • z.1.2) from
      Prod.ext (hfst u hu z) (hsnd u z)]
  map_apply z := z.2

omit [IX.Boundaryless] [IsManifold IX ∞ X] [CompleteSpace EX] [CompleteSpace V] in
/-- The first projection is a submersion for any structure with the universal property. -/
theorem IsGaugeCover.surjective_mfderiv_fst {Φ₀ : X → G} (hΦ : ContMDiff IX IG ∞ Φ₀)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN (fibreProduct Φ₀ hol)]
    (hval : ContMDiff IN (IX.prod 𝓘(ℝ, V)) ∞ (Subtype.val : fibreProduct Φ₀ hol → X × V))
    (hinto : ∀ {f : X → fibreProduct Φ₀ hol} {x : X},
      ContMDiffAt IX (IX.prod 𝓘(ℝ, V)) ∞ (fun y => (f y : X × V)) x → ContMDiffAt IX IN ∞ f x)
    (z : fibreProduct Φ₀ hol) :
    Surjective (mfderiv IN IX (fun z : fibreProduct Φ₀ hol => z.1.1) z) := by
  classical
  obtain ⟨i, hi⟩ := h.exists_mem (hol z.1.2)
  have hzi : Φ₀ z.1.1 ∈ U i := (show Φ₀ z.1.1 = hol z.1.2 from z.2).symm ▸ hi
  choose j hj using fun x => h.exists_mem (Φ₀ x)
  let s : X → fibreProduct Φ₀ hol := fun x => if hx : Φ₀ x ∈ U i then
    ⟨(x, g i z.1.2 • σ i (Φ₀ x)), ((h.hol_smul _ (h.gauge_mem i _ hi) _).trans
      (h.hol_section i _ hx)).symm⟩
    else ⟨(x, σ (j x) (Φ₀ x)), (h.hol_section _ _ (hj x)).symm⟩
  have hUx : Φ₀ ⁻¹' U i ∈ 𝓝 z.1.1 := ((h.isOpen i).preimage hΦ.continuous).mem_nhds hzi
  have hs : ContMDiffAt IX (IX.prod 𝓘(ℝ, V)) ∞ (fun y => (s y : X × V)) z.1.1 := by
    refine (contMDiffAt_id.prodMk (hV.contMDiffAt.comp z.1.1
        ((contMDiffAt_const (c := g i z.1.2)).prodMk
      (((h.contMDiffOn_section i).contMDiffAt ((h.isOpen i).mem_nhds hzi)).comp z.1.1
        hΦ.contMDiffAt)))).congr_of_eventuallyEq ?_
    filter_upwards [hUx] with y hy
    simp only [s, comp_apply, dif_pos (show Φ₀ y ∈ U i from hy)]
    rfl
  have hsz : s z.1.1 = z := by
    simp only [s, dif_pos hzi]
    refine Subtype.ext (Prod.ext rfl ?_)
    show g i z.1.2 • σ i (Φ₀ z.1.1) = z.1.2
    rw [show Φ₀ z.1.1 = hol z.1.2 from z.2, h.gauge_smul i _ hi]
  intro w
  have hq : MDifferentiableAt IN IX (fun z : fibreProduct Φ₀ hol => z.1.1) z :=
    ((contMDiff_fst.comp hval).mdifferentiable (by simp)) z
  have h1 := mfderiv_comp_apply_of_eq (g := fun z : fibreProduct Φ₀ hol => z.1.1) (f := s) z.1.1
    hq ((hinto hs).mdifferentiableAt (by simp)) hsz w
  have hev : (fun z : fibreProduct Φ₀ hol => z.1.1) ∘ s =ᶠ[𝓝 z.1.1] id := by
    filter_upwards [hUx] with y hy
    simp only [s, comp_apply, dif_pos (show Φ₀ y ∈ U i from hy), id_eq]
  rw [hev.mfderiv_eq, mfderiv_id] at h1
  exact ⟨_, h1.symm⟩

end Manifold
