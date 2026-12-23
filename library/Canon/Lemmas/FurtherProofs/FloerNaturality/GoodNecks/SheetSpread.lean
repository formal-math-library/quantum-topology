/-
The sheets of a holomorphic map into a symmetric product are constant or open, and the other points
are constant near all points when they are so near one.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDisk
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CarriedSheet
import Mathlib.Analysis.Complex.Conformal

/-!
# Unique continuation for the sheets of a holomorphic strip

Where a path of structures on a symmetric product is a product `K × i` in the coordinates of one
point and of the others, a sheet of a holomorphic map is a holomorphic function, and the other
points solve an equation with unique continuation.

## Main results

* `FurtherProofs.FloerNaturality.IsSheetReading.eventually_eq_or_nhds_le_map`: a sheet is constant
  or open near each point.
* `FurtherProofs.FloerNaturality.IsSheetReading.others_eq_of_isPreconnected`: constancy of the
  other points spreads.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {u : ℝ × ℝ → SymmetricProductSpace S (m + 1)}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
  {v : ℝ × ℝ → SymmetricProductSpace S m} {b : ℝ × ℝ → S} {O : Set (ℝ × ℝ)}

namespace IsSheetReading

/-- The equations of the two components of a reading. -/
theorem fderiv_fst_snd (h : IsSheetReading J u φ ψ K v b O) {q : ℝ × ℝ} (hq : q ∈ O)
    (heq : flatDeriv (E := Fin (m + 1) → ℂ) u q (1, 0) +
      flatPath J q.1 (u q) (flatDeriv u q (0, 1)) = 0) :
    fderiv ℝ (fun q => φ (v q)) q (1, 0) +
        K (q.1, φ (v q), ψ (b q)) (fderiv ℝ (fun q => φ (v q)) q (0, 1)) = 0 ∧
      fderiv ℝ (fun q => ψ (b q)) q (1, 0) +
        Complex.I * fderiv ℝ (fun q => ψ (b q)) q (0, 1) = 0 := by
  have hw := (h.isReading.contDiffOn.contDiffAt (h.isReading.isOpen.mem_nhds hq)).differentiableAt
    (by simp)
  have h1 : fderiv ℝ (fun q => φ (v q)) q = (ContinuousLinearMap.fst ℝ _ _).comp
      (fderiv ℝ (fun q => (φ (v q), ψ (b q))) q) := hw.hasFDerivAt.fst.fderiv
  have h2 : fderiv ℝ (fun q => ψ (b q)) q = (ContinuousLinearMap.snd ℝ _ _).comp
      (fderiv ℝ (fun q => (φ (v q), ψ (b q))) q) := hw.hasFDerivAt.snd.fderiv
  have h3 := h.isReading.equation hq heq
  rw [h1, h2]
  exact ⟨by simpa [blockPath] using congrArg Prod.fst h3,
    by simpa [blockPath] using congrArg Prod.snd h3⟩

/-- **A sheet of a holomorphic map is constant or open** near each point. -/
theorem eventually_eq_or_nhds_le_map (h : IsSheetReading J u φ ψ K v b O)
    (heq : ∀ q ∈ O, flatDeriv (E := Fin (m + 1) → ℂ) u q (1, 0) +
      flatPath J q.1 (u q) (flatDeriv u q (0, 1)) = 0) {q : ℝ × ℝ} (hq : q ∈ O) :
    (∀ᶠ q' in 𝓝 q, b q' = b q) ∨ 𝓝 (b q) ≤ map b (𝓝 q) := by
  set xy := Complex.equivRealProdCLM
  have hO : IsOpen (xy ⁻¹' O) := h.isReading.isOpen.preimage xy.continuous
  have hd : ∀ z ∈ xy ⁻¹' O, DifferentiableAt ℂ (fun z => ψ (b (xy z))) z := fun z hz => by
    have h1 : DifferentiableAt ℝ (fun q => ψ (b q)) (xy z) :=
      ((h.isReading.contDiffOn.contDiffAt (h.isReading.isOpen.mem_nhds hz)).differentiableAt
        (by simp)).snd
    have h2 : HasFDerivAt (fun z => ψ (b (xy z))) _ z := h1.hasFDerivAt.comp z xy.hasFDerivAt
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h2.differentiableAt, ?_⟩
    have h3 := (h.fderiv_fst_snd hz (heq _ hz)).2
    have h4 : xy Complex.I = (0, 1) := by simp [xy, Complex.equivRealProdCLM_apply]
    have h5 : xy 1 = (1, 0) := by simp [xy, Complex.equivRealProdCLM_apply]
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, h4, h5, smul_eq_mul]
    linear_combination (-Complex.I) * h3 +
      fderiv ℝ (fun q => ψ (b q)) (xy z) (0, 1) * Complex.I_mul_I
  have hm : ∀ z ∈ xy ⁻¹' O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => b (xy z)) z := fun z hz => by
    have h1 := (mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) h.isBlockChart.point_mem) (ψ.map_source (h.mem _ hz).2.1)).comp z
        (hd z hz).mdifferentiableAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hz] with y hy using (ψ.left_inv (h.mem _ hy).2.1).symm
  have h1 := FloerAnalysis.eventually_eq_or_nhds_le_map hO hm (z₀ := xy.symm q) (by simpa using hq)
  rw [xy.apply_symm_apply] at h1
  have h2 : map xy (𝓝 (xy.symm q)) = 𝓝 q := by
    simpa using xy.toHomeomorph.map_nhds_eq (xy.symm q)
  rw [← h2]
  exact h1.imp (fun h => eventually_map.2 h) fun h => h.trans_eq map_map.symm

/-- **Constancy of the other points spreads.** -/
theorem others_eq_of_isPreconnected (h : IsSheetReading J u φ ψ K v b O)
    (hJ : ∀ q ∈ O, ∀ a : Fin (m + 1) → ℂ, flatPath J q.1 (u q) (flatPath J q.1 (u q) a) = -a)
    (heq : ∀ q ∈ O, flatDeriv (E := Fin (m + 1) → ℂ) u q (1, 0) +
      flatPath J q.1 (u q) (flatDeriv u q (0, 1)) = 0) {B : Set (ℝ × ℝ)} (hB : B ⊆ O)
    (hBc : IsPreconnected B) {q₁ : ℝ × ℝ} (hq₁ : q₁ ∈ B) {x : SymmetricProductSpace S m}
    (h₁ : ∀ᶠ q in 𝓝 q₁, v q = x) {q : ℝ × ℝ} (hq : q ∈ B) : ∀ᶠ q' in 𝓝 q, v q' = x := by
  have hO := h.isReading.isOpen
  have hx : x ∈ φ.source := h₁.self_of_nhds ▸ (h.mem q₁ (hB hq₁)).1
  have hw : ∀ q ∈ O, ContDiffAt ℝ ∞ (fun q => (φ (v q), ψ (b q))) q := fun q hq =>
    h.isReading.contDiffOn.contDiffAt (hO.mem_nhds hq)
  have hiff : ∀ q ∈ O, (φ (v q) - φ x = 0 ↔ v q = x) := fun q hq =>
    sub_eq_zero.trans (φ.injOn.eq_iff (h.mem q hq).1 hx)
  set Z := interior {q | φ (v q) - φ x = 0} with hZ
  have hmem : ∀ q ∈ O, q ∈ Z ↔ ∀ᶠ q' in 𝓝 q, v q' = x := fun q hq => by
    rw [hZ, mem_interior_iff_mem_nhds]
    constructor <;> intro h1
    · filter_upwards [h1, hO.mem_nhds hq] with y hy hyO using (hiff y hyO).1 hy
    · filter_upwards [h1, hO.mem_nhds hq] with y hy hyO using (hiff y hyO).2 hy
  refine (hmem q (hB hq)).1 (hBc.subset_of_closure_inter_subset isOpen_interior
    ⟨q₁, hq₁, (hmem q₁ (hB hq₁)).2 h₁⟩ (fun z hz => ?_) hq)
  have hzO := hB hz.2
  refine mem_interior_iff_mem_nhds.2 (eventually_zero_of_dbar_le_prod
    (J := fun q => K (q.1, φ (v q), ψ (b q))) (C := 0) ?_ ?_ ?_ ?_ hz.1)
  all_goals filter_upwards [hO.mem_nhds hzO] with y hy
  · exact ((h.isBlockChart.contDiffAt (h.isReading.subset hy).1 ⟨φ.map_source (h.mem y hy).1,
      ψ.map_source (h.mem y hy).2.1⟩).comp y (contDiffAt_fst.prodMk (hw y hy))).of_le
        (WithTop.coe_le_coe.2 le_top)
  · intro a
    simpa [blockPath] using congrArg Prod.fst (h.isReading.apply_apply hy (hJ y hy) (a, 0))
  · exact ((hw y hy).fst.sub contDiffAt_const).of_le (WithTop.coe_le_coe.2 le_top)
  · rw [fderiv_sub_const, (h.fderiv_fst_snd hy (heq y hy)).1, norm_zero, zero_mul]

end IsSheetReading

end FurtherProofs.FloerNaturality

end
