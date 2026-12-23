/-
The equation `∂̄ u = η` on the quotients of a family, with poles at one point.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.DualForms
import Canon.Lemmas.FurtherProofs.LaszloGluing.Sections

/-!
# The equation `∂̄ u = η` with poles at one point

If cut-off poles at `q` detect the holomorphic forms of the dual factor at one parameter, then near
this parameter every smooth family of automorphic forms is `∂̄` of a smooth family of automorphic
functions with poles of bounded order at the orbit of `q`.

## Main results

* `LaszloRoute.exists_solution`
-/

noncomputable section

open Set Filter Topology MeasureTheory FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Real

namespace LaszloRoute

/-- The product of the cut-off pole with a power of the coordinate. -/
def polarMul (q : ℂ) (n m : ℕ) (s : ℂ) : ℂ :=
  s ^ (n - m - 1) * ((diagCutoff (q + s) q : ℂ) * (π : ℂ)⁻¹)

variable {q s : ℂ} {n m : ℕ}

/-- The product with the power of the coordinate is smooth. -/
theorem contDiff_polarMul (hq : q ∈ upperHalfPlaneSet) (n m : ℕ) :
    ContDiff ℝ ∞ (polarMul q n m) := by
  have h1 : ContDiff ℝ ∞ fun s => (diagCutoff (q + s) q : ℂ) := contDiff_iff_contDiffAt.2 fun s =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp s ((contDiffAt_diagCutoff hq).comp s
      (f := fun s => (q + s, q)) (by fun_prop))
  exact (contDiff_id.pow _).mul (h1.mul contDiff_const)

/-- The cut-off pole times the power of the coordinate. -/
theorem polarMul_eq (hm : m < n) (hs : s ≠ 0) : polarMul q n m s = s ^ n * polar q m (q + s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [polarMul, polar, cutPole, add_sub_cancel_left, show m + k + 1 - m - 1 = k by omega, pow_add,
    pow_add, mul_inv, inv_pow]
  field_simp

variable {Γ : Type*} [Group Γ] {E A κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [Fintype κ] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {μ : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {r : ℝ} {e : κ → ℕ} {b : κ → A}

/-- A smooth family of test functions with a combination of cut-off poles. -/
theorem isPolePart_add (hq : q ∈ upperHalfPlaneSet) (he : ∀ k, e k < n) {W : E → ℂ → A}
    {c : E → κ → ℂ} {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hWL : ∀ x, ∀ y ∉ L, W x y = 0) (hW : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry W) (x₀, y))
    (hc : ∀ k, ContDiffAt ℝ ∞ (fun x => c x k) x₀) :
    IsPolePart x₀ q n (fun x y => W x y + ∑ k, c x k • polar q (e k) y • b k)
      fun x s => s ^ n • W x (q + s) + ∑ k, c x k • polarMul q n (e k) s • b k where
  exists_isCompact := by
    obtain ⟨L₀, hL₀, hLU₀, h0⟩ := exists_isCompact_polar hq
    refine ⟨L ∪ L₀, hL.union hL₀, union_subset hLU hLU₀, fun x y hy => ?_⟩
    rw [hWL x y fun hm => hy (Or.inl hm), zero_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [(h0 (e k) y fun hm => hy (Or.inr hm)).1, zero_smul, smul_zero]
  contDiffAt y hy := (hW y).add (ContDiffAt.sum fun k _ => ((hc k).comp (x₀, y)
    (f := Prod.fst) contDiffAt_fst).smul (((dzbar_polar hq (e k) hy).1.comp (x₀, y)
      (f := Prod.snd) contDiffAt_snd).smul contDiffAt_const))
  contDiffAt_mul s := by
    refine ContDiffAt.add (ContDiffAt.smul (contDiffAt_snd.pow n) ?_)
      (ContDiffAt.sum fun k _ => ((hc k).comp (x₀, s) (f := Prod.fst) contDiffAt_fst).smul
        (((contDiff_polarMul hq n (e k)).contDiffAt.comp (x₀, s) (f := Prod.snd)
          contDiffAt_snd).smul contDiffAt_const))
    exact (hW (q + s)).comp (x₀, s) (f := fun y : E × ℂ => (y.1, q + y.2)) (by fun_prop)
  eq_smul x s hs := by
    rw [smul_add, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [polarMul_eq (he k) hs, mul_smul, smul_comm]

/-- **The equation `∂̄ u = η` in families, with poles at one point.** -/
theorem exists_solution [CompleteSpace A] [ProperSpace A] (h : IsFactorFamily R x₀ ι μ j)
    (hq : q ∈ upperHalfPlaneSet) (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1) (he : ∀ k, e k < n)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ →
      (∀ k, ∫ z in upperHalfPlaneSet, φ z (polarBar q (e k) z • b k) = 0) →
        ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    {η : E → ℂ → A} (hη : ∀ z ∈ upperHalfPlaneSet, IsSmoothNear R x₀ η z)
    (hηx : ∀ᶠ x in 𝓝[R] x₀, ContDiffOn ℝ ∞ (η x) upperHalfPlaneSet ∧
      IsAutomorphic (ι x) (barFactor (ι x) fun γ => j γ x) (η x)) :
    ∃ U G : E → ℂ → A, IsSmoothPolar R x₀ ι q r n U G ∧
      (∀ᶠ x in 𝓝[R] x₀, IsAutomorphic (ι x) (fun γ => j γ x) (U x) ∧
        IsSmoothPolar (univ : Set ℝ) 0 (fun _ => ι x) q r n (fun _ => U x) (fun _ => G x) ∧
        ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) z ≠ q) → dzbar (U x) z = η x z) ∧
      ((∀ z ∈ upperHalfPlaneSet, η x₀ z = 0) → U x₀ = 0 ∧ G x₀ = 0) := by
  obtain ⟨W, c, L, hW⟩ := h.exists_solutionOperator
    (ε := fun k y => polarBar q (e k) y • b k) (fun k => isTestFunction_polarBar hq _ _) hdual
  obtain ⟨η', hη', hηη'⟩ := exists_smooth_extension hW.isCompact fun z hz => hη z (hW.subset hz)
  have hs := hW.contDiffAt η' hη'
  set V : E → ℂ → A := fun x y => W x (η' x) y + ∑ k, c x (η' x) k • polar q (e k) y • b k with hVd
  set H : E → ℂ → A := fun x s => s ^ n • W x (η' x) (q + s) +
    ∑ k, c x (η' x) k • polarMul q n (e k) s • b k with hHd
  have hV : IsPolePart x₀ q n V H := isPolePart_add hq he hW.isCompact hW.subset
    (fun x => hW.eq_zero x _) hs.1 hs.2
  refine ⟨fun x => average (ι x) (fun γ => j γ x) (V x),
    fun x => averageMul (ι x) (fun γ => j γ x) q n (V x) (H x),
    hV.isSmoothPolar_average h hrU (hr.self_of_nhdsWithin h.mem), ?_, fun h0 => ?_⟩
  · obtain ⟨M, -, -, hM⟩ := h.exists_isCompact
    obtain ⟨L₀, hL₀, hLU₀, hVL⟩ := hV.exists_isCompact
    filter_upwards [hW.eventually, hM, hηx, hηη', hr, self_mem_nhdsWithin]
      with x hxW hxM hxη hxη' hxr hxR
    have hj := h.isFactor x hxR
    have hx := hj.isFactorFamily (h.differentiableOn x hxR) hxM.1
    obtain ⟨h1, h2⟩ := hxW (η x) hxη.1 hxη.2
    obtain ⟨h3, h4⟩ := hW.congr x _ _ hxη'
    rw [h3] at h1
    simp only [h3, h4] at h2
    have hVx : IsPolePart (0 : ℝ) q n (fun _ => V x) fun _ => H x :=
      isPolePart_add (E := ℝ) (x₀ := 0) (W := fun _ => W x (η' x)) (c := fun _ => c x (η' x)) hq he
        hW.isCompact hW.subset (fun _ => hW.eq_zero x _)
        (fun y => h1.contDiffAt.comp ((0 : ℝ), y) (f := Prod.snd) contDiffAt_snd)
        fun _ => contDiffAt_const
    have hsL : Function.support (V x) ⊆ L₀ := fun y hy => by_contra fun hn => hy (hVL x y hn)
    refine ⟨hj.isAutomorphic_average hxM.1 hL₀ hLU₀ hsL, hVx.isSmoothPolar_average hx hrU hxr,
      fun z hz hne => ?_⟩
    have hd : ∀ y ≠ q, DifferentiableAt ℝ (V x) y ∧ dzbar (V x) y =
        dzbar (W x (η' x)) y + ∑ k, c x (η' x) k • polarBar q (e k) y • b k := fun y hy => by
      have hp : ∀ k, DifferentiableAt ℝ (fun y => polar q (e k) y • b k) y ∧
          dzbar (fun y => polar q (e k) y • b k) y = polarBar q (e k) y • b k := fun k => by
        obtain ⟨h5, h6⟩ := dzbar_polar hq (e k) hy
        have h7 := h5.differentiableAt (by simp)
        exact ⟨h7.smul_const _, by rw [(dz_smul_vec (b k) h7).2, ← dzbar_eq_wirtingerBar, h6]⟩
      have h5 := h1.differentiable (by simp) y
      have h6 : DifferentiableAt ℝ (fun y => ∑ k, c x (η' x) k • polar q (e k) y • b k) y :=
        DifferentiableAt.fun_sum fun k _ => (hp k).1.fun_const_smul _
      refine ⟨h5.add h6, (dz_add h5 h6).2.trans (congrArg _ ?_)⟩
      rw [dzbar_sum_smul fun k => (hp k).1]
      exact Finset.sum_congr rfl fun k _ => by rw [(hp k).2]
    rw [← h2 z hz]
    exact dzbar_average_eq hxM.1 (h.differentiableOn x hxR) hL₀ hLU₀ (hVL x) hd hz hne
  · have h1 := hW.congr x₀ (η' x₀) 0 fun z hz => by
      rw [← hηη'.self_of_nhdsWithin h.mem z hz, h0 z (hW.subset hz), Pi.zero_apply]
    obtain ⟨h2, h3⟩ := hW.map_zero x₀
    have hV0 : V x₀ = 0 := funext fun y => by simp [hVd, h1.1, h1.2, h2, h3]
    have hH0 : H x₀ = 0 := funext fun y => by simp [hHd, h1.1, h1.2, h2, h3]
    constructor
    · exact funext fun z => by simp [FurtherTheory.Faithful.average, hV0]
    · exact funext fun s => by simp [averageMul, FurtherTheory.Faithful.average, hV0, hH0]

end LaszloRoute

end
