/-
The perturbations of a space of perturbations depend differentiably on their coefficients.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TermFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeTerms

/-!
# The values of a space of perturbations

The perturbations in a space of perturbations of a closed slice are series.  Their values depend
differentiably on the coefficients and on the connection together.

## Main result

* `FurtherProofs.Orbifold.TermSpace.differentiableAt_value`
-/

open scoped Quaternion NNReal Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open SingularCube

/-- Linear maps which are Lipschitz in a parameter, and whose values at one point are differentiable
in it, have differentiable values. -/
private theorem differentiableAt_clm_apply {P E U W : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : P → U →L[ℝ] W} {x : E → U}
    {p : P} {z : E} (h : (fun c => φ c - φ p) =O[𝓝 p] fun c => c - p)
    (hφ : DifferentiableAt ℝ (fun c => φ c (x z)) p) (hx : DifferentiableAt ℝ x z) :
    DifferentiableAt ℝ (fun q : P × E => φ q.1 (x q.2)) (p, z) := by
  have h1 : (fun q : P × E => φ q.1 (x q.2)) = fun q =>
      φ q.1 (x z) + φ p (x q.2 - x z) + (φ q.1 - φ p) (x q.2 - x z) := funext fun q => by
    rw [_root_.sub_apply, map_sub, map_sub]
    abel
  have h2 : DifferentiableAt ℝ (fun q : P × E => x q.2 - x z) (p, z) :=
    (hx.comp (p, z) differentiableAt_snd).sub_const (x z)
  have h3 : (fun q : P × E => x q.2 - x z) =o[𝓝 (p, z)] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using h2.continuousAt.tendsto
  have h4 : (fun q : P × E => φ q.1 - φ p) =O[𝓝 (p, z)] fun q => q - (p, z) :=
    (h.comp_tendsto (continuousAt_fst (p := (p, z)))).trans (Asymptotics.isBigO_of_le _ fun q =>
      norm_fst_le (q - (p, z)))
  rw [h1]
  refine ((hφ.comp (p, z) differentiableAt_fst).add ((φ p).differentiableAt.comp _ h2)).add
    (HasFDerivAt.differentiableAt (f' := 0) (.of_isLittleO ?_))
  simp only [sub_self, map_zero, sub_zero, _root_.zero_apply]
  refine (Asymptotics.IsBigO.of_bound' (g := fun q : P × E => ‖φ q.1 - φ p‖ * ‖x q.2 - x z‖)
    (.of_forall fun q => ((φ q.1 - φ p).le_opNorm (x q.2 - x z)).trans
      (le_abs_self _))).trans_isLittleO ?_
  simpa using h4.norm_norm.mul_isLittleO h3.norm_left

/-- Series are continuous linear functions of the coefficients. -/
private theorem exists_clm_eq_tsum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {v : ℕ → W}
    (h : ∀ x : SumSpace, Summable fun k => x k • v k) :
    ∃ φ : SumSpace →L[ℝ] W, ∀ x, φ x = ∑' k, x k • v k := by
  refine ⟨continuousLinearMapOfTendsto (l := atTop) (f := fun x => ∑' k, x k • v k) (fun n =>
    ∑ k ∈ Finset.range n, (lp.evalCLM ℝ (fun _ => ℝ) 1 k).smulRight (v k))
      (tendsto_pi_nhds.2 fun x => ?_), fun x => rfl⟩
  refine (h x).hasSum.tendsto_sum_nat.congr fun n => ?_
  rw [_root_.sum_apply]
  rfl

/-- **The perturbations of a space** depend differentiably on the coefficients and on the
connection. -/
theorem TermSpace.differentiableAt_value {N : SliceDatum (𝓡 3)} [CompactSpace N.Slice]
    (V : TermSpace N) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {B : (Fin d → ℝ) → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.bundle.forms.IsSmoothFamily univ B) (hBc : ∀ c, N.bundle.IsConnection (B c))
    {a : E → ℝ} {x : E → SumSpace} {z : E} (ha : DifferentiableAt ℝ a z)
    (hx : DifferentiableAt ℝ x z) (y : N.Slice) :
    DifferentiableAt ℝ (fun q : (Fin d → ℝ) × E => V.value (a q.2) (x q.2) (B q.1) y) (0, z) := by
  have hS (x : SumSpace) : ∃ S : SliceTerm N.bundle, ∀ c, HasSum
      (fun k => x k • (V.weight k : ℝ)⁻¹ • (V.term k).toFun (B c) y) (S.toFun (B c) y) := by
    obtain ⟨_, hC⟩ := V.exists_hasSum ‖x‖₊
    obtain ⟨S, -, hS⟩ := hC x le_rfl
    refine ⟨S, fun c => ?_⟩
    simpa only [smul_smul, ← div_eq_mul_inv] using hS (B c) (hBc c) y
  choose S hS using hS
  choose φ hφ using fun c => exists_clm_eq_tsum fun x => (hS x c).summable
  have hφS (c x) : φ c x = (S x).toFun (B c) y := (hφ c x).trans (hS x c).tsum_eq
  obtain ⟨C, hC, h1⟩ := hB.exists_norm_sub_le 0
  lift C to ℝ≥0 using hC
  obtain ⟨D, hD⟩ : ∃ D, ∀ c : {c | ∀ y, ‖B c y - B 0 y‖ ≤ C * ‖c - 0‖},
      ‖‖(c : Fin d → ℝ)‖⁻¹ • (φ c - φ 0)‖ ≤ D := banach_steinhaus fun x => by
    refine ⟨C * (S x).bound, fun c => ?_⟩
    have h2 : ‖(S x).toFun (B c) y - (S x).toFun (B 0) y‖ ≤
        C * ‖(c : Fin d → ℝ)‖ * (S x).bound := by
      have h3 (y) : ‖(B c - B 0) y‖ₑ ≤ (C * ‖(c : Fin d → ℝ)‖₊ : ℝ≥0) :=
        enorm_le_coe.2 ((c.2 y).trans_eq (by simp))
      have h4 := ((S x).enorm_toFun_add_sub_le (hBc 0) ((hBc c).sub (hBc 0)) y).trans
        ((S x).majorant_le h3 y)
      rw [add_sub_cancel] at h4
      exact_mod_cast h4
    rw [_root_.smul_apply, _root_.sub_apply, hφS, hφS, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) (by positivity) (h2.trans_eq (by ring))
  have h2 : (fun c => φ c - φ 0) =O[𝓝 0] fun c => c - 0 := by
    refine .of_bound D (h1.mono fun c hc => ?_)
    have h3 := hD ⟨c, hc⟩
    rw [norm_smul, norm_inv, norm_norm] at h3
    rcases eq_or_ne c 0 with h4 | h4
    · simp [h4]
    · rw [sub_zero]
      rwa [inv_mul_le_iff₀ (norm_pos_iff.2 h4), mul_comm] at h3
  have h3 : (fun q : (Fin d → ℝ) × E => V.value (a q.2) (x q.2) (B q.1) y) = fun q =>
      a q.2 • N.term.toFun (B q.1) y + φ q.1 (x q.2) := by
    funext q
    rw [hφ]
    simp only [smul_smul, ← div_eq_mul_inv]
    rfl
  rw [h3]
  refine DifferentiableAt.add (.fun_smul ?_ ?_) (differentiableAt_clm_apply h2 ?_ hx)
  · exact ha.comp (0, z) differentiableAt_snd
  · exact (N.term.differentiableAt_toFun hB hBc 0 y).comp ((0 : Fin d → ℝ), z) (f := Prod.fst)
      differentiableAt_fst
  · simpa only [hφS] using (S (x z)).differentiableAt_toFun hB hBc 0 y

end FurtherProofs.Orbifold
