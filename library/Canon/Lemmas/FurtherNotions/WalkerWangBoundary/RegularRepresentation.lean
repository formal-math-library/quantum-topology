/-
The regular representation of a commutative fusion ring.
-/
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The regular representation of a commutative fusion ring

Operators that multiply by commutative fusion rules and whose adjoints belong to the dual labels are
diagonal in an orthonormal basis. If their traces are those of the regular representation, each
character occurs once, and a vector with suitable weights of all characters is moved by the
operators to an orthonormal basis.

## Main results

* `FurtherNotions.WalkerWang.exists_orthonormalBasis_eigenvectors`: commuting symmetric operators have
  an orthonormal basis of common eigenvectors.
* `FurtherNotions.WalkerWang.exists_orthonormalBasis_cyclic`: the regular representation.
-/

namespace FurtherNotions.WalkerWang

open Module
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- Commuting symmetric operators have an orthonormal basis of common eigenvectors. -/
theorem exists_orthonormalBasis_eigenvectors {ι : Type*} {A : ι → Module.End ℂ G}
    (hA : ∀ i, (A i).IsSymmetric) (hcomm : ∀ i j, Commute (A i) (A j)) :
    ∃ (v : OrthonormalBasis (Fin (finrank ℂ G)) ℂ G) (γ : Fin (finrank ℂ G) → ι → ℂ),
      ∀ a i, A i (v a) = γ a i • v a := by
  classical
  have hV := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hA
    fun i j _ => hcomm i j
  have hV' := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hA
  have := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have h := (DirectSum.isInternal_ne_bot_iff).2 hV
  have h' := hV'.comp (γ := {γ : ι → ℂ // (⨅ j, End.eigenspace (A j) (γ j)) ≠ ⊥})
    Subtype.val_injective
  refine ⟨h.subordinateOrthonormalBasis rfl h',
    fun a => (h.subordinateOrthonormalBasisIndex rfl a h').1, fun a i => ?_⟩
  exact End.mem_eigenspace_iff.1
    ((Submodule.mem_iInf _).1 (h.subordinateOrthonormalBasis_subordinate rfl a h') i)

/-- **The regular representation.** Let operators multiply by commutative fusion rules, with the
dual labels for the adjoints, and have the traces of the regular representation. Then some unit
vector is moved by them to an orthonormal basis. -/
theorem exists_orthonormalBasis_cyclic {M : Type*} [Fintype M] [DecidableEq M]
    {N : M → M → M → ℕ} {one : M} {dual : M → M} (hcomm : ∀ s t u, N s t u = N t s u)
    (hdual : ∀ s t u, N s t u = N (dual s) u t) (hdd : ∀ s, dual (dual s) = s)
    {W : M → Module.End ℂ G} (hone : W one = 1) (hmul : ∀ s t, W s * W t = ∑ u, (N s t u : ℂ) • W u)
    (hadj : ∀ s x y, ⟪W s x, y⟫_ℂ = ⟪x, W (dual s) y⟫_ℂ)
    (htrace : ∀ s, LinearMap.trace ℂ G (W s) = ∑ x, (N s x x : ℂ))
    (hG : finrank ℂ G = Fintype.card M) :
    ∃ e : OrthonormalBasis M ℂ G, ∀ s, W s (e one) = e s := by
  -- the operators are diagonal in an orthonormal basis
  obtain ⟨v, l, hl⟩ : ∃ (v : OrthonormalBasis (Fin (finrank ℂ G)) ℂ G)
      (l : Fin (finrank ℂ G) → M → ℂ), ∀ a s, W s (v a) = l a s • v a := by
    have hW : ∀ s t, Commute (W s) (W t) := fun s t => by
      rw [Commute, SemiconjBy, hmul, hmul]
      simp only [hcomm s t]
    let A : M × Bool → Module.End ℂ G := fun i =>
      bif i.2 then Complex.I • (W i.1 - W (dual i.1)) else W i.1 + W (dual i.1)
    have hA : ∀ i, (A i).IsSymmetric := by
      rintro ⟨s, _ | _⟩ x y
      · simp only [A, cond_false, LinearMap.add_apply, inner_add_left, inner_add_right, hadj, hdd]
        exact add_comm _ _
      · simp only [A, cond_true, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left,
          inner_smul_right, inner_sub_left, inner_sub_right, hadj, hdd, Complex.conj_I]
        ring
    have hAA : ∀ i j, Commute (A i) (A j) := by
      rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩
      all_goals
        simp only [A, cond_true, cond_false]
        first
          | exact ((hW _ _).add_left (hW _ _)).add_right ((hW _ _).add_left (hW _ _))
          | exact (((hW _ _).add_left (hW _ _)).sub_right ((hW _ _).add_left (hW _ _))).smul_right _
          | exact (((hW _ _).sub_left (hW _ _)).add_right ((hW _ _).sub_left (hW _ _))).smul_left _
          | exact ((((hW _ _).sub_left (hW _ _)).sub_right
              ((hW _ _).sub_left (hW _ _))).smul_right _).smul_left _
    obtain ⟨v, γ, h⟩ := exists_orthonormalBasis_eigenvectors hA hAA
    refine ⟨v, fun a s => (γ a (s, false) - Complex.I * γ a (s, true)) / 2, fun a s => ?_⟩
    have h₁ := h a (s, false)
    have h₂ := h a (s, true)
    simp only [A, cond_true, cond_false, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply] at h₁ h₂
    have h₃ : (2 : ℂ) • W s (v a) = (γ a (s, false) - Complex.I * γ a (s, true)) • v a := by
      rw [sub_smul, mul_smul, ← h₁, ← h₂, smul_smul, Complex.I_mul_I]
      module
    dsimp only
    rw [div_eq_inv_mul, mul_smul, ← h₃, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hv : ∀ a, v a ≠ 0 := fun a => v.toBasis.ne_zero a
  -- each eigenvector has a character
  have hlmul : ∀ a s t, l a s * l a t = ∑ u, (N s t u : ℂ) * l a u := fun a s t => by
    refine smul_left_injective ℂ (hv a) ?_
    have h := LinearMap.congr_fun (hmul s t) (v a)
    simp only [Module.End.mul_apply, hl, map_smul, smul_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, ← Finset.sum_smul] at h
    rwa [mul_comm (l a t)] at h
  have hlone : ∀ a, l a one = 1 := fun a => by
    refine smul_left_injective ℂ (hv a) ?_
    have h := hl a one
    rw [hone, Module.End.one_apply] at h
    simpa using h.symm
  have hlconj : ∀ a s, conj (l a s) = l a (dual s) := fun a s => by
    have h := hadj s (v a) (v a)
    rw [hl, hl, inner_smul_left, inner_smul_right] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.2 (hv a)) h
  have hltrace : ∀ s, ∑ a, l a s = ∑ x, (N s x x : ℂ) := fun s => by
    rw [← htrace, LinearMap.trace_eq_sum_inner _ v]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hl, inner_smul_right, inner_self_eq_norm_sq_to_K, v.norm_eq_one]
    simp
  -- different eigenvectors have orthogonal characters
  set g : Fin (finrank ℂ G) → Fin (finrank ℂ G) → ℂ := fun a b => ∑ s, conj (l a s) * l b s with hg
  have hgmul : ∀ a b t, l b t * g a b = l a t * g a b := fun a b t => by
    have h : ∀ s u, N t s u = N (dual t) u s := fun s u => hdual t s u
    calc l b t * g a b = ∑ s, ∑ u, conj (l a s) * ((N t s u : ℂ) * l b u) := by
          rw [hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, ← hlmul]
          ring
      _ = ∑ u, (∑ s, (N (dual t) u s : ℂ) * conj (l a s)) * l b u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [h]
          ring
      _ = l a t * g a b := by
          rw [hg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h' := congrArg conj (hlmul a (dual t) u)
          simp only [map_mul, map_sum, map_natCast, hlconj _ (dual t), hdd] at h'
          rw [← h', mul_assoc]
  have hgsum : ∀ a, ∑ b, g a b = g a a := fun a => by
    calc ∑ b, g a b = ∑ s, ∑ x, (N (dual x) x s : ℂ) * conj (l a s) := by
          rw [hg, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, hltrace, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hcomm s x x, hdual x s x, mul_comm]
      _ = g a a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          have h := congrArg conj (hlmul a (dual x) x)
          simp only [map_mul, map_sum, map_natCast, hlconj _ (dual x), hdd] at h
          rw [← h, mul_comm]
  have hpos : ∀ a, g a a = (∑ s, ‖l a s‖ ^ 2 : ℝ) := fun a => by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
  have hpos' : ∀ a, 0 < ∑ s, ‖l a s‖ ^ 2 := fun a =>
    Finset.sum_pos' (fun s _ => sq_nonneg _) ⟨one, Finset.mem_univ _, by simp [hlone]⟩
  have horth : ∀ a b, a ≠ b → g a b = 0 := by
    intro a b hab
    have hcase : ∀ b, 0 ≤ (g a b).re ∧ (g a b = 0 ∨ 0 < (g a b).re) := by
      intro b
      by_cases h : l a = l b
      · have h' : g a b = g a a := by simp only [hg, h]
        rw [h', hpos, Complex.ofReal_re]
        exact ⟨(hpos' a).le, Or.inr (hpos' a)⟩
      · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
        have h0 : g a b = 0 := by
          have := hgmul a b t
          by_contra h0
          exact ht (mul_right_cancel₀ h0 this).symm
        simp [h0]
    have h := congrArg Complex.re (hgsum a)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Complex.add_re, add_eq_left,
      Complex.re_sum, Finset.sum_eq_zero_iff_of_nonneg fun b _ => (hcase b).1] at h
    have h0 := h b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
    exact (hcase b).2.resolve_right h0.not_gt
  -- the characters are the rows of a unitary matrix
  let r : Fin (finrank ℂ G) → ℝ := fun a => (√(∑ s, ‖l a s‖ ^ 2))⁻¹
  let U : Matrix (Fin (finrank ℂ G)) M ℂ := Matrix.of fun a s => r a * l a s
  have hU : U * U.conjTranspose = 1 := by
    ext a b
    have h : (U * U.conjTranspose) a b = r a * r b * g b a := by
      rw [Matrix.mul_apply, hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      ring
    rw [h]
    by_cases hab : a = b
    · subst hab
      rw [hpos, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hs := Real.mul_self_sqrt (hpos' a).le
      rw [show r a * r a * ∑ s, ‖l a s‖ ^ 2 = 1 by
        simp only [r]
        rw [← mul_inv, hs, inv_mul_cancel₀ (hpos' a).ne'], Complex.ofReal_one]
    · rw [horth b a (Ne.symm hab), mul_zero, Matrix.one_apply_ne hab]
  have hU' : U.conjTranspose * U = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by rw [Fintype.card_fin, hG])).1 hU
  let e : M → G := fun s => ∑ a, U a s • v a
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro s t
    rw [v.orthonormal.inner_sum]
    have h := congrFun (congrFun hU' s) t
    rw [Matrix.one_apply] at h
    exact h
  have : Nonempty M := ⟨one⟩
  let e' := (basisOfOrthonormalOfCardEqFinrank he hG.symm).toOrthonormalBasis (by simpa using he)
  have hee : ∀ s, e' s = e s := fun s => by simp [e']
  refine ⟨e', fun s => ?_⟩
  rw [hee, hee]
  simp only [e, map_sum, map_smul, hl, smul_smul, U, Matrix.of_apply, hlone, mul_one]

end FurtherNotions.WalkerWang
