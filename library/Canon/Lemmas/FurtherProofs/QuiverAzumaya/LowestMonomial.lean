/-
The monomial of lowest degree in a graded fibre is regular.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FibreMap
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading

/-!
# The monomial of lowest degree

Consider the points of the classical locus with arbitrary matrices at some arrows `f c` whose
reverses are zero.  If the moment matrices have invertible corners at the point where the matrices
of the `f c` vanish, then the fibre there is a matrix algebra.  So the monomial `t` of lowest degree
in the fibre over all these points satisfies `t b t = t` for some `b`.

* `FurtherProofs.QuiverAzumaya.IsFibre.exists_mul_lowestMonomial_mul`: this element.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya
open MvPolynomial (X constantCoeff)

namespace FurtherProofs.QuiverAzumaya

/-- Matrices over a field are von Neumann regular. -/
theorem exists_mul_mul_eq_self {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) : ∃ N, M * N * M = M := by
  let f := Matrix.toLin' M
  obtain ⟨g₀, hg₀⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  show f (g (f v)) = f v
  have h : g (f v) = g₀ (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hg₀ (f.rangeRestrict v))

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₀] [Fintype P.I₁]
  [LinearOrder P.I₁] {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
  {hq : IsPrimitiveRoot (q : ℂ) ℓ} {κ : Type} [Fintype κ] {f : κ → P.I₁}
  {B : Type} [Ring B] [Algebra ℂ B] [Algebra (MvPolynomial (FramePlace d f) ℂ) B]
  {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] MvPolynomial (FramePlace d f) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B}

/-- **The monomial of lowest degree is regular.** -/
theorem IsFibre.exists_mul_lowestMonomial_mul (h : IsFibre hℓ hℓ1 hq y j) [DecidableEq κ]
    {𝒜 : (κ → ℤ) → Submodule ℂ B} [GradedAlgebra 𝒜]
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    (hc : ∀ v, HasCorners ((FramedCoordinateRing.momentMap ℂ P d v).map fun z =>
      constantCoeff (y z))) :
    ∃ b, j (lowestMonomial d f q ℓ) * b * j (lowestMonomial d f q ℓ) =
      j (lowestMonomial d f q ℓ) := by
  let Z := FramedCoordinateRing ℂ P d
  let D := DetLocalizedQuantumQuiverAlgebra q P d
  let Fr := frobeniusEmbedding P d hℓ hℓ1 hq
  have hcomm := frobeniusEmbedding_mul_comm (P := P) (d := d) hℓ hℓ1 hq
  let n := Fin (ℓ ^ ∑ e, d (P.s e) * d (P.t e))
  let g : MvPolynomial (FramePlace d f) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval 0
  have hg : ∀ r, g r = constantCoeff r := fun r => by simp [g]
  -- the fibre at the origin is a matrix algebra
  obtain ⟨ρ, hρ, hρz, hli⟩ : ∃ ρ : D →ₐ[ℂ] Matrix n n ℂ, Function.Surjective ρ ∧
      (∀ z, ρ (Fr z) = algebraMap ℂ (Matrix n n ℂ) (g (y z))) ∧
      LinearIndependent ℂ fun m : P.Entry d → Fin ℓ =>
        ρ (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ)) := by
    have H : HasMatrixFibres hℓ hℓ1 hq hcomm := hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hcomm
      (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
        (fun N => hasLargeLoops hℓ hℓ1 hq (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) P d)
    let := Fr.toRingHom.toAlgebra' hcomm
    obtain ⟨ρ, hρ, hρz⟩ := H (g.comp y) fun v => by
      refine (congrArg HasCorners (Matrix.ext fun i k => ?_)).mpr (hc v)
      exact hg _
    obtain ⟨b, hb⟩ := exists_basis_matrix (span_monomial_frobenius hℓ hℓ1 hq hcomm)
      (card_exponents ℓ) hρ hρz
    refine ⟨{ ρ with commutes' := fun c => ?_ }, hρ, hρz,
      (funext hb : _ = ⇑b) ▸ b.linearIndependent⟩
    refine ((congrArg ρ (Fr.commutes c)).symm.trans (hρz _)).trans ?_
    exact congrArg (Matrix.scalar n) ((g.comp y).commutes c)
  obtain ⟨π, hπj, hπr⟩ := h.exists_algHom g hρz
  let L (c : κ) : ℤ := d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ)
  have := h.isScalarTower
  -- the elements of the kernel have no part of lowest degree
  have key : ∀ w, π w = 0 → GradedAlgebra.proj 𝒜 (-L) w = 0 := fun w hw => by
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h.span.ge
      (Submodule.mem_top (x := w)))
    have hr : ∀ m, constantCoeff (r m) = 0 := fun m => by
      rw [← hg]
      refine Fintype.linearIndependent_iff.1 hli (fun m => g (r m)) (Eq.trans ?_ hw) m
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hπr, hπj]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [(r m).as_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hw := SetLike.mul_mem_graded (algebraMap_monomial_mem h₂ γ)
      (map_monomial_mem h₁ fun e => (m e : ℕ))
    rw [← mul_one (MvPolynomial.coeff γ (r m)), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
      smul_assoc, map_smul, Algebra.smul_def (MvPolynomial.monomial γ 1), GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_ne 𝒜 hw, smul_zero]
    intro hL
    obtain ⟨u, hu⟩ : ∃ u, γ u ≠ 0 := by
      by_contra! h0
      refine MvPolynomial.mem_support_iff.1 hγ ?_
      rw [show γ = 0 from Finsupp.ext h0]
      exact hr m
    have h₃ := (abs_le.1 (abs_sum_smul_letterDegree_le (f := f) m u.1)).1
    have h₄ := congrFun hL u.1
    have h₅ : (0 : ℤ) < (∑ u, γ u • Pi.single u.1 (ℓ : ℤ) : κ → ℤ) u.1 := by
      rw [Finset.sum_apply]
      refine Finset.sum_pos' (fun u' _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
      · rw [Pi.smul_apply, Pi.single_apply]
        positivity
      · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
        exact mul_pos (by positivity) (by exact_mod_cast hℓ.pos)
    rw [Pi.add_apply, Pi.neg_apply] at h₄
    simp only [L] at h₄
    linarith
  have ht : j (lowestMonomial d f q ℓ) ∈ 𝒜 (-L) := map_lowestMonomial_mem h₁ ℓ
  obtain ⟨N, hN⟩ := exists_mul_mul_eq_self (π (j (lowestMonomial d f q ℓ)))
  obtain ⟨a, rfl⟩ := hρ N
  have h0 := key (j (lowestMonomial d f q ℓ) * j a * j (lowestMonomial d f q ℓ) -
    j (lowestMonomial d f q ℓ)) (by rw [map_sub, map_mul, map_mul, hπj a, hN, sub_self])
  refine ⟨DirectSum.decompose 𝒜 (j a) L, ?_⟩
  rw [map_sub, sub_eq_zero, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same 𝒜 ht] at h0
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 ht,
    ← DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 ht, neg_add_cancel, zero_add, h0]

end FurtherProofs.QuiverAzumaya

end
