/-
The trace form of a compact group of matrices on the simple factors of its Lie algebra.
-/
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.FurtherProofs.VerlindeVolume.GroupSide
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Adapted
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Dimension

/-!
# The trace form on the simple factors

Invariant forms on a simple Lie algebra are proportional, so the trace form of a simply connected
compact group of matrices is a positive multiple of a normalised form on each simple factor.

## Main results

* `FurtherProofs.VerlindeVolume.exists_matrixForm_eq_mul`: the multiples.
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup KTheory KTheory.ConjugationTwisting
open scoped DirectSum Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherProofs.VerlindeVolume

/-- An invariant symmetric form on a simple Lie algebra is a multiple of the Killing form. -/
theorem exists_eq_mul_killingForm {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g} (hsymm : ∀ x y, B x y = B y x)
    (hinv : B.lieInvariant g) : ∃ c : ℂ, ∀ x y, B x y = c * killingForm ℂ g x y := by
  let R : LieIdeal ℂ g :=
    { LinearMap.ker B with
      lie_mem := fun {x y} hy => by
        change B ⁅x, y⁆ = 0
        have hy' : B y = 0 := hy
        ext z
        rw [hinv, hy', LinearMap.zero_apply, LinearMap.zero_apply, neg_zero] }
  have hR : ∀ x, x ∈ R ↔ B x = 0 := fun x => Iff.rfl
  rcases IsSimple.eq_bot_or_eq_top (R := ℂ) R with h | h
  · have h0 : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx => by
      have hx' : x ∈ R := (hR x).2 (LinearMap.ext hx)
      rwa [h, LieSubmodule.mem_bot] at hx'
    obtain ⟨c, -, hc⟩ := IsSimple.exists_eq_mul_killingForm (B := B)
      ⟨h0, fun x hx => h0 x fun y => (hsymm x y).trans (hx y)⟩ hinv
    exact ⟨c, hc⟩
  · refine ⟨0, fun x y => ?_⟩
    have hx : x ∈ R := h ▸ LieSubmodule.mem_top x
    rw [(hR x).1 hx, LinearMap.zero_apply, zero_mul]

/-- The form `tr (φ x φ y) / (n + 1)`. -/
def matrixForm {n : Type*} [Fintype n] {L : Type*} [AddCommGroup L] [Module ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) : LinearMap.BilinForm ℂ L :=
  LinearMap.mk₂ ℂ (fun x y => ((Fintype.card n : ℂ) + 1)⁻¹ * (φ x * φ y).trace)
    (fun x x' y => by rw [map_add, add_mul, Matrix.trace_add, mul_add])
    (fun c x y => by rw [map_smul, smul_mul_assoc, Matrix.trace_smul, mul_smul_comm])
    (fun x y y' => by rw [map_add, mul_add, Matrix.trace_add, mul_add])
    (fun c x y => by rw [map_smul, mul_smul_comm, Matrix.trace_smul, mul_smul_comm])

/-- Its values. -/
theorem matrixForm_apply {n : Type*} [Fintype n] {L : Type*} [AddCommGroup L] [Module ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (x y : L) :
    matrixForm φ x y = ((Fintype.card n : ℂ) + 1)⁻¹ * (φ x * φ y).trace := rfl

section Factor

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {K : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}

omit [DecidableEq n] in
/-- The trace form is symmetric. -/
theorem matrixForm_comm (x y : L) : matrixForm φ x y = matrixForm φ y x := by
  rw [matrixForm_apply, matrixForm_apply, Matrix.trace_mul_comm]

omit [DecidableEq n] in
/-- The trace form is invariant. -/
theorem matrixForm_lieInvariant (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) :
    (matrixForm φ).lieInvariant L := fun x y z => by
  simp only [matrixForm_apply, hφ]
  rw [← mul_neg, ← Matrix.trace_neg, sub_mul, mul_sub, neg_sub, Matrix.trace_sub, Matrix.trace_sub,
    mul_assoc, mul_assoc, Matrix.trace_mul_comm (φ x), mul_assoc]

/-- The trace form on an element of `i` times the Lie algebra of the group. -/
theorem matrixForm_self_eq (x : L) {X : Matrix n n ℂ} (hX : X = (2 * π * Complex.I : ℂ) • φ x)
    (hXs : X.conjTranspose = -X) :
    matrixForm φ x x = ((traceNorm X / (4 * π ^ 2) : ℝ) : ℂ) := by
  have h1 : (X ^ 2).trace = ((X ^ 2).trace.re : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_pow, hXs, neg_sq]
  have h2 : (X ^ 2).trace = -(4 * π ^ 2) * (φ x * φ x).trace := by
    rw [hX, smul_pow, Matrix.trace_smul, sq (φ x), smul_eq_mul]
    congr 1
    rw [mul_pow, Complex.I_sq]
    ring
  have hn : ((Fintype.card n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [matrixForm_apply, traceNorm]
  push_cast
  rw [← h1, h2]
  field_simp

/-- **The trace form on a simple factor** is a positive multiple of a form that is positive on an
element of `i` times the Lie algebra of the group. -/
theorem exists_matrixForm_eq_mul_of_simple (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [IsSimple ℂ g] (f : g →ₗ⁅ℂ⁆ L) {κ : LinearMap.BilinForm ℂ L} (hsymm : ∀ x y, κ x y = κ y x)
    (hκ : κ.lieInvariant L) {u : g} {r : ℝ} (hr : 0 < r) (h1 : κ (f u) (f u) = (r : ℂ))
    (hX : (2 * π * Complex.I : ℂ) • φ (f u) ∈ Gauge.lieAlgebra (matrixSubmonoid K)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x y, matrixForm φ (f x) (f y) = (t : ℂ) * κ (f x) (f y) := by
  have hcomp : ∀ B : LinearMap.BilinForm ℂ L, (∀ x y, B x y = B y x) → B.lieInvariant L →
      ∃ c : ℂ, ∀ x y, B (f x) (f y) = c * killingForm ℂ g x y := fun B hBs hB =>
    exists_eq_mul_killingForm (B := B.comp f.toLinearMap f.toLinearMap) (fun x y => hBs _ _)
      fun x y z => by
        change B (f ⁅x, y⁆) (f z) = -B (f y) (f ⁅x, z⁆)
        rw [LieHom.map_lie, LieHom.map_lie, hB]
  obtain ⟨c₁, hc₁⟩ := hcomp κ hsymm hκ
  obtain ⟨c₂, hc₂⟩ := hcomp _ matrixForm_comm (matrixForm_lieInvariant hG.map_lie)
  set X := (2 * π * Complex.I : ℂ) • φ (f u)
  have hXs : X.conjTranspose = -X := by
    refine Gauge.conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => ?_
    obtain ⟨g, -, hg⟩ := hX t
    rw [← hg]
    exact g.2
  have hfu : f u ≠ 0 := fun h0 => by
    rw [h0, map_zero, eq_comm, Complex.ofReal_eq_zero] at h1
    exact hr.ne' h1
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hX0 : X ≠ 0 := smul_ne_zero hpi fun h0 =>
    hfu (hG.injective (h0.trans (map_zero φ).symm))
  have h2 := matrixForm_self_eq (φ := φ) (f u) rfl hXs
  have hpos : 0 < traceNorm X / (4 * π ^ 2) := div_pos (traceNorm_pos hXs hX0) (by positivity)
  refine ⟨traceNorm X / (4 * π ^ 2) / r, div_pos hpos hr, fun x y => ?_⟩
  have h3 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Complex.ofReal_div _ r, ← h2, ← h1, hc₁, hc₂, hc₁, hc₂]
  rw [← h1, hc₁] at h3
  have h4 : killingForm ℂ g u u ≠ 0 := right_ne_zero_of_mul h3
  have h5 : c₁ ≠ 0 := left_ne_zero_of_mul h3
  field_simp

end Factor

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type} [Fintype J]
  [DecidableEq J] {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

omit [Fintype J] in
/-- **The trace form on the simple factors** is a positive multiple of a normalised form. -/
theorem exists_matrixForm_eq_mul (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e)
    {ψ : (⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ≃ₗ⁅ℂ⁆ L}
    (hψ : ∀ p : Σ j, I j, ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) p.1
      (CartanMatrix.serreH (C p.1).cartan p.2)) =
        (((rootSystem H).coroot (e p : H.root) : H) : L))
    (horth : ∀ κ : LinearMap.BilinForm ℂ L, κ.lieInvariant L → ∀ j j', j ≠ j' → ∀ x y,
        κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
          (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j' y)) = 0)
    {κ : LinearMap.BilinForm ℂ L} (hsymm : ∀ x y, κ x y = κ y x) (hκ : κ.lieInvariant L)
    (hval : ∀ j l i, 2 * ((C j).d i : ℂ) * κ (((rootSystem H).coroot (e ⟨j, l⟩ : H.root) : H) : L)
      (((rootSystem H).coroot (e ⟨j, i⟩ : H.root) : H) : L) =
        ((C j).rootNorm (C j).highestRoot : ℂ) * ((C j).cartan l i : ℂ)) :
    ∃ t : J → ℝ, (∀ j, 0 < t j) ∧ ∀ j x y,
      matrixForm φ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x)) y =
        (t j : ℂ) * κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x)) y := by
  suffices hj : ∀ j, ∃ t : ℝ, 0 < t ∧ ∀ x y,
      matrixForm φ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
        (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j y)) =
        (t : ℂ) * κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
          (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j y)) by
    choose t ht heq using hj
    refine ⟨t, ht, fun j x y => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, ψ z = y := ψ.surjective y
    induction z using DirectSum.induction_on with
    | zero => simp
    | of j' y =>
      rcases eq_or_ne j j' with rfl | hne
      · exact heq j x y
      · rw [horth _ (matrixForm_lieInvariant hG.map_lie) j j' hne, horth _ hκ j j' hne, mul_zero]
    | add z w hz hw => rw [map_add, map_add, map_add, hz, hw, mul_add]
  intro j
  have hC := h.isFiniteType j
  have := finiteDimensional_toLieAlgebra hC
  have := isKilling_toLieAlgebra hC
  have : IsSimple ℂ (Matrix.ToLieAlgebra ℂ (C j).cartan) :=
    LowDimensionalTopology.SerreSimple.isSimple_toLieAlgebra hC (h.isIndecomposable j)
  obtain ⟨i⟩ := (h.isIndecomposable j).1
  have hΘ : (0 : ℝ) < ((C j).rootNorm (C j).highestRoot : ℝ) := Int.cast_pos.2
    ((C j).rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot (h.isIndecomposable j)).1)
  have hd : (0 : ℝ) < (C j).d i := Nat.cast_pos.2 ((C j).d_pos i)
  refine exists_matrixForm_eq_mul_of_simple hG (ψ.toLieHom.comp
    (DirectSum.lieAlgebraOf ℂ J (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j)) hsymm hκ
    (u := CartanMatrix.serreH (C j).cartan i) (div_pos hΘ hd) ?_ ?_
  · have hu := hψ ⟨j, i⟩
    have h2 := hval j i i
    rw [← hu, (C j).cartan_diag] at h2
    have hd' : ((C j).d i : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    rw [eq_div_iff hd']
    push_cast at h2
    have h3 : ∀ z : ℂ, 2 * ((C j).d i : ℂ) * z = ((C j).rootNorm (C j).highestRoot : ℂ) * 2 →
        z * ((C j).d i : ℂ) = ((C j).rootNorm (C j).highestRoot : ℂ) := fun z hz => by
      linear_combination hz / 2
    exact h3 _ h2
  · have := h.coroot_mem ⟨j, i⟩
    rw [← hψ ⟨j, i⟩] at this
    exact this

end FurtherProofs.VerlindeVolume

end
