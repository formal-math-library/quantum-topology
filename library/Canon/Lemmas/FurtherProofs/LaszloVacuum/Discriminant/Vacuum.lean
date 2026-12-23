/-
Determinants of vacua are vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.FormDeterminant
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.Products

/-!
# The discriminant vacuum

Let functions with simple poles at finitely many points be given, and vacua of one level.  The
values of the vacua at the vectors that arise from the vector of a word by the loops with these
poles form a matrix; its determinant is the value of a vacuum of a higher level at the word.

## Main definitions

* `LaszloVacuum.IsPolarExpansion`: the expansion of a function with a simple pole at one point.
* `LaszloVacuum.pointOperator`: the operators of the columns of the matrix.

## Main result

* `LaszloVacuum.exists_discriminant`
-/

noncomputable section

open scoped TensorProduct MatrixGroups
open Function CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
  QuantumRep.SUn LaszloLoops FlatConnection UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

/-- The adjoint action of a traceless matrix has trace zero. -/
theorem trace_ad_eq_zero {N : ℕ} [NeZero N] (x : sl (Fin N) ℂ) :
    LinearMap.trace ℂ _ (ad ℂ (sl (Fin N) ℂ) x) = 0 := by
  let T : sl (Fin N) ℂ →ₗ[ℂ] ℂ := LinearMap.trace ℂ _ ∘ₗ (ad ℂ (sl (Fin N) ℂ)).toLinearMap
  have hT : ∀ A B : Matrix (Fin N) (Fin N) ℂ, T (slProjection (A * B - B * A)) = 0 := by
    intro A B
    rw [← slProjection_lie_slProjection]
    change LinearMap.trace ℂ _ (ad ℂ _ ⁅_, _⁆) = 0
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm,
      sub_self]
  have hoff : ∀ i j, i ≠ j → T (slProjection (Matrix.single i j 1)) = 0 := by
    intro i j hij
    have h := hT (Matrix.single i i 1) (Matrix.single i j 1)
    rwa [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_of_ne (h := hij.symm),
      sub_zero] at h
  have hdiag : ∀ i, T (slProjection (Matrix.single i i 1)) =
      T (slProjection (Matrix.single 0 0 1)) := by
    intro i
    have h := hT (Matrix.single i 0 1) (Matrix.single 0 i 1)
    rwa [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, map_sub, map_sub,
      sub_eq_zero] at h
  change T x = 0
  rw [← slProjection_apply_sl x, Matrix.matrix_eq_sum_single (x : Matrix (Fin N) (Fin N) ℂ)]
  have h1 : ∀ i j : Fin N, T (slProjection (Matrix.single i j (x.1 i j))) =
      if i = j then x.1 i j * T (slProjection (Matrix.single 0 0 1)) else 0 := by
    intro i j
    rw [← mul_one (x.1 i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul, map_smul]
    split_ifs with hij
    · rw [hij, hdiag, smul_eq_mul, smul_eq_mul, mul_one]
    · rw [hoff i j hij, smul_zero]
  simp only [map_sum, h1, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul]
  exact (congrArg (· * _) x.2).trans (zero_mul _)

variable {g N : ℕ}

/-- The series `c` expands a function with at most a simple pole at the point of `q`: its product
with a regular function that vanishes at `q` is regular. -/
def IsPolarExpansion (h : SurfaceGroupExtension g →* SL(2, ℝ)) (q : ℍ) (c : LaurentSeries ℂ) :
    Prop :=
  ∀ (f : ℂ → ℂ) (d : LaurentSeries ℂ), IsRegularOffOrbit h f →
    d.IsExpansionAtZero (fun s => f (Complex.I + s)) →
      ∃ f', IsRegularOffOrbit h f' ∧
        (c * (d - HahnSeries.C (f q))).IsExpansionAtZero fun s => f' (Complex.I + s)

variable {hN : 2 ≤ N} {m : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- A vacuum at the product of a polar and a regular function. -/
theorem apply_op_mul {φ : Module.Dual ℂ (vacuumModule hN m)} (hφ : φ ∈ vacuaFibre hN m h) {q : ℍ}
    {c : LaurentSeries ℂ} (hc : IsPolarExpansion h q c) {f : ℂ → ℂ} {d : LaurentSeries ℂ}
    (hf : IsRegularOffOrbit h f) (hd : d.IsExpansionAtZero fun s => f (Complex.I + s))
    (x : sl (Fin N) ℂ) (u : vacuumModule hN m) :
    φ (op (vacuumRep hN m) (c * d) x u) = f q * φ (op (vacuumRep hN m) c x u) := by
  obtain ⟨f', hf', hcd⟩ := hc f d hf hd
  have h0 : φ (op (vacuumRep hN m) (c * (d - HahnSeries.C (f q))) x u) = 0 :=
    (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span ⟨x, f', _, u, hf', hcd, rfl⟩)
  have h1 : c * d = c * (d - HahnSeries.C (f q)) + f q • c := by
    rw [mul_sub, ← HahnSeries.C_mul_eq_smul, mul_comm c (HahnSeries.C _), sub_add_cancel]
  have h2 : op (vacuumRep hN m) (c * d) x =
      op (vacuumRep hN m) (c * (d - HahnSeries.C (f q))) x + f q • op (vacuumRep hN m) c x := by
    rw [h1]
    simp only [op, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul]
  rw [h2, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h0, zero_add, smul_eq_mul]

variable {L B : Type*} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]

variable (hN m) in
/-- The operators of the columns: the identity, and the loops with a pole at one of the points. -/
def pointOperator (b : Module.Basis B ℂ (sl (Fin N) ℂ)) (c : L → LaurentSeries ℂ) :
    Option (L × B) → Module.End ℂ (vacuumModule hN m)
  | none => 1
  | some p => op (vacuumRep hN m) (c p.1) (b p.2)

/-- **The discriminant vacuum**. -/
theorem exists_discriminant (b : Module.Basis B ℂ (sl (Fin N) ℂ)) {q : L → ℍ}
    {c : L → LaurentSeries ℂ} (hc : ∀ l, IsPolarExpansion h (q l) (c l))
    {φ : Option (L × B) → Module.Dual ℂ (vacuumModule hN m)} (hφ : ∀ i, φ i ∈ vacuaFibre hN m h)
    {K : ℕ} (hK : K = m * Fintype.card (Option (L × B))) :
    ∃ Φ ∈ vacuaFibre hN K h, ∀ w, Φ (loopOrbitVector hN K w) =
      (Matrix.of fun i j => φ i (pointOperator hN m b c j (loopOrbitVector hN m w))).det := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨P, hP, hP'⟩ := exists_formProduct hN m hK
  let ψ : Option (L × B) → Option (L × B) → Module.Dual ℂ (vacuumModule hN m) := fun j i =>
    φ i ∘ₗ pointOperator hN m b c j
  refine ⟨formDet P ψ, ?_, fun w => ?_⟩
  · rw [vacuaFibre, Submodule.mem_dualAnnihilator]
    refine Submodule.span_le (p := LinearMap.ker (formDet P ψ)) |>.2 ?_
    rintro _ ⟨x, f, d, u, hf, hd, rfl⟩
    let M : Matrix (Option (L × B)) (Option (L × B)) ℂ := Matrix.of fun l j =>
      match j, l with
      | none, _ => 0
      | some j, none => slTraceForm N (b j.2) x * LaurentSeries.residuePairing ℂ (c j.1) d * m
      | some j, some l => if l.1 = j.1 then f (q j.1) * b.repr ⁅b j.2, x⁆ l.2 else 0
    have hM : M.trace = 0 := by
      rw [Matrix.trace, Fintype.sum_option, Fintype.sum_prod_type]
      have h1 : ∀ l : L, ∑ a : B, M.diag (some (l, a)) = 0 := by
        intro l
        have h2 := trace_ad_eq_zero x
        rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace] at h2
        have h3 : ∀ a, M.diag (some (l, a)) =
            -f (q l) * (LinearMap.toMatrix b b (ad ℂ (sl (Fin N) ℂ) x)).diag a := by
          intro a
          rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, ad_apply]
          change (if l = l then f (q l) * b.repr ⁅b a, x⁆ a else 0) = _
          rw [if_pos rfl, ← lie_skew x, map_neg, Finsupp.neg_apply, mul_neg, neg_mul, neg_neg]
        rw [Finset.sum_congr rfl fun a _ => h3 a, ← Finset.mul_sum, h2, mul_zero]
      rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const_zero, add_zero]
      rfl
    have key := apply_formDet (P := P) (δ := (op (vacuumRep hN m) d x).lcomp ℂ ℂ)
      (δ' := (op (vacuumRep hN K) d x).lcomp ℂ ℂ) (fun v => hP' v d x) (ψ := ψ) (M := M)
      fun j i => ?_
    · rw [hM, zero_smul] at key
      exact LinearMap.congr_fun key u
    · have hφ0 : ∀ u, φ i (op (vacuumRep hN m) d x u) = 0 := fun u =>
        (Submodule.mem_dualAnnihilator _).1 (hφ i) _
          (Submodule.subset_span ⟨x, f, d, u, hf, hd, rfl⟩)
      ext u
      rw [LinearMap.sum_apply, Fintype.sum_option]
      cases j with
      | none =>
        change φ i (op (vacuumRep hN m) d x u) = 0 * _ + ∑ _, 0 * _
        simp only [hφ0, zero_mul, Finset.sum_const_zero, add_zero]
      | some j =>
        have h1 := loop_loop_apply (vacuumRep hN m) (c j.1) d (b j.2) x u
        change φ i (op (vacuumRep hN m) (c j.1) (b j.2) (op (vacuumRep hN m) d x u)) = _
        rw [h1, map_add, map_add, hφ0, zero_add, map_smul, apply_op_mul (hφ i) (hc j.1) hf hd,
          add_comm, Fintype.sum_prod_type, Finset.sum_eq_single j.1]
        · refine congrArg₂ (· + ·) rfl ?_
          have h2 : op (vacuumRep hN m) (c j.1) ⁅b j.2, x⁆ =
              ∑ a, b.repr ⁅b j.2, x⁆ a • op (vacuumRep hN m) (c j.1) (b a) := by
            conv_lhs => rw [← b.sum_repr ⁅b j.2, x⁆]
            simp only [op, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul]
          rw [h2, LinearMap.sum_apply, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          change _ = (if j.1 = j.1 then f (q j.1) * b.repr ⁅b j.2, x⁆ a else 0) *
            φ i (op (vacuumRep hN m) (c j.1) (b a) u)
          rw [if_pos rfl, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc]
        · intro l _ hl
          refine Finset.sum_eq_zero fun a _ => ?_
          change (if l = j.1 then f (q j.1) * b.repr ⁅b j.2, x⁆ a else 0) * _ = 0
          rw [if_neg hl, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
  · rw [formDet_apply, LinearMap.sum_apply, ← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => congrArg (Equiv.Perm.sign σ • ·) (hP _ w)

end LaszloVacuum
