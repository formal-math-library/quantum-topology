/-
The Lie algebra of type `C₃` and the compact symplectic group `Sp(3)`.
-/
import Canon.Lemmas.Gauge.SerreSpanning
import Canon.Lemmas.Gauge.SpecialUnitary
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The Cartan type of the compact symplectic group of rank three

In the convention `A i j = α_j (H i)` of the relations `[H i, E j] = A i j E j` the matrix of
type `C₃`, with the long root last, is `!![2, -1, 0; -1, 2, -2; 0, -1, 2]`.

* `CartanMatrix.serreC3_span_eq_top`: twenty-one elements span its Lie algebra.
* `Gauge.mem_span_lieAlgebra_compactSymplectic_iff`: the complex span of the Lie algebra of
  `Sp(3) = Sp(6, ℂ) ∩ U(6)` is the complex symplectic Lie algebra.
* `Gauge.exists_serre_iso_sp6`: the two are isomorphic.
* `Gauge.finrank_toLieAlgebra_typeC3`: both have dimension twenty-one.
-/

noncomputable section

namespace CartanMatrix

/-- The Cartan matrix of type `C₃` with entries `α_j (H i)`, the third root being long. -/
abbrev typeC3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -2; 0, -1, 2]

/-- The nine root vectors of type `C₃` built from three generators `g` by a bracket `br`. -/
def c3Words {R : Type*} (br : R → R → R) (g : Fin 3 → R) : Fin 9 → R :=
  ![g 0, g 1, g 2, br (g 0) (g 1), br (g 1) (g 2), br (g 1) (br (g 1) (g 2)),
    br (g 0) (br (g 1) (g 2)), br (g 0) (br (g 1) (br (g 1) (g 2))),
    br (g 0) (br (g 0) (br (g 1) (br (g 1) (g 2))))]

/-- A map that takes one bracket to another takes root vectors to root vectors. -/
theorem map_c3Words {R S : Type*} (br : R → R → R) (br' : S → S → S) (φ : R → S)
    (h : ∀ x y, φ (br x y) = br' (φ x) (φ y)) (g : Fin 3 → R) (k : Fin 9) :
    φ (c3Words br g k) = c3Words br' (φ ∘ g) k := by
  fin_cases k <;> simp [c3Words, h]

/-- The relations of Serre of type `C₃` make the span of the nine root vectors stable under
bracketing with the three generators. -/
theorem lie_mem_span_c3Words {L : Type*} [LieRing L] [LieAlgebra ℂ L] (a b c : L)
    (hac : ⁅a, c⁆ = 0) (haab : ⁅a, ⁅a, b⁆⁆ = 0) (hbba : ⁅b, ⁅b, a⁆⁆ = 0)
    (hbbbc : ⁅b, ⁅b, ⁅b, c⁆⁆⁆ = 0) (hccb : ⁅c, ⁅c, b⁆⁆ = 0) (j : Fin 3) (k : Fin 9) :
    ⁅![a, b, c] j, c3Words (fun x y => ⁅x, y⁆) ![a, b, c] k⁆ ∈
      Submodule.span ℂ (Set.range (c3Words (fun x y => ⁅x, y⁆) ![a, b, c])) := by
  set W := Submodule.span ℂ (Set.range (c3Words (fun x y => ⁅x, y⁆) ![a, b, c])) with hW
  have hw : ∀ i, c3Words (fun x y => ⁅x, y⁆) ![a, b, c] i ∈ W :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hca : ⁅c, a⁆ = 0 := by rw [← lie_skew, hac, neg_zero]
  have hba : ⁅b, a⁆ = -⁅a, b⁆ := (lie_skew b a).symm
  have hcb : ⁅c, b⁆ = -⁅b, c⁆ := (lie_skew c b).symm
  have hbp : ⁅b, ⁅a, b⁆⁆ = 0 := by
    have := hbba
    rwa [hba, lie_neg, neg_eq_zero] at this
  have hpb : ⁅⁅a, b⁆, b⁆ = 0 := by rw [← lie_skew, hbp, neg_zero]
  have hcq : ⁅c, ⁅b, c⁆⁆ = 0 := by
    have := hccb
    rwa [hcb, lie_neg, neg_eq_zero] at this
  have hcr : ⁅c, ⁅b, ⁅b, c⁆⁆⁆ = 0 := by
    rw [leibniz_lie, hcb, hcq, neg_lie, lie_self, lie_zero, neg_zero, add_zero]
  have hcp : ⁅c, ⁅a, b⁆⁆ = -⁅a, ⁅b, c⁆⁆ := by
    rw [leibniz_lie, hca, hcb, zero_lie, zero_add, lie_neg]
  have has : ⁅a, ⁅a, ⁅b, c⁆⁆⁆ = 0 := by
    have h : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ := by rw [leibniz_lie, hac, lie_zero, add_zero]
    rw [h, leibniz_lie, haab, hac, zero_lie, lie_zero, zero_add]
  have hpq : ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = ⁅⁅a, b⁆, ⁅b, c⁆⁆ := by
    have h : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ := by rw [leibniz_lie, hac, lie_zero, add_zero]
    rw [h, leibniz_lie, hbp, zero_lie, zero_add]
  have hbs : (2 : ℂ) • ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = ⁅a, ⁅b, ⁅b, c⁆⁆⁆ := by
    conv_rhs => rw [leibniz_lie, ← hpq]
    rw [two_smul]
  have hpr : (2 : ℂ) • ⁅⁅a, b⁆, ⁅b, ⁅b, c⁆⁆⁆ = ⁅b, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ := by
    rw [leibniz_lie ⁅a, b⁆ b ⁅b, c⁆, hpb, zero_lie, zero_add, ← hpq, ← lie_smul, hbs]
  have hbt : ⁅b, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = 0 := by
    have h : ⁅b, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = -⁅⁅a, b⁆, ⁅b, ⁅b, c⁆⁆⁆ := by
      rw [leibniz_lie, hba, hbbbc, lie_zero, add_zero, neg_lie]
    have h3 : (3 : ℂ) • ⁅b, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = 0 := by
      linear_combination (norm := module) (2 : ℂ) • h - hpr
    simpa using h3
  have hpr0 : ⁅⁅a, b⁆, ⁅b, ⁅b, c⁆⁆⁆ = 0 := by
    rw [hbt] at hpr
    simpa using hpr
  have hpt : ⁅⁅a, b⁆, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = 0 := by
    rw [leibniz_lie ⁅a, b⁆ a, hpr0, lie_zero, ← lie_skew ⁅a, b⁆ a, haab, neg_zero, zero_lie,
      zero_add]
  have hps : ⁅a, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = (2 : ℂ) • ⁅⁅a, b⁆, ⁅a, ⁅b, c⁆⁆⁆ := by
    rw [← hbs, lie_smul, leibniz_lie a b, has, lie_zero, add_zero]
  have hau : ⁅a, ⁅a, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆⁆ = 0 := by
    rw [hps, lie_smul, leibniz_lie, haab, has, zero_lie, lie_zero, add_zero, smul_zero]
  fin_cases j <;> fin_cases k <;> simp only [c3Words, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val, Fin.reduceFinMk]
  · simp
  · exact hw 3
  · simp [hac]
  · simp [haab]
  · exact hw 6
  · exact hw 7
  · simp [has]
  · exact hw 8
  · simp [hau]
  · rw [hba]
    exact W.neg_mem (hw 3)
  · simp
  · exact hw 4
  · simp [hbp]
  · exact hw 5
  · simp [hbbbc]
  · have h : ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = (1 / 2 : ℂ) • ⁅a, ⁅b, ⁅b, c⁆⁆⁆ := by
      rw [← hbs, smul_smul]
      norm_num
    rw [h]
    exact W.smul_mem _ (hw 7)
  · simp [hbt]
  · rw [leibniz_lie b a, hba, hbt, lie_zero, add_zero, neg_lie, hpt, neg_zero]
    exact W.zero_mem
  · simp [hca]
  · rw [hcb]
    exact W.neg_mem (hw 4)
  · simp
  · rw [hcp]
    exact W.neg_mem (hw 6)
  · simp [hcq]
  · simp [hcr]
  · simp [leibniz_lie c a, hca, hcq]
  · simp [leibniz_lie c a, hca, hcr]
  · have hct : ⁅c, ⁅a, ⁅b, ⁅b, c⁆⁆⁆⁆ = 0 := by
      rw [leibniz_lie, hca, hcr, zero_lie, lie_zero, add_zero]
    rw [leibniz_lie, hca, hct, zero_lie, lie_zero, add_zero]
    exact W.zero_mem

/-- The nine positive root vectors of the Lie algebra of type `C₃`. -/
def c3Pos : Fin 9 → Matrix.ToLieAlgebra ℂ typeC3 :=
  c3Words (fun x y => ⁅x, y⁆) (serreE typeC3)

/-- The nine negative root vectors of the Lie algebra of type `C₃`. -/
def c3Neg : Fin 9 → Matrix.ToLieAlgebra ℂ typeC3 :=
  c3Words (fun x y => ⁅x, y⁆) (serreF typeC3)

/-- Every root vector of type `C₃` is a generator or a bracket of a generator with an earlier
one. -/
theorem c3Words_generated {R : Type*} (br : R → R → R) (g : Fin 3 → R) (k : Fin 9) :
    (∃ j, c3Words br g k = g j) ∨
      ∃ j, ∃ k' < k, c3Words br g k = br (g j) (c3Words br g k') := by
  fin_cases k
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨0, 1, by decide, rfl⟩
  · exact Or.inr ⟨1, 2, by decide, rfl⟩
  · exact Or.inr ⟨1, 4, by decide, rfl⟩
  · exact Or.inr ⟨0, 4, by decide, rfl⟩
  · exact Or.inr ⟨0, 5, by decide, rfl⟩
  · exact Or.inr ⟨0, 7, by decide, rfl⟩

/-- The three `H i` and the eighteen root vectors span the Lie algebra of type `C₃`. -/
theorem serreC3_span_eq_top :
    Submodule.span ℂ (Set.range (serreH typeC3) ∪ (Set.range c3Pos ∪ Set.range c3Neg)) = ⊤ := by
  have hmem : ∀ (g : Fin 3 → Matrix.ToLieAlgebra ℂ typeC3) (i : Fin 3),
      g i ∈ Submodule.span ℂ (Set.range (c3Words (fun x y => ⁅x, y⁆) g)) := fun g i =>
    Submodule.subset_span ⟨Fin.castLE (by norm_num) i, by fin_cases i <;> rfl⟩
  have closed : ∀ g : Fin 3 → Matrix.ToLieAlgebra ℂ typeC3,
      (∀ i j, (fun z => ⁅g i, z⁆)^[(-typeC3 i j).toNat] ⁅g i, g j⁆ = 0) → ∀ j k,
        ⁅g j, c3Words (fun x y => ⁅x, y⁆) g k⁆ ∈
          Submodule.span ℂ (Set.range (c3Words (fun x y => ⁅x, y⁆) g)) := by
    intro g hs j k
    have hg : g = ![g 0, g 1, g 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hg]
    exact lie_mem_span_c3Words (g 0) (g 1) (g 2) (hs 0 2) (hs 0 1) (hs 1 0) (hs 1 2) (hs 2 1) j k
  exact serre_span_eq_top_of_rootVectors typeC3
    (c3Words_generated _ _) (hmem _) (closed _ (serre_ad_E_pow typeC3))
    (c3Words_generated _ _) (hmem _) (closed _ (serre_ad_F_pow typeC3))

end CartanMatrix

namespace Gauge

open Matrix CartanMatrix
open scoped Matrix.Norms.L2Operator

/-- The commutator of two elements of a ring, as a function of two arguments. -/
def commutatorFun {R : Type*} [Ring R] (x y : R) : R := x * y - y * x

/-- The Chevalley generators `h` of the symplectic Lie algebra `sp(6)`, over the integers. -/
def sp6H (i : Fin 3) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  diagonal (Sum.elim (![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]] i)
    (-(![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]] i)))

/-- The positive root vectors of `sp(6)`, over the integers. -/
def sp6Pos : Fin 9 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  ![fromBlocks (single 0 1 1) 0 0 (-single 1 0 1), fromBlocks (single 1 2 1) 0 0 (-single 2 1 1),
    fromBlocks 0 (single 2 2 1) 0 0, fromBlocks (single 0 2 1) 0 0 (-single 2 0 1),
    fromBlocks 0 (single 1 2 1 + single 2 1 1) 0 0, fromBlocks 0 (single 1 1 2) 0 0,
    fromBlocks 0 (single 0 2 1 + single 2 0 1) 0 0, fromBlocks 0 (single 0 1 2 + single 1 0 2) 0 0,
    fromBlocks 0 (single 0 0 4) 0 0]

/-- The negative root vectors of `sp(6)`, over the integers. -/
def sp6Neg (k : Fin 9) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  (![1, 1, 1, -1, -1, 1, 1, -1, 1] k : ℤ) • (sp6Pos k)ᵀ

/-- The Chevalley generators `e` of `sp(6)`. -/
def sp6E (i : Fin 3) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  sp6Pos (Fin.castLE (by norm_num) i)

/-- The Chevalley generators `f` of `sp(6)`. -/
def sp6F (i : Fin 3) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  sp6Neg (Fin.castLE (by norm_num) i)

/-- A basis of `sp(6)`. -/
def sp6Basis : Fin 3 ⊕ (Fin 9 ⊕ Fin 9) → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  Sum.elim sp6H (Sum.elim sp6Pos sp6Neg)

/-- The dual family of `sp6Basis` for the trace form, up to the factors `sp6Norm`. -/
def sp6Dual : Fin 3 ⊕ (Fin 9 ⊕ Fin 9) → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  Sum.elim
    (fun i => diagonal (Sum.elim (![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] i)
      (-(![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] i))))
    (Sum.elim (fun k => (sp6Pos k)ᵀ) fun k => (sp6Neg k)ᵀ)

/-- The values of the trace form on `sp6Dual k` and `sp6Basis k`. -/
def sp6Norm : Fin 3 ⊕ (Fin 9 ⊕ Fin 9) → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim ![2, 2, 1, 2, 2, 4, 2, 8, 16] ![2, 2, 1, 2, 2, 4, 2, 8, 16])

/-- The generators of `sp(6)` satisfy the relations of Chevalley and Serre of type `C₃`. -/
theorem sp6_relations :
    (∀ i j, sp6H i * sp6H j - sp6H j * sp6H i = 0) ∧
    (∀ i j, sp6E i * sp6F j - sp6F j * sp6E i = if i = j then sp6H i else 0) ∧
    (∀ i j, sp6H i * sp6E j - sp6E j * sp6H i = typeC3 i j • sp6E j) ∧
    (∀ i j, sp6H i * sp6F j - sp6F j * sp6H i = -(typeC3 i j • sp6F j)) ∧
    (∀ i j, (fun z => sp6E i * z - z * sp6E i)^[(-typeC3 i j).toNat]
      (sp6E i * sp6E j - sp6E j * sp6E i) = 0) ∧
    (∀ i j, (fun z => sp6F i * z - z * sp6F i)^[(-typeC3 i j).toNat]
      (sp6F i * sp6F j - sp6F j * sp6F i) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The root vectors of `sp(6)` are the iterated commutators of its generators. -/
theorem sp6_words :
    (∀ k, c3Words commutatorFun sp6E k = sp6Pos k) ∧
      ∀ k, c3Words commutatorFun sp6F k = sp6Neg k := by
  unfold commutatorFun
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The trace pairing of `sp6Dual` and `sp6Basis`. -/
theorem trace_sp6Dual_mul_sp6Basis :
    ∀ k l, (sp6Dual k * sp6Basis l).trace = if k = l then (sp6Norm k : ℤ) else 0 := by
  decide +kernel

/-- The completeness of the basis of `sp(6)`: twice its projector is `1 + (M ↦ J Mᵀ J)`. -/
theorem sp6_projector :
    ∀ a b c d, 2 * ∑ k, ((16 / sp6Norm k : ℕ) : ℤ) * sp6Dual k b a * sp6Basis k c d =
      16 * ((if a = c ∧ b = d then 1 else 0) + J (Fin 3) ℤ c b * J (Fin 3) ℤ a d) := by
  decide +kernel

/-- The cast of integer matrices to complex matrices. -/
def castMat : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ →+*
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  (Int.castRingHom ℂ).mapMatrix

/-- The entries of the cast of an integer matrix. -/
theorem castMat_apply (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ) (a b : Fin 3 ⊕ Fin 3) :
    castMat M a b = (M a b : ℂ) := rfl

/-- The matrices of the basis of `sp(6)` are linearly independent over the complex numbers: the
trace pairing with the dual family separates their coefficients. -/
theorem linearIndependent_castMat_sp6Basis :
    LinearIndependent ℂ fun k => castMat (sp6Basis k) := by
  have hpair : ∀ k l, (castMat (sp6Dual k) * castMat (sp6Basis l)).trace =
      if k = l then (sp6Norm k : ℂ) else 0 := by
    intro k l
    have h := congrArg (fun z : ℤ => (z : ℂ)) (trace_sp6Dual_mul_sp6Basis k l)
    simp only [apply_ite (fun z : ℤ => (z : ℂ)), Int.cast_natCast, Int.cast_zero] at h
    rw [← h, ← map_mul]
    simp only [Matrix.trace, Matrix.diag, castMat_apply, Int.cast_sum]
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have h := congrArg (fun M => (castMat (sp6Dual k) * M).trace) hc
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, hpair,
    smul_eq_mul, mul_ite, mul_zero, Matrix.trace_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  refine (mul_eq_zero.mp h).resolve_right ?_
  exact_mod_cast (show ∀ k, sp6Norm k ≠ 0 by decide +kernel) k

/-- The linear map from the Lie algebra of type `C₃` to the `6 × 6` matrices that sends the
generators to those of `sp(6)`. -/
theorem exists_serre_lift_sp6 :
    ∃ φ : Matrix.ToLieAlgebra ℂ typeC3 →ₗ[ℂ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧
        (∀ i, φ (serreH typeC3 i) = castMat (sp6H i)) ∧
        (∀ k, φ (c3Pos k) = castMat (sp6Pos k)) ∧ (∀ k, φ (c3Neg k) = castMat (sp6Neg k)) := by
  obtain ⟨hHH, hEF, hHE, hHF, hadE, hadF⟩ := sp6_relations
  have hsemi : ∀ a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ, Function.Semiconj castMat
      (fun z => a * z - z * a) fun z => castMat a * z - z * castMat a := fun a z => by simp
  obtain ⟨φ, hbr, hH, hE, hF⟩ := exists_serre_lift typeC3 (castMat ∘ sp6H) (castMat ∘ sp6E)
    (castMat ∘ sp6F)
    (fun i j => by simpa using congrArg castMat (hHH i j))
    (fun i j => by simpa [apply_ite castMat] using congrArg castMat (hEF i j))
    (fun i j => by
      simpa only [map_sub, map_mul, map_zsmul, Function.comp_apply] using
        congrArg castMat (hHE i j))
    (fun i j => by
      simpa only [map_sub, map_mul, map_neg, map_zsmul, Function.comp_apply] using
        congrArg castMat (hHF i j))
    (fun i j => by
      have h := congrArg castMat (hadE i j)
      rw [((hsemi _).iterate_right _).eq, map_zero, map_sub, map_mul, map_mul] at h
      exact h)
    (fun i j => by
      have h := congrArg castMat (hadF i j)
      rw [((hsemi _).iterate_right _).eq, map_zero, map_sub, map_mul, map_mul] at h
      exact h)
  have hcast : ∀ x y, castMat (commutatorFun x y) = commutatorFun (castMat x) (castMat y) :=
    fun x y => by simp [commutatorFun]
  refine ⟨φ, hbr, hH, fun k => ?_, fun k => ?_⟩
  · rw [← sp6_words.1 k, c3Pos, map_c3Words _ commutatorFun φ hbr,
      map_c3Words _ commutatorFun castMat hcast,
      show φ ∘ serreE typeC3 = castMat ∘ sp6E from funext hE]
  · rw [← sp6_words.2 k, c3Neg, map_c3Words _ commutatorFun φ hbr,
      map_c3Words _ commutatorFun castMat hcast,
      show φ ∘ serreF typeC3 = castMat ∘ sp6F from funext hF]

/-- The compact symplectic group `Sp(3)`: unitary symplectic `6 × 6` matrices. -/
abbrev compactSymplecticThree : Submonoid (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :=
  symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ

/-- The Lie algebra of the compact symplectic group consists of the skew-Hermitian `X` with
`J Xᵀ J = X`. -/
theorem mem_lieAlgebra_compactSymplectic_iff
    (X : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :
    X ∈ lieAlgebra compactSymplecticThree ↔
      Xᴴ = -X ∧ J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ = X := by
  have hJ : J (Fin 3) ℂ * -J (Fin 3) ℂ = 1 := by rw [Matrix.mul_neg, J_squared, neg_neg]
  have hJ' : -J (Fin 3) ℂ * J (Fin 3) ℂ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  let U : (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)ˣ := ⟨J _ ℂ, -J _ ℂ, hJ, hJ'⟩
  have hconj : ∀ t : ℝ, J (Fin 3) ℂ * (NormedSpace.exp (t • X))ᵀ * -J (Fin 3) ℂ =
      NormedSpace.exp (t • -(J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ)) := by
    intro t
    have h := Matrix.exp_units_conj U (t • Xᵀ)
    simp only [U, Units.inv_mk, Units.val_mk] at h
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, ← h]
    simp
  have hinv : ∀ t : ℝ, NormedSpace.exp (t • X) * NormedSpace.exp (t • -X) = 1 := by
    intro t
    rw [← Matrix.exp_add_of_commute]
    · simp
    · exact ((Commute.refl X).neg_right.smul_left t).smul_right t
  constructor
  · intro hX
    refine ⟨conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => (hX t).2, ?_⟩
    have hfun : (fun t : ℝ => NormedSpace.exp (t • -(J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ))) =
        fun t : ℝ => NormedSpace.exp (t • -X) := by
      funext t
      have h : NormedSpace.exp (t • X) * J (Fin 3) ℂ * (NormedSpace.exp (t • X))ᵀ =
          J (Fin 3) ℂ := SymplecticGroup.mem_iff.mp (hX t).1
      rw [← hconj]
      refine (Matrix.isUnit_exp (t • X)).mul_right_injective ?_
      change NormedSpace.exp (t • X) * (_ * _ * _) = NormedSpace.exp (t • X) * _
      rw [hinv, ← mul_assoc, ← mul_assoc, h, hJ]
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(J (Fin 3) ℂ * Xᵀ * J (Fin 3) ℂ)) (0 : ℝ)
    rw [hfun] at hd
    have hd' := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
    exact neg_inj.mp (by simpa using hd.unique hd')
  · rintro ⟨hskew, hsymp⟩ t
    refine ⟨SymplecticGroup.mem_iff.mpr ?_, (mem_lieAlgebra_unitaryGroup_iff X).mpr hskew t⟩
    have h := hconj t
    rw [hsymp] at h
    calc NormedSpace.exp (t • X) * J (Fin 3) ℂ * (NormedSpace.exp (t • X))ᵀ
        = NormedSpace.exp (t • X) * (J (Fin 3) ℂ * (NormedSpace.exp (t • X))ᵀ *
            -J (Fin 3) ℂ) * J (Fin 3) ℂ := by simp only [mul_assoc, hJ', mul_one]
      _ = J (Fin 3) ℂ := by rw [h, hinv, one_mul]

/-- The complex span of the Lie algebra of `Sp(3)` is the symplectic Lie algebra `sp(6, ℂ)`. -/
theorem mem_span_lieAlgebra_compactSymplectic_iff
    (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) :
    M ∈ Submodule.span ℂ (lieAlgebra compactSymplecticThree) ↔
      J (Fin 3) ℂ * Mᵀ * J (Fin 3) ℂ = M := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem X hX => exact ((mem_lieAlgebra_compactSymplectic_iff X).mp hX).2
    | zero => simp
    | add X Y _ _ hX hY => simp [Matrix.mul_add, Matrix.add_mul, hX, hY]
    | smul c X _ hX => simp [hX]
  · intro hM
    have hJH : (J (Fin 3) ℂ)ᴴ = -J (Fin 3) ℂ := by
      simp [J, fromBlocks_conjTranspose, fromBlocks_neg]
    have hH : J (Fin 3) ℂ * Mᴴᵀ * J (Fin 3) ℂ = Mᴴ := by
      have h := congrArg Matrix.conjTranspose hM
      rw [conjTranspose_mul, conjTranspose_mul, hJH, ← mul_assoc, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h
      exact h
    have h1 : M - Mᴴ ∈ lieAlgebra compactSymplecticThree := by
      rw [mem_lieAlgebra_compactSymplectic_iff]
      exact ⟨by simp, by simp [Matrix.mul_sub, Matrix.sub_mul, hM, hH]⟩
    have h2 : Complex.I • (M + Mᴴ) ∈ lieAlgebra compactSymplecticThree := by
      rw [mem_lieAlgebra_compactSymplectic_iff]
      refine ⟨?_, by simp [Matrix.mul_add, Matrix.add_mul, hM, hH]⟩
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      simp [add_comm]
    have hsum : M = (1 / 2 : ℂ) • (M - Mᴴ) + (-Complex.I / 2) • (Complex.I • (M + Mᴴ)) := by
      rw [smul_smul, show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add]
      rw [sub_add_add_cancel, ← two_smul ℂ M, smul_smul]
      norm_num
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- The Lie algebra of type `C₃` is isomorphic to the complexified Lie algebra of `Sp(3)`. -/
theorem exists_serre_iso_sp6 :
    ∃ φ : Matrix.ToLieAlgebra ℂ typeC3 →ₗ[ℂ] Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        (LinearMap.range φ : Set (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)) =
          Submodule.span ℂ (lieAlgebra compactSymplecticThree) := by
  obtain ⟨φ, hbr, hH, hP, hN⟩ := exists_serre_lift_sp6
  set v := Sum.elim (serreH typeC3) (Sum.elim c3Pos c3Neg) with hv
  have hφv : ∀ k, φ (v k) = castMat (sp6Basis k) := by
    rintro (i | k | k)
    · exact hH i
    · exact hP k
    · exact hN k
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [hv, Set.Sum.elim_range, Set.Sum.elim_range]
    exact serreC3_span_eq_top
  refine ⟨φ, hbr, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp
      (hspan.symm ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range v))
    simp only [map_sum, map_smul, hφv] at hx
    simp [Fintype.linearIndependent_iff.mp linearIndependent_castMat_sp6Basis c hx]
  · ext M
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_span_lieAlgebra_compactSymplectic_iff]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ Submodule.span ℂ (Set.range v) := hspan.symm ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        rw [hφv]
        have h : J (Fin 3) ℤ * (sp6Basis k)ᵀ * J (Fin 3) ℤ = sp6Basis k :=
          (show ∀ k, J (Fin 3) ℤ * (sp6Basis k)ᵀ * J (Fin 3) ℤ = sp6Basis k by decide +kernel) k
        have h' := congrArg castMat h
        rw [map_mul, map_mul] at h'
        have hJ : castMat (J (Fin 3) ℤ) = J (Fin 3) ℂ := map_J _ _
        rw [hJ] at h'
        exact h'
      | zero => simp
      | add y z _ _ hy hz => simp [Matrix.mul_add, Matrix.add_mul, hy, hz]
      | smul c y _ hy => simp [hy]
    · intro hM
      refine ⟨∑ k, (((16 / sp6Norm k : ℕ) : ℂ) / 16 *
        (castMat (sp6Dual k) * M).trace) • v k, ?_⟩
      simp only [map_sum, map_smul, hφv]
      ext c d
      have key : ∀ a b, 2 * ∑ k, ((16 / sp6Norm k : ℕ) : ℂ) * castMat (sp6Dual k) b a *
          castMat (sp6Basis k) c d = 16 * ((if a = c ∧ b = d then 1 else 0) +
            J (Fin 3) ℂ c b * J (Fin 3) ℂ a d) := by
        intro a b
        have hJ : ∀ p q, (J (Fin 3) ℤ p q : ℂ) = J (Fin 3) ℂ p q := fun p q =>
          congrFun (congrFun (map_J (Fin 3) (Int.castRingHom ℂ)) p) q
        have h := congrArg (fun z : ℤ => (z : ℂ)) (sp6_projector a b c d)
        simp only [Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_add, Int.cast_ofNat,
          apply_ite (fun z : ℤ => (z : ℂ)), Int.cast_one, Int.cast_zero, hJ] at h
        simpa only [castMat_apply] using h
      calc (∑ k, (((16 / sp6Norm k : ℕ) : ℂ) / 16 * (castMat (sp6Dual k) * M).trace) •
              castMat (sp6Basis k)) c d
          = ∑ k, ∑ b, ∑ a, M a b / 32 * (2 * (((16 / sp6Norm k : ℕ) : ℂ) *
              castMat (sp6Dual k) b a * castMat (sp6Basis k) c d)) := by
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
              Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun a _ => ?_
            ring
        _ = ∑ b, ∑ a, M a b / 32 * (16 * ((if a = c ∧ b = d then 1 else 0) +
              J (Fin 3) ℂ c b * J (Fin 3) ℂ a d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← key a b, Finset.mul_sum, Finset.mul_sum]
        _ = (M c d + (J (Fin 3) ℂ * Mᵀ * J (Fin 3) ℂ) c d) / 2 := by
            simp only [mul_add, Finset.sum_add_distrib, add_div]
            congr 1
            · simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                Finset.mem_univ, if_true]
              ring
            · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
                Finset.sum_div]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              ring
        _ = M c d := by
            rw [hM]
            ring

/-- The Lie algebra of type `C₃` has dimension twenty-one: the three `H i` and the eighteen root
vectors are sent to linearly independent matrices. -/
theorem finrank_toLieAlgebra_typeC3 :
    Module.finrank ℂ (Matrix.ToLieAlgebra ℂ typeC3) = 21 := by
  obtain ⟨φ, -, hH, hP, hN⟩ := exists_serre_lift_sp6
  set v := Sum.elim (serreH typeC3) (Sum.elim c3Pos c3Neg) with hv
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [hv, Set.Sum.elim_range, Set.Sum.elim_range]
    exact serreC3_span_eq_top
  have hli : LinearIndependent ℂ v := by
    refine LinearIndependent.of_comp φ ?_
    convert linearIndependent_castMat_sp6Basis
    rename_i k
    rcases k with i | l | l
    · exact hH i
    · exact hP l
    · exact hN l
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)]
  rfl

end Gauge
