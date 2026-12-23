/-
A reducible principal triple: the special orthogonal group of dimension six.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.SpecialOrthogonal

/-!
# The principal triple of `SO(6)`

The sum of the representation of `so(3)` of dimension five and a trivial one is a principal triple
of `SO(6)`, although `ℂ ^ 6` has an invariant line.

## Main results

* `FurtherTheory.PrincipalTriple.isPrincipalTriple_quadrupoleTriple`: the triple is principal.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace FurtherTheory.PrincipalTriple

/-- The rational parts of the matrices of `quadrupoleTriple`. -/
def quadrupoleRational : Fin 3 → Matrix (Fin 6) (Fin 6) ℤ :=
  ![!![0, 0, 0, -1, 0, 0; 0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, 0; 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, -2, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 1, 0, 0, 0;
      0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]]

/-- The coefficients of `√3` in the matrices of `quadrupoleTriple`. -/
def quadrupoleIrrational : Fin 3 → Matrix (Fin 6) (Fin 6) ℤ :=
  ![!![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0;
      0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    0]

/-- The three infinitesimal rotations of `ℝ ^ 3`, acting on the traceless symmetric matrices of
size three, and trivially on a sixth coordinate. -/
def quadrupoleTriple (a : Fin 3) : Matrix (Fin 6) (Fin 6) ℂ :=
  (Int.castRingHom ℂ).mapMatrix (quadrupoleRational a) +
    (√3 : ℂ) • (Int.castRingHom ℂ).mapMatrix (quadrupoleIrrational a)

theorem sqrt_three_mul_self : (√3 : ℂ) * √3 = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Commutators of the triple by those of the integral matrices. -/
theorem quadrupoleTriple_commutator {a b c : Fin 3}
    (h1 : quadrupoleRational a * quadrupoleRational b - quadrupoleRational b * quadrupoleRational a +
      3 • (quadrupoleIrrational a * quadrupoleIrrational b -
        quadrupoleIrrational b * quadrupoleIrrational a) = quadrupoleRational c)
    (h2 : quadrupoleRational a * quadrupoleIrrational b -
      quadrupoleIrrational b * quadrupoleRational a +
      (quadrupoleIrrational a * quadrupoleRational b -
        quadrupoleRational b * quadrupoleIrrational a) = quadrupoleIrrational c) :
    quadrupoleTriple a * quadrupoleTriple b - quadrupoleTriple b * quadrupoleTriple a =
      quadrupoleTriple c := by
  set R := (Int.castRingHom ℂ).mapMatrix (m := Fin 6)
  simp only [quadrupoleTriple, ← h1, ← h2, map_add, map_sub, map_mul, map_nsmul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) sqrt_three_mul_self • (R (quadrupoleIrrational a) *
    R (quadrupoleIrrational b) - R (quadrupoleIrrational b) * R (quadrupoleIrrational a))

/-- The triple has the relations of `su(2)`. -/
theorem quadrupoleTriple_relations :
    quadrupoleTriple 0 * quadrupoleTriple 1 - quadrupoleTriple 1 * quadrupoleTriple 0 =
        quadrupoleTriple 2 ∧
      quadrupoleTriple 1 * quadrupoleTriple 2 - quadrupoleTriple 2 * quadrupoleTriple 1 =
        quadrupoleTriple 0 ∧
      quadrupoleTriple 2 * quadrupoleTriple 0 - quadrupoleTriple 0 * quadrupoleTriple 2 =
        quadrupoleTriple 1 :=
  ⟨quadrupoleTriple_commutator (by decide +kernel) (by decide +kernel),
    quadrupoleTriple_commutator (by decide +kernel) (by decide +kernel),
    quadrupoleTriple_commutator (by decide +kernel) (by decide +kernel)⟩

/-- The triple lies in the Lie algebra of `SO(6)`. -/
theorem quadrupoleTriple_mem (a : Fin 3) :
    quadrupoleTriple a ∈ lieAlgebra (specialOrthogonal (Fin 6)) := by
  have h1 : ∀ a, (quadrupoleRational a)ᵀ = -quadrupoleRational a := by decide +kernel
  have h2 : ∀ a, (quadrupoleIrrational a)ᵀ = -quadrupoleIrrational a := by decide +kernel
  refine mem_lieAlgebra_specialOrthogonal_iff.2 ⟨?_, ?_⟩
  · ext i j
    simp [quadrupoleTriple]
  · have h : ∀ A : Matrix (Fin 6) (Fin 6) ℤ, ((Int.castRingHom ℂ).mapMatrix A)ᵀ =
        (Int.castRingHom ℂ).mapMatrix Aᵀ := fun A => rfl
    rw [quadrupoleTriple, transpose_add, transpose_smul, h, h, h1, h2, map_neg, map_neg]
    module

/-- The values of `t₁ + i t₂`. -/
theorem quadrupoleTriple_raise_mulVec (a b c d f g : ℂ) :
    (quadrupoleTriple 0 + Complex.I • quadrupoleTriple 1) *ᵥ ![a, b, c, d, f, g] =
      ![-Complex.I * c - d, c - Complex.I * d, Complex.I * a - b - Complex.I * √3 * f,
        a + Complex.I * b + √3 * f, Complex.I * √3 * c - √3 * d, 0] := by
  ext i
  fin_cases i <;>
    simp [quadrupoleTriple, quadrupoleRational, quadrupoleIrrational, mulVec, dotProduct,
      Fin.sum_univ_six] <;> ring

/-- The centraliser of the nilpotent element of the triple has dimension at most three. -/
theorem finrank_quadrupoleTriple_le :
    finrank ℂ (complexCentralizer (specialOrthogonal (Fin 6))
      (quadrupoleTriple 0 + Complex.I • quadrupoleTriple 1)) ≤ 3 := by
  have hI := Complex.I_mul_I
  have hs := sqrt_three_mul_self
  set e := quadrupoleTriple 0 + Complex.I • quadrupoleTriple 1 with he
  have hskew : eᵀ = -e := by
    have h := fun a => (mem_lieAlgebra_specialOrthogonal_iff.1 (quadrupoleTriple_mem a)).2
    rw [he, transpose_add, transpose_smul, h, h]
    module
  let u : Fin 6 → ℂ := ![1, -Complex.I, 0, 0, 0, 0]
  have h1 : e ^ 1 *ᵥ u = ![0, 0, 2 * Complex.I, 2, 0, 0] := by
    rw [pow_one, quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp <;> grind
  have h2 : e ^ 2 *ᵥ u = ![0, 0, 0, 0, -4 * (√3 : ℂ), 0] := by
    rw [pow_succ' e 1, ← mulVec_mulVec, h1, quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp <;> grind
  have h3 : e ^ 3 *ᵥ u = ![0, 0, 12 * Complex.I, -12, 0, 0] := by
    rw [pow_succ' e 2, ← mulVec_mulVec, h2, quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp <;> grind
  have h4 : e ^ 4 *ᵥ u = ![24, 24 * Complex.I, 0, 0, 0, 0] := by
    rw [pow_succ' e 3, ← mulVec_mulVec, h3, quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp <;> grind
  have h5 : e ^ 5 *ᵥ u = 0 := by
    rw [pow_succ' e 4, ← mulVec_mulVec, h4, quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp <;> grind
  refine finrank_specialOrthogonal_le hskew (u := u) (z := ![0, 0, 0, 0, 0, 1]) 2 h5 ?_ ?_
  · rw [quadrupoleTriple_raise_mulVec]
    ext i
    fin_cases i <;> simp
  · refine eq_top_iff.2 fun v _ => ?_
    set W := Submodule.span ℂ (insert ![0, 0, 0, 0, 0, 1] (Set.range fun k : ℕ => e ^ k *ᵥ u))
    have hz : (![0, 0, 0, 0, 0, 1] : Fin 6 → ℂ) ∈ W := Submodule.subset_span (Or.inl rfl)
    have hk : ∀ k : ℕ, e ^ k *ᵥ u ∈ W := fun k => Submodule.subset_span (Or.inr ⟨k, rfl⟩)
    have h0 := hk 0
    rw [pow_zero, one_mulVec] at h0
    have hs0 : (√3 : ℂ) ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hv : v = ((v 0 + Complex.I * v 1) / 2) • u +
        ((-Complex.I * v 2 + v 3) / 4) • (e ^ 1 *ᵥ u) + (v 4 / (-4 * (√3 : ℂ))) • (e ^ 2 *ᵥ u) +
        ((-Complex.I * v 2 - v 3) / 24) • (e ^ 3 *ᵥ u) +
        ((v 0 - Complex.I * v 1) / 48) • (e ^ 4 *ᵥ u) + v 5 • ![0, 0, 0, 0, 0, 1] := by
      rw [h1, h2, h3, h4]
      ext i
      fin_cases i <;> simp [u] <;> grind
    rw [hv]
    exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h0)
      (W.smul_mem _ (hk 1))) (W.smul_mem _ (hk 2))) (W.smul_mem _ (hk 3))) (W.smul_mem _ (hk 4)))
      (W.smul_mem _ hz)

/-- The rotations in three orthogonal planes of `ℝ ^ 6`, a basis of a maximal torus. -/
def planeRotation : Fin 3 → Matrix (Fin 6) (Fin 6) ℤ :=
  ![single 1 0 1 - single 0 1 1, single 3 2 1 - single 2 3 1, single 5 4 1 - single 4 5 1]

/-- A combination of the three rotations. -/
def torusElement : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 6) (Fin 6) ℂ :=
  Fintype.linearCombination ℂ fun a => (Int.castRingHom ℂ).mapMatrix (planeRotation a)

theorem torusElement_apply (v : Fin 3 → ℂ) : torusElement v =
    ∑ a, v a • (Int.castRingHom ℂ).mapMatrix (planeRotation a) := rfl

theorem torusElement_commute (v w : Fin 3 → ℂ) :
    torusElement v * torusElement w = torusElement w * torusElement v := by
  have h : ∀ a b, planeRotation a * planeRotation b = planeRotation b * planeRotation a := by
    decide +kernel
  simp only [torusElement_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← map_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h, smul_comm]

theorem quadrupoleTriple_two : quadrupoleTriple 2 =
    !![0, -2, 0, 0, 0, 0; 2, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadrupoleTriple, quadrupoleRational, quadrupoleIrrational]

/-- The centraliser of `t₃` is the maximal torus. -/
theorem mem_centralizer_quadrupoleTriple_iff {X : Matrix (Fin 6) (Fin 6) ℂ} :
    X ∈ complexCentralizer (specialOrthogonal (Fin 6)) (quadrupoleTriple 2) ↔
      ∃ v, torusElement v = X := by
  rw [mem_complexCentralizer_specialOrthogonal_iff]
  constructor
  · rintro ⟨hX, hc⟩
    have hs : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
    have hc' : ∀ i j, (quadrupoleTriple 2 * X) i j = (X * quadrupoleTriple 2) i j := fun i j =>
      congrFun (congrFun hc i) j
    refine ⟨![X 1 0, X 3 2, X 5 4], ?_⟩
    rw [quadrupoleTriple_two] at hc'
    have e1 := hc' 0 2
    have e2 := hc' 0 3
    have e3 := hc' 1 2
    have e4 := hc' 1 3
    have e5 := hc' 0 4
    have e6 := hc' 1 4
    have e7 := hc' 0 5
    have e8 := hc' 1 5
    have e9 := hc' 2 4
    have e10 := hc' 3 4
    have e11 := hc' 2 5
    have e12 := hc' 3 5
    simp [mul_apply, Fin.sum_univ_six] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    ext i j
    have hij := hs i j
    fin_cases i <;> fin_cases j <;>
      simp [torusElement_apply, planeRotation, Fin.sum_univ_three] at hij ⊢ <;> grind
  · rintro ⟨v, rfl⟩
    have h1 : ∀ a, (planeRotation a)ᵀ = -planeRotation a := by decide +kernel
    have h2 : ∀ A : Matrix (Fin 6) (Fin 6) ℤ, ((Int.castRingHom ℂ).mapMatrix A)ᵀ =
        (Int.castRingHom ℂ).mapMatrix Aᵀ := fun A => rfl
    refine ⟨?_, ?_⟩
    · simp only [torusElement_apply, transpose_sum, transpose_smul, h2, h1, map_neg, smul_neg,
        Finset.sum_neg_distrib]
    · have h3 : quadrupoleTriple 2 = torusElement ![2, 1, 0] := by
        rw [quadrupoleTriple_two]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [torusElement_apply, planeRotation, Fin.sum_univ_three]
      rw [h3, torusElement_commute]

/-- **A reducible principal triple.**  The representation of dimension five and the trivial one make
a principal triple of `SO(6)`. -/
theorem isPrincipalTriple_quadrupoleTriple :
    IsPrincipalTriple (specialOrthogonal (Fin 6)) quadrupoleTriple := by
  refine ⟨quadrupoleTriple_mem, quadrupoleTriple_relations, fun x hx =>
    finrank_quadrupoleTriple_le.trans (le_trans ?_ (finrank_le_of_commutative
      (fun g hg => mem_unitaryGroup_of_mem_specialOrthogonal hg) isClosed_specialOrthogonal
      (quadrupoleTriple_mem 2) (fun X hX Y hY => ?_) hx))⟩
  · have hinj : Function.Injective torusElement := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 := congrFun (congrFun hv 1) 0
      have h2 := congrFun (congrFun hv 3) 2
      have h3 := congrFun (congrFun hv 5) 4
      simp [torusElement_apply, planeRotation, Fin.sum_univ_three] at h1 h2 h3
      ext i
      fin_cases i <;> assumption
    have h := LinearMap.finrank_range_of_inj hinj
    rw [finrank_fin_fun] at h
    refine h.ge.trans (Submodule.finrank_mono ?_)
    rintro _ ⟨v, rfl⟩
    exact mem_centralizer_quadrupoleTriple_iff.2 ⟨v, rfl⟩
  · obtain ⟨v, rfl⟩ := mem_centralizer_quadrupoleTriple_iff.1 hX
    obtain ⟨w, rfl⟩ := mem_centralizer_quadrupoleTriple_iff.1 hY
    exact torusElement_commute v w

/-- The triple kills the last basis vector, so `ℂ ^ 6` is not irreducible. -/
theorem quadrupoleTriple_mulVec_single (a : Fin 3) :
    quadrupoleTriple a *ᵥ (Pi.single 5 1 : Fin 6 → ℂ) = 0 := by
  rw [mulVec_single_one]
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [quadrupoleTriple, quadrupoleRational, quadrupoleIrrational]

end FurtherTheory.PrincipalTriple

end
