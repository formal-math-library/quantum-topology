import Canon.Lemmas.GarsideBaxter.Baxter.HighestVector
import Canon.Lemmas.QuantumAffine.Fundamental
import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules

/-!
# The two-dimensional simple module of quantum affine `sl₂`

For a Cartan datum on one node the evaluation module at `a` is simple, of type 1, its highest
vector has the monomial `Y_{a/v}` and its q-character is `Y_{a/v} + Y_{a v}⁻¹`, `v = q ^ d`.
Every simple module with a vector killed by `x^+_0` on which `φ^+` is the series
`v (1 - a v⁻² z) / (1 - a z)` is isomorphic to it.

## Main statements

* `GarsideBaxter.Baxter.qCharacter_evalModule`
* `GarsideBaxter.Baxter.isSimpleModule_evalModule`
* `GarsideBaxter.Baxter.qCharacter_eq_of_highest_eval`
-/

open Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Baxter

/-- Inverting `r` inverts the series of a variable. -/
theorem variableSeries_inv {K : Type*} [Field K] (r b : Kˣ) :
    variableSeries r⁻¹ b = (variableSeries r b)⁻¹ := by
  simp only [variableSeries, constUnit_inv, inv_inv, mul_inv]
  ac_rfl

variable {C : CartanDatum (Fin 1)} {q : ℂˣ}

/-- The number `v - v⁻¹` of the only node is not zero. -/
theorem sub_inv_ne_zero (hq : ¬ IsOfFinOrder q) :
    (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val]
  exact qPow_sub_inv_ne_zero hq 0

/-- The evaluation module at `a` as a finite-dimensional module of type 1. -/
noncomputable def evalModule (C : CartanDatum (Fin 1)) {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
    (a : ℂˣ) : TypeOneModule C q :=
  haveI : Module.Finite ℂ (RepModule (evalEnd C q a (sub_inv_ne_zero hq))) :=
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))
  { carrier := RepModule (evalEnd C q a (sub_inv_ne_zero hq))
    typeOne := QuantumAffineExampleModules.eval_isTypeOne C q a (sub_inv_ne_zero hq) }

/-- The identification of the evaluation module with `ℂ²`. -/
noncomputable def evalCoord (C : CartanDatum (Fin 1)) {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] evalModule C hq a :=
  RepModule.of _

/-- An element acts on the evaluation module by its matrix. -/
theorem smul_evalCoord (hq : ¬ IsOfFinOrder q) (a : ℂˣ) (z : QuantumAffine C q) (w : Fin 2 → ℂ) :
    z • evalCoord C hq a w = evalCoord C hq a ((evalRep C q a (sub_inv_ne_zero hq) z).mulVec w) :=
  rfl

/-- The monomials of the two coordinate vectors. -/
noncomputable def evalMonomials (C : CartanDatum (Fin 1)) (q a : ℂˣ) :
    Fin 2 → (Fin 1 × ℂˣ →₀ ℤ) :=
  ![Finsupp.single (0, a * (qPow C q 0)⁻¹) 1, Finsupp.single (0, a * qPow C q 0) (-1)]

/-- The coordinate vectors are eigenvectors of the Cartan modes with those monomials. -/
theorem cartan_evalCoord (hq : ¬ IsOfFinOrder q) (a : ℂˣ) (j : Fin 2) (y : CartanIndex (Fin 1)) :
    (loopAction C q _ (evalModule C hq a).typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y
        (evalCoord C hq a (Pi.single j 1)) =
      monomialEigen C.d q (evalMonomials C q a j) y • evalCoord C hq a (Pi.single j 1) := by
  suffices h : ∀ (s : ℤˣ) (n : ℕ), phi C q s 0 ((s : ℤ) * n) •
      evalCoord C hq a (Pi.single j 1) = lWeightEigenvalue C q (evalMonomials C q a j) s 0 n •
        evalCoord C hq a (Pi.single j 1) by
    rcases y with ⟨i, n⟩ | ⟨i, n⟩ <;> obtain rfl := Fin.eq_zero i
    · simpa [lWeightEigenvalue, monomialEigen, loopAction, phiMode, qPow] using! h 1 n
    · simpa [lWeightEigenvalue, monomialEigen, loopAction, phiMode, qPow] using! h (-1) n
  intro s n
  rw [smul_evalCoord, evalRep, phi, QuantumGroup.QuantumAffine.lift_mk,
    eval_freePhi a,
    if_neg (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp), ← map_smul]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos (by simp)]
    rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases j <;> funext l <;> fin_cases l <;>
      simp [lWeightEigenvalue, evalMonomials, monomialSeriesInfty, invertPoints,
        -Finsupp.single_neg, Finsupp.mapDomain_single, monomialSeries_single, ← variableSeries_inv,
        coeff_variableSeries, evalGen,
        Matrix.mulVec_diagonal]
  · rw [if_neg (mul_ne_zero s.ne_zero (by simpa using hn))]
    rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases j <;> funext l <;> fin_cases l <;>
      simp [lWeightEigenvalue, evalMonomials, monomialSeriesInfty, invertPoints,
        -Finsupp.single_neg, Finsupp.mapDomain_single, monomialSeries_single, ← variableSeries_inv,
        coeff_variableSeries, hn] <;> ring

/-- The q-character of the evaluation module is `Y_{a/v} + Y_{a v}⁻¹`. -/
theorem qCharacter_evalModule (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    qCharacter C q (evalModule C hq a) =
      AddMonoidAlgebra.single (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single (0, a * qPow C q 0) (-1)) 1 := by
  rw [qCharacter_eq_sum_of_basis (evalModule C hq a).typeOne hq
    ((Pi.basisFun ℂ (Fin 2)).map (evalCoord C hq a)) (evalMonomials C q a) fun j y => by
      simpa using cartan_evalCoord hq a j y, Fin.sum_univ_two]
  rfl

/-- The raising modes kill the first coordinate vector. -/
theorem x_smul_evalCoord_zero (hq : ¬ IsOfFinOrder q) (a : ℂˣ) (i : Fin 1) (n : ℤ) :
    x C q 1 i n • evalCoord C hq a (Pi.single 0 1) = 0 := by
  rw [smul_evalCoord, ← map_zero (evalCoord C hq a)]
  congr 1
  funext l
  fin_cases l <;> simp [evalRep, x, freeX, evalGen]

/-- The evaluation module is simple. -/
theorem isSimpleModule_evalModule (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    IsSimpleModule (QuantumAffine C q) (evalModule C hq a) := by
  set ι := evalCoord C hq a
  have : Nontrivial (evalModule C hq a) := ι.toEquiv.symm.nontrivial
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun u hu v => ?_⟩
  obtain ⟨w, rfl⟩ := ι.surjective u
  obtain ⟨z, rfl⟩ := ι.surjective v
  set W := LinearMap.range (LinearMap.toSpanSingleton (QuantumAffine C q) _ (ι w))
  have hW : ι w ∈ W := ⟨1, one_smul _ _⟩
  have hx : ∀ s, x C q s 0 0 • ι w =
      ι (if s = 1 then ![w 1, 0] else ![0, w 0]) := by
    intro s
    rw [smul_evalCoord]
    congr 1
    rcases Int.units_eq_one_or s with rfl | rfl <;> funext l <;> fin_cases l <;>
      simp [evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsmul : ∀ (c : ℂ) (p : evalModule C hq a), p ∈ W → c • p ∈ W := fun c p hp => by
    rw [← algebraMap_smul (QuantumAffine C q) c p]
    exact W.smul_mem _ hp
  have hbasis : ι ![1, 0] ∈ W ∧ ι ![0, 1] ∈ W := by
    have h1 : ι ![w 1, 0] ∈ W := by simpa using hx 1 ▸ W.smul_mem (x C q 1 0 0) hW
    have h2 : ι ![0, w 0] ∈ W := by simpa using hx (-1) ▸ W.smul_mem (x C q (-1) 0 0) hW
    rcases eq_or_ne (w 1) 0 with hw1 | hw1
    · have hw0 : w 0 ≠ 0 := fun h0 => hu (by
        rw [show w = 0 by funext l; fin_cases l <;> assumption, map_zero])
      constructor
      · have := hsmul (w 0)⁻¹ _ hW
        rw [← map_smul] at this
        convert this using 2
        funext l; fin_cases l <;> simp [hw0, hw1]
      · have := hsmul (w 0)⁻¹ _ h2
        rw [← map_smul] at this
        simpa [hw0] using this
    · have he : ι ![1, 0] ∈ W := by
        have := hsmul (w 1)⁻¹ _ h1
        rw [← map_smul] at this
        simpa [hw1] using this
      refine ⟨he, ?_⟩
      have := hsmul (w 1)⁻¹ _ (W.sub_mem hW (hsmul (w 0) _ he))
      rw [← map_smul, ← map_sub, ← map_smul] at this
      convert this using 2
      funext l; fin_cases l <;> simp [Matrix.vecHead, Matrix.vecTail, hw1]
  have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by funext l; fin_cases l <;> simp
  rw [hz, map_add, map_smul, map_smul]
  exact W.add_mem (hsmul _ _ hbasis.1) (hsmul _ _ hbasis.2)

/-- A simple module with a nonzero vector killed by `x^+_0` on which the `φ^+` act as on the
highest vector of the evaluation module at `a` is isomorphic to that module. -/
theorem nonempty_equiv_evalModule (hq : ¬ IsOfFinOrder q) (a : ℂˣ) (S : TypeOneModule C q)
    [IsSimpleModule (QuantumAffine C q) S] {v : S} (hv : v ≠ 0) (hx : x C q 1 0 0 • v = 0)
    (hphi : ∀ n : ℕ, phi C q 1 0 n • v =
      PowerSeries.coeff n (variableSeries (qPow C q 0) (a * (qPow C q 0)⁻¹) : PowerSeries ℂ) • v) :
    Nonempty (S ≃ₗ[QuantumAffine C q] evalModule C hq a) := by
  set Ψ : Fin 1 → PowerSeries ℂ :=
    fun _ => (variableSeries (qPow C q 0) (a * (qPow C q 0)⁻¹) : PowerSeries ℂ)
  obtain ⟨m, u, -, hu, hup, hucartan, hser⟩ := exists_monomial_of_plus (Ψ := Ψ) S.typeOne hq hv
    (fun i => Fin.eq_zero i ▸ hx) fun i n => by
      obtain rfl := Fin.eq_zero i
      simpa [phiMode, Ψ] using hphi n
  obtain rfl : m = evalMonomials C q a 0 := by
    refine monomialSeries_injective (r := qPow C q) (fun i h => hq (h.of_pow (C.d_pos i).ne'))
      fun i => Additive.toMul.injective (Units.ext ?_)
    rw [← hser i]
    obtain rfl := Fin.eq_zero i
    simp [Ψ, evalMonomials, monomialSeries_single]
  have := isSimpleModule_evalModule (C := C) hq a
  exact nonempty_equiv_of_highest (fun i j h => absurd (Subsingleton.elim j i) h) hq S
    (evalModule C hq a) hu (by simp) hucartan (fun y => cartan_evalCoord hq a 0 y) hup
    (x_smul_evalCoord_zero hq a)

/-- A simple module with a nonzero vector killed by `x^+_0` on which `φ^+` is the series
`v (1 - a v⁻² z) / (1 - a z)` has the q-character `Y_{a/v} + Y_{a v}⁻¹`. -/
theorem qCharacter_eq_of_highest_eval (hq : ¬ IsOfFinOrder q) (a : ℂˣ) (S : TypeOneModule C q)
    [IsSimpleModule (QuantumAffine C q) S] {v : S} (hv : v ≠ 0) (hx : x C q 1 0 0 • v = 0)
    (hphi : ∀ n : ℕ, phi C q 1 0 n • v =
      PowerSeries.coeff n (variableSeries (qPow C q 0) (a * (qPow C q 0)⁻¹) : PowerSeries ℂ) • v) :
    qCharacter C q S =
      AddMonoidAlgebra.single (Finsupp.single (0, a * (qPow C q 0)⁻¹) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single (0, a * qPow C q 0) (-1)) 1 := by
  obtain ⟨e⟩ := nonempty_equiv_evalModule hq a S hv hx hphi
  rw [qCharacter_congr hq e, qCharacter_evalModule]

end GarsideBaxter.Baxter
