/-
A basis of the space of the torus for one variable with q = t = -1.
-/
import Canon.FieldTheory.RationalFunctionValue
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Eigenvectors
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Mathlib.Analysis.Complex.Basic

/-!
# Two classes

In one variable the Macdonald polynomial of a partition `μ` is the power `X^(μ_1)`.  For
`q = t = -1` the classes of `1` and `X`, or of any even and any odd power, are a basis of the space
of the torus.

## Main results

* `FurtherTheory.TwoClasses.power_spec`: the polynomials.
* `FurtherTheory.TwoClasses.exists_basis_of_parity`, `FurtherTheory.TwoClasses.exists_basis`: the
  bases.
-/

noncomputable section

namespace FurtherTheory.TwoClasses

open DAHA.TypeA Finset

/-- The power of the variable of a partition. -/
def power (K : Type*) [Field K] (μ : YoungDiagram) : symmetricLaurent K 0 :=
  ⟨mon (partitionExponent 0 μ), mem_symmetricLaurent.2 fun i => i.elim0⟩

variable {K : Type*} [Field K]

/-- A triangular polynomial in one variable is a power. -/
theorem eq_power {μ : YoungDiagram} {P : Laurent K 0} (h1 : P.coeff (partitionExponent 0 μ) = 1)
    (ht : ∀ a, P.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ) : P = power K μ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  show _ = (AddMonoidAlgebra.single _ _ : Laurent K 0).coeff a
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with ha
  · rw [← ha, h1]
  · by_contra hne
    refine ha (funext fun j => ?_)
    have h := (ht a hne).2.2
    obtain rfl := Fin.fin_one_eq_zero j
    simpa [partialSum, partitionExponent] using h.symm

/-- The power is the specialised Macdonald polynomial and an eigenvector at its point. -/
theorem power_spec {M β : ℕ} [NeZero M] {r v : ℂˣ} (hβ : 0 < β) (hq : IsPrimitiveRoot (r ^ 2) M)
    (ht : v ^ 2 = (r ^ 2) ^ β) {μ : YoungDiagram} (hn : μ.colLen 0 ≤ 1) (hM : β ≤ M) :
    (∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
        (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 0),
        (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
          (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) ∧
          IsMacdonaldPolynomial (R ^ 2) V μ G ∧
          ∀ a, MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (G.coeff a)
            ((power ℂ μ : Laurent ℂ 0).coeff a)) ∧
      IsPointEigenvector (r ^ 2) v (partitionPoint 0 M β μ) (power ℂ μ : Laurent ℂ 0) := by
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  obtain ⟨G, Q, -, -, hG, -, -, -, hs, h1, htri, hval, hY⟩ :=
    exists_specialised_macdonald (n := 0) (independentParameters_variables
      (r := Units.mk0 _ (hne 0)) (v := Units.mk0 _ (hne 1)) rfl rfl) hβ hq ht μ hn (by omega)
  obtain rfl := eq_power h1 htri
  obtain rfl := eq_power hG.monic hG.triangular
  refine ⟨⟨_, _, _, rfl, rfl, hG, fun a => ?_⟩, hs, hval,
    fun b hb => by rw [hY b hb, evalPoint_partitionPoint hq.pow_eq_one ht]⟩
  show MvPolynomial.IsRationalValue _ ((AddMonoidAlgebra.single _ _ : Laurent _ 0).coeff a)
    ((AddMonoidAlgebra.single _ _ : Laurent ℂ 0).coeff a)
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The imaginary unit. -/
def rootI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- Its square has order two. -/
theorem isPrimitiveRoot_rootI_sq : IsPrimitiveRoot (rootI ^ 2) 2 := by
  have h : (rootI ^ 2 : ℂˣ) = -1 := Units.ext (by simp [rootI])
  rw [h]
  exact IsPrimitiveRoot.coe_units_iff.1
    (by simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num))

/-- The partition with one row of a given length. -/
def row (i : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [i] (List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _))

/-- Its length. -/
theorem row_rowLen (i : ℕ) : (row i).rowLen 0 = i :=
  YoungDiagram.rowLen_ofRowLens (hw := _) ⟨0, by simp⟩

/-- The partitions `∅` and `(1)`. -/
def label : Fin 2 ↪ YoungDiagram :=
  ⟨fun i => row i, fun i j h => Fin.ext (by
    simpa only [row_rowLen] using congrArg (YoungDiagram.rowLen · 0) h)⟩

/-- Their parts. -/
theorem label_spec (i : Fin 2) : (label i).colLen 0 ≤ 1 ∧ (label i).rowLen 0 = i := by
  refine ⟨?_, row_rowLen i⟩
  by_contra h
  have hm : (1, 0) ∈ row i := YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h)
  exact absurd (YoungDiagram.mem_ofRowLens.1 hm).1 (by simp)

/-- They have at most one part. -/
theorem colLen_of_mem {μ : YoungDiagram} (h : μ ∈ univ.map label) : μ.colLen 0 ≤ 1 := by
  obtain ⟨i, -, rfl⟩ := mem_map.1 h
  exact (label_spec i).1

/-- They are the partitions with at most one part that is less than two. -/
theorem mem_label_iff (μ : YoungDiagram) : μ ∈ univ.map label ↔
    μ.colLen 0 ≤ 0 + 1 ∧ μ.rowLen 0 ≤ μ.rowLen 0 + 1 ∧ μ.rowLen 0 < 1 + 1 := by
  refine ⟨fun hμ => ?_, fun ⟨h1, _, hμ⟩ => mem_map.2
    ⟨⟨μ.rowLen 0, hμ⟩, mem_univ _, YoungDiagram.ext_rowLen fun j => ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hμ
    rw [(label_spec i).2]
    exact ⟨(label_spec i).1, Nat.le_succ _, i.2⟩
  · match j with
    | 0 => exact (label_spec _).2
    | j + 1 =>
      exact (YoungDiagram.rowLen_eq_zero_of_colLen_zero_le
          ((label_spec _).1.trans (by omega))).trans
        (YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (h1.trans (by omega))).symm

/-- The first of them is empty. -/
theorem label_zero : label 0 = ⊥ :=
  SetLike.ext fun x => ⟨fun hx => by
    have h0 := (label_spec 0).2
    have h1 := (label 0).rowLen_anti 0 x.1 (Nat.zero_le _)
    have h2 := YoungDiagram.mem_iff_lt_rowLen.1 (show (x.1, x.2) ∈ label 0 from hx)
    simp at h0
    omega, fun hx => absurd hx (YoungDiagram.notMem_bot x)⟩

/-- **The classes of an even and an odd power of `X` are a basis of the space of the torus.** -/
theorem exists_basis_of_parity {B : Finset YoungDiagram} (h1 : ∀ μ ∈ B, μ.colLen 0 ≤ 1)
    (hB : Function.Bijective fun μ : B => ((μ : YoungDiagram).rowLen 0 : ZMod 2)) :
    ∃ b : Module.Basis B ℂ (TorusSpace 0 rootI rootI),
      ∀ μ, b μ = Submodule.Quotient.mk (power ℂ μ) := by
  have hq := isPrimitiveRoot_rootI_sq
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  choose! P hP using fun (p : Fin 1 → ZMod 2) (hp : IsAdmissiblePoint 1 p) =>
    exists_isPointEigenvector (n := 0)
      (independentParameters_variables (r := Units.mk0 _ (hne 0)) (v := Units.mk0 _ (hne 1)) rfl
        rfl) one_pos hq (pow_one (rootI ^ 2)).symm (by norm_num) hp
  have hadm : ∀ p : Fin 1 → ZMod 2, IsAdmissiblePoint 1 p := fun p a b hab =>
    absurd hab (by omega)
  have hset : ∀ μ : B, univ.image (partitionPoint 0 2 1 (μ : YoungDiagram)) =
      {((μ : YoungDiagram).rowLen 0 : ZMod 2)} := fun μ => by
    ext x
    simp [partitionPoint]
  refine exists_torus_basis (n := 0) one_pos (by norm_num) hq (pow_one (rootI ^ 2)).symm hP
    (fun μ => hadm (partitionPoint 0 2 1 (μ : YoungDiagram)))
    (fun μ => (power_spec one_pos hq (pow_one (rootI ^ 2)).symm (h1 μ μ.2) one_le_two).2)
    ⟨fun μ ν h => hB.1 (singleton_injective
      ((hset μ).symm.trans ((congrArg Subtype.val h).trans (hset ν)))), fun T => ?_⟩
  obtain ⟨p, -, hp⟩ := mem_image.1 T.2
  obtain ⟨μ, hμ⟩ := hB.2 (p 0)
  refine ⟨μ, Subtype.ext ((hset μ).trans ?_)⟩
  rw [← hp]
  ext x
  simp [← hμ]

/-- The classes of `1` and `X` are a basis of the space of the torus. -/
theorem exists_basis :
    ∃ b : Module.Basis (univ.map label : Finset YoungDiagram) ℂ (TorusSpace 0 rootI rootI),
      ∀ μ, b μ = Submodule.Quotient.mk (power ℂ μ) := by
  refine exists_basis_of_parity (fun μ => colLen_of_mem) ⟨fun μ ν h => ?_, fun x => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_map.1 μ.2
    obtain ⟨j, -, hj⟩ := mem_map.1 ν.2
    have hinj : ∀ a b : Fin 2, ((a : ℕ) : ZMod 2) = ((b : ℕ) : ZMod 2) → a = b := by decide
    refine Subtype.ext (hi.symm.trans (Eq.trans ?_ hj))
    rw [hinj i j (by simpa [← hi, ← hj, label_spec] using h)]
  · obtain ⟨j, hj⟩ : ∃ j : Fin 2, ((j : ℕ) : ZMod 2) = x := by revert x; decide
    exact ⟨⟨label j, mem_map_of_mem _ (mem_univ j)⟩, by simp [label_spec, hj]⟩

/-- The power of the empty partition. -/
theorem power_bot : power K ⊥ = 1 := by
  have h : (⊥ : YoungDiagram).rowLen 0 = 0 := by rw [← label_zero]; exact (label_spec 0).2
  exact Subtype.ext (congrArg mon (funext fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    simp [partitionExponent, h]))

/-- The values at `t^(-ρ)` are `1`. -/
theorem evalRho_power (v : Kˣ) (μ : YoungDiagram) : evalRho v (power K μ : Laurent K 0) = 1 := by
  simp [power, mon, rhoScalar]

end FurtherTheory.TwoClasses

end
