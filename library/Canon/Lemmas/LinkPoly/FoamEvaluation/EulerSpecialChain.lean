/-
Homogeneous bases of the chains of a drawn diagram.
-/
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Mathlib.LinearAlgebra.StdBasis

/-!
# Homogeneous bases of the chains

If the state spaces of the resolutions of a diagram have homogeneous bases with degrees summing to
their MOY evaluations, so have the chains in each homological degree, with the shifts by powers of
`q`, and the alternating sum of these sums is the MOY invariant of the diagram.

* `GlFoam.HasHomogeneousBasis`: such a basis of one state space.
* `GlFoam.DrawnDiagram.exists_chain_homogeneousBasis`: the chains in one degree.
* `GlFoam.DrawnDiagram.finsum_chainRank`: the alternating sum.
-/

set_option maxSynthPendingDepth 3

namespace GlFoam

variable (N : ℕ)

/-- The value at `x₁ = … = x_N = 0` of a symmetric polynomial. -/
noncomputable def evalZero (k : Type) [CommRing k] : SymPoly N k →ₐ[k] k where
  toRingHom := (MvPolynomial.constantCoeff (R := k) (σ := Fin N)).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) k).val.toRingHom
  commutes' r := by simp

/-- The state space of the web has a basis of homogeneous classes in which the coordinates of a
homogeneous class vanish at zero away from its degree, with degrees summing to the MOY
evaluation. -/
def HasHomogeneousBasis (Γ : PlaneWeb) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) (SymPoly N ℚ) (StateSpace N ℚ Γ)) (deg : Fin n → ℤ),
    (∀ a, b a ∈ StateSpace.part N ℚ Γ (deg a)) ∧
      (∀ j, ∀ x ∈ StateSpace.part N ℚ Γ j, ∀ a, deg a ≠ j → evalZero N ℚ (b.repr x a) = 0) ∧
      Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (deg a)

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The graded rank of the chains in homological degree `i`: the shifted MOY evaluations. -/
noncomputable def chainRank (i : ℤ) : LaurentPolynomial ℤ :=
  ∑ r : {r : D.State // D.stateDegree r = i},
    LaurentPolynomial.T (D.stateShift N r.1) * (D.resolution r.1).moyEvaluation N

/-- A degree without resolutions has rank zero. -/
theorem chainRank_eq_zero {i : ℤ} (h : ∀ r, D.stateDegree r ≠ i) : D.chainRank N i = 0 := by
  have : IsEmpty {r : D.State // D.stateDegree r = i} := ⟨fun r => h r.1 r.2⟩
  rw [chainRank, Finset.univ_eq_empty, Finset.sum_empty]

/-- Only finitely many degrees have chains. -/
theorem finite_support_chainRank : (Function.support (D.chainRank N)).Finite :=
  (Set.finite_range D.stateDegree).subset fun i hi => by
    by_contra h
    exact hi (D.chainRank_eq_zero N fun r hr => h ⟨r, hr⟩)

/-- The alternating sum of the chain ranks is the MOY invariant. -/
theorem finsum_chainRank :
    ∑ᶠ i : ℤ, LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) * D.chainRank N i =
      D.colouredMOYInvariant N := by
  classical
  have hsub : Function.support
      (fun i : ℤ => LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) * D.chainRank N i) ⊆
      ↑(Finset.univ.image D.stateDegree) := fun i hi => by
    by_contra h
    refine hi ?_
    show LaurentPolynomial.C _ * _ = 0
    rw [D.chainRank_eq_zero N fun r hr => h (by simp [← hr]), mul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsub, colouredMOYInvariant,
    ← Finset.sum_fiberwise_of_maps_to (g := D.stateDegree)
      (fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ r))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chainRank, Finset.mul_sum, ← Finset.sum_subtype (s := Finset.univ.filter
    fun r => D.stateDegree r = i) (by simp)
    (fun r => LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) *
      (LaurentPolynomial.T (D.stateShift N r) * (D.resolution r).moyEvaluation N))]
  exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2, mul_assoc]

open Classical in
/-- The chains in one degree have a homogeneous basis of the shifted degrees. -/
theorem exists_chain_homogeneousBasis
    (hD : ∀ r : D.State, HasHomogeneousBasis N (D.resolution r)) (i : ℤ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (SymPoly N ℚ)
        (∀ r : {r : D.State // D.stateDegree r = i}, StateSpace N ℚ (D.resolution r.1)))
      (deg : Fin n → ℤ),
      (∀ a, b a ∈ Submodule.pi (R := ℚ) Set.univ fun r : {r : D.State // D.stateDegree r = i} =>
          StateSpace.part N ℚ (D.resolution r.1) (deg a - D.stateShift N r.1)) ∧
        (∀ j, ∀ x ∈ Submodule.pi (R := ℚ) Set.univ fun r : {r : D.State // D.stateDegree r = i} =>
            StateSpace.part N ℚ (D.resolution r.1) (j - D.stateShift N r.1),
          ∀ a, deg a ≠ j → evalZero N ℚ (b.repr x a) = 0) ∧
        D.chainRank N i = ∑ a, LaurentPolynomial.T (deg a) := by
  choose n b d hb hrepr hmoy using fun r : {r : D.State // D.stateDegree r = i} => hD r.1
  let e := Fintype.equivFin (Σ r : {r : D.State // D.stateDegree r = i}, Fin (n r))
  let B := (Pi.basis b).reindex e
  let deg := fun a => d (e.symm a).1 (e.symm a).2 + D.stateShift N (e.symm a).1.1
  refine ⟨_, B, deg, fun a r _ => ?_, fun j x hx a ha => ?_, ?_⟩
  · simp only [B, Module.Basis.reindex_apply, deg]
    rcases e.symm a with ⟨r₀, l⟩
    rw [Pi.basis_apply]
    by_cases h : r = r₀
    · subst h
      rw [Pi.single_eq_same, add_sub_cancel_right]
      exact hb r l
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · simp only [deg] at ha
    simp only [B, Module.Basis.repr_reindex_apply]
    revert ha
    rcases e.symm a with ⟨r₀, l⟩
    intro ha
    change d r₀ l + D.stateShift N r₀.1 ≠ j at ha
    rw [Pi.basis_repr]
    exact hrepr r₀ _ _ (hx r₀ (Set.mem_univ _)) l (by omega)
  · simp only [deg]
    rw [← e.sum_comp (fun a => LaurentPolynomial.T (d (e.symm a).1 (e.symm a).2 +
      D.stateShift N (e.symm a).1.1)), Fintype.sum_sigma, chainRank]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hmoy r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Equiv.symm_apply_apply, LaurentPolynomial.T_add, mul_comm]

end DrawnDiagram

end GlFoam
