import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Mathlib.Algebra.DualNumber
import Mathlib.GroupTheory.PresentedGroup

/-!
# The universal representation and the tautological representation

`Canon.CharacterVariety.universalRepresentation G` has its values over the universal representation
algebra of `G`, which may have nilpotent elements, and `CharacterVariety.tautologicalRep 2 G` over
the ring of functions on the representations of `G` in `SL₂(ℂ)` that the matrix entries generate.
The second is the first followed by the surjection that sends an element of the algebra to the
function that it defines.  For a finitely generated group the two therefore agree exactly when the
universal representation algebra is reduced.  It is not reduced for the integral Heisenberg group.

## Main results

In the namespace `Published3.Links.TautologicalRep`:

* `exists_surjective_map_universalRepresentation`: the tautological representation is the image of
  the universal one under a surjection whose kernel consists of the elements that vanish at every
  representation in `SL₂(ℂ)`.
* `exists_equiv_universalRepresentation_iff`: for a finitely generated group the two agree up to an
  isomorphism exactly when the universal representation algebra is reduced.
* `not_isReduced_representationRing_heisenberg`: it is not reduced for the Heisenberg group.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Published3.Links.TautologicalRep

open CharacterVariety

variable (G : Type*) [Group G]

/-- The homomorphism from the universal representation algebra to the functions on the
representations in `SL₂(ℂ)` that sends an element to the function that it defines. -/
def toFunctions : Canon.CharacterVariety.representationRing G →ₐ[ℂ] coordinateRingSL 2 G :=
  Canon.CharacterVariety.evalRepresentation (tautologicalRep 2 G)

/-- The tautological representation is the universal representation followed by the homomorphism
to the functions on the representations. -/
theorem map_toFunctions_universalRepresentation :
    (SpecialLinearGroup.map (toFunctions G).toRingHom).comp
      (Canon.CharacterVariety.universalRepresentation G) = tautologicalRep 2 G :=
  MonoidHom.ext (Canon.CharacterVariety.map_evalRepresentation (tautologicalRep 2 G))

variable {G}

/-- The function that an element of the universal representation algebra defines has at each
representation the value of the element there. -/
theorem toFunctions_apply (x : Canon.CharacterVariety.representationRing G)
    (ρ : G →* SL(2, ℂ)) :
    (toFunctions G x : (G →* SL(2, ℂ)) → ℂ) ρ =
      Canon.CharacterVariety.evalRepresentation ρ x := by
  let ev : coordinateRingSL 2 G →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ : G →* SL(2, ℂ) => ℂ) ρ).comp (coordinateRingSL 2 G).val
  have h : ev.comp (toFunctions G) = Canon.CharacterVariety.evalRepresentation ρ :=
    Canon.CharacterVariety.representationRing_algHom_ext fun g i j => by
      rw [Canon.CharacterVariety.evalRepresentation_universalMatrix, AlgHom.comp_apply, toFunctions,
        Canon.CharacterVariety.evalRepresentation_universalMatrix]
      rfl
  exact DFunLike.congr_fun h x

/-- The values of corresponding elements of the two universal representation algebras at a
representation are equal. -/
theorem evalRepresentation_repRingEquiv (ρ : G →* SL(2, ℂ)) (x : RepRing ℂ G) :
    Canon.CharacterVariety.evalRepresentation ρ (repRingEquiv G x) = evalRep G x ρ := by
  have h : (Canon.CharacterVariety.evalRepresentation ρ).comp (repRingEquiv G).toAlgHom =
      RepRing.liftHom ρ := by
    refine RepRing.algHom_ext_univMatrix ℂ G fun g => ?_
    rw [RepRing.map_liftHom_univMatrix]
    ext i j
    change Canon.CharacterVariety.evalRepresentation ρ
      ((RepRing.univMatrix ℂ G g).map (repRingEquiv G) i j) = _
    rw [map_repRingEquiv_univMatrix, Canon.CharacterVariety.evalRepresentation_universalMatrix]
  exact DFunLike.congr_fun h x

/-- Corresponding elements of the two universal representation algebras define the same function on
the representations. -/
theorem toFunctions_repRingEquiv (x : RepRing ℂ G) :
    (toFunctions G (repRingEquiv G x) : (G →* SL(2, ℂ)) → ℂ) = evalRep G x :=
  funext fun ρ => (toFunctions_apply _ ρ).trans (evalRepresentation_repRingEquiv ρ x)

/-- Every function on the representations that the matrix entries generate comes from the universal
representation algebra. -/
theorem toFunctions_surjective : Function.Surjective (toFunctions G) := by
  rintro ⟨f, hf⟩
  obtain ⟨x, rfl⟩ : f ∈ (evalRep G).range := by rw [range_evalRep]; exact hf
  exact ⟨repRingEquiv G x, Subtype.ext (toFunctions_repRingEquiv x)⟩

variable (G) in
/-- The tautological representation of a group is the image of its universal representation under a
surjective homomorphism of algebras, whose kernel consists of the elements that vanish at every
representation in `SL₂(ℂ)`. -/
theorem exists_surjective_map_universalRepresentation :
    ∃ π : Canon.CharacterVariety.representationRing G →ₐ[ℂ] coordinateRingSL 2 G,
      Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∀ ρ : G →* SL(2, ℂ), Canon.CharacterVariety.evalRepresentation ρ x = 0) ∧
      (SpecialLinearGroup.map π.toRingHom).comp
        (Canon.CharacterVariety.universalRepresentation G) = tautologicalRep 2 G := by
  refine ⟨toFunctions G, toFunctions_surjective, fun x => ?_,
    map_toFunctions_universalRepresentation G⟩
  rw [← ZeroMemClass.coe_eq_zero, funext_iff]
  simp only [toFunctions_apply, Pi.zero_apply]

/-- For a finitely generated group the elements of the universal representation algebra that define
the function zero are the nilpotent ones. -/
theorem toFunctions_eq_zero_iff [Group.FG G] (x : Canon.CharacterVariety.representationRing G) :
    toFunctions G x = 0 ↔ IsNilpotent x := by
  obtain ⟨y, rfl⟩ := (repRingEquiv G).surjective x
  rw [IsNilpotent.map_iff (repRingEquiv G).injective, ← evalRep_eq_zero_iff,
    ← toFunctions_repRingEquiv, ZeroMemClass.coe_eq_zero]

/-- For a finitely generated group there is an isomorphism of algebras that carries the universal
representation to the tautological one exactly when the universal representation algebra is
reduced. -/
theorem exists_equiv_universalRepresentation_iff [Group.FG G] :
    (∃ e : Canon.CharacterVariety.representationRing G ≃ₐ[ℂ] coordinateRingSL 2 G,
      (SpecialLinearGroup.map e.toAlgHom.toRingHom).comp
        (Canon.CharacterVariety.universalRepresentation G) = tautologicalRep 2 G) ↔
      IsReduced (Canon.CharacterVariety.representationRing G) := by
  have : IsReduced (coordinateRingSL 2 G) :=
    isReduced_of_injective (coordinateRingSL 2 G).val Subtype.val_injective
  refine ⟨fun ⟨e, _⟩ => isReduced_of_injective e e.injective, fun _ => ?_⟩
  have h : Function.Injective (toFunctions G) :=
    (injective_iff_map_eq_zero _).2 fun x hx => ((toFunctions_eq_zero_iff x).1 hx).eq_zero
  exact ⟨AlgEquiv.ofBijective (toFunctions G) ⟨h, toFunctions_surjective⟩,
    map_toFunctions_universalRepresentation G⟩

/-! ### A group for which the two do not agree -/

/-- If the commutator of two matrices of `SL₂` commutes with both, it is diagonal. -/
theorem commutator_apply_zero_one {k : Type*} [Field k] {A B : SL(2, k)} (hA : Commute ⁅A, B⁆ A)
    (hB : Commute ⁅A, B⁆ B) : (⁅A, B⁆ : SL(2, k)).1 0 1 = 0 := by
  by_contra h
  have key : ∀ X : SL(2, k), Commute ⁅A, B⁆ X →
      ⁅A, B⁆.1 0 1 * X.1 1 0 = ⁅A, B⁆.1 1 0 * X.1 0 1 ∧
      ⁅A, B⁆.1 0 1 * (X.1 1 1 - X.1 0 0) = (⁅A, B⁆.1 1 1 - ⁅A, B⁆.1 0 0) * X.1 0 1 := by
    intro X hX
    have h1 := congrArg Subtype.val hX.eq
    have h00 := congrFun (congrFun h1 0) 0
    have h01 := congrFun (congrFun h1 0) 1
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    exact ⟨by linear_combination h00, by linear_combination h01⟩
  obtain ⟨a1, a2⟩ := key A hA
  obtain ⟨b1, b2⟩ := key B hB
  have e1 : A.1 0 1 * B.1 1 0 = B.1 0 1 * A.1 1 0 :=
    mul_left_cancel₀ h (by linear_combination A.1 0 1 * b1 - B.1 0 1 * a1)
  have e2 : A.1 0 1 * (B.1 1 1 - B.1 0 0) = B.1 0 1 * (A.1 1 1 - A.1 0 0) :=
    mul_left_cancel₀ h (by linear_combination A.1 0 1 * b2 - B.1 0 1 * a2)
  have e3 : A.1 1 0 * (B.1 1 1 - B.1 0 0) = B.1 1 0 * (A.1 1 1 - A.1 0 0) :=
    mul_left_cancel₀ h (by
      linear_combination (B.1 1 1 - B.1 0 0) * a1 - (A.1 1 1 - A.1 0 0) * b1 + ⁅A, B⁆.1 1 0 * e2)
  have hAB : A * B = B * A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one]
    · linear_combination e1
    · linear_combination e2
    · linear_combination -e3
    · linear_combination -e1
  exact h (by rw [(commutatorElement_eq_one_iff_mul_comm).2 hAB]; rfl)

/-- The relators of the integral Heisenberg group: the commutator of the two generators commutes
with both. -/
def heisenbergRelators : Set (FreeGroup Bool) :=
  {⁅⁅FreeGroup.of true, FreeGroup.of false⁆, FreeGroup.of true⁆,
    ⁅⁅FreeGroup.of true, FreeGroup.of false⁆, FreeGroup.of false⁆}

/-- Over a ring with an element `e` of square zero the integral Heisenberg group has a
representation in which the commutator of the generators has the entry `2 * e` off the diagonal. -/
theorem exists_heisenberg_representation {R : Type*} [CommRing R] {e : R} (he : e * e = 0) :
    ∃ ρ : PresentedGroup heisenbergRelators →* SL(2, R),
      (⁅ρ (.of true), ρ (.of false)⁆ : SL(2, R)).1 0 1 = 2 * e := by
  let A : SL(2, R) := ⟨!![1 + e, 0; 0, 1 - e], by
    rw [Matrix.det_fin_two_of]; linear_combination -he⟩
  let B : SL(2, R) := ⟨!![1, 1; 0, 1], by simp⟩
  let C : SL(2, R) := ⟨!![1, 2 * e; 0, 1], by simp⟩
  have hC : ⁅A, B⁆ = C := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Subtype.ext ?_
    change !![1 + e, 0; 0, 1 - e] * !![1, 1; 0, 1] =
      !![1, 2 * e; 0, 1] * !![1, 1; 0, 1] * !![1 + e, 0; 0, 1 - e]
    simp only [Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · ring
    · linear_combination 2 * he
    · ring
    · ring
  have hA : ⁅C, A⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    refine Subtype.ext ?_
    change !![1, 2 * e; 0, 1] * !![1 + e, 0; 0, 1 - e] =
      !![1 + e, 0; 0, 1 - e] * !![1, 2 * e; 0, 1]
    simp only [Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_]
    · ring
    · linear_combination -4 * he
    · ring
    · ring
  have hB : ⁅C, B⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    refine Subtype.ext ?_
    change !![1, 2 * e; 0, 1] * !![1, 1; 0, 1] = !![1, 1; 0, 1] * !![1, 2 * e; 0, 1]
    simp only [Matrix.mul_fin_two]
    congrm !![?_, ?_; ?_, ?_] <;> ring
  refine ⟨PresentedGroup.toGroup (f := fun b => cond b A B) ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · simp [hC, hA]
    · simp [hC, hB]
  · rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
    change (⁅A, B⁆ : SL(2, R)).1 0 1 = 2 * e
    rw [hC]
    rfl

/-- The universal representation algebra of the integral Heisenberg group is not reduced, so its
universal representation and its tautological representation do not agree. -/
theorem not_isReduced_representationRing_heisenberg :
    ¬ IsReduced (Canon.CharacterVariety.representationRing
      (PresentedGroup heisenbergRelators)) := by
  intro hred
  have : Group.FG (PresentedGroup heisenbergRelators) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  let a : PresentedGroup heisenbergRelators := .of true
  let b : PresentedGroup heisenbergRelators := .of false
  have ha : ⁅⁅a, b⁆, a⁆ = 1 := PresentedGroup.one_of_mem (Or.inl rfl)
  have hb : ⁅⁅a, b⁆, b⁆ = 1 := PresentedGroup.one_of_mem (Or.inr rfl)
  let x := Canon.CharacterVariety.universalMatrix _ ⁅a, b⁆ 0 1
  have hx : toFunctions _ x = 0 := Subtype.ext (funext fun ρ => by
    rw [toFunctions_apply, Canon.CharacterVariety.evalRepresentation_universalMatrix,
      map_commutatorElement]
    refine commutator_apply_zero_one ?_ ?_
    · rw [← map_commutatorElement]
      exact ((commutatorElement_eq_one_iff_commute).1 ha).map ρ
    · rw [← map_commutatorElement]
      exact ((commutatorElement_eq_one_iff_commute).1 hb).map ρ)
  obtain ⟨ρ, hρ⟩ := exists_heisenberg_representation (DualNumber.eps_mul_eps (R := ℂ))
  have h0 : x = 0 := ((toFunctions_eq_zero_iff x).1 hx).eq_zero
  have h1 := Canon.CharacterVariety.evalRepresentation_universalMatrix ρ ⁅a, b⁆ 0 1
  rw [map_commutatorElement, hρ] at h1
  have h2 : (2 * DualNumber.eps : DualNumber ℂ) = 0 := by
    rw [← h1, show Canon.CharacterVariety.universalMatrix _ ⁅a, b⁆ 0 1 = 0 from h0, map_zero]
  rw [two_mul] at h2
  simpa using congrArg TrivSqZeroExt.snd h2

end Published3.Links.TautologicalRep
