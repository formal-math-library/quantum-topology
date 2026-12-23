/-
The representation of a surface group given by a tuple, in its two versions.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.UniversalTuple
import Canon.Published3.CharacterVariety.SurfaceRepresentation

/-!
# Representations of a surface group given by tuples

Officially a tuple `(A₁, B₁, …, A_g, B_g)` with `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = 1` is a representation
of the surface group of genus `g` (`Published3.surfaceRepresentationEquiv`).  Some proofs use other
generators, the loops `x i` and the arcs `s i` of a doubled disc with `g` holes, and the
representation `representationOfTuple` of a tuple of their values.  It is the official
representation of the tuple of standard generators `A i = V i * s i * (V i)⁻¹` and
`B i = V i * x i * (V i)⁻¹` with `V i = x 0 * ⋯ * x (i - 1)`, and every official tuple arises in
this way from exactly one tuple of loops and arcs.

## Main results

* `surfaceGroupEquiv`: the two presentations of the surface group.
* `representationOfTuple_surfaceGroupEquiv`: the two representations agree.
* `exists_standardPairs_eq`, `eq_of_standardPairs_eq`: the two kinds of tuples correspond.
-/

open scoped commutatorElement
open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity

namespace Published3.Links.SurfaceTuples

variable {g : ℕ} {G : Type*} [Group G]

/-- The names of the standard generators: `A i` is `(i, 0)` and `B i` is `(i, 1)`. -/
def generatorEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, b⟩; fin_cases b <;> rfl

/-- The relator of the official presentation is the relator of the other one. -/
theorem freeGroupCongr_relator (g : ℕ) :
    FreeGroup.freeGroupCongr (generatorEquiv g) (SurfaceGroup.relator g) = orientableWord g := by
  rw [SurfaceGroup.relator, orientableWord, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_commutatorElement]
  rfl

/-- The isomorphism of the official surface group with the group of the other presentation. -/
noncomputable def surfaceGroupEquiv (g : ℕ) :
    SurfaceGroup g ≃* PresentedGroup {orientableWord g} :=
  (PresentedGroup.equivPresentedGroup _ (generatorEquiv g)).trans
    (QuotientGroup.quotientMulEquivOfEq (by
      rw [Set.image_singleton, freeGroupCongr_relator]))

/-- The values of the standard generators `(A i, B i)` at a tuple of loops and arcs. -/
def standardPairs (g : ℕ) (P : Tuple G) (i : Fin g) : G × G :=
  (P.standard g (i, 0), P.standard g (i, 1))

/-- The relation of the loops and arcs is that of the standard generators. -/
theorem relation_iff (P : Tuple G) :
    P.Relation g ↔
      (List.ofFn fun i => ⁅(standardPairs g P i).1, (standardPairs g P i).2⁆).prod = 1 := by
  have h := P.lift_standard_orientableWord g
  rw [orientableWord, map_list_prod, List.map_ofFn] at h
  simp only [Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of] at h
  exact mul_inv_eq_one.symm.trans (by rw [← h]; rfl)

/-- **The representation given by a tuple of loops and arcs is the official representation given by
the tuple of its standard generators.** -/
theorem representationOfTuple_surfaceGroupEquiv (P : Tuple G) (hP : P.Relation g) :
    (representationOfTuple P hP).comp (surfaceGroupEquiv g).toMonoidHom =
      surfaceRepresentationEquiv g G ⟨standardPairs g P, (relation_iff P).1 hP⟩ := by
  have h (x) : representationOfTuple P hP (PresentedGroup.of (generatorEquiv g x)) =
      P.standard g (generatorEquiv g x) := PresentedGroup.toGroup.of _
  exact (Equiv.symm_apply_eq _).1 <| Subtype.ext <| funext fun i =>
    Prod.ext (h (.inl i)) (h (.inr i))

/-- Every tuple of standard generators comes from a tuple of loops and arcs. -/
theorem exists_standardPairs_eq (x : Fin g → G × G) : ∃ P : Tuple G, standardPairs g P = x :=
  ⟨ofStandard g fun p => if p.2 = 0 then (x p.1).1 else (x p.1).2, funext fun i => by
    simp only [standardPairs, standard_ofStandard]
    rfl⟩

/-- The standard generators determine the loops and arcs of the `g` holes. -/
theorem eq_of_standardPairs_eq {P Q : Tuple G} (h : standardPairs g P = standardPairs g Q) :
    ∀ i < g, P.x i = Q.x i ∧ P.s i = Q.s i := by
  have hs : P.standard g = Q.standard g := by
    funext ⟨i, b⟩
    fin_cases b
    · exact congrArg Prod.fst (congrFun h i)
    · exact congrArg Prod.snd (congrFun h i)
  intro i hi
  have hP := ofStandard_standard g P
  have hQ := ofStandard_standard g Q
  rw [← hP.1 i hi, ← hP.2 i hi, ← hQ.1 i hi, ← hQ.2 i hi, hs]
  exact ⟨rfl, rfl⟩

end Published3.Links.SurfaceTuples
