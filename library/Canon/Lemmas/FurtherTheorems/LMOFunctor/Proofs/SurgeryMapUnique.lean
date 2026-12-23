/-
There is exactly one surgery map, and one realisation of every diagram determines it.
-/
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.StrutlessSpan
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.ColourMap
import Canon.Lemmas.Tangle.Parenthesized
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap.Proofs
import Canon.Models.FurtherTheorems.LMOFunctor.FamilyBracket

/-!
# The surgery map exists and is unique

Let `M` be a member of a Y-equivalence class of Lagrangian cobordisms. The surgery map sends every
diagram without struts to the class of the surgery bracket of `M` along one topological realisation
of the diagram in `M`. There is exactly one such map, it is an isomorphism in every degree, and it
depends neither on the member nor on the realisations.

## Main results

* `FurtherTheorems.LMOFunctor.existsUnique_isSurgeryMap`: there is exactly one surgery map.
* `FurtherTheorems.LMOFunctor.IsSurgeryMap.bijective`: it is an isomorphism in every degree.
* `FurtherTheorems.LMOFunctor.isSurgeryMap_iff_exists_realisation`: one member and one realisation of
  every diagram determine it.
-/

open Clasper FiniteTypeFoundations JacobiSeries

namespace FurtherTheorems.LMOFunctor

variable {g f : ℕ} {M₀ : LagrangianClass g f}
  {S T : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i}

/-- A graded linear map which sends every diagram without struts to the class of the bracket of one
realisation in one member is equal to the surgery map. -/
theorem IsSurgeryMap.eq_of_exists_realisation (hS : IsSurgeryMap M₀ S) {c : yGraphClass M₀}
    {M : Cobordism g f} (hM : Quot.mk _ M = c.1.1)
    (hT : ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f)
      (a : strutlessPart ℚ (Fin g ⊕ Fin f) i), D.LegsOnVertices → a.1 = ofDiagram ℚ D col →
      ∃ (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (x : yFiltration M₀ i), IsTopologicalRealisation D col P C ∧ IsClasperBracket M₀ P C x.1 ∧
          T i a = Submodule.Quotient.mk x) : T = S := by
  funext i
  have h : strutlessPart ℚ (Fin g ⊕ Fin f) i ≤
      (LinearMap.eqLocus (T i) (S i)).map (Submodule.subtype _) := by
    refine (strutlessPart_eq_span ℚ _ i).le.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨l, D, col, hD, rfl⟩
    have hm := (strutlessPart_eq_span ℚ (Fin g ⊕ Fin f) i).ge
      (Submodule.subset_span ⟨l, D, col, hD, rfl⟩)
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    obtain ⟨P, C, x, hC, hx, e⟩ :=
      hT i l D col ⟨_, hm⟩ ((DiagramSpace.isSubstantial_univ_iff D col).1 hD) rfl
    obtain ⟨y, hy, e'⟩ := hS i l D col ⟨_, hm⟩ rfl c M hM P C hC
    obtain rfl : x = y := Subtype.ext (ClasperComponents.eq_of_isClasperBracket hx hy)
    exact e.trans e'.symm
  refine LinearMap.ext fun a => ?_
  obtain ⟨b, hb, e⟩ := h a.2
  obtain rfl : b = a := Subtype.ext e
  exact hb

/-- There is a surgery map, and it is an isomorphism in every degree. -/
theorem exists_linearEquiv_isSurgeryMap (M₀ : LagrangianClass g f) :
    ∃ S : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i ≃ₗ[ℚ] YGraded M₀ i,
      IsSurgeryMap M₀ fun i => S i := by
  obtain ⟨⟨Φ, hΦ, hΦ'⟩, _, _, h⟩ := exists_gr_surgeryMap_eq_proved
  obtain ⟨w, hw⟩ := NonAssocWord.exists_length_eq g
  obtain ⟨v, hv⟩ := NonAssocWord.exists_length_eq f
  obtain ⟨_, _, _, S, _, hS, -⟩ := h Φ hΦ hΦ' g f w v hw hv M₀
  exact ⟨S, hS⟩

/-- **One member and one realisation of every diagram determine the surgery map.** For a member `M`
of the class, a graded linear map is the surgery map exactly if it sends every diagram `D` without
struts to the class of the surgery bracket `[M, C]` of some topological realisation `C` of `D` in
`M`. -/
theorem isSurgeryMap_iff_exists_realisation {c : yGraphClass M₀} {M : Cobordism g f}
    (hM : Quot.mk _ M = c.1.1) :
    IsSurgeryMap M₀ S ↔
      ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f)
        (a : strutlessPart ℚ (Fin g ⊕ Fin f) i), D.LegsOnVertices → a.1 = ofDiagram ℚ D col →
        ∃ (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
          (x : yFiltration M₀ i), IsTopologicalRealisation D col P C ∧
            IsClasperBracket M₀ P C x.1 ∧ S i a = Submodule.Quotient.mk x := by
  refine ⟨fun h i l D col a hD ha => ?_, fun h => ?_⟩
  · obtain ⟨P, C, hC⟩ := exists_isTopologicalRealisation M D col hD
    obtain ⟨x, hx, e⟩ := h i l D col a ha c M hM P C hC
    exact ⟨P, C, x, hC, hx, e⟩
  · obtain ⟨S', hS'⟩ := exists_linearEquiv_isSurgeryMap M₀
    rwa [hS'.eq_of_exists_realisation hM h]

/-- **There is exactly one surgery map.** -/
theorem existsUnique_isSurgeryMap (M₀ : LagrangianClass g f) :
    ∃! S : ∀ i : ℕ, strutlessPart ℚ (Fin g ⊕ Fin f) i →ₗ[ℚ] YGraded M₀ i, IsSurgeryMap M₀ S := by
  obtain ⟨S, hS⟩ := exists_linearEquiv_isSurgeryMap M₀
  obtain ⟨M, hM⟩ := Quot.exists_rep M₀.1
  exact ⟨_, hS, fun T hT => hS.eq_of_exists_realisation (c := ⟨M₀, .refl _⟩) hM
    ((isSurgeryMap_iff_exists_realisation (c := ⟨M₀, .refl _⟩) hM).1 hT)⟩

/-- **The surgery map is an isomorphism in every degree.** -/
theorem IsSurgeryMap.bijective (h : IsSurgeryMap M₀ S) (i : ℕ) : Function.Bijective (S i) := by
  obtain ⟨S', hS'⟩ := exists_linearEquiv_isSurgeryMap M₀
  rw [(existsUnique_isSurgeryMap M₀).unique h hS']
  exact (S' i).bijective

end FurtherTheorems.LMOFunctor
