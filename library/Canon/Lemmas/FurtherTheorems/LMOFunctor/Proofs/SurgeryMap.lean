/-
The surgery map and the graded LMO invariant, from the linked families of topological realisations.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Linked
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.ComponentSign
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutLinking
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionBeside
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedComponents
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedValue
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.RealisationComponents
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap
import Canon.Models.FurtherTheorems.LMOFunctor.FamilyBracket

/-!
# The surgery map from linked families

Fission splits a topological realisation of a diagram into Y-graphs which are linked as the diagram
and have the bracket of the realisation up to a sign.  So the graded LMO invariant of the bracket of
a realisation is the diagram up to a sign, and its inverse, corrected by these signs, is the surgery
map.

## Main results

* `FurtherTheorems.LMOFunctor.exists_gr_surgeryMap_degreewise`: the two maps in one degree.
-/

open Clasper FiniteTypeFoundations FurtherTheory.LoopGrading FurtherTheorems.ClasperComponents

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- The number of components of the diagrams as an automorphism of the series without struts. -/
def strutlessSign (g f i : ℕ) : strutless g f i ≃ₗ[ℚ] strutless g f i :=
  LinearEquiv.ofInvolutive (componentSign.restrict fun _ => componentSign_mem_strutless) fun x =>
    Subtype.ext (componentSign_componentSign x.1)

/-- **The graded LMO invariant inverts the surgery map**, one degree at a time: every topological
realisation splits into a linked family with the same bracket up to the sign of the numbers of
vertices and components. -/
theorem exists_gr_surgeryMap_degreewise :
    ∃ σ τ : ℤˣ, ∀ Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3),
      StrandChord.IsAssociator ℚ Φ → StrandChord.IsGroupLike Φ →
      ∀ (g f : ℕ) (w v : NonAssocWord Unit), w.length = g → v.length = f →
      ∀ M₀ : LagrangianClass g f, ∃ z : yGraphClass M₀ → topSubstantial ℚ g f,
        (∀ (c : yGraphClass M₀) (y : topSubstantial ℚ g f), IsLMOValue Φ w v c.1.1 y ↔ y = z c) ∧
        ∀ i : ℕ,
          ∃ (Gr : YGraded M₀ i ≃ₗ[ℚ] JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i)
            (𝔖 : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i ≃ₗ[ℚ] YGraded M₀ i),
            (∀ x : yFiltration M₀ i, (Gr (Submodule.Quotient.mk x)).1 =
              Finsupp.linearCombination ℚ (fun c =>
                JacobiSeries.iDegreePart ℚ _ i (JacobiSeries.yPart ℚ _ (z c).1)) x.1) ∧
            ∀ (l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f),
              DiagramSpace.IsSubstantial Set.univ D col →
              ∃ a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i,
                a.1 = JacobiSeries.ofDiagram ℚ D col ∧
                ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
                  (∃ (P : Cobordism.InteriorPiece M)
                    (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
                    IsTopologicalRealisation D col P C) ∧
                  ∀ (P : Cobordism.InteriorPiece M)
                    (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
                    IsTopologicalRealisation D col P C →
                      (∃ x : yFiltration M₀ i,
                        (∀ y, IsClasperBracket M₀ P C y ↔ y = x.1) ∧
                          𝔖 a = Submodule.Quotient.mk x) ∧
                      Gr (𝔖 a) = ((-1) ^ Nat.card (ConnectedComponents C.carrier) *
                        σ ^ i * τ ^ ((3 * i - l) / 2)) • a := by
  obtain ⟨_, _, _, _, _, hK⟩ := Cutting.exists_isEdgeSplit
  obtain ⟨σ, hval⟩ := exists_value_of_isLeafBracket
  refine ⟨-σ, 1, fun Φ hΦ hΦ' g f w v hw hv M₀ => ?_⟩
  obtain ⟨-, huni, -, hgraded⟩ := isDegreeLE_iff_exists_linearMap_lmo_graded Φ hΦ hΦ' w v hw hv M₀
  choose z hz huz using fun c => huni c
  refine ⟨z, fun c y => ⟨fun h => huz c y h, fun h => h ▸ hz c⟩, fun i => ?_⟩
  obtain ⟨-, hker, himage⟩ := hgraded z hz i
  obtain ⟨Gr, hGr⟩ := exists_quotient_linearEquiv (yFiltration M₀ i) (yFiltration M₀ (i + 1))
    _ (JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i) hker
    (himage.trans (congrArg LinearMap.range (LinearMap.ext fun a =>
      (JacobiSeries.yPart_iDegreePart i a).symm)))
  let A := (strutlessSign g f i).trans
    (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom ℚ).toMonoidHom ((-σ) ^ i)))
  refine ⟨Gr, A.trans Gr.symm, hGr, fun l D col hD =>
    ⟨⟨_, ofDiagram_mem_strutless hD⟩, rfl, fun c M hM => ⟨?_, fun P C hC => ?_⟩⟩⟩
  · obtain ⟨P, -, C, node, ends, χ, hC, -⟩ := exists_isRealisation M D col fun l => by
      rcases hl : D.pair (Sum.inr l) with s | l'
      · exact ⟨s, rfl⟩
      · exact absurd ⟨trivial, trivial⟩ (hD l l' hl)
    exact ⟨P, C, node, ends, χ, hC⟩
  obtain ⟨S, ends, χ, leafAt, leg, x, hS, hx, hxS⟩ := exists_isLinkedFamily
    (fun _ _ _ _ hc ha hχ hκ => exists_isFissionBeside_isCutAtlas hc ha hχ hκ hK) hC c hM
  obtain ⟨N, hN, hNlag⟩ := c.1.2
  have hcard := card_connectedComponents_of_isTopologicalRealisation hC
  set q := Nat.card (ConnectedComponents C.carrier)
  set s : ℤˣ := (-1) ^ q * (-σ) ^ i with hs
  have hsq : ((-1 : ℚ) ^ (i + q)) * (-1) ^ (i + q) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  -- the bracket lies in the term of the filtration
  have hxi : x ∈ yFiltration M₀ i := by
    rw [← one_smul ℚ x, ← hsq, mul_smul]
    refine Submodule.smul_mem _ _ ?_
    cases i with
    | zero => exact Submodule.mem_top
    | succ i => exact Submodule.subset_span ⟨c, M, hM, P, S, hxS⟩
  -- its value
  have hx' : Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ _ i
      (JacobiSeries.yPart ℚ _ (z c).1)) x = (s : ℤ) • JacobiSeries.ofDiagram ℚ D col := by
    have h := hval hΦ hΦ' hw hv hz hD hS.legsOnVertices (hNlag.of_equivalent
      (Cobordism.equivalent_of_mk_eq (hN.trans hM.symm))) (hS.isLeafBracket (linksWith_cutLoop hK) hxS)
    rw [map_smul] at h
    rw [← one_smul ℚ (Finsupp.linearCombination ℚ _ x), ← hsq, mul_smul, h,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    congr 1
    rw [hs]
    push_cast
    rw [neg_pow (σ : ℚ), pow_add]
    ring
  have hA : (A ⟨_, ofDiagram_mem_strutless hD⟩).1 = (s : ℤ) • JacobiSeries.ofDiagram ℚ D col := by
    show (((-σ) ^ i : ℤˣ) : ℚ) • componentSign (JacobiSeries.ofDiagram ℚ D col) = _
    rw [componentSign_ofDiagram, hs, hcard, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      smul_smul]
    push_cast
    rw [mul_comm]
  refine ⟨⟨⟨x, hxi⟩, fun y => ⟨fun hy => eq_of_isClasperBracket hy hx, fun h => h ▸ hx⟩,
    Gr.injective (Subtype.ext ?_)⟩, Subtype.ext ?_⟩
  · rw [LinearEquiv.trans_apply, Gr.apply_symm_apply, hA, hGr, hx']
  · rw [LinearEquiv.trans_apply, Gr.apply_symm_apply, hA, one_pow, mul_one]
    rfl

end FurtherTheorems.LMOFunctor

end
