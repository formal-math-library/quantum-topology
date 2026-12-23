/-
Homology cylinders whose LMO value is the identity.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.ClaspAbsorbs
import Canon.Lemmas.FurtherTheory.CylinderValues.StrutUnits
import Canon.Lemmas.FurtherTheory.CylinderValues.Tripod
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.EmptyTangleValue

/-!
# Homology cylinders whose LMO value is the identity

The composite of the value of the clasp and that of a kinked clasp is the value of the kinked clasp,
which can be cancelled.  So the value of the clasp is the identity, and its linking matrix makes it
a homology cylinder.  In higher genus clasps stand side by side.

## Main results

* `FurtherTheory.CylinderValues.comp_tGenus_eq_id`.
* `FurtherTheory.CylinderValues.exists_isLMOValue_id`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations StrandChord Matrix
open CylinderLie (leftBracketedWord Cylinder)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The normalised value of the clasp is the identity.** -/
theorem comp_tGenus_eq_id (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {D : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0)} (hD : HasStandardPlaces D)
    (hw : D.slabWord = claspWord false true true)
    (ht : D.top = bulletWord (NonAssocWord.of ())) (hb : D.bottom = bulletWord (NonAssocWord.of ()))
    (hW : ∀ a b, D.writhe (.inl a) (.inl b) =
      (if a = b then 1 else 2) * (fromBlocks 0 1 1 0 : Matrix (ArcIndex 1 1) _ ℤ) a b)
    {u t : TsA ℚ 1 1} (hu : IsSurgeryValue Φ D 0 u.1) (htg : t.1 = tGenus Φ 1) :
    TsA.comp u t = TsA.id ℚ 1 := by
  obtain ⟨S, hS, E, hE, hEw, hEt, hEb, hEW⟩ := exists_kinkedTangle
  have hL : ∀ A : Matrix (Fin 1) (Fin 1) ℤ, A.IsSymm →
      (fromBlocks 0 1 1 A : Matrix (ArcIndex 1 1) _ ℤ).IsSymm := fun A hA =>
    isSymm_zero.fromBlocks transpose_one hA
  have hN := hasStandardPlaces_of_presents hS hE
  obtain ⟨v, hv⟩ := exists_value_of_writhe hA hG (hL _ isSymm_one.neg) (fun _ _ => rfl) hEW
  refine eq_id_of_sPart (isSymm_one.neg) (comp_comp_eq hA hG hD hN hw hEw ht hb hEt hEb
    (hL _ isSymm_zero) (hL _ isSymm_one.neg) (fun _ _ => rfl) (fun _ _ => rfl) hW hEW hu hv htg) ?_
  exact sPart_of_isSurgeryValue hG (funext hN.closed) ((hL _ isSymm_one.neg).map _) isSymm_zero
    (chordCount_of_writhe hA hG hEW) (by simp [fromBlocks_map, Matrix.map_neg]) hv

/-- **A class over the surface of genus one whose value is the identity.** -/
theorem exists_hasLinking_isLMOValue_id_one (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    ∃ c : LagrangianClass 1 1, c.HasLinking (fromBlocks 0 1 1 0) ∧
      IsLMOValue Φ (NonAssocWord.of ()) (NonAssocWord.of ()) c.1 (TsA.id ℚ 1) := by
  obtain ⟨S, hS, D, hD, hw, ht, hb, hW⟩ := exists_hookTangle
  have hp := hasStandardPlaces_of_presents hS hD
  obtain ⟨u, hu⟩ := exists_value_of_writhe hA hG
    (isSymm_zero.fromBlocks transpose_one isSymm_zero) (fun _ _ => rfl) hW
  let t : TsA ℚ 1 1 :=
    ⟨_, TKernel.tGenus_mem_topSubstantial (TKernel.isGaussianAlong_claspSeries hA hG) 1⟩
  obtain ⟨S', x, hS', hD', hx, -⟩ := hS.exists_presents_isPresentedClass hD
  obtain ⟨M, hM, hL⟩ := hx.exists_isLinkingMatrix hD' hW
  have hlag : M.IsLagrangian := hL.isLagrangian fun _ _ => rfl
  obtain ⟨T, N, hST, hTN, hNx⟩ := hx
  refine ⟨⟨x, M, hM, hlag⟩, ⟨M, hM, hL⟩, ⟨hA, hG, rfl, rfl, M, hM, hlag⟩, N, u, t, hNx,
    ⟨T, hTN, hST.isHomologyCube, 0, S', 0, D, ⟨hST.isHomologyCube, hST⟩,
      ⟨1, one_pos, fun _ _ i => i.elim0⟩, hD', ht, hb, hu⟩, rfl,
    (comp_tGenus_eq_id hA hG hp hw ht hb hW hu rfl).symm⟩

/-- **Every genus has a class whose value is the identity.** -/
theorem exists_hasLinking_isLMOValue_id (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (g : ℕ) :
    ∃ c : LagrangianClass g g, c.HasLinking (fromBlocks 0 1 1 0) ∧
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) c.1 (TsA.id ℚ g) := by
  induction g with
  | zero =>
    obtain ⟨x, hx⟩ := CylinderLie.exists_isLMOValue_disc hA hG
    obtain ⟨h, M, u, t, hM, ⟨T, hTM, hT, -⟩, -⟩ := id hx
    obtain ⟨L, hL, -⟩ := T.existsUnique_isLinkingMatrix hT
    obtain rfl := Subsingleton.elim L (fromBlocks 0 1 1 0)
    exact ⟨⟨x.1, h.2.2.2.2⟩, ⟨M, hM, T, hT, hTM, hL⟩, hx⟩
  | succ g ih =>
    obtain ⟨c, hc, hz⟩ := ih
    obtain ⟨d, hd, hy⟩ := exists_hasLinking_isLMOValue_id_one hA hG
    refine ⟨c.tensor d, reindex_product g 1 ▸ hasLinking_tensor hc hd, ?_⟩
    rw [leftBracketedWord_succ, ← TsA.id_tensor_id]
    exact hz.tensor_class hy

/-- **Homology cylinders whose value is the identity**: in every genus the normalised invariant of
some homology cylinder is the identity, for every group-like associator. -/
theorem exists_isLMOValue_id (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (g : ℕ) :
    ∃ x : Cylinder g,
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 (TsA.id ℚ g) := by
  obtain ⟨c, hc, hz⟩ := exists_hasLinking_isLMOValue_id hA hG g
  obtain ⟨x, hx⟩ := exists_cylinder_of_hasLinking hc
  exact ⟨x, hx ▸ hz⟩

end FurtherTheory.CylinderValues

end
