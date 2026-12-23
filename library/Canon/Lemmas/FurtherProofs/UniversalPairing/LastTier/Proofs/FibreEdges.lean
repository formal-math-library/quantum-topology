/-
Fibre classes next to the tori at the boundary of a part of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FibreMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.TypedPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.ClassSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.MarkedSides

/-!
# Fibre classes at the boundary

A part of a closed manifold is cut along tori.  Let the mark next to a torus of a piece at the
boundary be a fibre class.  Either it is the class of the Seifert piece on the other side, or all
elements that keep the class keep the group of the torus.

## Main results

* `UniversalPairing.MarksAgree.mk_eq_of_isFibre`: the members of a mark have common powers.
* `UniversalPairing.IsTorusSide.near_eq_or_stabilizer_smul_eq`: the two cases.
-/

open Function MulAction BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

/-- The members of the mark of a fibre class have common powers. -/
theorem MarksAgree.mk_eq_of_isFibre {m : ℕ} {S : ClosedOrientedManifold m}
    {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier} {x : Bool} (hA : MarksAgree A)
    {t : sideMarks a x} {y z : FundamentalGroup (A x).carrier (a x)} (hy : t.1.IsFibre y)
    (hz : t.1.IsFibre z) : PowerClass.mk y = .mk z := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  rw [← footprint_sideMark hA (isPart_left h) t, Mark.isFibre_footprint] at hy hz
  obtain ⟨_, hy⟩ := hy
  obtain ⟨_, hz⟩ := hz
  exact PowerClass.map_injective (hA.injective_map (isPart_left h) (a x))
    (Mark.fibre.inj (hy.symm.trans hz))

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {x : Bool} [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} (h : IsTorusSide C (g x))
  {w : sideMarks a x}
  {near torus : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) → sideMarks a x}
  {d e : (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) ×
    (Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier))}

/-- **A fibre class next to a torus at the boundary** is that of the Seifert piece on the other side
of the torus, or the elements that keep it keep the group of the torus. -/
theorem IsTorusSide.near_eq_or_stabilizer_smul_eq (hA : MarksAgree A)
    (hde : (h.edgeMarks (h.innerMark w) near torus).IsOpposite d e)
    (hd : d.1 ∈ boundaryVertices (FundamentalGroup (A x).carrier (a x)) h.vertex)
    (he : e.1 ∈ h.inner → near e = h.innerMark w e.1)
    (hτ : ∃ τ ∈ stabilizer (FundamentalGroup (A x).carrier (a x)) d,
      τ ≠ 1 ∧ (near d).1.IsFibre τ) :
    near d = near e ∧ e.1 ∈ h.inner ∨ ∀ y : FundamentalGroup (A x).carrier (a x),
      y • near d = near d → stabilizer (FundamentalGroup (A x).carrier (a x)) (y • d) =
        stabilizer _ d := by
  obtain ⟨τ, hτ, hτ1, hm⟩ := hτ
  refine or_iff_not_imp_left.2 fun h1 y hy => ?_
  have h2 := hm.smul y
  rw [show y • (near d).1 = (near d).1 from congrArg Subtype.val hy] at h2
  refine (h.isTorusTree.stabilizer_smul_eq_or h.isCuspVertex_or (h.isCuspVertex hd) hde.adj_left hτ1
    (congrArg Prod.fst hτ) (congrArg Prod.snd hτ) (hA.mk_eq_of_isFibre h2 hm)).resolve_right ?_
  rintro ⟨t, ht, e1⟩
  have h3 := h.mem_inner ht
  obtain rfl := hde.swap_or.resolve_right fun h4 => h4.2 (.inl h3)
  refine h1 ⟨hA.eq_of_isFibre hm ?_, h3⟩
  rw [he h3]
  exact (h.isFibre_innerMark_iff ht).2 e1

end UniversalPairing
