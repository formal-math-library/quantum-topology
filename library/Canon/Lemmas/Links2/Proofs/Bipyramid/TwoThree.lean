/-
2–3 moves at a bipyramid, performed in the proofs, and the official moves.
-/
import Canon.Lemmas.Links3.ThreeDIndex.BipyramidSpaces
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeForward
import Canon.Published2.Bipyramid
import Canon.Published2.FacePairing
import Canon.Published3.ThreeDIndex.TwoThreeHomeomorph

/-!
# Performing a 2–3 move at a bipyramid

The proofs perform a 2–3 move at a bipyramid of an ideal triangulation of a space, and get another
triangulation of this space.  The bipyramids are the official ones with positively oriented
tetrahedra, and the new triangulation is the result of an official 2–3 move there, unique up to the
names of the tetrahedra and of their vertices.  The homeomorphism of the two glued spaces in the
proofs is an official one, too.

## Main results

* `Published2.Links.Bipyramid.equiv`: the bipyramids of the proofs are the official ones with
  positively oriented tetrahedra.
* `Published2.Links.Bipyramid.isTwoThreeHomeomorph_spaceHomeomorph`: the homeomorphism of the proofs
  goes with the move.
* `Published2.Links.Bipyramid.exists_twoThreeMove`: the official move in the proofs.
* `Published2.Links.Bipyramid.isIso_subdivide`: every official move at the bipyramid has this
  result.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace Published2.Links.Bipyramid

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- **The bipyramids of the proofs are the official ones** in which both tetrahedra are positively
oriented by the numbering of their vertices. -/
def equiv : SpineCalculus.Bipyramid T ≃
    {B : Published2.Bipyramid T // ∀ j, Equiv.Perm.sign (B.order j) = 1} where
  toFun B := ⟨⟨B.tet, B.tet_injective, B.order, B.glue⟩, B.sign_order⟩
  invFun B := ⟨B.1.tet, B.1.tet_injective, B.1.order, B.2, B.1.glue⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The homeomorphism of the proofs goes with the 2–3 move**: as a map between the triangulated
spaces it is the identity outside the bipyramid and maps the cones on its outer faces linearly. -/
theorem isTwoThreeHomeomorph_spaceHomeomorph (m : TwoThreeMove T T') (hT : ∀ t a, T.ideal t a) :
    Published3.IsTwoThreeHomeomorph m
      (T.homeo.symm.trans ((TwoThree.spaceHomeomorph m hT).trans T'.homeo)) := by
  refine ⟨fun t x hx hx' => congrArg T'.homeo ?_,
    fun j k y hj hk hy s hs hx hx' => congrArg T'.homeo ?_⟩
  · exact (congrArg _ (T.homeo.symm_apply_apply _)).trans
      (TwoThree.spaceHomeomorph_keep m hT t x hx hx')
  · exact (congrArg _ (T.homeo.symm_apply_apply _)).trans
      (TwoThree.spaceHomeomorph_cone m hT j k y hj hk hy hs.1 hx hx')

/-- **The triangulation after the move** in the proofs is the result of an official 2–3 move at the
bipyramid, and the identity of the space goes with this move. -/
theorem exists_twoThreeMove (B : SpineCalculus.Bipyramid T) (hT : ∀ t a, T.ideal t a) :
    ∃ m : TwoThreeMove T (B.subdivide hT), m.oldTet = (equiv B).1.tet ∧
      m.oldOrder = (equiv B).1.order ∧ Published3.IsTwoThreeHomeomorph m (.refl M) := by
  refine ⟨B.twoThreeMove hT, rfl, rfl, ?_⟩
  have h := isTwoThreeHomeomorph_spaceHomeomorph (B.twoThreeMove hT) hT
  convert h
  ext x
  exact ((congrArg T.homeo ((TwoThree.spaceHomeomorph (B.patternMove hT) hT).symm_apply_apply
    (T.homeo.symm x))).trans (T.homeo.apply_symm_apply x)).symm

section Unique

open Equiv

variable (m : TwoThreeMove T T')

/-- The bipyramid at which an official 2–3 move is made. -/
def ofMove : SpineCalculus.Bipyramid T :=
  ⟨m.oldTet, m.oldTet_injective, m.oldOrder, m.sign_oldOrder, m.glue_old⟩

/-- The tetrahedra after the move in the proofs are those after any official move at the same
bipyramid. -/
noncomputable def newTetEquiv : (ofMove m).NewTet ≃ T'.Tet :=
  Equiv.ofBijective (Sum.elim (fun t => (m.keep t).1) m.newTet) <| by
    refine ⟨Function.Injective.sumElim (Subtype.val_injective.comp m.keep.injective)
      m.newTet_injective fun t k h => (m.keep t).2 ⟨k, h.symm⟩, fun t => ?_⟩
    by_cases h : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := h
      exact ⟨.inr k, rfl⟩
    · exact ⟨.inl (m.keep.symm ⟨t, h⟩), congrArg Subtype.val (m.keep.apply_symm_apply ⟨t, h⟩)⟩

/-- The numbering of the vertices of a tetrahedron after the move in the proofs, compared with the
official one. -/
def renumber : (ofMove m).NewTet → Perm (Fin 4) :=
  Sum.elim (fun _ => 1) fun k => (m.newOrder k)⁻¹ * SpineCalculus.Bipyramid.newOrder k

/-- Sides that correspond in the move of the proofs correspond in the official move. -/
theorem sideCorr_of_twoThreeMove {hT : ∀ t a, T.ideal t a} {x : T.Tet × Fin 4}
    {x' : (ofMove m).NewTet × Fin 4} {φ : Perm (Fin 4)}
    (h : ((ofMove m).twoThreeMove hT).SideCorr x x' φ) :
    m.SideCorr x (newTetEquiv m x'.1, renumber m x'.1 x'.2) (renumber m x'.1 * φ) := by
  obtain ⟨t, a⟩ := x
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, rfl, hl, rfl, rfl⟩ := h.cases
  · exact m.sideCorr_keep hx a
  · have h1 : renumber m (.inr k) * ((ofMove m).twoThreeMove hT).outerMap j k = m.outerMap j k := by
      simp only [renumber, Sum.elim_inr, TwoThreeMove.outerMap, mul_assoc]
      exact congrArg _ (mul_inv_cancel_left _ _)
    have h2 := m.sideCorr_outer hl
    rw [← h1] at h2
    exact h2

/-- **The result of a 2–3 move is unique**: any official move at a bipyramid leads to the
triangulation of the proofs, up to the names of the tetrahedra and of their vertices. -/
theorem isIso_subdivide (hT : ∀ t a, T.ideal t a) :
    (FacePairing.facePairing ((ofMove m).subdivide hT)).IsIso (FacePairing.facePairing T') := by
  refine ⟨newTetEquiv m, renumber m, fun f => ?_⟩
  set m' := (ofMove m).twoThreeMove hT
  obtain ⟨k, l, hkl, h1, h2⟩ | ⟨x, φ, hx⟩ := m'.inner_or_sideCorr f
  · obtain ⟨t, a⟩ := f
    obtain rfl : t = m'.newTet k := h1
    have hl (k : Fin 3) (a : Fin 4) : m.newLabel k (renumber m (.inr k) a) = m'.newLabel k a :=
      congrArg (missedNew k).succAbove ((m.newOrder k).apply_symm_apply _)
    have h3 := (hl k a).trans h2
    obtain ⟨h4, h5⟩ := m'.neighbourSide_newTet hkl h2
    obtain ⟨h6, h7⟩ := m.neighbourSide_newTet hkl h3
    have h8 (c : Fin 4) : T'.gluingPerm (m.newTet k) (renumber m (.inr k) a)
        (renumber m (.inr k) c) = renumber m (.inr l)
          (((ofMove m).subdivide hT).gluingPerm (m'.newTet k) a c) := by
      refine m.newLabel_injective l ?_
      rw [hl, TwoThree.newLabel_gluingPerm m hkl h3, TwoThree.newLabel_gluingPerm m' hkl h2, hl]
      simp only [(renumber m (.inr k)).injective.eq_iff]
    have h9 : (FacePairing.facePairing ((ofMove m).subdivide hT)).partner (m'.newTet k, a) = _ := h4
    rw [h9]
    refine ⟨h6.trans (Prod.ext rfl (h8 a)), Equiv.ext fun c => ?_⟩
    obtain ⟨c, rfl⟩ := (renumber m (.inr k)).surjective c
    exact (h8 c).trans (congrArg (fun c => renumber m (.inr l)
      (((ofMove m).subdivide hT).gluingPerm (m'.newTet k) a c))
      ((renumber m (.inr k)).symm_apply_apply c).symm)
  · obtain ⟨y', ψ, hy⟩ := m'.exists_sideCorr_neighbourSide hx
    obtain ⟨rfl, h2⟩ := m'.glue_outer _ _ _ hx _ _ hy
    obtain ⟨h3, h4⟩ := m.glue_outer _ _ _ (sideCorr_of_twoThreeMove m hx) _ _
      (sideCorr_of_twoThreeMove m hy)
    refine ⟨h3, h4.trans ?_⟩
    have h5 : (FacePairing.facePairing ((ofMove m).subdivide hT)).vertexMap f = _ := h2
    rw [h5, mul_inv_rev]
    simp only [mul_assoc]
    rfl

end Unique

end Published2.Links.Bipyramid
