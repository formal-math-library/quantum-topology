import Canon.Lemmas.FurtherNotions.FramedTangles.CompleteDelooping
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridAdjoints
import Canon.Tangle.FramedRibbon

/-!
# The `(∞, 3)`-category of framed tangles has adjoints

Framed tangles are framed bordisms of dimension one in a thickened plane. They form a braided
monoidal category, which is the same as an `(∞, 3)`-category with one object and one 1-morphism: its
2-morphisms are the words of signed points and its 3-morphisms are the framed tangles between them.
A framed tangle that can be undone on the empty word is empty, so this `(∞, 3)`-category is complete.
A word run through backwards, with the opposite signs, is an adjoint of the word: the unit and the
counit are nested cups and caps.

## Main results

* `FurtherNotions.FramedTangles.eq_unit_of_iso`: the adjoints are not inverses.
* `FurtherNotions.FramedTangles.isCompleteNFoldSegal_framedTangles`
* `FurtherNotions.FramedTangles.hasAdjoints_framedTangles`
-/

open CategoryTheory MonoidalCategory HigherCat HigherFusion TangleB

namespace FurtherNotions.FramedTangles

/-- Two classes of framed tangles without components agree. -/
theorem framedHom_eq_of_isEmpty {v w : List Bool} {f g : FramedHom v w} {S T : FramedTangleB 0 0}
    (hS : FramedHom.IsClassOf f S) (hT : FramedHom.IsClassOf g T) : f = g := by
  obtain ⟨h, rfl⟩ := hS
  obtain ⟨h', rfl⟩ := hT
  exact (FramedHom.mk_eq_mk_iff h h').2 (FramedTangleB.IsRescaling.isotopic
    ⟨_, _, ⟨FramedTangleB.isIncrDiffeo_const_mul (div_pos T.width_pos S.width_pos),
      FramedTangleB.isIncrDiffeo_const_mul (div_pos T.height_pos S.height_pos), mul_zero _,
      div_mul_cancel₀ _ S.width_pos.ne', mul_zero _, div_mul_cancel₀ _ S.height_pos.ne',
      fun i => i.elim0, fun j => j.elim0⟩, fun i => i.elim0, fun j => j.elim0⟩).freeEndIsotopic

/-- A framed tangle from the empty word that can be undone has no components. -/
theorem exists_isClassOf_of_comp_eq_id {v : FT} {f : 𝟙_ FT ⟶ v} {g : v ⟶ 𝟙_ FT}
    (h : f ≫ g = 𝟙 _) : ∃ S : FramedTangleB 0 0, FramedHom.IsClassOf f S := by
  obtain ⟨k, a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, hP⟩ := FramedHom.exists_isComp f g
  have hk : k = f ≫ g := (FramedHom.isComp_iff f g k).1 ⟨_, _, _, _, _, _, S, T, U, hS, hT, hU, hP⟩
  have hid : FramedHom.IsClassOf k (FramedTangleB.strands []) := by
    rw [hk, h]
    exact FramedHom.isClassOf_mk _ _
  obtain ⟨rfl, rfl⟩ := hU.components hid
  have hfr : U.framing = ∅ := by simp [FramedTangleB.framing]
  have hS' : S.framing = ∅ := (Set.union_empty_iff.1 (hP.2.symm.trans hfr)).1
  obtain rfl : a₁ = 0 := Nat.eq_zero_of_not_pos fun h₁ => Set.eq_empty_iff_forall_notMem.1 hS' _
    (Or.inl ⟨⟨0, h₁⟩, 0, Set.left_mem_Icc.2 zero_le_one, rfl⟩)
  obtain rfl : c₁ = 0 := Nat.eq_zero_of_not_pos fun h₁ => Set.eq_empty_iff_forall_notMem.1 hS' _
    (Or.inr ⟨⟨0, h₁⟩, 0, rfl⟩)
  exact ⟨S, hS⟩

/-- Only the empty word has an inverse: a word and its adjoint are not inverse to each other. -/
theorem eq_unit_of_iso {v w : FT} (e : v ⊗ w ≅ 𝟙_ FT) : v = 𝟙_ FT := by
  obtain ⟨S, ⟨-, hS⟩, -⟩ := exists_isClassOf_of_comp_eq_id e.inv_hom_id
  have := S.length_topWord_add_length_botWord
  have hv : S.topWord = [] := List.length_eq_zero_iff.1 (by omega)
  exact (List.append_eq_nil_iff.1 (hS.symm.trans hv)).1

/-- The empty word is the only object with an inverse, and the empty link is the only framed link
with an inverse. -/
theorem hasTrivialPicard : HasTrivialPicard FT where
  nonempty_iso e := ⟨eqToIso (eq_unit_of_iso e)⟩
  eq_id f := by
    obtain ⟨S, hS⟩ := exists_isClassOf_of_comp_eq_id f.hom_inv_id
    exact framedHom_eq_of_isEmpty hS (T := FramedTangleB.strands []) (FramedHom.isClassOf_mk _ _)

/-- **The framed tangles form an `(∞, 3)`-category**, with one object and one 1-morphism. -/
theorem isCompleteNFoldSegal_framedTangles : IsCompleteNFoldSegal (gridDelooping FT) :=
  isCompleteNFoldSegal_gridDelooping hasTrivialPicard

/-- **The `(∞, 3)`-category of framed tangles has adjoints.** -/
theorem hasAdjoints_framedTangles : HasAdjoints (gridDelooping FT) :=
  hasAdjoints_gridDelooping FT

end FurtherNotions.FramedTangles
