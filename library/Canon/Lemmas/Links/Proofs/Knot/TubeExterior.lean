import Canon.Lemmas.SharedLemmasB.Proofs.TubeExterior

/-!
# Exteriors of round and of square tubes

`Canon.tubeExterior` is what is left of a space when the open parts of a family of solid tori
`S¹ × D²` are removed. `FramedLink.tubeExterior` is what is left when the open parts of the tubes
`S¹ × [0,1] × [0,1]` of a framed link are removed. A homeomorphism of the disc with the square that
takes the open disc to the open square makes the tubes of a framed link round. So framed links in a
space are the same as finite families of disjoint solid tori, and the exteriors are equal.

## Main definitions

* `Published.Links.TubeExterior.SolidTori`: finite families of disjoint solid tori in a space.
* `Published.Links.TubeExterior.framedLinkEquiv`: framed links as families of disjoint solid tori.

## Main results

* `Published.Links.TubeExterior.tubeExterior_framedLinkEquiv`: the exteriors agree.
* `Published.Links.TubeExterior.tubeExterior_framedLinkEquiv_symm`: the same from the other side.
* `Published.Links.TubeExterior.tubeExterior_ofIsTubeFamily`: the case of tubes in the sense of
  `Canon.IsTubeFamily`.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Published.Links.TubeExterior

variable {M : Type*} [TopologicalSpace M]

/-- A homeomorphism of the closed disc with the square that takes the open disc to the open
square. -/
def discHomeomorph : Canon.ClosedDisc ≃ₜ I × I :=
  SharedLemmasB.exists_homeomorph_closedDisc.choose

/-- The open disc corresponds to the open square. -/
theorem norm_lt_one_iff (w : Canon.ClosedDisc) : ‖(w : ℂ)‖ < 1 ↔
    ((discHomeomorph w).1 : ℝ) ∈ Ioo 0 1 ∧ ((discHomeomorph w).2 : ℝ) ∈ Ioo 0 1 :=
  SharedLemmasB.exists_homeomorph_closedDisc.choose_spec w

/-- The solid torus with round sections and the one with square sections. -/
def torusHomeomorph : Canon.SolidTorus ≃ₜ Circle × I × I :=
  (Homeomorph.refl Circle).prodCongr discHomeomorph

variable (M) in
/-- A finite family of disjoint solid tori `S¹ × D²` in a space. -/
structure SolidTori where
  /-- The index set. -/
  index : Type
  /-- The index set is finite. -/
  [fintype : Fintype index]
  /-- The solid tori, given by continuous maps. -/
  toFun : index → C(Canon.SolidTorus, M)
  /-- The maps are injective, and their images are disjoint. -/
  injective : Injective fun p : index × Canon.SolidTorus => toFun p.1 p.2

/-- Framed links are finite families of disjoint solid tori: the homeomorphism of the disc with the
square makes the tubes of a framed link round. -/
def framedLinkEquiv : FramedLink M ≃ SolidTori M where
  toFun L := ⟨L.ι, fun k => (L.toFun k).comp torusHomeomorph,
    L.injective.comp (injective_id.prodMap torusHomeomorph.injective)⟩
  invFun T :=
    have := T.fintype
    ⟨T.index, fun k => (T.toFun k).comp torusHomeomorph.symm,
      T.injective.comp (injective_id.prodMap torusHomeomorph.symm.injective)⟩
  left_inv L := by
    obtain ⟨ι, f, h⟩ := L
    simp [ContinuousMap.comp_assoc]
  right_inv T := by
    obtain ⟨ι, f, h⟩ := T
    simp [ContinuousMap.comp_assoc]

/-- **The exteriors agree.** The exterior `FramedLink.tubeExterior` of a framed link is the exterior
`Canon.tubeExterior` of the family of disjoint solid tori that corresponds to it under
`framedLinkEquiv`. -/
theorem tubeExterior_framedLinkEquiv (L : FramedLink M) :
    Canon.tubeExterior (fun k => (framedLinkEquiv L).toFun k) = L.tubeExterior :=
  SharedLemmasB.tubeExterior_comp_eq norm_lt_one_iff L

/-- For every finite family of disjoint solid tori, `Canon.tubeExterior` is the exterior
`FramedLink.tubeExterior` of the corresponding framed link. -/
theorem tubeExterior_framedLinkEquiv_symm (T : SolidTori M) :
    (framedLinkEquiv.symm T).tubeExterior = Canon.tubeExterior fun k => T.toFun k := by
  rw [← tubeExterior_framedLinkEquiv, framedLinkEquiv.apply_symm_apply]

/-- A finite family of tubes, each of which extends to an open embedding of `S¹ × ℂ`, is a family of
disjoint solid tori. -/
def ofIsTubeFamily {ι : Type} [Fintype ι] {τ : ι → Canon.SolidTorus → M}
    (h : Canon.IsTubeFamily τ) : SolidTori M where
  index := ι
  toFun k := ⟨τ k, (h.isTube k).isEmbedding.continuous⟩
  injective := by
    rintro ⟨j, x⟩ ⟨k, y⟩ (e : τ j x = τ k y)
    obtain rfl | hjk := eq_or_ne j k
    · rw [(h.isTube j).isEmbedding.injective e]
    · exact (disjoint_left.1 (h.disjoint hjk) ⟨x, rfl⟩ ⟨y, e.symm⟩).elim

/-- The exterior `Canon.tubeExterior` of a finite family of tubes is the exterior
`FramedLink.tubeExterior` of the framed link with these tubes. -/
theorem tubeExterior_ofIsTubeFamily {ι : Type} [Fintype ι] {τ : ι → Canon.SolidTorus → M}
    (h : Canon.IsTubeFamily τ) :
    (framedLinkEquiv.symm (ofIsTubeFamily h)).tubeExterior = Canon.tubeExterior τ :=
  tubeExterior_framedLinkEquiv_symm _

end Published.Links.TubeExterior
