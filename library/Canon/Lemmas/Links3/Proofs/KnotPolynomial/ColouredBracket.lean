import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.ColoredJones.Tail.Normalisation

/-!
# The coloured bracket of a diagram

`Canon.LinkDiagram.coloredBracket` puts a Chebyshev polynomial, of a colour of its own, on every
component of an oriented code and extends the Kauffman bracket of the cables linearly.  For a
planar code this is the multi-bracket `LinkPoly.multiBracket` of the code with labelled darts that
has the same edges, with the same Chebyshev polynomials on the same components; when all colours
are one natural number `N` it is the decorated bracket `LinkPoly.decoratedBracket`.

## Main results

* `Published3.Links.exists_coloredBracket_eq_multiBracket`: arbitrary colours.
* `Published3.Links.coloredBracket_eq_decoratedBracket`: one colour on all components.
* `Published3.Links.coloredBracket_toLinkDiagram`,
  `Published3.Links.decoratedBracket_eq_coloredBracket`: the same for the translation of an
  oriented code with labelled darts.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links

open _root_.Diagram _root_.Diagram.PD

/-- A planar code and the code with labelled darts that has its edges draw one picture: the slots
are the darts. -/
def slotMatchOfUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    SlotMatch D (ofUnoriented D h) where
  dart := Equiv.refl _
  dart_edge _ := rfl
  dart_turn _ := rfl
  isOver_one _ := rfl
  loops_eq := rfl

/-- The components of two codes that draw one picture are matched so that the component through a
slot goes to the component through its dart. -/
theorem exists_componentEquiv_slotMatch {D : Canon.UnorientedDiagram} {P : PD}
    (M : SlotMatch D P) :
    ∃ ι : D.Component ≃ P.Component, ∀ x, ι (D.componentOf x) = P.componentOf (M.dart x) := by
  classical
  have hrel : ∀ x y, D.componentOf x = D.componentOf y ↔
      P.componentOf (M.dart x) = P.componentOf (M.dart y) := by
    intro x y
    rw [D.componentOf_eq_iff, P.componentOf_eq_iff_rel]
    constructor
    · intro h
      induction h with
      | rel a b h =>
        refine .rel _ _ (h.imp ?_ ?_) <;> rintro rfl
        · exact M.dart_edge a
        · exact M.dart_opposite a
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    · intro h
      suffices key : ∀ u v, P.componentSetoid.r u v →
          Canon.generatedSetoid D.edge D.opposite (M.dart.symm u) (M.dart.symm v) by
        simpa using key _ _ h
      intro u v h
      induction h with
      | rel a b h =>
        obtain ⟨a, rfl⟩ := M.dart.surjective a
        refine .rel _ _ (h.imp ?_ ?_) <;> rintro rfl
        · rw [← M.dart_edge]; simp
        · rw [← M.dart_opposite]; simp
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  let f : {S // S ∈ Finset.univ.image D.componentSlots} → Quotient P.componentSetoid :=
    fun S => Quotient.mk _ (M.dart (Finset.mem_image.1 S.2).choose)
  have hf : ∀ x, f ⟨D.componentSlots x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ =
      Quotient.mk _ (M.dart x) := by
    intro x
    have hx := Finset.mem_image.1 (Finset.mem_image_of_mem D.componentSlots (Finset.mem_univ x))
    have h1 : D.componentOf hx.choose = D.componentOf x :=
      congrArg Sum.inl (Subtype.ext hx.choose_spec.2)
    exact Sum.inl_injective ((hrel _ _).1 h1)
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun q => ?_⟩
    · rintro ⟨S, hS⟩ ⟨T, hT⟩ h
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hT
      have h2 : P.componentOf (M.dart x) = P.componentOf (M.dart y) :=
        congrArg Sum.inl ((hf x).symm.trans (h.trans (hf y)))
      exact Sum.inl_injective ((hrel x y).2 h2)
    · induction q using Quotient.ind with
      | _ d =>
        exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (M.dart.symm d))⟩,
          (hf _).trans (congrArg (Quotient.mk _) (M.dart.apply_symm_apply d))⟩
  exact ⟨Equiv.sumCongr (Equiv.ofBijective f hbij) (finCongr M.loops_eq),
    fun x => congrArg Sum.inl (hf x)⟩

/-- **The coloured bracket is the multi-bracket with Chebyshev colours.**  For a planar code `D`
and the code `P` with labelled darts that has the edges of `D`, the components are matched by a
bijection that sends the component through a slot to the component through the same dart, and the
coloured bracket of `D` is the multi-bracket of `P` with the Chebyshev polynomials of the same
colours. -/
theorem exists_coloredBracket_eq_multiBracket (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    ∃ ι : D.Component ≃ (ofUnoriented D.toUnorientedDiagram h).Component,
      (∀ x, ι (D.componentOf x) = (ofUnoriented D.toUnorientedDiagram h).componentOf x) ∧
      ∀ c : D.Component → ℤ, D.coloredBracket c =
        LinkPoly.multiBracket (ofUnoriented D.toUnorientedDiagram h) fun i =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c (ι.symm i)) := by
  obtain ⟨ι, hι⟩ := exists_componentEquiv_slotMatch
    (slotMatchOfUnoriented D.toUnorientedDiagram h)
  refine ⟨ι, hι, fun c => ?_⟩
  have hc : LinkPoly.CableBracketsAgree (ofUnoriented D.toUnorientedDiagram h) D ι.symm := by
    intro m
    rw [LinkPoly.kauffmanBracket, (slotMatchOfUnoriented D.toUnorientedDiagram h).bracketAt_cable
      (D := D) ι hι m]
    exact LinkPoly.eval₂_T_one_eq_self _
  rw [LinkPoly.multiBracket, hc.multiBracketAt_chebyshev _ c, LinkPoly.eval₂_T_one_eq_self]

/-- **The coloured bracket with one colour is the decorated bracket.**  For a planar code `D` and a
natural number `N`, the coloured bracket of `D` with the colour `N` on every component is the
bracket of the `N`-parallel of the same diagram decorated with the `N`-th idempotent. -/
theorem coloredBracket_eq_decoratedBracket (D : Canon.LinkDiagram) (h : D.IsPlanar) (N : ℕ) :
    (D.coloredBracket fun _ => (N : ℤ)) =
      LinkPoly.decoratedBracket (ofUnoriented D.toUnorientedDiagram h) N := by
  obtain ⟨ι, -, hc⟩ := exists_coloredBracket_eq_multiBracket D h
  rw [hc, LinkPoly.decoratedBracket]

/-- The coloured bracket of the translation of an oriented code with labelled darts is the
multi-bracket of the code, with the Chebyshev polynomials of the same colours. -/
theorem coloredBracket_toLinkDiagram (P : PD) (o : P.Orientation)
    (c : (P.toLinkDiagram o).Component → ℤ) :
    (P.toLinkDiagram o).coloredBracket c =
      LinkPoly.multiBracket P fun i =>
        Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c (P.componentEquiv o i)) := by
  rw [LinkPoly.multiBracket,
    (LinkPoly.cableBracketsAgree_toLinkDiagram P o).multiBracketAt_chebyshev,
    LinkPoly.eval₂_T_one_eq_self]

/-- **The decorated bracket of a code is the coloured bracket of its translation**, for every
orientation, with the same colour on all components. -/
theorem decoratedBracket_eq_coloredBracket (P : PD) (o : P.Orientation) (N : ℕ) :
    LinkPoly.decoratedBracket P N = (P.toLinkDiagram o).coloredBracket fun _ => (N : ℤ) := by
  rw [coloredBracket_toLinkDiagram, LinkPoly.decoratedBracket]

end Published3.Links

end
