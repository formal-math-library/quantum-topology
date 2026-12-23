/-
Cobordisms of drawn links whose values keep a part of the plane.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MirrorValues
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OutsideColours

/-!
# Values that keep a part of the plane

Some cobordisms of drawn links have values that agree on homology with equivalences that keep what
lies over a part of the plane, with its winding colours.  So do their stacks and the cobordisms
isotopic to them.

## Main definitions

* `KhRTwo.IsKeptOver S E`: the cobordism `E` has such a value.

## Main results

* `KhRTwo.IsKeptOver.stack`, `KhRTwo.IsKeptOver.of_isotopicB`.
* `KhRTwo.isKeptOver_of_isOutsideEquiv`: cobordisms that rest outside a disc.
-/

open Canon (roundDisc openRoundDisc)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open FoamCat (DrawnLink planeProj)
open FurtherProofs.LasagnaAlgebra
open Set

noncomputable section

namespace KhRTwo

variable {X Y Z : DrawnLink} {S : Set (ℝ × ℝ)}

/-- The cobordism has a value on homology that is an equivalence and keeps what lies over the part
`S` of the plane, and the winding colours there are the same. -/
structure IsKeptOver (S : Set (ℝ × ℝ)) (E : Knot.LinkCobordism X.link Y.link) : Prop where
  exists_value : ∃ F F', HasMirrorValue E F ∧
    IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) S F F'
  colour : ∀ y ∈ S, ∀ q q', IsOver (mirrorDrawn X) q y → IsOver (mirrorDrawn Y) q' y →
    windingColour (mirrorDrawn Y) q' = windingColour (mirrorDrawn X) q

namespace IsKeptOver

theorem mono {E : Knot.LinkCobordism X.link Y.link} (h : IsKeptOver S E) {S' : Set (ℝ × ℝ)}
    (hS : S' ⊆ S) : IsKeptOver S' E := by
  obtain ⟨⟨F, F', h1, h2⟩, h3⟩ := h
  exact ⟨⟨F, F', h1, h2.mono hS⟩, fun y hy => h3 y (hS hy)⟩

theorem of_isotopicB {E E' : Knot.LinkCobordism X.link Y.link} (h : IsKeptOver S E)
    (hE : E'.IsotopicB E) : IsKeptOver S E' := by
  obtain ⟨⟨F, F', h1, h2⟩, h3⟩ := h
  exact ⟨⟨F, F', h1.of_isotopicB hE, h2⟩, h3⟩

theorem stack {E : Knot.LinkCobordism X.link Y.link} {E' : Knot.LinkCobordism Y.link Z.link}
    (h : IsKeptOver S E) (h' : IsKeptOver S E') : IsKeptOver S (E.stack E') := by
  obtain ⟨⟨F, F', h1, h2⟩, h3⟩ := h
  obtain ⟨⟨G, G', h1', h2'⟩, h3'⟩ := h'
  refine ⟨⟨_, _, h1.stack h1', h2.trans (k := Equiv.refl _) (by simpa using h2')⟩,
    fun y hy q q'' hq hq'' => ?_⟩
  obtain ⟨q', hq'⟩ := h2.matches_to.arc y hy q hq
  exact (h3' y hy q' q'' hq' hq'').trans (h3 y hy q q' hq hq')

end IsKeptOver

/-- **Cobordisms that rest off a closed part of the plane** have the same links there. -/
theorem agreesOn_of_rest {E : Knot.LinkCobordism X.link Y.link} {K : Set (ℝ × ℝ)} (hK : IsClosed K)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ K →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    (mirrorDrawn X).link.AgreesOn (mirrorDrawn Y).link Kᶜ := by
  refine agreesOn_of_resting (T := (mirrorCobordism E).toSlab) hK.isOpen_compl fun t ht x hx => ?_
  refine Iff.trans ⟨fun hz => hz.1, fun hz => ⟨hz, ht.1, ht.2⟩⟩
    ((hrest t ht (Knot.mirrorMap x) hx).trans ?_)
  exact (mem_carrier_mirror X.link x).symm.trans
    (Set.ext_iff.1 (Knot.Link.image_toPeriodOne X.link.mirror) x).symm

/-- **Cobordisms that rest outside a disc** have the same links and winding colours there, so only
the equivalence is to be known. -/
theorem isKeptOver_of_isOutsideEquiv {E : Knot.LinkCobordism X.link Y.link} {c : ℝ × ℝ} {r₀ r₁ : ℝ}
    (h₀ : 0 ≤ r₀) (h : r₀ < r₁) (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc c r₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hval : ∃ ψ F F', (mirrorCobordism E).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
        (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      EqOnHomology ℤ F (formalChains ℤ ψ) ∧
      IsOutsideEquiv (mirrorDrawn X) (mirrorDrawn Y) (Equiv.refl _) (roundDisc c r₁)ᶜ F F') :
    IsKeptOver (roundDisc c r₁)ᶜ E := by
  obtain ⟨ψ, F, F', h1, h2, h3⟩ := hval
  refine ⟨⟨F, F', ⟨h3.comm_to, ψ, h1, h2⟩, h3⟩, fun y hy q q' hq hq' =>
    windingColour_eq_of_agreesOn (h₀.trans h.le) ((agreesOn_of_rest
      (isClosed_le (by fun_prop) continuous_const : IsClosed (roundDisc c r₀)) hrest).mono
        (compl_subset_compl.2 ?_)) hy hq hq'⟩
  exact fun x hx => lt_of_le_of_lt (α := ℝ) hx (pow_lt_pow_left₀ h h₀ two_ne_zero)

end KhRTwo

end
