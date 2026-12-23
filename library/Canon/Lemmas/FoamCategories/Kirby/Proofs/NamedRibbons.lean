/-
Every framed tangle in the cube with named closed components has a diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.Proofs.FramedReidemeister
import Canon.Lemmas.Links2.Proofs.RibbonTangles.NamedRibbons

/-!
# Diagrams of framed tangles with named components

A framed tangle in the cube is a ribbon diagram without coupons.  Its closed components have names
when each of `r` colours is the colour of exactly one closed ribbon and there are no other closed
ribbons.  Every such framed tangle is drawn by a diagram `FoamCat.FramedTangle`, and by exactly one
up to framed isotopy.

## Main results

* `FoamCat.FramedTangle.existsUnique_isDeformableTo_iff`: framed tangles in space and diagrams.
-/

open CategoryTheory RibbonDiagramB.OtherBridge
open Published2.Links.RibbonTangles
open RibbonDiagramB (boundary)

universe v u

noncomputable section

namespace FoamCat.FramedTangle

variable {r : ℕ} {s t : List Bool} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {F : Option (Fin r) → C}

/-- The drawing of a diagram has named ribbons. -/
theorem hasNamedRibbons_iff_hasNamedCurves (hF : F.Injective)
    {T : Canon.SlicedTangle (Option (Fin r)) (Canon.SlicedTangle.NoCoupon (Option (Fin r)))
      (s.map fun b => (none, b)) (t.map fun b => (none, b))}
    {D : RibbonGraphB.Diagram (boundary (endRow F s)) (boundary (endRow F t))}
    (hD : D.figure = (tangle F (ends_endRow F s) (ends_endRow F t) T).figure) :
    HasNamedRibbons F D ↔ Published2.Links.SlicedTangle.HasNamedCurves T.slices := by
  have h : ∀ s : List Bool, endRow F s = nest ((s.map fun b => ((none : Option (Fin r)), b)).map
      (Prod.map F id)) := fun s => congrArg nest (by rw [List.map_map]; rfl)
  exact hasNamedRibbons_iff hF (by aesop) (h s) (h t) hD

/-- **Framed tangles in space and their diagrams.**  A ribbon diagram `D` in the cube whose ends
have the colour `F none` is drawn by a diagram, up to isotopy, exactly when it is a framed tangle
with `r` named closed components: there are no coupons, and the closed ribbons are numbered such
that the ribbon number `i` has the colour `F (some i)`.  The diagram is then unique up to framed
isotopy. -/
theorem existsUnique_isDeformableTo_iff (hF : F.Injective)
    {D : RibbonGraphB.Diagram (boundary (endRow F s)) (boundary (endRow F t))} :
    (∃! q : Quot (@IsFramedIsotopic r s t), ∃ T E, Quot.mk _ T = q ∧
      E.figure = (T.picture F).figure ∧ D.IsDeformableTo E) ↔
        D.graph.coupons = 0 ∧ ∃ e : Fin r ≃ {ρ // D.graph.annular ρ = true},
          ∀ i, D.colouring.ribbon (e i) = F (some i) := by
  constructor
  · rintro ⟨_, ⟨T, E, -, hE, h⟩, -⟩
    exact (hasNamedRibbons_iff_of_isDeformableTo h).2
      ((hasNamedRibbons_iff_hasNamedCurves hF hE).2
        (Published2.Links.SlicedTangle.framedTangleEquiv s t T).2)
  · intro h
    have hc : ∀ ρ, D.colouring.ribbon ρ ∈ Set.range F := fun ρ => by
      obtain ⟨h0, e, he⟩ := h
      by_cases hρ : D.graph.annular ρ = true
      · obtain ⟨i, hi⟩ := e.surjective ⟨ρ, hρ⟩
        exact ⟨some i, by rw [← he i, hi]⟩
      · rcases ribbon_mem_endColours h0 (Bool.eq_false_of_not_eq_true hρ) with
          ⟨a, ha, e⟩ | ⟨a, ha, e⟩
        all_goals
          rw [endRow, ends_nest] at ha
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
          exact ⟨none, e⟩
    obtain ⟨T, E, hE, hDE⟩ := exists_isDeformableTo_tangle hF (ends_endRow F s) (ends_endRow F t)
      h.1 hc
    have hT := (hasNamedRibbons_iff_hasNamedCurves hF hE).1
      ((hasNamedRibbons_iff_of_isDeformableTo hDE).1 h)
    obtain ⟨T, rfl⟩ : ∃ T', (Published2.Links.SlicedTangle.framedTangleEquiv s t T').1 = T :=
      ⟨(Published2.Links.SlicedTangle.framedTangleEquiv s t).symm ⟨T, hT⟩, by simp⟩
    refine ⟨Quot.mk _ T, ⟨T, E, rfl, hE, hDE⟩, ?_⟩
    rintro _ ⟨T', E', rfl, hE', hDE'⟩
    exact Quot.sound ((isFramedIsotopic_iff_isDeformableTo hF hE' hE).2 (hDE'.symm.trans hDE))

end FoamCat.FramedTangle

end
