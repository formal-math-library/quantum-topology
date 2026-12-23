import Canon.Lemmas.LanglandsStatement.Satake.Fusion.GrassmannianPrestack
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Sections over the powers of a curve cover their values

A section of `Gr_{T,X^J}` over `X^J` is a morphism of prestacks that is bijective on maps between
points.  It covers the locus of its values, and the restriction to the diagonal of a section over
`X²` covers the values over pairs of equal points.

## Main definitions and results

* `LanglandsStatement.powerSection_map_bijective`, `LanglandsStatement.coversLocus_powerSection`:
  for sections over `X^J`.
* `LanglandsStatement.diagonalSection`: the restriction of a section to the diagonal, with
  `LanglandsStatement.coversLocus_diagonalSection`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry.BeilinsonDrinfeld

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

section Power

variable {J : Type u} [Finite J]
  (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J)))))

/-- **A section over `X^J` is bijective on maps between points.** -/
theorem powerSection_map_bijective
    (a b : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (power X J))).obj) :
    Function.Bijective ((powerSection s).map : (a ⟶ b) → _) :=
  ⟨fun _ _ h => CategoryOfElements.ext _ _ _
    (congrArg (fun m : (powerSection s).obj a ⟶ (powerSection s).obj b => m.1) h), fun f =>
    ⟨CategoryOfElements.homMk _ _ f.1 <| by
      have h := congrArg Point.x f.2
      exact (congrArg (_ ≫ ·) (Category.comp_id a.2).symm).trans (h.trans (Category.comp_id b.2)),
    CategoryOfElements.ext _ _ _ rfl⟩⟩

/-- **A section over `X^J` covers the locus of its values.** -/
theorem coversLocus_powerSection :
    SatakeTheory.CoversLocus (powerSection s) (Set.range (powerSection s).obj) where
  mem b _ := ⟨b, rfl⟩
  exists_smooth := by
    rintro _ ⟨b, rfl⟩ _ p
    exact ⟨b, 𝟙 _, RingHom.Smooth.id _, p, rfl⟩

end Power

variable (s : TrivialisedTorsor.Class (torusScheme k M)
  (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool))))))

/-- The restriction to the diagonal of a section over `X²`. -/
def diagonalSection : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).toBasedCategory
    ⥤ᵇ (pairPrestack M X).toBasedCategory :=
  (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
    (tuple fun _ : ULift.{u} Bool => 𝟙 X))).comp (pairSection s)

/-- The two coordinates of a value over the diagonal. -/
theorem coord_diagonalSection (a : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).obj)
    (i : ULift.{u} Bool) : coord (Point.x ((diagonalSection s).obj a).2) i = a.2 := by
  have h {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ X) :
      coord ((x ≫ tuple fun _ : ULift.{u} Bool => 𝟙 X) ≫ 𝟙 _) i = x := by
    rw [Category.comp_id, coord_comp, coord_tuple, Category.comp_id]
  exact h a.2

/-- **On the diagonal a section covers its values over pairs of equal points.** -/
theorem coversLocus_diagonalSection : SatakeTheory.CoversLocus (diagonalSection s)
    {a | a ∈ Set.range (pairSection s).obj ∧
      coord (Point.x a.2) ⟨false⟩ = coord (Point.x a.2) ⟨true⟩} where
  mem b _ := ⟨⟨_, rfl⟩, (coord_diagonalSection s b _).trans (coord_diagonalSection s b _).symm⟩
  exists_smooth a ha := by
    have h {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ power X (ULift.{u} Bool))
        (hx : coord (x ≫ 𝟙 _) ⟨false⟩ = coord (x ≫ 𝟙 _) ⟨true⟩) :
        coord x ⟨false⟩ ≫ (tuple fun _ => 𝟙 X) = x := by
      rw [Category.comp_id] at hx
      refine power_hom_ext fun i => ?_
      rw [coord_comp, coord_tuple, Category.comp_id]
      obtain ⟨_ | _⟩ := i
      exacts [rfl, hx]
    obtain ⟨b, rfl⟩ : a ∈ Set.range (diagonalSection s).obj := by
      obtain ⟨⟨b, rfl⟩, hb⟩ := ha
      exact ⟨⟨b.1, coord b.2 ⟨false⟩⟩, congrArg (fun z => (pairSection s).obj ⟨b.1, z⟩) (h b.2 hb)⟩
    exact fun _ p => ⟨b, 𝟙 _, RingHom.Smooth.id _, p, rfl⟩

end LanglandsStatement

end
