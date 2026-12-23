import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.SpacesStrictPullback
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint

/-!
# Small products of spaces

A product of a small family of Kan complexes is a Kan complex, and maps of every dimension into it
are the families of maps into the factors.  So it is a coproduct in the opposite simplicial
category, whose coherent nerve is the opposite of the infinity-category of spaces (Lurie, *Higher
topos theory*, Theorem 4.2.4.1).

## Main results

* `FoundationalLemmas.SigmaInfinity.kanComplex_pi`: small products of Kan complexes.
* `FoundationalLemmas.SigmaInfinity.hasColimitsOfShape_sigma_point_op_spaces`: small discrete
  diagrams have colimits in the opposite of spaces.
-/

universe w

open CategoryTheory Limits SSet Simplicial SimplicialCategory MonoidalCategory Opposite

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

open InfinityCat (HasColimitsOfShape)

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_pi {J : Type*} [Small.{w} J] (X : J → SSet.{w})
    [∀ j, KanComplex (X j)] : KanComplex (∏ᶜ X) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  choose σ hσ using fun j => KanComplex.hornFilling (hf.desc ≫ Pi.π X j)
  refine ⟨Pi.lift σ, fun k hk => Pi.hom_ext _ _ fun j => ?_⟩
  rw [Category.assoc, Pi.lift_π, ← horn.ι_ι i k hk, Category.assoc, ← hσ,
    ← Category.assoc, hf.ι_desc]

/-- **Small products of spaces**, as colimits in the opposite infinity-category. -/
theorem hasColimitsOfShape_sigma_point_op_spaces (J : Type (w + 1)) [Small.{w} J] :
    HasColimitsOfShape (∐ fun _ : J => (Δ[0] : SSet.{w + 1})) infinityCategoryOfSpaces.{w}.op := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory infinityCategoryOfSpaces.{w}.op := SSet.JoyalHorn.quasicategory_op
  let i : SimplicialNerve InfinityCat.Kan.{w}ᵒᵖ ≅ infinityCategoryOfSpaces.{w}.op :=
    CoherentNerve.opNerveIso InfinityCat.Kan.{w}
  have : Quasicategory (SimplicialNerve InfinityCat.Kan.{w}ᵒᵖ) :=
      InfinityCat.quasicategory_of_iso i.symm
  refine HasColimitsOfShape.of_iso i fun p => ?_
  let m : J → InfinityCat.Kan.{w}ᵒᵖ := fun j =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ => (Δ[0] : SSet.{w + 1})) j ≫ p)).obj ⟨⟨0⟩⟩
  have hp : ∀ j, Sigma.ι (fun _ => (Δ[0] : SSet.{w + 1})) j ≫ p =
      SSet.const (CoherentNerve.vertexOf (m j)) := fun j => by
    rw [← Equiv.apply_eq_iff_eq SSet.yonedaEquiv, yonedaEquiv_const]
    exact CoherentNerve.eq_vertexOf_obj _
  let X : J → SSet.{w} := fun j => (m j).unop.obj
  have : ∀ j, KanComplex (X j) := fun j => (m j).unop.property
  let P : InfinityCat.Kan.{w} := ⟨∏ᶜ X, kanComplex_pi X⟩
  let π : ∀ j, P ⟶ (m j).unop := fun j => ObjectProperty.homMk (Pi.π X j)
  have hπ : ∀ (y : InfinityCat.Kan.{w}ᵒᵖ) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom (op P) y).obj d) j =>
        CoherentNerve.sComp (CoherentNerve.constSimplex (π j).op d) x := by
    intro y d
    -- maps of dimension `d` into the product are the families of maps into the factors
    let G : SSet.{w} ⥤ Type w := ihom y.unop.obj ⋙ (evaluation _ (Type w)).obj d
    have hlim := isLimitFanMkObjOfIsLimit G X _ (productIsProduct X)
    have key : ∀ (j : J) (x : (sHom y.unop P).obj d),
        CoherentNerve.sComp x (CoherentNerve.constSimplex (π j) d) = G.map (Pi.π X j) x :=
      fun j x =>
        (CoherentNerve.eHomWhiskerLeft_app y.unop (π j) d x).symm
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · refine Concrete.isLimit_ext _ hlim _ _ fun j => ?_
      exact ((key j.as x).symm.trans (congrFun h j.as)).trans (key j.as x')
    · obtain ⟨x, hx, -⟩ := (Types.isLimit_iff _).1 ⟨hlim⟩
        (fun j => (show G.obj (X j.as) from z j.as)) (fun {a b} f => by
          obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
          simp; rfl)
      exact ⟨x, funext fun j => (key j x).trans (hx ⟨j⟩)⟩
  obtain ⟨c, hc⟩ := CoherentNerve.exists_isStronglyInitial_coproduct (fun j => (π j).op) hπ p hp
  obtain ⟨h, x, h₀, hx, rfl⟩ := InfinityCat.altSlice.exists_eq_coconeVertexOf c
  exact ⟨h, x, h₀,
    (InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hx).2 hc⟩

end FoundationalLemmas.SigmaInfinity

end
