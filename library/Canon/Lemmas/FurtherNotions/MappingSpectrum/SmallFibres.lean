import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy

/-!
# Few twisted arrows between given simplices

A map from a small simplicial set to spaces or to spectra is determined up to a small set of choices
by its values at the vertices.  So the twisted arrows of spectra between given simplices form small
sets, as those of a small infinity-category do.

See more: Lurie, *Higher topos theory*, Section 5.4.1.

## Main results

* `FurtherNotions.MappingSpectrum.small_maps_spectra`
* `FurtherNotions.MappingSpectrum.small_fibre_twistedDiagonal_spectra`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityCat InfinityFoundations CoherentNerve.Subdiagram

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- Twisted arrows with the same ends have the same vertices. -/
theorem map_const_eq_of_twistedDiagonal {C : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {x y : (edgewiseSubdivision.obj C).obj d}
    (h : C.twistedDiagonal.app d x = C.twistedDiagonal.app d y)
    (p : Fin ((SimplexCategory.edgewise.obj d.unop).len + 1)) :
    C.map (SimplexCategory.const ⦋0⦌ _ p).op x = C.map (SimplexCategory.const ⦋0⦌ _ p).op y := by
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := SimplexCategory.exists_copy p
  · have h₁ := congrArg (fun z : C.obj (op (SimplexCategory.rev.obj d.unop)) =>
      C.map (SimplexCategory.const ⦋0⦌ _ a.rev).op z) (congrArg Prod.fst h)
    exact (C.map_comp_apply _ _ x).trans (h₁.trans (C.map_comp_apply _ _ y).symm)
  · have h₁ := congrArg (fun z : C.obj d => C.map (SimplexCategory.const ⦋0⦌ _ a).op z)
      (congrArg Prod.snd h)
    exact (C.map_comp_apply _ _ x).trans (h₁.trans (C.map_comp_apply _ _ y).symm)

/-- Small simplicial sets have a small set of maps to spaces with given values at the vertices. -/
theorem small_maps_spaces {Z : SSet.{w + 1}} (hZ : ∀ n, Small.{w} (Z.obj n))
    (v : Z _⦋0⦌ → infinityCategoryOfSpaces.{w} _⦋0⦌) :
    Small.{w} {f : Z ⟶ infinityCategoryOfSpaces.{w} // ∀ z, f.app _ z = v z} := by
  let V : Set InfinityCat.Kan.{w} := Set.range fun z =>
    EnrichedFunctor.obj (show EnrichedFunctor SSet.{w}
      (SimplicialThickening (ULift.{w} (Fin 1))) InfinityCat.Kan.{w} from v z) ⟨ULift.up 0⟩
  have := hZ (op ⦋0⦌)
  have : Small.{w} V := small_range _
  have := small_diagrams hZ V
  exact small_of_injective (β := {p : Z ⟶ SimplicialNerve InfinityCat.Kan.{w} //
    ∀ a, objAt p a ∈ V}) (f := fun f => ⟨(f.1 :), fun a => ⟨a, congrArg
      (fun q => EnrichedFunctor.obj (show EnrichedFunctor SSet.{w}
        (SimplicialThickening (ULift.{w} (Fin 1))) InfinityCat.Kan.{w} from q) ⟨ULift.up 0⟩)
          (f.2 a).symm⟩⟩) fun f g h =>
      Subtype.ext (congrArg Subtype.val h :)

/-- The values at the vertices of a map out of a product. -/
theorem uncurry_app_vertex {K X Z : SSet.{u}} (f : Z ⟶ (ihom K).obj X) (k : K _⦋0⦌) (z : Z _⦋0⦌) :
    (uncurry f).app (op ⦋0⦌) (k, z) = (evalAt X k).app _ (f.app _ z) := by
  rw [uncurry_eq]
  change ((ihom.ev K).app X).app (op ⦋0⦌) (k, f.app _ z) =
    ((ihom.ev K).app X).app (op ⦋0⦌) ((SSet.const k).app _ (f.app _ z), f.app _ z)
  rw [SSet.const_app_vertex]

/-- Few maps with given values at the vertices: this property passes to functors out of a small
simplicial set. -/
theorem small_maps_functors {X K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    (hX : ∀ {Z : SSet.{u}}, (∀ n, Small.{w} (Z.obj n)) → ∀ v : Z _⦋0⦌ → X _⦋0⦌,
      Small.{w} {f : Z ⟶ X // ∀ z, f.app _ z = v z})
    {Z : SSet.{u}} (hZ : ∀ n, Small.{w} (Z.obj n)) (v : Z _⦋0⦌ → ((ihom K).obj X) _⦋0⦌) :
    Small.{w} {f : Z ⟶ (ihom K).obj X // ∀ z, f.app _ z = v z} := by
  have := hX (Z := K ⊗ Z) (fun n => by
    have := hK n
    have := hZ n
    exact small_prod (α := K.obj n) (β := Z.obj n))
    fun a => (evalAt X a.1).app _ (v a.2)
  exact small_of_injective (f := fun f => (⟨uncurry f.1, fun a => by
    rw [← f.2]
    exact uncurry_app_vertex _ _ _⟩ : {f : K ⊗ Z ⟶ X // ∀ a, f.app _ a =
      (evalAt X a.1).app _ (v a.2)})) fun f g h =>
    Subtype.ext (uncurry_injective (congrArg Subtype.val h))

/-- Few maps with given values at the vertices: this property passes to subcomplexes. -/
theorem small_maps_subcomplex {X : SSet.{u}} (S : X.Subcomplex)
    (hX : ∀ {Z : SSet.{u}}, (∀ n, Small.{w} (Z.obj n)) → ∀ v : Z _⦋0⦌ → X _⦋0⦌,
      Small.{w} {f : Z ⟶ X // ∀ z, f.app _ z = v z})
    {Z : SSet.{u}} (hZ : ∀ n, Small.{w} (Z.obj n)) (v : Z _⦋0⦌ → (S : SSet.{u}) _⦋0⦌) :
    Small.{w} {f : Z ⟶ (S : SSet.{u}) // ∀ z, f.app _ z = v z} := by
  have := hX hZ fun z => S.ι.app _ (v z)
  exact small_of_injective (f := fun f => (⟨f.1 ≫ S.ι, fun z => congrArg (S.ι.app _) (f.2 z)⟩ :
    {f : Z ⟶ X // ∀ z, f.app _ z = S.ι.app _ (v z)})) fun f g h =>
    Subtype.ext ((cancel_mono S.ι).1 (congrArg Subtype.val h))

/-- **Small simplicial sets have a small set of maps to spectra with given values at the
vertices.** -/
theorem small_maps_spectra {Z : SSet.{w + 1}} (hZ : ∀ n, Small.{w} (Z.obj n))
    (v : Z _⦋0⦌ → spectra.{w} _⦋0⦌) : Small.{w} {f : Z ⟶ spectra.{w} // ∀ z, f.app _ z = v z} :=
  small_maps_subcomplex _ (small_maps_functors FoundationalLemmas.SigmaInfinity.small_staircase
    (small_maps_subcomplex _ (small_maps_functors (small_obj_stdSimplex 1) small_maps_spaces))) hZ v

/-- When there are few maps with given values at the vertices, there are few twisted arrows between
given simplices. -/
theorem small_fibre_twistedDiagonal {X : SSet.{u}}
    (hX : ∀ {Z : SSet.{u}}, (∀ n, Small.{w} (Z.obj n)) → ∀ v : Z _⦋0⦌ → X _⦋0⦌,
      Small.{w} {f : Z ⟶ X // ∀ z, f.app _ z = v z})
    (d : SimplexCategoryᵒᵖ) (t : (X.op ⊗ X).obj d) :
    Small.{w} {x : (edgewiseSubdivision.obj X).obj d // X.twistedDiagonal.app d x = t} := by
  by_cases h : Nonempty {x : (edgewiseSubdivision.obj X).obj d // X.twistedDiagonal.app d x = t}
  · obtain ⟨y⟩ := h
    let E := SimplexCategory.edgewise.obj d.unop
    let f (x : (edgewiseSubdivision.obj X).obj d) : SSet.stdSimplex.obj E ⟶ X :=
      SSet.yonedaEquiv.symm x
    have := hX (Z := SSet.stdSimplex.obj E) (fun n => small_obj_stdSimplex E.len n)
      fun z => (f y.1).app _ z
    refine small_of_injective (f := fun x => (⟨f x.1, fun z => ?_⟩ :
      {g : SSet.stdSimplex.obj E ⟶ X // ∀ z : (SSet.stdSimplex.obj E : SSet.{u}) _⦋0⦌,
        g.app _ z = (f y.1).app _ z})) fun x x' hx =>
        Subtype.ext ((SSet.yonedaEquiv (X := X) (n := E)).symm.injective
          (congrArg Subtype.val hx :))
    obtain ⟨p, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    exact map_const_eq_of_twistedDiagonal (x.2.trans y.2.symm) p
  · have := not_nonempty_iff.1 h
    infer_instance

/-- **The twisted arrows of spectra between given simplices form a small set.** -/
theorem small_fibre_twistedDiagonal_spectra (d : SimplexCategoryᵒᵖ)
    (t : (spectra.{w}.op ⊗ spectra.{w}).obj d) :
    Small.{w} {x : (edgewiseSubdivision.obj spectra.{w}).obj d //
      spectra.{w}.twistedDiagonal.app d x = t} :=
  small_fibre_twistedDiagonal small_maps_spectra d t

end FurtherNotions.MappingSpectrum
