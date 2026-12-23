import Canon.Lemmas.FoundationalLemmas.SpacesBinaryCoproduct
import Canon.Lemmas.HigherFusion.Condensation.SigmaSpace
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.SpacesDiscreteReflection
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint

/-!
# The discretisation of spaces preserves coproducts

Connected components take a disjoint union of Kan complexes to the disjoint union of the sets of
components, so replacing a space by the discrete space of its components carries the strict
coproducts of small families to strict coproducts, and preserves their colimits in the
infinity-category of spaces.

## Main results

* `FoundationalLemmas.SigmaInfinity.preservesColimitsOfShape_sset_discreteComponents`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  InfinityCat CoherentNerve DerivedGeometry

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- The discretisation of a map is the constant map of its components. -/
theorem underlying_discreteComponents_map {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y) :
    (CoherentNerve.underlying discreteComponents).map f =
      discreteKanComplex.map (componentsFunctor.map f) := by
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  change constSimplex (discreteKanComplex.map (vertexComponents (homEquiv' X Y f))) (op ⦋0⦌) = _
  rw [constSimplex_zero]
  refine congrArg (fun k => homEquiv' _ _ (discreteKanComplex.map k)) ?_
  ext c
  induction c using π₀.rec with
  | mk a => exact (vertexComponents_mk _ a).trans (image_eq_mapπ₀ _ a)

/-- The components of a disjoint union are those of the members. -/
theorem bijective_mapπ₀_sigmaSpace {T : Type u} (X : T → SSet.{u}) :
    Function.Bijective fun c : Σ t, π₀ (X t) => mapπ₀ (HigherFusion.sigmaSpace.ι X c.1) c.2 := by
  let back : π₀ (HigherFusion.sigmaSpace X) → Σ t, π₀ (X t) :=
    π₀.lift (fun a => ⟨a.1, π₀.mk a.2⟩) fun a b e => by
      obtain ⟨⟨t, x⟩, rfl, rfl⟩ := e
      exact congrArg (Sigma.mk (β := fun s => π₀ (X s)) t)
        (π₀.sound (Edge.mk x rfl rfl))
  refine Function.bijective_iff_has_inverse.2 ⟨back, fun ⟨t, c⟩ => ?_, fun c => ?_⟩
  · induction c using π₀.rec with
    | mk a => rfl
  · induction c using π₀.rec with
    | mk a => rfl

/-- A disjoint union of Kan complexes is a strict coproduct. -/
theorem bijective_sComp_sigmaSpace_ι {T : Type u} (m : T → InfinityCat.Kan.{u})
    (hK : SSet.KanComplex (HigherFusion.sigmaSpace fun t => (m t).obj))
    (y : InfinityCat.Kan.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (sHom (⟨_, hK⟩ : InfinityCat.Kan.{u}) y).obj d) t =>
      sComp (constSimplex (ObjectProperty.homMk
        (HigherFusion.sigmaSpace.ι (fun t => (m t).obj) t) : m t ⟶ ⟨_, hK⟩) d) x := by
  refine ⟨fun x x' h => ?_, fun z => ?_⟩
  · refine Functor.functorHom_ext fun c f => ?_
    ext ⟨t, a⟩
    exact congrArg (fun ψ : (sHom (m t) y).obj d => ψ.app c f a) (congrFun h t)
  · refine ⟨(show (sHom (⟨HigherFusion.sigmaSpace fun t => (m t).obj, hK⟩ :
        InfinityCat.Kan.{u}) y).obj d from
      { app := fun c f => ↾fun a => (show (sHom (m a.1) y).obj d from z a.1).app c f a.2
        naturality := fun {c c'} g f => by
          ext ⟨t, a⟩
          exact ConcreteCategory.congr_hom
            ((show (sHom (m t) y).obj d from z t).naturality g f) a }), ?_⟩
    funext t
    refine Functor.functorHom_ext fun c f => ?_
    ext a
    rfl

/-- Discrete spaces take a disjoint union of sets to a strict coproduct. -/
theorem bijective_sComp_discreteKanComplex {J : Type*} {M : J → Type u} {N : Type u}
    (g : ∀ j, M j → N) (hg : Function.Bijective fun b : Σ j, M j => g b.1 b.2)
    (y : InfinityCat.Kan.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : (sHom (discreteKanComplex.obj N) y).obj d) j =>
      sComp (constSimplex (discreteKanComplex.map (↾(g j))) d) x := by
  refine ⟨fun x x' h => ?_, fun z => ?_⟩
  · refine Functor.functorHom_ext fun c f => ?_
    ext b
    obtain ⟨⟨t, a⟩, rfl⟩ := hg.2 b
    exact congrArg (fun ψ : (sHom (discreteKanComplex.obj (M t)) y).obj d => ψ.app c f a)
      (congrFun h t)
  · let σ := (Equiv.ofBijective _ hg).symm
    let w : ∀ b : Σ j, M j, ∀ c, (d ⟶ c) → y.obj.obj c := fun b c f =>
      (show (sHom (discreteKanComplex.obj (M b.1)) y).obj d from z b.1).app c f b.2
    refine ⟨(show (sHom (discreteKanComplex.obj N) y).obj d from
      { app := fun c f => ↾fun b => w (σ b) c f
        naturality := fun {c c'} g' f => by
          ext b
          exact ConcreteCategory.congr_hom
            ((show (sHom (discreteKanComplex.obj (M (σ b).1)) y).obj d from
              z (σ b).1).naturality g' f) (σ b).2 }), ?_⟩
    funext j
    refine Functor.functorHom_ext fun c f => ?_
    ext a
    exact congrArg (fun b => w b c f) ((Equiv.ofBijective _ hg).symm_apply_apply ⟨j, a⟩)

/-- **The discretisation preserves the coproducts of small families of spaces.** -/
theorem preservesColimitsOfShape_sset_discreteComponents (S : Type (u + 1)) [Small.{u} S] :
    PreservesColimitsOfShape (DiscreteDiagram.sset S) (mapOfEnriched discreteComponents.{u}) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  let J := ULift.{u + 1} (Shrink.{u} S)
  obtain ⟨e⟩ := FoundationalLemmas.nonempty_sigmaPoint_iso_sset.{u + 1} J
  let e' : DiscreteDiagram.sset S ≅ DiscreteDiagram.sset J :=
    (Functor.const SimplexCategoryᵒᵖ).mapIso ((equivShrink S).trans Equiv.ulift.symm).toIso
  refine preservesColimitsOfShape_of_iso_shape (e' ≪≫ e.symm) ?_
  refine (preservesColimitsOfShape_iff_postcomp _).2 fun p c hc => ?_
  have := altSlice.quasicategory (p ≫ mapOfEnriched discreteComponents.{u})
  let m : J → InfinityCat.Kan.{u} := fun s =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ => (Δ[0] : SSet.{u + 1})) s ≫ p)).obj ⟨⟨0⟩⟩
  have hm : ∀ s, Sigma.ι (fun _ => (Δ[0] : SSet.{u + 1})) s ≫ p =
      SSet.const (CoherentNerve.vertexOf (m s)) := fun s => by
    rw [← Equiv.apply_eq_iff_eq SSet.yonedaEquiv, yonedaEquiv_const]
    exact KanNerveConstColimit.eq_vertexOf _
  let X : Shrink.{u} S → SSet.{u} := fun t => (m ⟨t⟩).obj
  have : ∀ t, SSet.KanComplex (X t) := fun t => (m ⟨t⟩).property
  let P : InfinityCat.Kan.{u} := ⟨HigherFusion.sigmaSpace X, inferInstanceAs (SSet.KanComplex _)⟩
  let inc : ∀ s, m s ⟶ P := fun s => ObjectProperty.homMk (HigherFusion.sigmaSpace.ι X s.down)
  have hinc : ∀ (y : InfinityCat.Kan.{u}) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom P y).obj d) s => sComp (constSimplex (inc s) d) x := fun y d => by
    have h := bijective_sComp_sigmaSpace_ι (fun t => m ⟨t⟩) P.property y d
    exact ⟨fun x x' e => h.1 (funext fun t => congrFun e ⟨t⟩),
      fun z => (h.2 fun t => z ⟨t⟩).imp fun x hx => funext fun s => congrFun hx s.down⟩
  have hσ := bijective_mapπ₀_sigmaSpace X
  have hinc' : ∀ (y : InfinityCat.Kan.{u}) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom (discreteComponents.obj P) y).obj d) s =>
        sComp (constSimplex ((CoherentNerve.underlying discreteComponents).map (inc s)) d) x := by
    intro y d
    simp only [underlying_discreteComponents_map]
    have h := bijective_sComp_discreteKanComplex
      (fun t c => mapπ₀ (HigherFusion.sigmaSpace.ι X t) c) hσ y d
    exact ⟨fun x x' e => h.1 (funext fun t => congrFun e ⟨t⟩),
      fun z => (h.2 fun t => z ⟨t⟩).imp fun x hx => funext fun s => congrFun hx s.down⟩
  obtain ⟨c₀, h₀, h₀'⟩ := hasPreservedColimit_coproduct discreteComponents inc hinc hinc' p hm
  exact h₀.app_of_app h₀' hc

end FoundationalLemmas.SigmaInfinity

end
