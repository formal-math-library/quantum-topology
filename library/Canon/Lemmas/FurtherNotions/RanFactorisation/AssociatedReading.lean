import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingEdges

/-!
# Functors associated to a map, on sections given by points

Where the spaces over the operations depend only on the output, a section that is given by points
over the images of operations has values at the source and the target of a map, and the functors
associated to the map take the first to the second.

## Main results

* `FurtherNotions.areNaturallyEquivalent_reading`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {K : SSet.{w}} {d d' : D} (t : d ⟶ d')

/-- The start of the edge of a map. -/
theorem ι₀_whiskerLeft_edgeMk : ι₀ ≫ K ◁ SSet.yonedaEquiv.symm (nerve.edgeMk t).edge =
    lift (𝟙 K) (SSet.const (nerveEquiv.symm d)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₀, lift_snd_assoc, const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The end of the edge of a map. -/
theorem ι₁_whiskerLeft_edgeMk : ι₁ ≫ K ◁ SSet.yonedaEquiv.symm (nerve.edgeMk t).edge =
    lift (𝟙 K) (SSet.const (nerveEquiv.symm d')) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, whiskerLeft_snd, lift_snd, ι₁, lift_snd_assoc, const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

variable {π : O ⥤ FinPtd.{w}} {g : D ⥤ O} {B E W : SSet.{w}} [Quasicategory B]
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  (h : HasOnePosition (g ⋙ π)) {ζ : imagePoints g ω ⟶ K} (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)

/-- **Functors associated to a map** take a section given by points at its source to the one at its
target. -/
theorem areNaturallyEquivalent_reading (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    {s : sectionsAlong p a ⟶ fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm (g.obj d))}
    (hs : s ≫ (fibre _ _).ι =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm d)) ≫ reading ω β p a h ζ hζ)
    {s' : sectionsAlong p a ⟶ fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm (g.obj d'))}
    (hs' : s' ≫ (fibre _ _).ι =
      lift (𝟙 _) (SSet.const (nerveEquiv.symm d')) ≫ reading ω β p a h ζ hζ)
    {F : (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm (g.obj d)) : SSet.{w}) ⟶
      fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm (g.obj d'))}
    (hF : IsAssociatedFunctor (correspondenceFamily.proj ω β p) (nerve.edgeMk (g.map t)) F) :
    AreNaturallyEquivalent (s ≫ F) s' := by
  let y : (Δ[1] : SSet.{w}) ⟶ nerve D := SSet.yonedaEquiv.symm (nerve.edgeMk t).edge
  refine hF.areNaturallyEquivalent_comp_of_transformation
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart)
    (h := sectionsAlong p a ◁ y ≫ reading ω β p a h ζ hζ) ⟨?_, fun v => ?_⟩ ?_ ?_
  · rw [Category.assoc, reading_proj, whiskerLeft_snd_assoc]
    refine congrArg (snd _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl ?_)))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have e : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1])) =
        (((sectionsAlong p a).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) :
          (sectionsAlong p a ⊗ Δ[1] : SSet.{w}) _⦋1⦌) :=
      Prod.ext (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (sectionsAlong p a).map f.op v)
        (Subsingleton.elim _ _)) rfl
    refine Eq.mp (congrArg (IsCoCartesianEdge (correspondenceFamily.proj ω β p)) ?_)
      (isCoCartesianEdge_reading h hζ hW hO hp hpart v (y.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))))
    exact (congrArg ((sectionsAlong p a ◁ y ≫ reading ω β p a h ζ hζ).app _) e).symm
  · rw [hs, ← Category.assoc, ι₀_whiskerLeft_edgeMk]
  · rw [hs', ← Category.assoc, ι₁_whiskerLeft_edgeMk]

end FurtherNotions

end
