import Canon.Lemmas.Links2.FunctionSpectrum.Maps
import Canon.Lemmas.Links2.RepresentableGamma.Adjunction

/-!
# The maps to the spectrum of a Γ-space given by simplices

A simplex of a Γ-space `A` at `⟨r⟩` gives a map from the spectrum of the representable Γ-space `Γ^r`
to the spectrum of `A`.

## Main definitions

* `Published2.GammaAdjunction.classifyMap`: this map.
-/

universe u

open CategoryTheory HigherCat Opposite CobordismProgram MonoidalCategory CartesianMonoidalCategory
  Simplicial

noncomputable section

namespace Published2.GammaAdjunction

open RepresentableGamma functionSpectrum

variable {A B : SegalGamma ⥤ SSet.{u}}

/-- The map given by the image of a simplex under a map of Γ-spaces, on simplices. -/
theorem classify_map_app (g : A ⟶ B) {r : SegalGamma} {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    (classify ((g.app r).app k a) n).app l (x, κ) =
      ((deloopingSpectrumSSet.map g).app n).app l ((classify a n).app l (x, κ)) := by
  obtain ⟨_ | f⟩ := x
  · rfl
  · have h1 := NatTrans.naturality_apply (g.app r) (SSet.stdSimplex.objEquiv κ).op a
    have h2 := ConcreteCategory.congr_hom (congr_app (g.naturality f.down) l)
      ((A.obj r).map (SSet.stdSimplex.objEquiv κ).op a)
    exact congrArg (fun y => Quot.mk _ (some y)) ((congrArg ((B.map f.down).app l) h1).symm.trans
      h2.symm)

/-- The map to the spectrum of `A` given by a simplex of `A` at `⟨r⟩`. -/
def classifyMap {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) :
    spectrum.obj (op r) ⟶
      functionSpectrum (deloopingSpectrumSSet A) (SSet.stdSimplex.obj k.unop) :=
  ofValue (fun n => (β_ _ _).hom ≫ classify a n)
    (fun n => by
      ext l ⟨κ, _⟩
      rfl)
    (fun n => by
      ext l ⟨κ, x, e⟩
      exact classify_σ a n x κ e)

/-- Its values. -/
theorem value_classifyMap {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ) :
    value (classifyMap a) n = (β_ _ _).hom ≫ classify a n :=
  value_ofValue _ _ _ n

/-- The map given by a face or degeneracy of a simplex. -/
theorem classifyMap_face {r : SegalGamma} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (a : (A.obj r).obj k) :
    classifyMap ((A.obj r).map θ a) = classifyMap a ≫
      (functionSpectrumFunctor.obj (deloopingSpectrumSSet A)).map
        (SSet.stdSimplex.map θ.unop).op := by
  refine ext_value fun n => ?_
  refine (value_classifyMap _ n).trans (Eq.trans ?_ ((value_comp_map _ _ n).trans
    (congrArg (_ ≫ ·) (value_classifyMap a n))).symm)
  ext l ⟨κ, x⟩
  exact classify_face θ a n x κ

/-- The map given by the image of a simplex under a map of `Γ`. -/
theorem classifyMap_gamma {r r' : SegalGamma} (f : r ⟶ r') {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) :
    classifyMap ((A.map f).app k a) = spectrum.map f.op ≫ classifyMap a := by
  refine ext_value fun n => ?_
  refine (value_classifyMap _ n).trans (Eq.trans ?_ ((value_comp _ _ n).trans
    (congrArg (_ ≫ ·) (value_classifyMap a n))).symm)
  ext l ⟨κ, x⟩
  exact classify_gamma f a n x κ

/-- The map given by the image of a simplex under a map of Γ-spaces. -/
theorem classifyMap_map (g : A ⟶ B) {r : SegalGamma} {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) :
    classifyMap ((g.app r).app k a) = classifyMap a ≫
      (functionSpectrumFunctor.map (deloopingSpectrumSSet.map g)).app
        (op (SSet.stdSimplex.obj k.unop)) := by
  refine ext_value fun n => ?_
  refine (value_classifyMap _ n).trans (Eq.trans ?_ ((value_comp_app _ _ n).trans
    (congrArg (· ≫ _) (value_classifyMap a n))).symm)
  ext l ⟨κ, x⟩
  exact classify_map_app g a n x κ

end Published2.GammaAdjunction
