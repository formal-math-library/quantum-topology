import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.ModuleUnit.LiftsOverAlgebra
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows

/-!
# The domain of bilinear functors out of the algebra and a module

For a symmetric monoidal infinity-category `q` and a module `(s, r)` over it, the domain of the
bilinear functors out of `q`, as a module over itself, and the module is a coCartesian fibration
over the sets with two marked points: it is the base change of the map of the module to the
algebra along that of the first variable.

## Main definitions and results

* `InfinityCat.selfModule.isCoCartesianEdge_toBase_iff`: the coCartesian edges of `q` over itself.
* `InfinityCat.selfDomain`, `InfinityCat.selfDomain.isPullback`.
* `InfinityCat.selfDomain.isCoCartesianFibration`, `InfinityCat.selfDomain.isCoCartesianEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)

namespace selfModule

/-- The module is the coCartesian edges over forgetting the marked point. -/
theorem toBase_eq :
    toBase q = TransformationArrows.toBase q MarkedFin.forgetMarked :=
  rfl

/-- The edge of an object of the module. -/
theorem arrow_eq : arrow q = TransformationArrows.arrow q MarkedFin.forgetMarked :=
  rfl

/-- The edge of an object of the module as a homotopy, ending at its image in the algebra. -/
noncomputable abbrev homotopy : selfModule q ⊗ Δ[1] ⟶ V :=
  TransformationArrows.homotopy q MarkedFin.forgetMarked

/-- The end of the edge is the image in the algebra. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy q = toAlgebra q :=
  TransformationArrows.ι₁_homotopy q MarkedFin.forgetMarked

/-- The map of the module to the algebra lies over forgetting the marked point. -/
theorem toAlgebra_comp : toAlgebra q ≫ q = toBase q ≫ NMarked.collapse := by
  rw [← ι₁_homotopy, Category.assoc]
  refine (congrArg (ι₁ ≫ ·)
    (TransformationArrows.homotopy_comp q MarkedFin.forgetMarked)).trans ?_
  rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
  rfl

variable {q}

/-- An edge of the module is coCartesian exactly when its marked source is. -/
theorem isCoCartesianEdge_toBase_iff (hq : IsCoCartesianFibration q)
    (e : (selfModule q) _⦋1⦌) :
    IsCoCartesianEdge (toBase q) e ↔
      IsCoCartesianEdge q ((arrow q ≫ arrowEnd V 0).app _ e) :=
  TransformationArrows.isCoCartesianEdge_toBase_iff hq e

/-- The map to the algebra preserves coCartesian edges. -/
theorem isCoCartesianEdge_toAlgebra (hq : IsCoCartesianFibration q) {e : (selfModule q) _⦋1⦌}
    (he : IsCoCartesianEdge (toBase q) e) : IsCoCartesianEdge q ((toAlgebra q).app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  rw [isCoCartesianEdge_toBase_iff hq] at he
  replace he : IsCoCartesianEdge q ((ι₀ ≫ homotopy q).app _ e) :=
    (congrArg (fun φ : selfModule q ⟶ V => IsCoCartesianEdge q (φ.app _ e))
      (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked)).mpr he
  rw [← ι₁_homotopy]
  exact isCoCartesianEdge_app_end hq.1 (homotopy q) e he
    (TransformationArrows.isCoCartesianEdge_homotopy q _)

end selfModule

/-- The domain of the bilinear functors out of `q` over itself and a module. -/
noncomputable abbrev selfDomain : SSet.{u} :=
  modulePairs (selfModule.toBase q) (selfModule.toAlgebra q) s r

namespace selfDomain

/-- The first variable. -/
noncomputable abbrev fstVar : selfDomain q s r ⟶ selfModule q :=
  bilinearDomain.fstVar (selfModule.toBase q) (selfModule.toAlgebra q) s r

/-- The second variable. -/
noncomputable abbrev sndVar : selfDomain q s r ⟶ M :=
  bilinearDomain.sndVar (selfModule.toBase q) (selfModule.toAlgebra q) s r

/-- The set with two marked points. -/
noncomputable abbrev toBase : selfDomain q s r ⟶ NMarked.{u} (Fin 2) :=
  bilinearDomain.toBase (selfModule.toBase q) (selfModule.toAlgebra q) s r

/-- The image in the algebra. -/
noncomputable abbrev toAlgebra : selfDomain q s r ⟶ V :=
  bilinearDomain.toAlgebra (selfModule.toBase q) (selfModule.toAlgebra q) s r

/-- The first variable read over two marked points. -/
noncomputable abbrev fstOver :
    selfDomain q s r ⟶ pullback (selfModule.toBase q) (NMarked.relabel NMarked.keepFst) :=
  pullback.fst _ _

/-- What the second variable lies over, from the first. -/
noncomputable def algebraOfFirst :
    pullback (selfModule.toBase q) (NMarked.relabel NMarked.keepFst) ⟶ algebraOverMarked q Unit :=
  pullback.lift (pullback.fst _ _ ≫ selfModule.toAlgebra q)
    (pullback.snd _ _ ≫ NMarked.relabel NMarked.keepSnd) (by
    rw [Category.assoc, selfModule.toAlgebra_comp, pullback.condition_assoc, Category.assoc]
    refine congrArg (pullback.snd _ _ ≫ ·) ?_
    exact congrArg nerveMap ((MarkedFin.relabel_collapse NMarked.keepFst).trans
      (MarkedFin.relabel_collapse NMarked.keepSnd).symm))

variable {q s r} (h : IsCommutativeModule q s r)
include h

/-- The domain is a base change of the map of the module to the algebra. -/
theorem isPullback :
    IsPullback (sndVar q s r) (fstOver q s r) h.toAlgebraOver (algebraOfFirst q) :=
  bilinearDomain.isPullback_variables (selfModule.toAlgebra_comp q) h

/-- An edge of the domain is coCartesian when both variables of it are. -/
theorem isCoCartesianEdge {e : (selfDomain q s r) _⦋1⦌}
    (h₁ : IsCoCartesianEdge (selfModule.toBase q) ((fstVar q s r).app _ e))
    (h₂ : IsCoCartesianEdge s ((sndVar q s r).app _ e)) :
    IsCoCartesianEdge (toBase q s r) e :=
  bilinearDomain.isCoCartesianEdge_of_variables (selfModule.toAlgebra_comp q) h h₁ h₂

/-- The domain is a coCartesian fibration over the sets with two marked points. -/
theorem isCoCartesianFibration : IsCoCartesianFibration (toBase q s r) :=
  bilinearDomain.isCoCartesianFibration_toBase (selfModule.toAlgebra_comp q)
    (TransformationArrows.isCoCartesianFibration_toBase
      h.isSymmetricMonoidal.isCoCartesianFibration)
    (fun _ he => selfModule.isCoCartesianEdge_toAlgebra
      h.isSymmetricMonoidal.isCoCartesianFibration he) h

end selfDomain

end InfinityCat
