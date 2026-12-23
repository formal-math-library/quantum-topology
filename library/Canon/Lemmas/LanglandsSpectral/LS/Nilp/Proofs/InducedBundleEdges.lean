import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedPoints
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldBundlePoints

/-!
# Images of the points of reductions from a homotopy of families

A homotopy over the constant algebras of the fields, from the images of the points of the smaller
bundles of reductions to the points of their bundles, gives at every reduction an edge over the
identity of the field.  Its class is an isomorphism that keeps evaluations and is natural in maps
of reductions.

## Main results

* `LanglandsSpectral.exists_bundleEdges`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat
open InfinityCat.mappingFibration LanglandsStatement SSet
open InfinityCat.LeftLocalization hiding edgeClass
open SSet.ArrowRetraction
open SSet (hoObj edgeClass)
open InfinityCat (imageClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] quasicategory_points

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {Z Z' : Prestack k} {f : Z' ⟶ Z}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z).points}
  {g' : (nerve (allBundles X H').FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X Z').points}

/-- **A homotopy of the families of reductions joins the image of the point of each smaller bundle
to the point of its bundle**, by classes of edges over the field that keep evaluations and are
natural in maps of reductions. -/
theorem exists_bundleEdges
    {E : (nerve (fieldReductions π X).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (localSystems X Z).points}
    (hE₀ : ι₀ ≫ E = nerveMap (reductionSmall π X) ≫ nerveMap fieldBundlesInclusion ≫ g' ≫
      Hom.points (localSystemsMap X f))
    (hE₁ : ι₁ ≫ E = nerveMap (reductionBundle π X) ≫ nerveMap fieldBundlesInclusion ≫ g)
    (hE : E ≫ (localSystems X Z).proj =
      fst _ _ ≫ nerveMap (reductionAlgebras π X) ≫ constantPoints k) :
    ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
        hoObj ((Hom.points (localSystemsMap X f)).app _ (bundlePoint g' a.1.small)) ≅
          hoObj (bundlePoint g a.1.bundle),
      (∀ a (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
        dgPoints.IsEvaluationAlong (w := v) b θ₀ → dgPoints.IsEvaluationAlong
          (K := a.1.bundle.toBunPoint.algebra) (b ≫ (n a).hom) θ₀) ∧
      (∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
        imageClass (Hom.points (localSystemsMap X f)) (bundleMorphismClass g' m.hom.small) ≫
            (n a').hom = (n a).hom ≫ bundleMorphismClass g m.hom.bundle) ∧
      ∀ a, ∃ ε : Edge ((Hom.points (localSystemsMap X f)).app _ (bundlePoint g' a.1.small))
          (bundlePoint g a.1.bundle),
        ε.edge = SSet.yonedaEquiv (lift (SSet.const (ComposableArrows.mk₀ a :
          (nerve (fieldReductions π X).FullSubcategory : SSet.{u + 1}) _⦋0⦌)) (𝟙 _) ≫ E) ∧
        (localSystems X Z).proj.app _ ε.edge =
          (animatedAlgebras k).σ 0 (constantVertex a.1.bundle.toBunPoint.algebra) ∧
        (n a).hom = edgeClass ε := by
  let F := Hom.points (localSystemsMap X f)
  let φ' := nerveMap (reductionSmall π X) ≫ nerveMap fieldBundlesInclusion ≫ g' ≫ F
  let φ := nerveMap (reductionBundle π X) ≫ nerveMap fieldBundlesInclusion ≫ g
  have hv' : ∀ (a : (fieldReductions π X).FullSubcategory),
      φ'.app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      F.app _ (bundlePoint g' a.1.small) := fun a =>
    congrArg (fun v => F.app _ (g'.app (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl)
  have hv : ∀ (a : (fieldReductions π X).FullSubcategory),
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = bundlePoint g a.1.bundle := fun a =>
    congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let ε : ∀ (a : (fieldReductions π X).FullSubcategory),
      Edge (F.app _ (bundlePoint g' a.1.small)) (bundlePoint g a.1.bundle) := fun a =>
    (MapEdge.component E hE₀ hE₁ (ComposableArrows.mk₀ a)).ofEq (hv' a) (hv a)
  have hψ : φ' ≫ (localSystems X Z).proj =
      nerveMap (reductionAlgebras π X) ≫ constantPoints k :=
    (congrArg (· ≫ (localSystems X Z).proj) hE₀.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hE).trans (ι₀_fst_assoc _ _)))
  have hσ' : ∀ (a : (fieldReductions π X).FullSubcategory),
      (localSystems X Z).proj.app _ (F.app _ (bundlePoint g' a.1.small)) =
      constantVertex a.1.bundle.toBunPoint.algebra := fun a => by
    refine (congrArg ((localSystems X Z).proj.app (op ⦋0⦌)) (hv' a).symm).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) hψ).trans ?_)
    exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
      (ComposableArrows.ext₀ rfl)
  have hε : ∀ (a : (fieldReductions π X).FullSubcategory),
      (localSystems X Z).proj.app _ (ε a).edge =
      (animatedAlgebras k).σ 0 (constantVertex a.1.bundle.toBunPoint.algebra) := fun a =>
    (proj_component hE₀ hE₁ hE a).trans (congrArg _ ((congrArg _ (hv' a)).trans (hσ' a)))
  have hσ : ∀ (a : (fieldReductions π X).FullSubcategory),
      (localSystems X Z).proj.app _ (bundlePoint g a.1.bundle) =
      constantVertex a.1.bundle.toBunPoint.algebra := fun a =>
    (congrArg ((localSystems X Z).proj.app (op ⦋0⦌)) (ε a).tgt_eq.symm).trans
      ((δ_naturality_apply (localSystems X Z).proj (0 : Fin 2) (ε a).edge :).trans
        ((congrArg ((animatedAlgebras k).δ 0) (hε a)).trans
          (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)))
  have hn : ∀ (a : (fieldReductions π X).FullSubcategory),
      PreservesConstants (hσ' a) (hσ a) (edgeClass (ε a)) := fun a =>
    preservesConstants_edgeClass _ _ (ε a) (hε a)
  refine ⟨fun a => @asIso _ _ _ _ (edgeClass (ε a)) (hn a).exists_edge.1,
    fun a => (preservesConstants_iff (hσ' a) (hσ a) _).1 (hn a), fun a a' m => ?_,
    fun a => ⟨ε a, rfl, hε a, rfl⟩⟩
  exact InfinityCat.HoCat.square_congr (edgeClass_component_natural hE₀ hE₁ m)
    (congrArg (fun z => F.app _ (g'.app (op ⦋1⦌) z))
      ((congrArg ((nerveMap fieldBundlesInclusion).app (op ⦋1⦌))
        (CategoryTheory.nerveMap_app_mk₁ (reductionSmall π X) m)).trans
          (CategoryTheory.nerveMap_app_mk₁ fieldBundlesInclusion _)))
    rfl rfl
    (congrArg (g.app (op ⦋1⦌))
      ((congrArg ((nerveMap fieldBundlesInclusion).app (op ⦋1⦌))
        (CategoryTheory.nerveMap_app_mk₁ (reductionBundle π X) m)).trans
          (CategoryTheory.nerveMap_app_mk₁ fieldBundlesInclusion _)))

end LanglandsSpectral

end
