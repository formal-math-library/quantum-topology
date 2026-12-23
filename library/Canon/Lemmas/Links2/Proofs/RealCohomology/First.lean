/-
First real cohomology: homomorphisms on first homology, homomorphisms on the fundamental group,
and cocycles modulo coboundaries.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RealCoefficients

/-!
# First real cohomology

The proofs read `H¹(X; ℝ)` as `Canon.RealFirstCohomology X`, the homomorphisms from first singular
homology to `ℝ`.  The official `Manifold3.RealFirstCohomology X x₀`, made for path-connected
spaces, consists of the homomorphisms from the fundamental group to `ℝ`.  The two agree for every
path-connected space, by evaluation on the homology classes of loops.  For every space at all the
notion of the proofs agrees with the official singular cohomology in degree one.

## Main results

* `Published2.Links.RealCohomology.loopEquiv`: for a path-connected space with a base point, the
  linear isomorphism onto the homomorphisms from the fundamental group, with its values in
  `loopEquiv_apply` and its naturality in `loopEquiv_map`.
* `Published2.Links.RealCohomology.singularEquiv`: for every space, the linear isomorphism with
  singular cohomology, with its naturality in `singularEquiv_map`.
-/

open CategoryTheory

noncomputable section

namespace Published2.Links.RealCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class in first singular homology of an element of the fundamental group. -/
def loopClass (x₀ : X) : Additive (FundamentalGroup X x₀) →+ Canon.singularHomology 1 X :=
  Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x₀

/-- The class of the image of a loop is the image of its class. -/
theorem singularHomologyMap_loopClass (f : C(X, Y)) (x₀ : X)
    (g : Additive (FundamentalGroup X x₀)) :
    Canon.singularHomologyMap 1 f (loopClass x₀ g) =
      loopClass (f x₀) (MonoidHom.toAdditive (FundamentalGroup.map f x₀) g) :=
  Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) f x₀ g

/-- Evaluation of a homomorphism on first homology at the classes of loops. -/
def evalLoops (x₀ : X) :
    Canon.RealFirstCohomology X →ₗ[ℝ] Manifold3.RealFirstCohomology X x₀ where
  toFun u := u.comp (loopClass x₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On a path-connected space evaluation at the classes of loops is bijective. -/
theorem bijective_evalLoops [PathConnectedSpace X] (x₀ : X) :
    Function.Bijective (evalLoops x₀) := by
  refine ⟨fun u v h => AddMonoidHom.ext fun c => ?_, fun v => ?_⟩
  · obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) x₀ c
    exact DFunLike.congr_fun h g
  · let e := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x₀
    let w : Additive (Abelianization (FundamentalGroup X x₀)) →+ ℝ :=
      MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight v))
    refine ⟨w.comp e.symm.toAddMonoidHom, AddMonoidHom.ext fun g => ?_⟩
    have hg : e (Additive.ofMul (Abelianization.of g.toMul)) = loopClass x₀ g :=
      Hurewicz.hurewiczAddEquiv_apply _ x₀ g.toMul
    change w (e.symm (loopClass x₀ g)) = v g
    rw [← hg, AddEquiv.symm_apply_apply]
    rfl

/-- For a path-connected space `X` with a base point, the homomorphisms from first singular
homology to `ℝ` and the homomorphisms from the fundamental group to `ℝ` are isomorphic real vector
spaces.  Hence `Canon.RealFirstCohomology` agrees with the official `Manifold3.RealFirstCohomology`
on the spaces for which the latter is made. -/
def loopEquiv [PathConnectedSpace X] (x₀ : X) :
    Canon.RealFirstCohomology X ≃ₗ[ℝ] Manifold3.RealFirstCohomology X x₀ :=
  LinearEquiv.ofBijective (evalLoops x₀) (bijective_evalLoops x₀)

/-- The isomorphism evaluates a homomorphism on first homology at the class of a loop. -/
theorem loopEquiv_apply [PathConnectedSpace X] (x₀ : X) (u : Canon.RealFirstCohomology X)
    (g : Additive (FundamentalGroup X x₀)) : loopEquiv x₀ u g = u (loopClass x₀ g) := rfl

/-- The isomorphism turns the pull-back of classes of the proofs along a map of path-connected
spaces into composition with the induced map of fundamental groups. -/
theorem loopEquiv_map [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) (x₀ : X)
    (u : Canon.RealFirstCohomology Y) :
    loopEquiv x₀ (Canon.RealFirstCohomology.map f u) =
      (loopEquiv (f x₀) u).comp (MonoidHom.toAdditive (FundamentalGroup.map f x₀)) :=
  AddMonoidHom.ext fun g => congrArg u (singularHomologyMap_loopClass f x₀ g)

variable (X) in
/-- For every space the first real cohomology of the proofs is isomorphic to the official singular
cohomology `H¹(X; ℝ)`: the class of a cocycle goes to its values on cycles. -/
def singularEquiv :
    AlgebraicTopology.singularCohomologyB ℝ X ℝ 1 ≃ₗ[ℝ] Canon.RealFirstCohomology X :=
  AlgebraicTopology.otherRealCohomologyEquiv X

/-- The isomorphism with singular cohomology commutes with pull-back along every continuous map. -/
theorem singularEquiv_map (f : C(X, Y)) (c : AlgebraicTopology.singularCohomologyB ℝ Y ℝ 1) :
    singularEquiv X (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 f c) =
      Canon.RealFirstCohomology.map f (singularEquiv Y c) :=
  AlgebraicTopology.otherRealCohomologyEquiv_map f c

end Published2.Links.RealCohomology
