import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap
import Canon.Published2.LocalCoefficients.Cap
import Canon.Published2.LocalCoefficients.Map

/-!
# The cap product with coefficients in a system of rank one

The cap product `Canon.EdgeTwist.cap` evaluates a cochain on the front face of each simplex of a
chain and keeps the back face. The official cap product evaluates it on the back face and keeps the
front face. The two agree when the vertices of all simplices are taken in the opposite order.

## Main results

* `Published2.Links.LocalCoefficients.along_reversal_evaluate`: the two conventions, for all systems
  of local coefficients.
* `Published2.Links.LocalCoefficients.cap_eq`: the cap products agree.
-/

open CategoryTheory Canon
open scoped TensorProduct

noncomputable section

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

universe u v w w'

section Reversal

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X)

/-- The affine map of a standard simplex that reverses the order of the vertices. -/
abbrev reversal (n : ℕ) : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  simplexMap Fin.rev

/-- Evaluating a cochain on the front face of the simplices of a chain and keeping the back face is
the cap product when the vertices are taken in the opposite order. -/
theorem along_reversal_evaluate {k m n : ℕ} (h : k + m = n) (c : Cochain L k) (z : Chain M n) :
    along (tensor L M) (reversal m)
        (evaluate L M (simplexMap fun i : Fin (m + 1) => ⟨k + i, by omega⟩)
          (simplexMap fun i : Fin (k + 1) => ⟨i, by omega⟩) c z) =
      cap L M (show m + k = n by omega) (coalong L (reversal k) c) (along M (reversal n) z) := by
  rw [cap, evaluate_coalong, ← LinearMap.comp_apply, ← LinearMap.comp_apply (g := along M _),
    along_evaluate, evaluate_along, ← simplexMap_comp, ← simplexMap_comp, ← simplexMap_comp,
    ← simplexMap_comp]
  congr 3 <;> refine congrArg simplexMap (funext fun i => Fin.ext ?_) <;>
    simp only [Function.comp_apply, Fin.val_rev] <;> omega

end Reversal

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The tensor product of a system of rank one with the constant system is the system itself. -/
def tensorTrivial (θ : EdgeTwist X R) :
    tensor (ofUnits (edgeTwistEquiv θ)) (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R))) ⟶
      pullback (ContinuousMap.id X) (ofUnits (edgeTwistEquiv θ)) where
  app _ := ModuleCat.ofHom (TensorProduct.lid R R).toLinearMap
  naturality x y γ := by
    induction γ using _root_.Quotient.inductionOn with | _ p => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun (a b : R) => ?_)
    show ((θ.val (Hurewicz.pathSimplex p) : R) * a) * ((1 : Rˣ) * b) =
      (θ.val (Hurewicz.pathSimplex (p.map (ContinuousMap.id X).continuous)) : R) * (a * b)
    rw [Units.val_one, one_mul, mul_assoc]
    rfl

/-- The cap product of the proofs evaluates a cochain with coefficients in the system of rank one on
the front face of the simplices of a chain with constant coefficients, and keeps the back face. -/
theorem cap_eq_evaluate (θ : EdgeTwist X R) {k m n : ℕ} (h : k + m = n)
    (φ : SingularSimplex X k → R) (c : TwistedChains X R n) :
    chainEquiv θ m (θ.cap h φ c) = map (ContinuousMap.id X) (tensorTrivial θ) m
      (evaluate (ofUnits (edgeTwistEquiv θ)) (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R)))
        (simplexMap fun i : Fin (m + 1) => ⟨k + i, by omega⟩)
        (simplexMap fun i : Fin (k + 1) => ⟨i, by omega⟩) φ
        (chainEquiv (EdgeTwist.trivial X R) n c)) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [chainEquiv_single]
    refine Eq.trans ?_ (congrArg (map (ContinuousMap.id X) (tensorTrivial θ) m)
      (evaluate_single (ofUnits (edgeTwistEquiv θ))
        (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R))) _ _ φ σ a).symm)
    refine Eq.trans ?_ (map_single _ _ _ _).symm
    have hσ : ∀ {l : ℕ} (f : Fin (l + 1) → Fin (n + 1)),
        σ.comp (affineSimplex (simplexVertex ∘ f)) = σ.comp (simplexMap f) := fun f =>
      ContinuousMap.ext fun t => congrArg σ (map_eq_affineSimplex f t).symm
    rw [← Finsupp.smul_single_one σ a, map_smul, EdgeTwist.cap_single, EdgeTwist.realize_single,
      one_smul, hσ, hσ, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
      chainEquiv_single]
    refine congrArg (DFinsupp.single _) ?_
    have hu : unitAlong (edgeTwistEquiv θ) σ
        (simplexMap (fun i : Fin (k + 1) => (⟨i, by omega⟩ : Fin (n + 1))) (stdSimplex.vertex 0))
        (simplexMap (fun i : Fin (m + 1) => (⟨k + i, by omega⟩ : Fin (n + 1)))
          (stdSimplex.vertex 0)) = θ.height σ ((simplexVertex ∘ backIndex h) 0) := by
      rw [show simplexMap (fun i : Fin (k + 1) => (⟨i, by omega⟩ : Fin (n + 1)))
        (stdSimplex.vertex 0) = simplexVertex 0 from stdSimplex.map_vertex _ _,
        show simplexMap (fun i : Fin (m + 1) => (⟨k + i, by omega⟩ : Fin (n + 1)))
        (stdSimplex.vertex 0) = (simplexVertex ∘ backIndex h) 0 from stdSimplex.map_vertex _ _]
      exact unitAlong_unitsFunctor θ σ _ _
    rw [← hu]
    show a * (φ _ * ((unitAlong (edgeTwistEquiv θ) σ _ _ : R) * 1)) =
      (unitAlong (edgeTwistEquiv θ) σ _ _ : R) * φ _ * ((1 : Rˣ) * a)
    rw [Units.val_one, one_mul, mul_one, mul_comm a, mul_comm (φ _)]
    rfl

/-- **The cap product.** For every system `θ` of units on the singular edges of a space, the cap
product `EdgeTwist.cap` of a function on the singular simplices with an untwisted chain is the cap
product of a cochain with coefficients in the system of rank one and a chain with constant
coefficients, when the order of the vertices of all simplices is reversed. -/
theorem cap_eq (θ : EdgeTwist X R) {k m n : ℕ} (h : k + m = n) (φ : SingularSimplex X k → R)
    (c : TwistedChains X R n) :
    along (ofUnits (edgeTwistEquiv θ)) (reversal m) (chainEquiv θ m (θ.cap h φ c)) =
      map (ContinuousMap.id X) (tensorTrivial θ) m
        (cap (ofUnits (edgeTwistEquiv θ)) (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R)))
          (show m + k = n by omega) (coalong (ofUnits (edgeTwistEquiv θ)) (reversal k) φ)
          (along (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R))) (reversal n)
            (chainEquiv (EdgeTwist.trivial X R) n c))) := by
  rw [cap_eq_evaluate, along_map]
  exact congrArg (map (ContinuousMap.id X) (tensorTrivial θ) m)
    (along_reversal_evaluate (ofUnits (edgeTwistEquiv θ))
      (ofUnits (edgeTwistEquiv (EdgeTwist.trivial X R))) h φ
      (chainEquiv (EdgeTwist.trivial X R) n c))

end Published2.Links.LocalCoefficients
