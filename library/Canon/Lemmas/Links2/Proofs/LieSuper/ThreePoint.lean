/-
The weight system of a metrised Lie superalgebra on diagrams with three fixed points, and the
elements that a Lie superalgebra kills.
-/
import Canon.Lemmas.LieSuper.VogelCharacter
import Canon.Lemmas.Links2.Proofs.LieSuper.JacobiTensor
import Canon.Lemmas.Links2.Proofs.Vogel.Lambda
import Canon.LieSuper.EnvelopingValue
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi
import Canon.Published2.LieSuper.Kills

/-!
# The tensor of diagrams on three points

A metrised Lie superalgebra sends the connected Jacobi diagrams on three fixed points to tensors
with three factors.  The proofs pair this tensor with a trilinear form, and the official notion
gives its coordinates in a homogeneous basis.

## Main definition

* `Published2.Links.JacobiTensor.threePointClass K`: the diagrams on three points as official ones.

## Main statements

* `Published2.Links.JacobiTensor.threePointLieWeight_eq`: the two tensors agree.
* `Published2.Links.JacobiTensor.kills_iff`: the two notions of killing agree.
-/

noncomputable section

open Canon.FiniteType Jacobi

namespace Published2.Links.JacobiTensor

section Space

variable (R : Type*) [CommRing R]

/-- A combination of connected diagrams on three fixed points, as a combination of official diagrams
with three numbered legs. -/
def threePointClass : ThreePointSpace R →ₗ[R] Jacobi.Space R (Fin 3) :=
  (Space.legged R (Fin 3)).symm.toLinearMap ∘ₗ
    JacobiModule.lift (fun D => JacobiModule.mk D.1 D.2.2)
      (linearCombination_relation_eq_zero JacobiDiagram.isStablePredicate_isThreePointDiagram _
        (fun _ _ e => JacobiModule.mk_eq_of_iso _ _ e)
        (by
          rintro ⟨D, hD⟩ ⟨_, hD'⟩ w rfl
          rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
          refine JacobiModule.ofCombination_eq_zero ?_
          simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          exact Or.inl (Or.inl (Or.inr ⟨D, w, rfl⟩)))
        (by
          rintro ⟨D, hD⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
          rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add, ← map_add]
          refine JacobiModule.ofCombination_eq_zero ?_
          simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          exact Or.inl (Or.inr ⟨D, u, i, w, j, huw, he, rfl⟩)))

variable {R}

/-- A diagram on three points, its univalent vertices numbered by the points, goes to its official
class. -/
theorem threePointClass_mk (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))
    (hP : P.IsThreePointDiagram) :
    threePointClass R (JacobiModule.mk P hP) =
      Space.of R P.numVertices (numbered P (P.legsEquiv hP.2)) := by
  have key : ∀ a : P.Ends, (Equiv.refl _).sumCongr (P.legsEquiv hP.2)
      (LeggedGraph.portEquiv P hP.2 a) = a := by
    rintro (a | ⟨x | x, i⟩ | j)
    · rfl
    · exact x.elim0
    · exact x.elim0
    · exact congrArg (fun j => Sum.inr (Sum.inr j))
        ((Equiv.ofBijective _ hP.2).symm_apply_apply j)
  have h : Diagram.ofLegged (LeggedGraph.ofDiagram P hP.2) = numbered P (P.legsEquiv hP.2) := by
    refine Diagram.ext fun x => ?_
    obtain ⟨a, rfl⟩ := (LeggedGraph.portEquiv P hP.2).surjective x
    rw [Vogel.pair_ofDiagram]
    refine (Equiv.eq_symm_apply _).2 ((key _).trans ?_)
    exact congrArg P.mate (key a).symm
  rw [threePointClass, LinearMap.comp_apply, JacobiModule.lift_mk, ← LeggedGraph.cls_ofDiagram,
    LinearEquiv.coe_coe, Space.legged_symm_cls, Diagram.cls_fin, h]

/-- For rings in the lowest universe this is the embedding used for Vogel's algebra. -/
theorem threePointClass_eq_toSpace (R : Type) [CommRing R] :
    threePointClass R = Vogel.toSpace R :=
  rfl

end Space

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L}

/-- **The weight systems on diagrams with three points agree**: the value of the proofs at a
trilinear form is the official tensor paired with this form, in the coordinates of any homogeneous
basis. -/
theorem threePointLieWeight_eq {I : Type*} [Fintype I] [DecidableEq I] (hB : g.IsMetric B)
    (b : (SuperLie.toOfficial g).HomogeneousBasis I)
    (Ψ : MultilinearMap K (fun _ : Fin 3 => L) K) (u : ThreePointSpace K) :
    threePointLieWeight hB Ψ u = ∑ a : Fin 3 → I,
      (SuperLie.toOfficial g).diagramTensor K B b 3 (threePointClass K u) a * Ψ (b.basis ∘ a) := by
  let F : ((Fin 3 → I) → K) →ₗ[K] K := ∑ a, Ψ (b.basis ∘ a) • LinearMap.proj a
  have hF : ∀ t, F t = ∑ a, t a * Ψ (b.basis ∘ a) := fun t => by simp [F, mul_comm]
  rw [← hF]
  refine LinearMap.congr_fun (f := threePointLieWeight hB Ψ) (g := F ∘ₗ
    (SuperLie.toOfficial g).diagramTensor K B b 3 ∘ₗ threePointClass K)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hF, threePointClass_mk,
    LieSuperalgebraB.diagramTensor_of_isMetrized K (SuperLie.isMetric_iff.1 hB),
    ← lieValue_eq_sum _ _ hB]
  exact JacobiModule.lift_mk _ _ P hP

/-- **A Lie superalgebra kills a combination of diagrams on three points** in the sense of the
proofs exactly when the official one kills it. -/
theorem kills_iff (g : Canon.FiniteType.LieSuperalgebra K L) (u : ThreePointSpace K) :
    g.Kills u ↔ Published2.LieSuper.Kills (SuperLie.toOfficial g) (threePointClass K u) := by
  constructor
  · intro h B hB d b
    have hB' := SuperLie.isMetric_iff.2 hB
    funext a
    let Ψ : MultilinearMap K (fun _ : Fin 3 => L) K :=
      (MultilinearMap.mkPiAlgebra K (Fin 3) K).compLinearMap fun i => b.basis.coord (a i)
    have hΨ : ∀ c, Ψ (b.basis ∘ c) = if c = a then 1 else 0 := fun c => by
      simp [Ψ, Finsupp.single_apply, funext_iff, Finset.prod_boole]
    have := h B hB' Ψ
    rw [threePointLieWeight_eq hB' b] at this
    simpa [hΨ] using this
  · intro h B hB Ψ
    let b := (SuperLie.toOfficial g).finiteHomogeneousBasis
    let e := Fintype.equivFin
      (Σ i : ZMod 2, Module.Free.ChooseBasisIndex K ((SuperLie.toOfficial g).part i))
    let b' : (SuperLie.toOfficial g).HomogeneousBasis (Fin _) :=
      { basis := b.basis.reindex e
        degree := b.degree ∘ e.symm
        mem_part := fun i => by
          rw [Module.Basis.reindex_apply]
          exact b.mem_part (e.symm i) }
    refine (threePointLieWeight_eq hB b' Ψ u).trans (Finset.sum_eq_zero fun a _ => ?_)
    exact mul_eq_zero_of_left (congrFun (h B (SuperLie.isMetric_iff.1 hB) _ b') a) _

end Published2.Links.JacobiTensor
