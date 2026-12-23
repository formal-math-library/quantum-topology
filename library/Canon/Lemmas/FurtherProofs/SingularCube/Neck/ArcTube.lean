/-
The coordinates of a tongue in a solid torus, and the reflection of the solid torus.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CircleTube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue

/-!
# Coordinates of a tongue

The coordinates near a tongue in a solid torus are a local diffeomorphism.  A solid torus in an
oriented manifold or its reflection keeps the orientation.  A tongue to one ball does not meet the
other balls.

## Main definition and results

* `SingularInstanton.ArcLink.isLocalDiffeomorph_tonguePoint`
* `FurtherProofs.SingularCube.turnCore`: the reflection of a solid torus.
* `FurtherProofs.SingularCube.preserves_or_preserves_turnCore`
* `FurtherProofs.SingularCube.disjoint_range_of_mem_iff`
-/

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace SingularInstanton.ArcLink

open FurtherProofs.SingularCube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- The coordinates near the tongue are a local diffeomorphism. -/
theorem isLocalDiffeomorph_tonguePoint :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tonguePoint 1) := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × ℂ :=
    { toFun := fun p => (p 0, ⟨p 1, p 2⟩)
      invFun := fun q => !₂[q.1, q.2.re, q.2.im]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Prod.ext rfl (Complex.ext (by simp) (by simp))
      left_inv := fun p => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have h (z : ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => -Complex.exp (1 / 2 + z)) z :=
    isLocalDiffeomorphAt_of_analyticAt (by fun_prop) (by
      rw [deriv.fun_neg, deriv_comp_const_add, Complex.deriv_exp]
      exact neg_ne_zero.2 (Complex.exp_ne_zero _))
  intro p
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp fun z => -Complex.exp (1 / 2 + z)) (L p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorph_circleExp (n := ∞) (L p).1).prodMap (h (L p).2)
  have h2 : tonguePoint 1 = (Prod.map Circle.exp fun z => -Complex.exp (1 / 2 + z)) ∘
      L.toContinuousLinearEquiv.toDiffeomorph := funext fun q => by
    have h3 : L q = (q 0, q 1 + q 2 * Complex.I) := Prod.ext rfl (Complex.mk_eq_add_mul_I _ _)
    show _ = Prod.map _ _ (L q)
    simp [tonguePoint, h3]
  rw [h2]
  exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p) h1

/-- The same for the tongue of the size `ε`. -/
theorem _root_.FurtherProofs.SingularCube.isLocalDiffeomorph_tonguePoint_of_ne_zero {ε : ℝ}
    (hε : ε ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (tonguePoint ε) := by
  let L := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
    (Units.mk0 ε hε)).toDiffeomorph
  rw [show tonguePoint ε = tonguePoint 1 ∘ L from funext fun p => (tonguePoint_smul ε p).symm]
  exact fun p => (L.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_tonguePoint _)

/-- The reflection of the solid torus which turns its core round. -/
def _root_.FurtherProofs.SingularCube.turnCore :
    (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun x := (x.1⁻¹, x.2)
  invFun x := (x.1⁻¹, x.2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := contMDiff_fst.inv.prodMk contMDiff_snd
  contMDiff_invFun := contMDiff_fst.inv.prodMk contMDiff_snd

/-- A solid torus in an oriented manifold or its reflection keeps the orientation. -/
theorem _root_.FurtherProofs.SingularCube.preserves_or_preserves_turnCore
    (o : Manifold.Orientation (𝓡 3) M) {τ : Circle × ℂ → M}
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) :
    ((Orientation.euclidean 3).Preserves o fun p => τ (tonguePoint 1 p)) ∨
      (Orientation.euclidean 3).Preserves o fun p => τ (turnCore (tonguePoint 1 p)) := by
  have hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun p => τ (tonguePoint 1 p) := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (isLocalDiffeomorph_tonguePoint p) (hτ _)
  refine (Orientation.forall_preservesAt_or_forall_neg (Orientation.euclidean 3) o (n := ∞)
    (by simp) isPreconnected_univ fun p _ => hq p).imp (fun ho p => ho p (mem_univ p))
    fun ho p => ?_
  let S := Manifold3.axisScale (p := -1) (q := 1) (by norm_num) (by norm_num)
  have h1 : (fun p => τ (turnCore (tonguePoint 1 p))) = (fun p => τ (tonguePoint 1 p)) ∘ S :=
    funext fun p => congrArg τ (by
      show ((tonguePoint 1 p).1⁻¹, (tonguePoint 1 p).2) = tonguePoint 1 (S p)
      simp [S, tonguePoint, Manifold3.axisScale_apply, Circle.exp_neg])
  have h2 := Orientation.preservesAt_neg_neg_iff.2 (ho (S p) (mem_univ _))
  rw [Orientation.neg_neg] at h2
  rw [h1]
  exact h2.comp (Manifold3.axisScale_preservesAt_neg (by norm_num) (by norm_num) (by norm_num) p)
    (hq.mdifferentiable (by simp) _) S.differentiableAt.mdifferentiableAt

end SingularInstanton.ArcLink

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y]

/-- The solid torus `τ` meets the arc `A` in a radius, and does not meet the closed set `K`.  A
tongue which keeps this radius does not meet `K` either. -/
theorem disjoint_range_of_mem_iff {A K : Set Y} (hA : IsClosed A) (hK : IsClosed K)
    (hAK : Disjoint A K) {τ Ψ : Circle × ℂ → Y} (hΨ : Continuous Ψ)
    (hτ : ∀ x, τ x ∈ A ∪ K ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r)
    (hΨτ : ∀ x, Ψ x ∈ A ∪ K ↔ τ x ∈ A ∪ K) (h0 : Ψ (1, 0) ∈ A) : Disjoint (range Ψ) K := by
  have h1 : {x : Circle × ℂ | x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r} =
      (fun r : ℝ => ((1 : Circle), (r : ℂ))) '' Ici 0 := by
    ext ⟨a, z⟩
    simp only [mem_ofPred_eq, mem_image, mem_Ici, Prod.mk.injEq]
    exact ⟨fun ⟨h, r, hr, h'⟩ => ⟨r, hr, h.symm, h'.symm⟩,
      fun ⟨r, hr, h, h'⟩ => ⟨h.symm, r, hr, h'.symm⟩⟩
  have h2 : IsPreconnected (Ψ '' {x | x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r}) := by
    rw [h1]
    exact (isPreconnected_Ici.image _ (by fun_prop)).image _ hΨ.continuousOn
  have h3 := (isPreconnected_iff_subset_of_disjoint_closed.1 h2 _ _ hA hK
    (image_subset_iff.2 fun x hx => (hΨτ x).2 ((hτ x).2 hx))
      (by rw [hAK.inter_eq, inter_empty])).resolve_right fun h => disjoint_left.1 hAK h0
        (h (mem_image_of_mem _ ⟨rfl, 0, le_rfl, by simp⟩))
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ h
  exact disjoint_left.1 hAK (h3 (mem_image_of_mem _ ((hτ x).1 ((hΨτ x).1 (.inr h))))) h

end FurtherProofs.SingularCube
