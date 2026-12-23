/-
Families of links whose diagrams are moved by an isotopy of the plane.
-/
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Still

/-!
# Links moved with the plane

A link whose diagram is moved by a diffeomorphism of the plane stays in general position.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isProjectionOf_of_moved`
* `FurtherTheorems.TangleCobordism.isParallel_of_moved`
-/

open Set Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link whose diagram is the image of that of a link in general position is in general
position. -/
theorem exists_isProjectionOf_of_moved
    (H : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (h : ∀ i s, vertProj (L' i s) = H (vertProj (L i s)))
    (hD : ∃ D : PlaneDiagram n, D.IsProjectionOf L) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L' := by
  rw [exists_isProjectionOf_iff L (fun i t => vertProj (L i t)) fun _ _ => rfl] at hD
  rw [exists_isProjectionOf_iff L' (fun i t => H (vertProj (L i t))) h]
  obtain ⟨h1, h2, h3⟩ := hD
  have hH := H.contMDiff.contDiff.differentiable (by simp)
  have hd : ∀ i t, deriv (fun s => H (vertProj (L i s))) t =
      fderiv ℝ H (vertProj (L i t)) (deriv (fun s => vertProj (L i s)) t) := fun i t =>
    ((hH _).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_vertProj_comp (L.contDiff i)).differentiable (by simp) t).hasDerivAt).deriv
  have hi := injective_fderiv_diffeomorph H
  refine ⟨fun i t => ?_, fun i j s t he hne => ?_, fun i j k s t u he he' =>
    h3 i j k s t u (H.injective he) (H.injective he')⟩
  · rw [hd]
    exact fun h4 => h1 i t (hi _ (h4.trans (map_zero _).symm))
  · have he' := H.injective he
    rw [hd, hd, ← he']
    refine planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun a b hab => ?_)
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (linearIndependent_of_planeDet_ne_zero (h2 i j s t he' hne))
      a b (hi _ (hab.trans (map_zero _).symm))

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin G.n ≃ Fin F.n} {ψ : Fin G.n → ℝ → ℝ}

/-- In a family that is moved with the plane the double points keep their parameters. -/
theorem isParallel_of_moved (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (h0 : Φ 0 = F.link) (h1 : RunsLike G.link (Φ 1) e ψ)
    {H : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (H t))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i s, vertProj (Φ t i s) = H t (F.diagram i s)) :
    IsParallel F G Φ e.symm fun i => ψ (e.symm i) where
  contDiff := hΦ
  zero := h0
  isCircleReparam _ := h1.isCircleReparam _
  one i s := by rw [h1.apply_eq, Equiv.apply_symm_apply]
  vertProj_eq_iff t ht i j s s' := by rw [hH t ht, hH t ht, (hi t ht).eq_iff]

end FurtherTheorems.TangleCobordism
