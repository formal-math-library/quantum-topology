import Canon.Lemmas.Checks.Diagram.DecoratedGraph
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Published.LinkMovie.PlaneMovie

/-!
# Plane diagrams that are the same picture

`Published.LinkMovie.AgreeOutside` compares two plane diagrams off a disc as pictures, by their
points, directions and overcrossings. When there is no disc to leave out, two diagrams agree in this
sense exactly if they differ by the numbers and the parameters of their curves.

## Main definitions

* `Published.Links.PlanePicture.IsRenumbered`: other numbers and parameters for the curves.

## Main results

* `Published.Links.PlanePicture.agreeOutside_zero_iff`: the same picture everywhere.
-/

open Set Metric Diagram

namespace Published.Links.PlanePicture

open Checks.DecoratedGraph

variable {n m : ℕ}

/-- The plane diagram `D'` is the plane diagram `D` with other numbers and other parameters for
its curves. -/
def IsRenumbered (D : PlaneDiagram n) (D' : PlaneDiagram m) : Prop :=
  ∃ (σ : Fin m ≃ Fin n) (φ : Fin m → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
    ∀ i t, D' i t = D (σ i) (φ i t) ∧ (D'.IsOver i t ↔ D.IsOver (σ i) (φ i t))

variable {D : PlaneDiagram n} {D' : PlaneDiagram m} {c : EuclideanSpace ℝ (Fin 2)}

/-- Vectors on one ray have determinant zero. -/
theorem planeDet_eq_zero_of_sameRay {v w : EuclideanSpace ℝ (Fin 2)} (h : SameRay ℝ v w) :
    planeDet v w = 0 := by
  obtain ⟨u, a, b, -, -, -, rfl, rfl⟩ := h.exists_eq_smul
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A diagram that runs along another everywhere has its points, with their tangent lines, among
those of the other. -/
theorem carrier_lift_subset (h : LinkMovie.RunsAlongOutside c 0 D D') :
    (lift D).carrier ⊆ (lift D').carrier := by
  rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
  obtain ⟨j, u, h1, h2, -⟩ := h i t (by simp)
  exact mem_iUnion.2 ⟨j, u, Prod.ext h1 ((line_eq_iff (D'.deriv_ne_zero j u)
    (D.deriv_ne_zero i t)).2 (planeDet_eq_zero_of_sameRay h2))⟩

/-- **The same picture.**  Two plane diagrams are the same picture everywhere, with the same points,
directions and overcrossings, exactly if they differ by the numbers and the parameters of their
curves. -/
theorem agreeOutside_zero_iff : LinkMovie.AgreeOutside c 0 D D' ↔ IsRenumbered D D' := by
  constructor
  · rintro ⟨h, h'⟩
    obtain rfl := Knot.Link.eq_of_carrier_eq (lift D) (lift D')
      ((carrier_lift_subset h).antisymm (carrier_lift_subset h'))
    have hon : ∀ {v w : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 → w ≠ 0 → SameRay ℝ v w →
        ∃ a : ℝ, 0 < a ∧ w = a • v := fun hv hw hvw => by
      obtain ⟨a, ha, h⟩ := (exists_pos_left_iff_sameRay hv hw).2 hvw
      exact ⟨a, ha, h.symm⟩
    have hdir : ∀ {E E' : PlaneDiagram n}, LinkMovie.RunsAlongOutside c 0 E E' →
        directions E ⊆ directions E' ∧ overStrands E ⊆ overStrands E' := by
      intro E E' h
      constructor
      · rintro _ ⟨i, t, a, ha, rfl⟩
        obtain ⟨j, u, h1, h2, -⟩ := h i t (by simp)
        obtain ⟨b, hb, h3⟩ := hon (E'.deriv_ne_zero j u) (E.deriv_ne_zero i t) h2
        exact ⟨j, u, a * b, mul_pos ha hb, by rw [h1, h3, smul_smul]⟩
      · rintro _ ⟨i, t, ho, a, ha, rfl⟩
        obtain ⟨j, u, h1, h2, h3⟩ := h i t (by simp)
        obtain ⟨b, hb, h4⟩ := hon (E'.deriv_ne_zero j u) (E.deriv_ne_zero i t) h2
        exact ⟨j, u, h3.2 ho, a * b, mul_ne_zero ha hb.ne', by rw [h1, h4, smul_smul]⟩
    have hd := (hdir h).1.antisymm (hdir h').1
    have ho := (hdir h).2.antisymm (hdir h').2
    obtain ⟨σ, ε, φ, hφ, hr⟩ := exists_reparam (D := D) (D' := D')
      (by rw [← image_fst_directions, hd, image_fst_directions])
    have hε := (directions_eq_iff hφ hr).1 hd
    have ho' := (overStrands_eq_iff hφ hr).1 ho
    simp only [hε] at hr ho'
    exact ⟨σ, φ, hφ, fun i t => ⟨hr i t, ho' i t⟩⟩
  · rintro ⟨σ, φ, hφ, h⟩
    have hder : ∀ i t, SameRay ℝ (deriv (D (σ i)) (φ i t)) (deriv (D' i) t) := fun i t => by
      have h1 : deriv (D' i) t = deriv (φ i) t • deriv (D (σ i)) (φ i t) := by
        rw [show D' i = fun t => D (σ i) (φ i t) from funext fun t => (h i t).1]
        exact ((((D.contDiff (σ i)).differentiable (by simp) _).hasDerivAt).scomp t
          ((hφ i).1.differentiable (by simp) t).hasDerivAt).deriv
      rw [h1]
      exact SameRay.sameRay_pos_smul_right _ ((hφ i).2.2 t)
    refine ⟨fun j u _ => ?_, fun i t _ => ⟨σ i, φ i t, (h i t).1.symm, hder i t, (h i t).2.symm⟩⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    obtain ⟨t, rfl⟩ := (hφ i).surjective u
    exact ⟨i, t, (h i t).1, (hder i t).symm, (h i t).2⟩

end Published.Links.PlanePicture
