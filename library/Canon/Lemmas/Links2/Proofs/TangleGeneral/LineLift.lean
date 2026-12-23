import Canon.Lemmas.TangleGeneral.OrthogonalLift

/-!
# Lifting a path of lines

A path of planes that all contain a subspace `B` of one dimension less is the same as a path of
lines orthogonal to `B`. A vector on the last line is carried back along the path by the transport
of projections, continuously in the path.

## Main definition

* `Published2.Links.LevelTangle.lineLift B e γ t`: the vector at the time `t`.
-/

open TangleGeneral unitInterval

noncomputable section

namespace Published2.Links.LevelTangle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Submodule ℝ V}

section Projection

variable {P : V →L[ℝ] V} (hP : IsStarProjection P) (hB : B ≤ P.range)
include hP hB

/-- The difference of the projections onto a plane and onto a smaller plane has values in the part
of the plane that is orthogonal to the smaller one. -/
theorem apply_sub_starProjection (v : V) :
    P ((P - B.starProjection) v) = (P - B.starProjection) v ∧ (P - B.starProjection) v ∈ Bᗮ := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨_, h1⟩ := isStarProjection_iff_eq_starProjection_range.1 hP
  have h2 : ∀ w ∈ P.range, P w = w := fun w hw => by
    rw [h1]
    exact Submodule.starProjection_eq_self_iff.2 hw
  refine ⟨h2 _ (Submodule.sub_mem _ ⟨v, rfl⟩ (hB (B.starProjection_apply_mem v))), ?_⟩
  have h3 : v - P v ∈ Bᗮ := by
    have h4 := Submodule.orthogonal_le hB (P.range.sub_starProjection_mem_orthogonal v)
    rwa [← h1] at h4
  simpa using Submodule.sub_mem _ (B.sub_starProjection_mem_orthogonal v) h3

/-- The difference of the projections onto a plane and onto a smaller plane is a projection. -/
theorem isIdempotentElem_sub_starProjection : IsIdempotentElem (P - B.starProjection) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨h1, h2⟩ := apply_sub_starProjection hP hB v
  show P ((P - B.starProjection) v) - B.starProjection ((P - B.starProjection) v) = _
  rw [h1, (Submodule.starProjection_apply_eq_zero_iff _).2 h2, sub_zero]

end Projection

/-- The vector carried from the end of a path of planes back to the time `t`, orthogonally to a
subspace of all of them. -/
def lineLift (B : Submodule ℝ V) (e : V) (γ : I → V →L[ℝ] V) (t : I) : V :=
  backTransport (fun t => γ t - B.starProjection) t e

/-- It depends continuously on the path and the time. -/
theorem continuous_lineLift {X : Type*} [TopologicalSpace X] {Γ : X → I → V →L[ℝ] V}
    (hΓ : Continuous ↿Γ) (hP : ∀ x t, IsStarProjection (Γ x t)) (hB : ∀ x t, B ≤ (Γ x t).range)
    (e : V) : Continuous fun p : X × I => lineLift B e (Γ p.1) p.2 :=
  (continuous_backTransport (Γ := fun x t => Γ x t - B.starProjection) (hΓ.sub continuous_const)
    fun x t => isIdempotentElem_sub_starProjection (hP x t) (hB x t)).clm_apply continuous_const

variable {γ : I → V →L[ℝ] V} (hP : ∀ t, IsStarProjection (γ t)) (hB : ∀ t, B ≤ (γ t).range)
include hP hB

/-- It lies in the plane at the time, orthogonally to the subspace. -/
theorem lineLift_mem (hγ : Continuous γ) (e : V) (t : I) :
    lineLift B e γ t ∈ (γ t).range ∧ lineLift B e γ t ∈ Bᗮ := by
  have h1 : (γ t - B.starProjection) (lineLift B e γ t) = lineLift B e γ t :=
    apply_backTransport (γ := fun t => γ t - B.starProjection) (hγ.sub continuous_const)
      (fun t => isIdempotentElem_sub_starProjection (hP t) (hB t)) t e
  obtain ⟨h2, h3⟩ := apply_sub_starProjection (hP t) (hB t) (lineLift B e γ t)
  rw [h1] at h2 h3
  exact ⟨⟨_, h2⟩, h3⟩

variable {e : V} (he : e ∈ Bᗮ) (he1 : γ 1 e = e)
include he he1

/-- At the end it is the given vector. -/
theorem lineLift_one : lineLift B e γ 1 = e := by
  rw [lineLift, backTransport_one fun t => isIdempotentElem_sub_starProjection (hP t) (hB t)]
  show γ 1 e - B.starProjection e = e
  rw [he1, (Submodule.starProjection_apply_eq_zero_iff _).2 he, sub_zero]

/-- It does not vanish. -/
theorem lineLift_ne_zero (hγ : Continuous γ) (h0 : e ≠ 0) (t : I) : lineLift B e γ t ≠ 0 := by
  have h1 : γ 1 e - B.starProjection e = e := by
    rw [he1, (Submodule.starProjection_apply_eq_zero_iff _).2 he, sub_zero]
  exact fun h => h0 (backTransport_eq_zero (γ := fun t => γ t - B.starProjection)
    (hγ.sub continuous_const) (fun t => isIdempotentElem_sub_starProjection (hP t) (hB t)) t h1 h)

omit hP hB he he1

/-- A plane is spanned by a plane in it of one dimension less and a vector orthogonal to that. -/
theorem eq_sup_span {L : Submodule ℝ V} {u : V} (hB : B ≤ L)
    (hd : Module.finrank ℝ L = Module.finrank ℝ B + 1) (hu : u ∈ L) (hu' : u ∈ Bᗮ) (h0 : u ≠ 0) :
    L = B ⊔ ℝ ∙ u :=
  (Submodule.eq_of_le_of_finrank_eq (sup_le hB ((Submodule.span_singleton_le_iff_mem _ _).2 hu))
    (by rw [hd, Submodule.finrank_sup_span_singleton
      fun h => h0 (inner_self_eq_zero.1 (hu' _ h))])).symm

end Published2.Links.LevelTangle
