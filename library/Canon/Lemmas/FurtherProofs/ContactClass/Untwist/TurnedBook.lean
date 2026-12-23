/-
Open books with a tube about the binding and a group of diffeomorphisms that turns the pages.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold3.CircleFlow

/-!
# Open books with turning pages

An open book is given by its angle, a tube about the binding and a one-parameter group of
diffeomorphisms that turns the pages.

## Main definitions

* `FurtherProofs.ContactClass.IsTurnedBook o T ρ H`: the tube `T` and the group `H` belong to the
  open book with angle `ρ`.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.isOpenBook`
-/

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (IsPageTurn)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The one-parameter group `H` turns the pages of the open book with angle `ρ`.  In the tube `T`
about the binding the angle is that of the disc coordinate, and the group is the rotation. -/
structure IsTurnedBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ)
    (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  /-- The angle is smooth off the binding. -/
  contMDiffAt_angle : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x
  /-- The angle is a point of the circle. -/
  norm_angle : ∀ x ∉ L.carrier, ‖ρ x‖ = 1
  /-- The tube is positive. -/
  preservesOrientation : T.PreservesOrientation o
  /-- The angle in the tube. -/
  angle_tube : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)
  /-- The diffeomorphisms depend smoothly on the time. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2
  /-- The diffeomorphisms are a one-parameter group. -/
  map_add : ∀ s t x, H (s + t) x = H s (H t x)
  /-- The diffeomorphisms turn the pages. -/
  isPageTurn : IsPageTurn L ρ fun t => (H t).toHomeomorph
  /-- The diffeomorphisms rotate the discs of the tube. -/
  turn_tube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
    H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)

namespace IsTurnedBook

variable {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsTurnedBook o T ρ H)

include h

/-- At the time zero nothing moves. -/
theorem turn_zero (x : M) : H 0 x = x := h.isPageTurn.2.1 x

/-- The binding is fixed. -/
theorem turn_of_mem (t : ℝ) {x : M} (hx : x ∈ L.carrier) : H t x = x := h.isPageTurn.2.2.1 t x hx

/-- The points off the binding stay off the binding. -/
theorem turn_notMem (t : ℝ) {x : M} (hx : x ∉ L.carrier) : H t x ∉ L.carrier := fun hc => hx <| by
  have h1 : H t (H t x) = H t x := h.turn_of_mem t hc
  rwa [← (H t).injective h1]

/-- The angle grows with the time. -/
theorem angle_turn (t : ℝ) {x : M} (hx : x ∉ L.carrier) : ρ (H t x) = Circle.exp t * ρ x :=
  h.isPageTurn.2.2.2 t x hx

/-- The orbits are smooth. -/
theorem contMDiff_orbit (x : M) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => H t x :=
  h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The angle has no critical points. -/
theorem mfderiv_angle_ne_zero {x : M} (hx : x ∉ L.carrier) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0 := by
  intro h0
  have hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ (H 0 x) := by
    rw [h.turn_zero]
    exact (h.contMDiffAt_angle x hx).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply (0 : ℝ) hρ
    ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
  have hexp : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * ρ x) (Complex.I * ρ x) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const (ρ x)
    simpa [Circle.coe_exp] using this
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (H 0 x) = 0 := by
    rw [h.turn_zero]
    exact h0
  rw [h2, show ρ ∘ (fun t => H t x) = fun t => (Circle.exp t : ℂ) * ρ x from
    funext fun t => h.angle_turn t hx, mfderiv_eq_fderiv, hexp.hasFDerivAt.fderiv] at h1
  have h3 : (1 : ℝ) • (Complex.I * ρ x) = 0 := h1
  rw [one_smul, mul_eq_zero, or_iff_right Complex.I_ne_zero] at h3
  have h4 := h.norm_angle x hx
  rw [h3, norm_zero] at h4
  exact zero_ne_one h4

/-- The pages form an open book. -/
theorem isOpenBook : IsSupportingOpenBook.IsOpenBook o L ρ := by
  refine ⟨fun x hx => ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩,
    ⟨fun x => ⟨ρ x, mem_sphere_zero_iff_norm.2 (h.norm_angle x x.2)⟩, fun x => rfl, ?_⟩,
    T, h.preservesOrientation, h.angle_tube⟩
  refine isFiberBundle_of_flow _ ?_ (fun t x => ⟨H t x, h.turn_notMem t x.2⟩) ?_ ?_ ?_ ?_
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact ContinuousAt.comp (g := ρ) (h.contMDiffAt_angle x x.2).continuousAt
      continuous_subtype_val.continuousAt
  · exact Continuous.subtype_mk (h.contMDiff.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  · exact fun x => Subtype.ext (h.turn_zero x)
  · exact fun s t x => Subtype.ext (h.map_add s t x).symm
  · exact fun s x => Subtype.ext (h.angle_turn s x.2)

end IsTurnedBook

end FurtherProofs.ContactClass
