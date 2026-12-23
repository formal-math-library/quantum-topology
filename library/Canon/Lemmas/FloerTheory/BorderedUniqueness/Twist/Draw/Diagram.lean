/-
The diagram of the pushed twist.
-/
import Canon.Lemmas.BorderedFloer.GeometricTwist.TwistedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Crossings

/-!
# The diagram of the drawing

The pushed twist fixes the discs, is a homeomorphism of the compression body and is the shear on
the axes.  So the moved loops with the old circles are a diagram of the sheared parametrisation,
the new crossings being transverse, and the complement of the new lower curves is the image of
that of the old ones.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.isBorderedDiagram_moved`: the diagram.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsSetting.isPreconnected_compl_moved`: the
  complement of its lower curves.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}

/-- A change of lattice coordinates keeps the periods of a parametrisation of a torus. -/
theorem parametrisation_comp_torusChange {T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hT : IsTorusChange T)
    (h : Continuous φ ∧ range φ = bd ∧
      ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) :
    Continuous (φ ∘ T) ∧ range (φ ∘ T) = bd ∧
      ∀ x y, (φ ∘ T) x = (φ ∘ T) y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  refine ⟨h.1.comp T.continuous, by rw [T.surjective.range_comp, h.2.1], fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, h.2.2]
  obtain ⟨-, a, b, c, d, hdet, hper⟩ := hT
  constructor <;> rintro ⟨i, j, e⟩
  · -- the inverse of an integral matrix of determinant one is integral
    obtain ⟨i', j', hi, hj⟩ : ∃ i' j' : ℤ, a * i' + b * j' = i ∧ c * i' + d * j' = j :=
      ⟨d * i - b * j, a * j - c * i, by linear_combination (i : ℤ) * hdet,
        by linear_combination (j : ℤ) * hdet⟩
    refine ⟨i', j', T.injective (e.trans ?_)⟩
    exact ((hper y i' j').trans (by rw [hi, hj]; rfl)).symm
  · refine ⟨a * i + b * j, c * i + d * j, ?_⟩
    rw [e]
    exact hper y i j

namespace FingerDrawing

variable [T2Space M] {g m n : ℕ} {C U : Set M} {D : Fin g → closedBall (0 : ℂ) 1 → M}
  {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {R : ℕ} {θ : ℕ → ℝ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {z₀ : M}
  {s : TwistSite p₀ edge low P n} {W : AnnulusCollar bd φ C U D G w}

namespace IsSetting

variable (hS : IsSetting W a b l pt c z₀ s up θ R)
include hS

/-- The bijection fixes the α-circles. -/
theorem pushTwist_apply_alpha (i : Fin g) (u : Circle) :
    pushTwist W hS.knots (a i u) = a i u := by
  rw [← hS.disc i ⟨(u : ℂ), by simp [Circle.norm_coe]⟩ u rfl]
  exact pushTwist_of_notMem W hS.knots fun h =>
    disjoint_left.1 (W.disjoint_disc i) h (mem_range_self _)

/-- The new lower curves are the image of the old ones. -/
theorem moved_eq_image :
    (⋃ i, range (a i)) ∪ (⋃ j, range (movedLoops W hS.knots l j)) =
      pushTwist W hS.knots '' ((⋃ i, range (a i)) ∪ ⋃ j, range (l j)) := by
  rw [image_union, image_iUnion, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun i => ?_)
    (iUnion_congr fun j => range_movedLoops W hS.knots l j)
  rw [← range_comp]
  exact congrArg range (funext fun u => (hS.pushTwist_apply_alpha i u).symm)

/-- **The complement of the new lower curves is connected.** -/
theorem isPreconnected_compl_moved
    (hconn : IsPreconnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ j, range (l j)))) :
    IsPreconnected ((C ∩ U) \
      ((⋃ i, range (a i)) ∪ ⋃ j, range (movedLoops W hS.knots l j))) := by
  set e := pushTwist W hS.knots
  have hCU : C ∩ U = e '' (C ∩ U) := by
    ext y
    rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_inter_iff, mem_inter_iff,
      ← pushTwist_mem_C_iff W hS.knots (x := e.symm y),
      ← pushTwist_mem_U_iff W hS.knots (x := e.symm y), e.apply_symm_apply]
  rw [hS.moved_eq_image, hCU, ← image_sdiff e.injective]
  exact hconn.image _ ((continuousOn_pushTwist W hS.knots hS.diagram.isClosed).1.mono
    (sdiff_subset.trans inter_subset_left))

variable {η : ℝ} {r : Fin m → ℝ} {L : ℕ → ℂ → ℝ × ℝ}
  {c' : Fin (m + n + (R + R)) → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  (hC : IsCharts W c s hS.knots l η r L c')

include hC in
/-- **The diagram of the sheared parametrisation.** -/
theorem isBorderedDiagram_moved :
    IsBorderedDiagramOf bd (φ ∘ collarShear W) g C U a b (movedLoops W hS.knots l) := by
  have hd := hS.diagram
  obtain ⟨hc, hc'⟩ := continuousOn_pushTwist W hS.knots hd.isClosed
  refine isBorderedDiagram_of_equiv hd (pushTwist W hS.knots)
    (fun _ => pushTwist_mem_C_iff W hS.knots) hc hc' (fun _ => pushTwist_mem_U_iff W hS.knots)
    (fun _ => pushTwist_mem_bd_iff W hS.knots)
    (parametrisation_comp_torusChange (isTorusChange_shear _ _ _) hd.parametrisation)
    (pushTwist_axis W hS.knots hd.parametrisation)
    (fun i u => (hS.pushTwist_apply_alpha i u).symm) (fun _ _ => rfl) ⟨?_, fun y hy => ?_⟩
  · obtain ⟨ht, h0, hax⟩ := hS.chart_spec hC (kept R (old n p₀))
    exact ⟨_, ht, h0.trans hS.newPoint_spec.2.1, fun x hx => by
      have h := hax x hx
      simp only [if_true] at h
      exact ⟨h.1, h.2.1⟩⟩
  · obtain ⟨q, rfl⟩ := (hS.newPoint_spec.2.2.2 y).2 (.inr hy)
    have hq : q ≠ kept R (old n p₀) := fun e => hS.newPoint_spec.2.2.1 (e ▸ hy.2)
    obtain ⟨ht, h0, hax⟩ := hS.chart_spec hC q
    refine ⟨fun e => hq (hS.newPoint_spec.1 (e.trans hS.newPoint_spec.2.1.symm)), _, ht, h0,
      fun x hx => ?_⟩
    have h := hax x hx
    simp only [if_neg hq] at h
    exact ⟨h.1, h.2.1⟩

end IsSetting

end FingerDrawing

end FloerTheory.BorderedUniqueness

end
