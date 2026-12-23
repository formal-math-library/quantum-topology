/-
Two balls taken out of a diagram.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram

/-!
# Taking two balls out of a diagram

Two disjoint balls of the open unit ball which miss the ball of a diagram, and whose spheres its
surface crosses along links, become input balls of the diagram with the surface less both open
balls.

## Main results

* `Lasagna.Diagram.exists_removeBalls`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna

/-- **Two balls taken out of a diagram.** -/
theorem Diagram.exists_removeBalls {L K T : SphereLink} (D : Diagram (fun _ : Unit => L) T)
    (b : Bool → Ball (Manifold.Orientation.euclidean 4))
    (hb : ∀ β, (b β).image ⊆ Metric.ball 0 1) (hdisj : Disjoint (b true).image (b false).image)
    (hout : ∀ β, Disjoint (D.ball ()).image (b β).image)
    (hK : ∀ β, D.surface.Crosses (b β) K) :
    ∃ D' : Diagram (Sum.elim (fun _ : Bool => K) fun _ : Unit => L) T,
      (∀ β, D'.ball (.inl β) = b β) ∧ D'.ball (.inr ()) = D.ball () ∧
      D'.surface.carrier = D.surface.carrier \ ⋃ β, (b β).toFun '' Metric.ball 0 1 ∧
      D'.surface.frames = {x | x ∈ D.surface.frames ∧
        x.1.proj ∉ ⋃ β, (b β).toFun '' Metric.ball 0 1} ∧
      D'.surface.normal = {x | x ∈ D.surface.normal ∧
        x.proj ∉ ⋃ β, (b β).toFun '' Metric.ball 0 1} := by
  obtain ⟨-, D₁, -, hb₁, hs₁, hc₁, hf₁, hn₁, -⟩ :=
    D.exists_insertion_of_crosses_outer (b true) K (hb true) (fun _ => hout true) (hK true)
  have hmiss : range (b false).sphereMap ⊆ ((b true).toFun '' Metric.ball 0 1)ᶜ :=
    range_subset_iff.2 fun p hp => disjoint_left.1 hdisj
      (image_mono ball_subset_closedBall hp) (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  obtain ⟨-, D₂, -, hb₂, hs₂, hc₂, hf₂, hn₂, -⟩ :=
    D₁.exists_insertion_of_crosses_outer (b false) K (hb false)
      (fun i => match i with
        | none => by rw [hb₁]; exact hdisj
        | some _ => by rw [hs₁]; exact hout false)
      ((hK false).of_cut (hc₁.trans (Set.sdiff_eq _ _)) hf₁ hn₁ hmiss)
  let e : Bool ⊕ Unit ≃ Option (Option Unit) :=
    { toFun := Sum.elim (fun β => if β then some none else none) fun u => some (some u)
      invFun := fun i => i.elim (.inl false) fun j => j.elim (.inl true) .inr
      left_inv := by rintro ((_ | _) | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  obtain ⟨D', hball, hS⟩ := D₂.exists_relabel e
    (L' := Sum.elim (fun _ : Bool => K) fun _ : Unit => L) (by rintro ((_ | _) | _) <;> rfl)
  have hU : ∀ {x : EuclideanSpace ℝ (Fin 4)}, x ∉ ⋃ β, (b β).toFun '' Metric.ball 0 1 ↔
      x ∉ (b true).toFun '' Metric.ball 0 1 ∧ x ∉ (b false).toFun '' Metric.ball 0 1 := fun {x} =>
    ⟨fun h => ⟨fun hx => h (mem_iUnion.2 ⟨_, hx⟩), fun hx => h (mem_iUnion.2 ⟨_, hx⟩)⟩,
      fun h hx => by
        obtain ⟨_ | _, hx⟩ := mem_iUnion.1 hx
        exacts [h.2 hx, h.1 hx]⟩
  refine ⟨D', fun β => ?_, (hball _).trans ((hs₂ _).trans (hs₁ _)), ?_, ?_, ?_⟩
  · cases β
    exacts [(hball _).trans hb₂, (hball _).trans ((hs₂ _).trans hb₁)]
  · rw [hS, hc₂, hc₁]
    ext x
    simp only [mem_sdiff, hU, and_assoc]
  · rw [hS, hf₂, hf₁]
    ext x
    simp only [mem_ofPred_eq, hU, and_assoc]
  · rw [hS, hn₂, hn₁]
    ext x
    simp only [mem_ofPred_eq, hU, and_assoc]

end Lasagna

end
