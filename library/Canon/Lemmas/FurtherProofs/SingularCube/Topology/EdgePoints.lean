import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Circles

/-!
# Points on the arcs of a marked diagram

On each arc of a diagram with a marked arc there is a point that is no crossing.  In every link over
the diagram these points show which components of the smoothed links are the circles of the smoothed
diagrams.

## Main result

* `FurtherProofs.SingularCube.exists_edgePoints`
-/

open Diagram Metric Set
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {p : P.mirror.Edge} {o : P.Orientation} {k : ℕ} {D : PlaneDiagram k}
  {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- **Points on the arcs of a marked diagram.**  The point on the marked arc `p` lies on the given
component `i`.  If charts at the crossings keep away from the points, then these are the points of
the darts, arcs and circles of the diagram in the smoothed links. -/
theorem exists_edgePoints (hM : P.IsMarking o D comp par) {i : Fin k}
    (hcomp : ∀ d, P.mirror.edgeOf d = p → comp d = i)
    (hloop : ∀ l, p = Sum.inr l → ∀ t, D i t ∉ D.crossings) :
    ∃ (j : P.mirror.Edge → Fin k) (t : P.mirror.Edge → ℝ), j p = i ∧
      (∀ e, D (j e) (t e) ∉ D.crossings) ∧
        ∀ {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
          {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
          IsMarkedSystem o D L comp par φ → (∀ e c, L (j e) (t e) ∉ range (φ c)) →
            ∀ {m : (P.Crossing → ZMod 3) → ℕ}
              {link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m v)},
              (∀ v, (link v).carrier = smoothing L φ v) →
                ∃ C : Corners P link φ, C.point = fun e => L (j e) (t e) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin P.loops ≃ {i : Fin k // ∀ t, D i t ∉ D.crossings},
      ∀ l, p = Sum.inr l → (ℓ l : Fin k) = i := by
    let ℓ := (Finite.equivFinOfCardEq hM.2.2.2.2.2.2.symm).symm
    rcases p with q | l
    · exact ⟨ℓ, fun l hl => absurd hl Sum.inl_ne_inr⟩
    · refine ⟨ℓ.trans (Equiv.swap (ℓ l) ⟨i, hloop l rfl⟩), fun l' hl => ?_⟩
      obtain rfl := Sum.inr.inj hl
      exact congrArg Subtype.val (Equiv.swap_apply_left (ℓ l) ⟨i, hloop l rfl⟩)
  obtain ⟨j, t, hjt, hj, hd⟩ := exists_edgeParam hM ℓ
  refine ⟨j, t, ?_, hjt, fun {L φ} hS hball {m link} hlink => ?_⟩
  · rcases p with q | l
    · have hq : P.mirror.edgeOf q.out = Sum.inl q := congrArg Sum.inl q.out_eq
      obtain ⟨d', hd', -, h, -⟩ := hd q.out
      rw [hq] at h
      rw [h, ← hcomp _ hq]
      rcases hd' with rfl | rfl
      exacts [rfl, hM.comp_edge _]
    · exact (hj l).trans (hℓ l rfl)
  · replace hball : ∀ e c (s : Set _), L (j e) (t e) ∉ φ c '' s := fun e c s h =>
      hball e c (image_subset_range _ _ h)
    obtain ⟨turn, hturn⟩ := hS.exists_isTurn
    obtain ⟨R, hR, hmem⟩ := hS.exists_isArcSystem hturn
    refine hR.exists_corners hS hturn ℓ hlink (fun e c => hball e c _) (fun d => ?_)
      fun l => hj l ▸ mem_range_self _
    obtain ⟨d', hd', ho, h1, h2, h3⟩ := hd d
    have h4 : R d' = R d := by
      rcases hd' with rfl | rfl
      exacts [rfl, hR.apply_edge d]
    have h5 := fun c => hball (P.mirror.edgeOf d) c (ball 0 1)
    rw [h1] at h5 ⊢
    exact h4 ▸ hmem d' ho _ h2 h3 h5

end FurtherProofs.SingularCube
