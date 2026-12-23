/-
Turns of discs round the axis.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Copies
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutLine

/-!
# Turns of discs round the axis

Along its boundary arcs a disc turns round the third axis, and its covectors turn in the planes
through this axis.  Over a thin knot these numbers tell apart the discs that stay near the ends of
their positive chords and those that go over half of the circle, upwards or downwards.

## Main definitions

* `KnotContact.ConeDisc.HasArgChange D g α`: the change of the argument of `g` along `D`.
* `KnotContact.ConeDisc.RotatesBy D α`: the disc turns round the axis by `α`.
* `KnotContact.ConeDisc.TiltsBy D α`: its covectors turn by `α`.

## Main results

* `KnotContact.ConeDisc.HasArgChange.eq`, `KnotContact.ConeDisc.HasArgChange.of_isSame`:
  the change is unique, and equal discs have the same one.
-/

open Filter Set Topology
open ContactCurves.ConormalDGA (tendsto_lineMap)

noncomputable section

namespace KnotContact

/-- The first two coordinates of a point. -/
def planar (q : Space) : ℂ :=
  q 0 + q 1 * Complex.I

/-- The part of a covector in the plane through its base point and the third axis. -/
def across (x : Phase) : ℂ :=
  ((x.1 0 * x.2 0 + x.1 1 * x.2 1) / ‖planar x.1‖ : ℝ) + x.2 2 * Complex.I

variable {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

namespace ConeDisc

/-- Along the boundary arcs of the disc the argument of `g` changes by `α` in all. -/
def HasArgChange (D : ConeDisc K J) (g : Phase → ℂ) (α : ℝ) : Prop :=
  ∃ (φ : ℝ → ℝ) (a b : Fin (D.arity + 1) → ℝ),
    (∀ s : ℝ, (∀ i, s ≠ D.puncture i) → ContinuousAt φ s ∧ HasArg (g (D.toFun s)) (φ s)) ∧
    (∀ j, Tendsto φ (arcStart D.puncture j) (𝓝 (a j)) ∧
      Tendsto φ (arcEnd D.puncture j) (𝓝 (b j))) ∧ ∑ j, (b j - a j) = α

/-- Along its boundary arcs the disc turns round the third axis by `α` in all. -/
def RotatesBy (D : ConeDisc K J) (α : ℝ) : Prop :=
  D.HasArgChange (fun x => planar x.1) α

/-- Along the boundary arcs of the disc its covectors turn by `α` in all, in the planes through the
third axis. -/
def TiltsBy (D : ConeDisc K J) (α : ℝ) : Prop :=
  D.HasArgChange across α

variable {D E : ConeDisc K J} {g : Phase → ℂ} {α β : ℝ}

/-- The change of the argument is unique. -/
theorem HasArgChange.eq (h : D.HasArgChange g α) (h' : D.HasArgChange g β) : α = β := by
  obtain ⟨φ, a, b, hφ, hab, rfl⟩ := h
  obtain ⟨ψ, c, d, hψ, hcd, rfl⟩ := h'
  refine Finset.sum_congr rfl fun j _ => ?_
  have := arcStart_neBot (t := D.puncture) j
  have := arcEnd_neBot (t := D.puncture) j
  have h1 := cutArc_mem_arcStart D.puncture_strictMono j
  have h2 := cutArc_mem_arcEnd D.puncture_strictMono j
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem h1
  have key : ∀ s ∈ cutArc D.puncture j, φ s - ψ s = φ x - ψ x := fun s hs => by
    have h3 := HasArg.sub_eq_sub (isPreconnected_cutArc j)
      (fun s hs => (hφ s (ne_of_mem_cutArc hs)).1.continuousWithinAt)
      (fun s hs => (hψ s (ne_of_mem_cutArc hs)).1.continuousWithinAt)
      (fun s hs => (hφ s (ne_of_mem_cutArc hs)).2) (fun s hs => (hψ s (ne_of_mem_cutArc hs)).2)
      hx hs
    linarith
  have h3 := tendsto_nhds_unique_of_eventuallyEq ((hab j).1.sub (hcd j).1) tendsto_const_nhds
    (mem_of_superset h1 key)
  have h4 := tendsto_nhds_unique_of_eventuallyEq ((hab j).2.sub (hcd j).2) tendsto_const_nhds
    (mem_of_superset h2 key)
  linarith

/-- Equal discs have the same change, if the argument does not depend on the length of the
covector. -/
theorem HasArgChange.of_isSame (h : D.IsSame E) (hα : D.HasArgChange g α)
    (hg : ∀ (x : Phase) (c : ℝ), 0 < c → ∀ a, HasArg (g x) a → HasArg (g (x.1, c • x.2)) a) :
    E.HasArgChange g α := by
  obtain ⟨k, x, hx, u, p, q, u1, u2, u3, u4, u5, u6, u7⟩ := D
  obtain ⟨k', x', hx', u', p', q', v1, v2, v3, v4, v5, v6, v7⟩ := E
  obtain ⟨a, ha, b, c, hc, hk, hp, hi, hf⟩ := h
  simp only at hk
  subst hk
  simp only [Fin.cast_eq_self] at hi hf
  obtain ⟨φ, y, z, hφ, hyz, hs⟩ := hα
  dsimp only at hφ hyz
  refine ⟨fun s => φ (a * s + b), y, z, fun s hs => ?_, fun j => ?_, hs⟩
  · obtain ⟨h1, h2⟩ := hφ (a * s + b) fun i e =>
      hs i (mul_left_cancel₀ ha.ne' (add_right_cancel (e.trans (hi i).2)))
    refine ⟨h1.comp (f := fun t => a * t + b) (x := s) (by fun_prop), ?_⟩
    dsimp only
    rw [hf s ⟨by simp, fun i e => hs i (Complex.ofReal_inj.1 e)⟩]
    push_cast at h2
    exact hg _ c hc _ h2
  · refine ⟨(hyz j).1.comp ?_, (hyz j).2.comp ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact (tendsto_lineMap ha b 0).2.1
      · simpa only [arcStart, Fin.cons_succ, (hi i).2] using (tendsto_lineMap ha b (x' i)).2.2.2
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [arcEnd, Fin.snoc_last] using (tendsto_lineMap ha b 0).1
      · simpa only [arcEnd, Fin.snoc_castSucc, (hi i).2] using (tendsto_lineMap ha b (x' i)).2.2.1

theorem RotatesBy.of_isSame (h : D.IsSame E) (hα : D.RotatesBy α) : E.RotatesBy α :=
  HasArgChange.of_isSame h hα fun _ _ _ _ => id

/-- The argument of the part in the plane through the axis does not depend on the length of the
covector. -/
theorem _root_.KnotContact.HasArg.across_smul {x : Phase} {a : ℝ} (h : HasArg (across x) a) {c : ℝ}
    (hc : 0 < c) : HasArg (across (x.1, c • x.2)) a := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨c * R, mul_pos hc hR, ?_⟩
  rw [Complex.ofReal_mul, mul_assoc, ← h, across, across]
  simp
  ring

theorem TiltsBy.of_isSame (h : D.IsSame E) (hα : D.TiltsBy α) : E.TiltsBy α :=
  HasArgChange.of_isSame h hα fun _ _ hc _ h => h.across_smul hc

/-- The change does not see the knot. -/
theorem hasArgChange_carry {U : Set Space} (h : AgreesOver U K K') (hD : D.IsOver U) :
    (D.carry h hD).HasArgChange g α ↔ D.HasArgChange g α :=
  Iff.rfl

end ConeDisc

end KnotContact

end
