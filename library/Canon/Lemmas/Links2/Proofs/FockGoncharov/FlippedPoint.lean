/-
A tropical point of the `A`-space in the chart of a flipped graph.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Degree
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipStrands

/-!
# A tropical point in the chart of a flipped graph

`FGDuality.IA.flipped l k` is the point `l` of the `A`-space with integral tropical values, read on
the graph flipped at the edge `k`.  It has the same coordinates as `l` in all the charts of the
atlas that both graphs give: those reached by the involution of a set of holes and a sequence of
flips.

## Main results

* `Published2.Links.FlippedPoint.tropAFlip_tropTwist`: rescaling at holes commutes with flips.
* `Published2.Links.FlippedPoint.chart_flipped`: the coordinates of the flipped point.
-/

open FockGoncharov FockGoncharov.TrivalentRibbonGraph ConjectureProofs.FGDuality
  ConjectureProofs.FGDuality.IA

namespace Published2.Links.FlippedPoint

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The tropical rescaling at the holes of a set commutes with the tropical flip. -/
theorem tropAFlip_tropTwist (σ : Finset Γ.Hole) (a : E → ℤ) :
    tropAFlip Γ k (tropTwist Γ σ a) =
      tropTwist (Γ.flip k) (σ.map (flipHole Γ k).toEmbedding) (tropAFlip Γ k a) := by
  let T : E × Bool → ℤ := fun d => if Γ.hole d ∈ σ then tropHorocycle Γ a d else 0
  let T' : E × Bool → ℤ := fun d =>
    if (Γ.flip k).hole d ∈ σ.map (flipHole Γ k).toEmbedding then
      tropHorocycle (Γ.flip k) (tropAFlip Γ k a) d else 0
  have hcongr : ∀ {d d'}, Γ.hole d = Γ.hole d' → T d = T d' := fun {d d'} h => by
    simp only [T, h, tropHorocycle]
  have hcongr' : ∀ {d d'}, (Γ.flip k).hole d = (Γ.flip k).hole d' → T' d = T' d' :=
    fun {d d'} h => by simp only [T', h, tropHorocycle]
  have hT : ∀ d : E × Bool, d.1 ≠ k ∨ Γ.IsLoop k → T' d = T d := fun d hd => by
    have e : flipHole Γ k (Γ.hole d) = (Γ.flip k).hole d :=
      hd.elim (flipHole_hole Γ k d) fun h => flipHole_hole_of_isLoop Γ k h d
    simp only [T, T', ← e, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact if_congr Iff.rfl (tropHorocycle_tropAChart Γ a [k] d d e) rfl
  have hother : ∀ (b : E × Bool → ℤ) (d : E × Bool), b (d.1, false) + b (d.1, true) =
      b d + b (otherEnd d) := by
    rintro b ⟨e, _ | _⟩
    · rfl
    · exact add_comm _ _
  have hrot : ∀ y, T (otherEnd (Γ.rot y)) = T y := fun y => hcongr (hole_otherEnd_rot Γ y)
  have htw : ∀ d : E × Bool, tropTwist Γ σ a d.1 = a d.1 + (T d + T (otherEnd d)) := fun d => by
    rw [← hother, ← add_assoc]
    rfl
  funext e
  change _ = tropAFlip Γ k a e + T' (e, false) + T' (e, true)
  by_cases hl : Γ.IsLoop k
  · rw [tropAFlip_of_isLoop Γ k hl, tropAFlip_of_isLoop Γ k hl, hT _ (.inr hl), hT _ (.inr hl)]
    rfl
  by_cases he : e = k
  · subst he
    obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ e hl
    obtain ⟨la', lb'⟩ := flip_left_ends Γ e hl
    have h1 : T' (e, false) = T (Γ.rot (e, false)) :=
      (hcongr' ((hole_left_eq (Γ.flip e) (e, false)).symm.trans (congrArg _ la'))).trans
        (hT _ (.inl hp))
    have h2 : T' (e, true) = T (Γ.rot (e, true)) :=
      (hcongr' ((hole_left_eq (Γ.flip e) (e, true)).symm.trans (congrArg _ lb'))).trans
        (hT _ (.inl hr))
    have h3 : T (Γ.rot (Γ.rot (e, false))) = T (e, true) := by
      rw [← hrot, Γ.rot_rot_rot]; rfl
    have h4 : T (Γ.rot (Γ.rot (e, true))) = T (e, false) := by
      rw [← hrot, Γ.rot_rot_rot]; rfl
    have h5 : tropTwist Γ σ a e = a e + (T (e, false) + T (e, true)) := htw (e, false)
    rw [tropAFlip_self Γ e hl, tropAFlip_self Γ e hl, htw, htw, htw, htw, h5, h1, h2]
    simp only [hrot, h3, h4]
    omega
  · rw [tropAFlip_of_ne Γ k _ e he, tropAFlip_of_ne Γ k _ e he, hT _ (.inl he), hT _ (.inl he)]
    rfl

variable {Γ}

/-- **The point in the chart of the flipped graph.** The coordinates of the flipped point in a chart
of the flipped graph are those of the point in the same chart of the graph. -/
theorem chart_flipped (l : ATropicalPoint Γ) (σ : Finset Γ.Hole) (w : List E) :
    (flipped l k).chart (σ.map (flipHole Γ k).toEmbedding, w) = l.chart (σ, k :: w) := by
  rw [ATropicalPoint.chart_eq, ATropicalPoint.chart_eq]
  exact congrArg (fun b => tropAChart (Γ.flip k) b w) (tropAFlip_tropTwist Γ k σ l.coord).symm

end Published2.Links.FlippedPoint
