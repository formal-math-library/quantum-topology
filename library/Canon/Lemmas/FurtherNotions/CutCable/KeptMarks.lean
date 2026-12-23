/-
With marked points on all bands one projector on each component is enough.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.KeptBoxes
import Canon.Lemmas.FurtherNotions.CutCable.CableCross
import Canon.Lemmas.FurtherNotions.CutCable.Stops

/-!
# One projector on each component

When every band of a cut cable has a marked point, the projectors absorb into one another along the
strands, until there is one left on each component.  It does not matter which ones are left.

## Main results

* `FurtherNotions.CutCable.exists_isBefore`: a marked point comes before each marked point.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_markedComplex_univ`: one projector on each component
  is enough.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory Diagram Diagram.PD

section Previous

variable {P : PD} {o : P.Orientation} {m : P.Component → ℕ} (hm : ∀ i, 0 < m i) {r : ℕ}
  {b : Fin r → Band o m}

/-- The marked point `i` comes before `j`, next to it or across one crossing. -/
def IsBefore (b : Fin r → Band o m) (i j : Fin r) : Prop :=
  next b (Sum.inr i) = Sum.inr j ∨
    ∃ d, next b (Sum.inr i) = Sum.inl d ∧ next b (Sum.inl (nextBand hm d)) = Sum.inr j

/-- A stop on a band with another one on it does not follow itself. -/
theorem next_ne_self {x y : Stop o m r} (h : stopBand b x = stopBand b y) (hxy : x ≠ y) :
    next b x ≠ x := by
  intro hx
  have h₁ := (List.formPerm_apply_mem_eq_self_iff _ (nodup_stops b _) x (mem_stops.2 rfl)).1 hx
  have h₂ := mem_stops.2 (rfl : stopBand b x = _)
  have h₃ := mem_stops.2 h.symm
  rcases hL : stops b (stopBand b x) with - | ⟨a, - | ⟨a', L⟩⟩ <;> rw [hL] at h₁ h₂ h₃
  · exact absurd h₂ List.not_mem_nil
  · exact hxy ((List.mem_singleton.1 h₂).trans (List.mem_singleton.1 h₃).symm)
  · simp at h₁

/-- With marked points on all bands, one comes before each of them. -/
theorem exists_isBefore (hb : ∀ t, ∃ j, b j = t) (j : Fin r) : ∃ i, IsBefore hm b i j := by
  have h : next b ((next b).symm (Sum.inr j)) = Sum.inr j := Equiv.apply_symm_apply _ _
  rcases h₁ : (next b).symm (Sum.inr j) with d | i
  · have h' : next b ((next b).symm (Sum.inl ((nextBand hm).symm d))) =
        Sum.inl ((nextBand hm).symm d) := Equiv.apply_symm_apply _ _
    rcases h₂ : (next b).symm (Sum.inl ((nextBand hm).symm d)) with d' | i
    · rw [h₂] at h'
      have h₃ := stopBand_next b (Sum.inl d')
      rw [h'] at h₃
      obtain ⟨a, ha⟩ := hb (Sum.inl d')
      refine absurd ?_
        (next_ne_self (b := b) (x := Sum.inl d') (y := Sum.inr a) ha.symm Sum.inl_ne_inr)
      rw [h', Sum.inl_injective h₃]
    · rw [h₂] at h'
      exact ⟨i, Or.inr ⟨_, h', by rw [Equiv.apply_symm_apply, ← h₁, h]⟩⟩
  · rw [h₁] at h
    exact ⟨i, Or.inl h⟩

/-- **Following the strands back** one meets the marked points in this order. -/
theorem exists_iterate_eq {prev : Fin r → Fin r} (hprev : ∀ j, IsBefore hm b (prev j) j) :
    ∀ (n : ℕ) (s j : Fin r), (travel hm b)^[n] (Sum.inr s) = Sum.inr j → ∃ n', prev^[n'] j = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s j h
    rcases n with - | n
    · exact ⟨0, (Sum.inr_injective h).symm⟩
    · rw [Function.iterate_succ_apply'] at h
      rcases hprev j with h₁ | ⟨d, h₁, h₂⟩
      · have h₃ := (travel hm b).injective (h.trans (travel_of_inr hm b h₁).symm)
        obtain ⟨n', hn'⟩ := ih n (by omega) s _ h₃
        exact ⟨n' + 1, hn'⟩
      · have h₃ := (travel hm b).injective (h.trans (travel_of_inr hm b h₂).symm)
        rcases n with - | n
        · exact absurd h₃ Sum.inr_ne_inl
        · rw [Function.iterate_succ_apply'] at h₃
          have h₄ := (travel hm b).injective (h₃.trans (travel_of_inl hm b h₁).symm)
          obtain ⟨n', hn'⟩ := ih n (by omega) s _ h₄
          exact ⟨n' + 1, hn'⟩

end Previous

section Kept

variable {P : PD} {o : P.Orientation} {k r : ℕ} {l : Fin r → ℕ} {e : P.Component ≃ Fin k}
  {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (Ω : MarkedPoints o (colourMult e n) l) {R : Type}
  [CommRing R] {C : ∀ w, BddTangleComplex R w} (hC : ∀ w, (C w).IsProjectorLike)
  (ov : P.Crossing → Bool)

include hn hC in
/-- **One box on each component is enough**: with marked points on all bands, the boxes outside `S₀`
may be left out when `S₀` meets every component. -/
theorem nonempty_homotopyEquiv_markedComplex_univ (hfull : ∀ t, ∃ j, Ω.1 j = t)
    {S₀ : Finset (Fin r)} (hS₀ : ∀ i, ∃ j ∈ S₀, bandComponent (Ω.1 j) = i) :
    Nonempty (HomotopyEquiv (markedComplex Ω ov (keptBoxes C l Finset.univ))
      (markedComplex Ω ov (keptBoxes C l S₀))) := by
  have hm : ∀ i, 0 < colourMult e n i := fun i => hn _
  choose prev hprev using exists_isBefore hm hfull
  refine FurtherTheory.ColouredLink.of_forall_erase prev (S₀ := S₀) (fun j => ?_)
    (P := fun S => Nonempty (HomotopyEquiv (markedComplex Ω ov (keptBoxes C l S))
      (markedComplex Ω ov (keptBoxes C l S₀)))) ⟨HomotopyEquiv.refl _⟩
    fun S j hj _ hj' hne ⟨E⟩ => ?_
  · obtain ⟨s, hs, h⟩ := hS₀ (bandComponent (Ω.1 j))
    obtain ⟨a, ha⟩ :=
      (sameCycle_travel hm Ω.1 (x := Sum.inr s) (y := Sum.inr j) h).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at ha
    obtain ⟨a', rfl⟩ := exists_iterate_eq hm hprev a s j ha
    exact ⟨a', hs⟩
  · have step : Nonempty (HomotopyEquiv (markedComplex Ω ov (keptBoxes C l S))
        (markedComplex Ω ov (keptBoxes C l (S.erase j)))) := by
      rcases hprev j with h | ⟨d, h₁, h₂⟩
      · exact nonempty_homotopyEquiv_markedComplex_next Ω hn hC ov hj' hj hne.symm h
      · exact nonempty_homotopyEquiv_markedComplex_cross Ω hn hC ov hj' hj hne.symm h₁ h₂ rfl
    obtain ⟨E'⟩ := step
    exact ⟨E'.trans E⟩

end Kept

end FurtherNotions.CutCable
