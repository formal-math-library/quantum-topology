/-
The fan of corners round an interior marked point.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PunctureCycle

/-!
# The fan round a puncture

No side at an interior marked point is a boundary interval, so the corners there are closed and
form one cycle.  In a triangulation without loop at the point and without self-folded faces this
is a fan of at least two different faces, each glued to the next one.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_punctureFan`: the fan.
-/

open Surface Function FockGoncharov
open scoped Manifold

namespace GarsideBaxter.DonaldsonThomas

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **The fan at a puncture** in a triangulation without loop there and without self-folded
faces. -/
theorem exists_punctureFan (hT : ∀ f, Injective (T.side f)) {p : P}
    (hp : (p : M) ∉ TopManifold.boundary 2 M)
    (hloop : ∀ f k l, cornerPoint T (f, k) = p → cornerPoint T (f, l) = p → k = l) :
    ∃ (N : ℕ) (c : ℕ → F × Fin 3), IsPunctureFan T c N ∧
      ∀ q, cornerPoint T q = p ↔ ∃ s < N, c s = q := by
  obtain ⟨f₀, k₀, h₀⟩ := exists_cornerTendsto_eq T p.2
  set q₀ : F × Fin 3 := (f₀, k₀)
  have hq₀ : cornerPoint T q₀ = p := (eq_cornerPoint (p := p) h₀).symm
  have hclosed : IsClosedCorner T q₀ := isClosedCorner_of_notMem_boundary (hq₀ ▸ hp)
  set N := minimalPeriod (nextCorner T) q₀ with hN
  have hN0 : 0 < N := minimalPeriod_pos_of_mem_periodicPts hclosed.mem_periodicPts
  have hper : ∀ i, (nextCorner T)^[i + N] q₀ = (nextCorner T)^[i] q₀ := fun i =>
    iterate_add_minimalPeriod_eq
  set c : ℕ → F × Fin 3 := fun s => (nextCorner T)^[(N - 1) * s] q₀ with hc
  have hmul : ∀ s t, (nextCorner T)^[N * s + t] q₀ = (nextCorner T)^[t] q₀ := by
    intro s t
    induction s with
    | zero => simp
    | succ s ih => rw [show N * (s + 1) + t = N * s + t + N by ring, hper, ih]
  have hback : ∀ s, (nextCorner T)^[s] (c s) = q₀ := fun s => by
    rw [hc, ← iterate_add_apply, show s + (N - 1) * s = N * s + 0 by
      obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      ring, hmul]
    rfl
  have hsucc : ∀ s, nextCorner T (c (s + 1)) = c s := fun s => by
    simp only [hc]
    rw [← iterate_succ_apply' (nextCorner T),
      show ((N - 1) * (s + 1)).succ = (N - 1) * s + N by rw [mul_add, mul_one]; omega, hper]
  have hmate : ∀ s, T.IsMate ((c s).1, (c s).2 + 2) (c (s + 1)) := fun s => by
    have h := (hclosed.iterate ((N - 1) * (s + 1))).mate
    have e := (nextCorner_eq h).symm.trans (hsucc s)
    refine IdealTriangulation.IsMate.symm ?_
    rw [← e]
    simpa [add_assoc, hc] using h
  have hperiodic : ∀ s, c (s + N) = c s := fun s => by
    rw [hc]
    simp only
    rw [mul_add, add_comm, mul_comm (N - 1) N, hmul]
  have hpt : ∀ s, cornerPoint T (c s) = p := by
    intro s
    induction s with
    | zero => simpa [hc] using hq₀
    | succ s ih =>
      have h := (cornerPoint_eq_of_isMate (hmate s)).2
      simp only [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero] at h
      exact h.symm.trans ih
  have hinj : Set.InjOn c (Set.Iio N) := by
    suffices key : ∀ s t, s < t → t < N → c s ≠ c t by
      intro s (hs : s < N) t (ht : t < N) e
      rcases lt_trichotomy s t with h | h | h
      exacts [absurd e (key s t h ht), h, absurd e.symm (key t s h hs)]
    intro s t hst ht e
    have h1 : (nextCorner T)^[t - s] q₀ = q₀ := by
      conv_lhs => rw [← hback s, ← iterate_add_apply, Nat.sub_add_cancel hst.le, e, hback t]
    have := IsPeriodicPt.minimalPeriod_le (f := nextCorner T) (by omega : 0 < t - s) h1
    omega
  have hcover : ∀ q, cornerPoint T q = p → ∃ s < N, c s = q := by
    intro q hq
    suffices h : ∀ a b, Relation.EqvGen (CornerGlued T.side) a b →
        ((∃ s, c s = a) ↔ ∃ s, c s = b) by
      have hv : T.vertex q₀.1 q₀.2 = T.vertex q.1 q.2 :=
        vertex_eq_of_cornerTendsto h₀ (hq ▸ tendsto_cornerPoint T q.1 q.2)
      obtain ⟨s, rfl⟩ := (h q₀ q (Quot.eqvGen_exact hv)).1 ⟨0, by simp [hc]⟩
      refine ⟨s % N, Nat.mod_lt _ hN0, ?_⟩
      have e : ∀ j, c (s % N + j * N) = c (s % N) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [show s % N + (j + 1) * N = s % N + j * N + N by ring, hperiodic, ih]
      rw [← e (s / N), Nat.mod_add_div']
    intro a b h
    induction h with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel a b h =>
      have hm : T.IsMate a (b.1, b.2 + 2) := h
      have e : nextCorner T a = b := (nextCorner_eq hm).trans (by simp [add_assoc])
      refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ⟨s + 1, ?_⟩⟩
      · obtain ⟨t, ht⟩ : ∃ t, s + N = t + 1 := ⟨s + N - 1, by omega⟩
        exact ⟨t, (hsucc t).symm.trans (by rw [← ht, hperiodic, hs, e])⟩
      · exact nextCorner_injOn (hclosed.iterate _ 0) ⟨_, hm⟩ ((hsucc s).trans (hs.trans e.symm))
  have hinj' : Set.InjOn (fun s => (c s).1) (Set.Iio N) := fun s hs t ht e => by
    refine hinj hs ht (Prod.ext e (hloop (c s).1 _ _ (hpt s) ?_))
    rw [show (c s).1 = (c t).1 from e]
    exact hpt t
  refine ⟨N, c, ⟨?_, hperiodic, hmate, hinj'⟩, fun q => ⟨hcover q, ?_⟩⟩
  · by_contra h
    have h1 : N = 1 := by omega
    have e : c 1 = c 0 := by simpa [h1] using hperiodic 0
    have hm := hmate 0
    rw [zero_add, e] at hm
    exact absurd (hT _ hm.2) (by simp)
  · rintro ⟨s, -, rfl⟩
    exact hpt s

end GarsideBaxter.DonaldsonThomas
