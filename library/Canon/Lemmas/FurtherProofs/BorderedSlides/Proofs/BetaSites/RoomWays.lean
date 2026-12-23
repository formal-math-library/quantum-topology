/-
Ways through rooms across alpha curves.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RisingPush
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RoomFingers

/-!
# Ways through rooms

An open connected set off the beta curves and off a closed set is cut by the alpha curves into
rooms, and one comes from each of them to each other one across finitely many alpha curves.  Let
the chart of a finger miss the closed set.  A rising push carries each room that is not next to the
pushed beta line into one room, and the tip of the finger is next to it if the room meets the chart.

## Main definitions

* `FurtherProofs.BorderedSlides.IsWay`: a way through rooms.

## Main results

* `FurtherProofs.BorderedSlides.exists_isWay`: there are ways.
* `FurtherProofs.BorderedSlides.image_room_subset`: where a room goes.
* `FurtherProofs.BorderedSlides.tip_mem_closure_room`: the tip is next to it.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

section Ways

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k} {Z Q B : Set S}

/-- **A way through rooms**: the rooms of the points `z 0, …, z n`, the points `r l` of the curves
between them, all in the set `Q`, and at the end a point `r n` of the set `B`. -/
structure IsWay (H : CurveSystem S m k) (Z Q B : Set S) (n : ℕ) (z r : ℕ → S) : Prop where
  /-- The rooms. -/
  mem : ∀ l ≤ n, z l ∈ Q ∩ H.complement
  /-- The points between them. -/
  wall : ∀ l < n, r l ∈ Q \ H.complement
  /-- They are next to one room. -/
  mem_closure : ∀ l ≤ n, r l ∈ closure (room H Z (z l))
  /-- They are next to the following room. -/
  mem_closure_succ : ∀ l < n, r l ∈ closure (room H Z (z (l + 1)))
  /-- The last point. -/
  last : r n ∈ B

/-- A way begins with any point of its first room. -/
theorem IsWay.congr {n : ℕ} {z r : ℕ → S} (h : IsWay H Z Q B n z r) {x : S}
    (hx : x ∈ Q ∩ H.complement) (he : room H Z x = room H Z (z 0)) :
    IsWay H Z Q B n (update z 0 x) r := by
  have key : ∀ l, room H Z (update z 0 x l) = room H Z (z l) := fun l => by
    rcases eq_or_ne l 0 with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]
  refine ⟨fun l hl => ?_, h.wall, fun l hl => key l ▸ h.mem_closure l hl,
    fun l hl => key (l + 1) ▸ h.mem_closure_succ l hl, h.last⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · rwa [update_self]
  · rw [update_of_ne hl0]
    exact h.mem l hl

/-- A way is lengthened at its beginning. -/
theorem IsWay.cons {n : ℕ} {z r : ℕ → S} (h : IsWay H Z Q B n z r) {x q : S}
    (hx : x ∈ Q ∩ H.complement) (hq : q ∈ Q \ H.complement) (hqx : q ∈ closure (room H Z x))
    (hqz : q ∈ closure (room H Z (z 0))) :
    IsWay H Z Q B (n + 1) (fun l => Nat.casesOn l x z) fun l => Nat.casesOn l q r where
  mem := by
    rintro (_ | l) hl
    exacts [hx, h.mem l (by omega)]
  wall := by
    rintro (_ | l) hl
    exacts [hq, h.wall l (by omega)]
  mem_closure := by
    rintro (_ | l) hl
    exacts [hqx, h.mem_closure l (by omega)]
  mem_closure_succ := by
    rintro (_ | l) hl
    exacts [hqz, h.mem_closure_succ l (by omega)]
  last := h.last

/-- A way without its first rooms. -/
theorem IsWay.drop {n : ℕ} {z r : ℕ → S} (h : IsWay H Z Q B n z r) {l : ℕ} (hl : l ≤ n) :
    IsWay H Z Q B (n - l) (fun a => z (a + l)) fun a => r (a + l) where
  mem a ha := h.mem _ (by omega)
  wall a ha := h.wall _ (by omega)
  mem_closure a ha := h.mem_closure _ (by omega)
  mem_closure_succ a ha := by
    rw [add_right_comm]
    exact h.mem_closure_succ _ (by omega)
  last := by
    rw [Nat.sub_add_cancel hl]
    exact h.last

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Canon.ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

include F in
/-- Near a limit of an open set there is a room that meets the set. -/
theorem exists_room_of_mem_closure (hZ : IsClosed Z) (hQ : IsOpen Q) {p : S} (hp : p ∈ closure Q)
    (hpZ : p ∉ Z) : ∃ z ∈ Q ∩ H.complement, p ∈ closure (room H Z z) := by
  have hcl := closure_minimal ((dense_complement F).open_subset_closure_inter hQ)
    isClosed_closure hp
  obtain ⟨z, hz, h⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually
    (eventually_mem_closure_room F hZ hpZ)).exists
  exact ⟨z, hz, h hz.2⟩

include F in
/-- **There is a way** through the rooms in a connected set. -/
theorem exists_isWay (hZ : IsClosed Z) (hQ : IsOpen Q) (hQc : IsPreconnected Q)
    (hQZ : Disjoint Q Z) {x y p : S} (hx : x ∈ Q ∩ H.complement) (hy : y ∈ Q ∩ H.complement)
    (hp : p ∈ B) (hpy : p ∈ closure (room H Z y)) :
    ∃ (n : ℕ) (z r : ℕ → S), z 0 = x ∧ IsWay H Z Q B n z r := by
  set W : S → Prop := fun x => ∃ (n : ℕ) (z r : ℕ → S), z 0 = x ∧ IsWay H Z Q B n z r
  have hZ' : ∀ {z}, z ∈ Q → z ∉ Z := fun h => Set.disjoint_left.1 hQZ h
  have hall := hQc.induction₂' (fun x y => (∀ z ∈ Q ∩ H.complement,
      x ∈ closure (room H Z z) → W z) → ∀ z ∈ Q ∩ H.complement, y ∈ closure (room H Z z) → W z)
    (fun q hq => ?_) (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) hy.1 hx.1
  · refine hall (fun z hz hyz => ?_) x hx (subset_closure (mem_room hx.2 (hZ' hx.1)))
    exact ⟨0, _, fun _ => p, update_self .., IsWay.congr (z := fun _ => y) ⟨fun _ _ => hy,
      fun _ h => absurd h (by omega), fun _ _ => hpy, fun _ h => absurd h (by omega), hp⟩ hz
      (room_eq (mem_room_of_mem_closure F hZ hy.2 (hZ' hy.1) hyz)).symm⟩
  have hev := eventually_mem_closure_room F hZ (hZ' hq)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hev.eventually_nhds, self_mem_nhdsWithin] with y hy hyQ
  have hnear : ∀ {z}, y ∈ closure (room H Z z) → q ∈ closure (room H Z z) := fun hyz => by
    obtain ⟨x, hx, h⟩ := ((mem_closure_iff_frequently.1 hyz).and_eventually hy).exists
    exact room_eq hx ▸ h (room_subset hx).1
  refine ⟨fun h z hz hyz => h z hz (hnear hyz), fun h z hz hqz => ?_⟩
  obtain ⟨z', hz', hyz'⟩ := exists_room_of_mem_closure F hZ hQ (subset_closure hyQ) (hZ' hyQ)
  obtain ⟨n, f, r, rfl, hway⟩ := h z' hz' hyz'
  by_cases hqc : q ∈ H.complement
  · have hm := fun {z} => mem_room_of_mem_closure F hZ (z := z) hqc (hZ' hq)
    exact ⟨n, _, r, update_self .., hway.congr hz
      ((room_eq (hm hqz)).symm.trans (room_eq (hm (hnear hyz'))))⟩
  · exact ⟨n + 1, _, _, rfl, hway.cons hz ⟨hq, hqc⟩ hqz (hnear hyz')⟩

end Ways

section Rise

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {Z : Set S} {z x : S}

/-- A room that is not next to the pushed line meets the chart beyond the alpha line alone. -/
theorem one_lt_of_notMem_closure_room (hZ : Disjoint c.chart.source Z)
    (hz : c.chart.symm !₂[0, 0] ∉ closure (room H Z z)) (hx : x ∈ room H Z z)
    (hxs : x ∈ c.chart.source) : 1 < c.chart x 1 := by
  have hxc := (c.mem_complement_iff' hxs).1 (room_subset hx).1
  by_contra! hle
  have key : ∀ I : Set ℝ, Convex ℝ I → c.chart x 1 ∈ I → (0 : ℝ) ∈ closure I → (0 : ℝ) ∉ I →
      (1 : ℝ) ∉ I → False := fun I hI hxI h0 h0' h1 =>
    hz (map_mem_closure (f := fun r : ℝ => c.chart.symm !₂[0, r])
      (c.continuous_symm.comp (by fun_prop)) h0 fun r hr => symm_mem_room hZ hI h0' h1 hxI
        (by simpa using hr) (by rwa [c.chart.left_inv hxs]))
  rcases lt_or_gt_of_ne hxc.1 with h | h
  · exact key (Iio 0) (convex_Iio 0) h (by simp) (by simp) (by simp)
  · exact key (Ioo 0 1) (convex_Ioo 0 1) ⟨h, hle.lt_of_ne hxc.2⟩ (by simp) (by simp) (by simp)

variable {φ : S ≃ₜ S} (hφ : IsRise c φ) (hZ : Disjoint c.chart.source Z)
  (hα : H'.alphaUnion = H.alphaUnion) (hβ : H'.betaUnion = φ '' H.betaUnion)
  (hz : c.chart.symm !₂[0, 0] ∉ closure (room H Z z))
include hφ hZ hα hβ hz

/-- **A room that is not next to the pushed line** is carried into a room. -/
theorem image_room_subset : φ '' room H Z z ⊆ room H' Z (φ z) := by
  by_cases hzc : z ∈ H.complement \ Z
  swap
  · rw [room, connectedComponentIn_eq_empty hzc, image_empty]
    exact empty_subset _
  refine (isPreconnected_room.image _ φ.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_room hzc.1 hzc.2)) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxc, hxZ⟩ := room_subset hx
  have hb : φ x ∉ H'.betaUnion := by
    rw [hβ, φ.injective.mem_set_image]
    exact fun h => hxc (.inr h)
  by_cases hxs : x ∈ c.chart.source
  · have hs := hφ.mem_source x hxs
    refine ⟨fun h => h.elim (fun h => ?_) hb, Set.disjoint_left.1 hZ hs⟩
    have h1 := one_lt_of_notMem_closure_room hZ hz hx hxs
    exact absurd ((c.alpha_iff _ hs).1 (hα ▸ h)) (h1.trans_le (hφ.le x hxs)).ne'
  · rw [hφ.apply_of_notMem x hxs] at hb ⊢
    exact ⟨fun h => h.elim (fun h => hxc (.inl (hα ▸ h))) hb, hxZ⟩

/-- **The tip of the finger is next to the room** that the crossed line borders. -/
theorem tip_mem_closure_room (hx : x ∈ room H Z z) (hxs : x ∈ c.chart.source) :
    c.chart.symm !₂[0, fingerProfile 0] ∈ closure (room H' Z (φ z)) := by
  have h1 := one_lt_of_notMem_closure_room hZ hz hx hxs
  have hs := hφ.mem_source x hxs
  set P : Set E2 := {v | 1 < v 1 ∧ fingerProfile (v 0) < v 1}
  have hP : IsPreconnected P := by
    have hg : Continuous fun v : E2 => (!₂[v 0, v 1 - 1 + max 1 (fingerProfile (v 0))] : E2) := by
      have := contDiff_fingerProfile.continuous
      fun_prop
    have he : (fun v : E2 => (!₂[v 0, v 1 - 1 + max 1 (fingerProfile (v 0))] : E2)) ''
        {v | 1 < v 1} = P := by
      refine Subset.antisymm ?_ fun v hv => ⟨!₂[v 0, v 1 + 1 - max 1 (fingerProfile (v 0))], ?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        have h1 : 1 < v 1 := hv
        have h2 := le_max_left 1 (fingerProfile (v 0))
        have h3 := le_max_right 1 (fingerProfile (v 0))
        constructor <;> simp <;> linarith
      · have := max_lt hv.1 hv.2
        simp only [mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · ext i; fin_cases i
        exacts [rfl, by simp; ring]
    exact he ▸ (convex_halfSpace_gt (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).isLinear
      1).isPreconnected.image _ hg.continuousOn
  have htip : 1 < fingerProfile 0 := one_lt_fingerProfile_iff.2 (by norm_num)
  refine map_mem_closure (f := fun r : ℝ => c.chart.symm !₂[0, r]) (s := Ioi (fingerProfile 0))
    (c.continuous_symm.comp (by fun_prop)) (by simp) fun r hr => ?_
  refine subset_room (hP.image _ c.continuous_symm.continuousOn) ?_
    ⟨_, ⟨h1.trans_le (hφ.le x hxs), (hφ.pos_iff x hxs).1 (one_pos.trans h1)⟩, c.chart.left_inv hs⟩
    (image_room_subset hφ hZ hα hβ hz (mem_image_of_mem _ hx))
    ⟨_, ⟨by simpa using htip.trans hr, by simpa using hr⟩, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  have hvs := c.symm_mem_source v
  refine ⟨fun h => h.elim (fun h => ?_) fun h => ?_, Set.disjoint_left.1 hZ hvs⟩
  · have := (c.alpha_iff _ hvs).1 (hα ▸ h)
    rw [c.apply_symm] at this
    exact hv.1.ne' this
  · rw [hβ] at h
    have := (hφ.mem_image_iff φ.bijective hvs).1 h
    rw [c.apply_symm] at this
    exact hv.2.ne' this

end Rise

end FurtherProofs.BorderedSlides

end
