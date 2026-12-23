/-
The boundaries of discs over a thin knot with one boundary arc on a fibre.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedArcs

/-!
# The boundaries of mixed discs over a thin knot

A disc of the quadric that joins a chord from the centre to a thin knot to another such chord turns
less than one slice round the axis, always to the same side.  So its boundary lies over the centre
or between the slice of its positive chord and a neighbouring one.

## Main results

* `KnotContact.IsEdgedPath.exists_room`: a disc with an edge on the fibre and without zeros stays
  between two slices.
* `KnotContact.Thin.IsSteep.eventually_mixed_room`,
  `KnotContact.Thin.IsSteep.eventually_mixed_boundary_mem`: where the boundaries of discs lie.
* `KnotContact.Thin.IsSteep.eventually_mixed_strip_mem`: the same for strips, on one strand.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Where a framed chord with its end on the knot ends. -/
theorem LinkCoordinates.FramedChord.IsOver.apply_left {K : SpaceKnot} {p : Space}
    {S : LinkCoordinates K p} {f : S.FramedChord} {c : LinkChord K p}
    (hf : f.IsOver (c.cylinder false)) (hc : c.finish ∈ unitConormal K) :
    K 0 (f.left 0) = c.finish.1 := by
  have h1 := f.torusPoint_left (fun h0 => by
    rw [hf.curve_ends.1] at h0
    obtain ⟨a, ha, -⟩ := hc
    exact S.ne a (ha.trans h0)) 0
  rw [turns_zero, add_zero, hf.curve_ends.1] at h1
  exact congrArg Prod.fst h1

/-- A disc with an edge on the fibre and without zeros stays between the slice where it begins and a
neighbouring one. -/
theorem IsEdgedPath.exists_room {w : ℂ → Fin 3 → ℂ} {l : ℕ} {x : Fin (l + 1) → ℝ}
    {Q : (Fin 3 → ℝ) → Fin 3 → ℂ} {lift : ℝ → Fin 3 → ℝ} {s t : Fin (l + 1) → Fin 3 → ℝ}
    (h : IsEdgedPath w x Q lift s t) {m : ℕ} (hm : 0 < m) (hw : ∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1)
    {Λ : (Fin 3 → ℝ) → ℂ} {Ψ θ : (Fin 3 → ℝ) → ℝ} (hA : HasAngles m Q Λ Ψ θ)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0)
    (hne : ∀ y ∈ upperHalf, doubled (x (Fin.last l)) (fun z => w z 2) y ^ 2 ≠ 1) :
    ∃ σ : ℤˣ, ∀ y < x (Fin.last l), (∀ i, y ≠ x i) → ∃ j,
      σ * (∑ i ∈ Finset.Iio j, (θ (t i) - θ (s i)) + (Ψ (lift y) - θ (s j))) ∈
        Icc 0 (Real.pi / (2 * m)) := by
  have hL := h.isTurnLift hm hA.continuous.2 hA.ne_zero hA.eq_exp hA.abs_sub_le hA.norm_eq hst
  have h0 (y) (hy : y ∈ upperHalf) := (doubled_mul_doubled hw (x (Fin.last l)) y hy).trans_ne
    (sub_ne_zero.2 (hne y hy).symm)
  obtain ⟨σ, key⟩ := hL.exists_room hm (fun y hy => left_ne_zero_of_mul (h0 y hy))
    fun y hy => right_ne_zero_of_mul (h0 y hy)
  refine ⟨σ, fun y hy hyx => ?_⟩
  have hy0 : 0 < x (Fin.last l) - y := sub_pos.2 hy
  have hsq : x (Fin.last l) - (-√(x (Fin.last l) - y)) ^ 2 = y := by
    rw [neg_sq, Real.sq_sqrt hy0.le, sub_sub_cancel]
  have hneg : -√(x (Fin.last l) - y) < 0 := neg_neg_of_pos (Real.sqrt_pos.2 hy0)
  obtain ⟨i, hi⟩ := exists_mem_cutArc (strictMono_doubledPoint h.strictMono)
    (s := -√(x (Fin.last l) - y)) fun i hi => by
      obtain ⟨j, hj⟩ := exists_sub_doubledPoint_sq h.strictMono i
      exact hyx j (by rw [← hj, ← hi, hsq])
  induction i using Fin.addCases (m := l + 1) (n := l + 1) with
  | right i => exact absurd (mem_cutArc_doubledPoint.2 hi) hneg.not_gt
  | left j =>
    have h2 := key _ _ hi
    rw [doubledPath, if_pos hneg, hsq, doubledEnd_castAdd, ← Fin.map_castAddEmb_Iio,
      Finset.sum_map] at h2
    simp only [Fin.castAddEmb_apply, doubledEnd_castAdd] at h2
    exact ⟨j, h2⟩

namespace Thin

open Compactness (stripCylinder)

variable {n m : ℕ}

/-- **Rooms of mixed discs.**  A disc of the quadric that joins a chord from the origin to a thin
knot to another such chord has its boundary over the origin or between the slice of its positive
chord and a neighbouring one, and then on the strand of this chord if it has no other punctures. -/
theorem IsSteep.eventually_mixed_room (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = c.finish.1 → ∃ σ : ℤˣ, ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 = 0 ∨ ∃ k, (l = 0 → k = i) ∧ ∃ t ∈ Icc 0 (Real.pi / (2 * m)),
          point r z ε k (θ + σ * t) = (u y).1 := by
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_ends (n := n) hm C one_pos]
    with ε (hε : 0 < ε) hturn hends ρ r z h hcrit K ⟨i₀, hK⟩ l x u c e hu hc hpure hlast i θ hθ
  obtain ⟨S, Θ, F, hΘ, hΘ', hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hK
  have hfr := hu.isFramedDisc (hF c) fun i => hF (e i)
  obtain ⟨A, hA⟩ := hfr.exists_hasClasses hu.strictMono
  obtain ⟨s, hs⟩ : ∃ s : Fin (l + 1) → Fin 3 → ℝ,
    s = Fin.cons (F c).left fun i : Fin l => (F (e i.castSucc)).right := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (l + 1) → Fin 3 → ℝ,
    t = fun j => (F (e j)).left + turns (A j.castSucc) := ⟨_, rfl⟩
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, -, hflat, -, hwK, -⟩ := hturn h hcrit K i₀ hK S Θ hΘ
    hΘ' l x u c e (fun _ => false) hu hc (fun i => ⟨hpure i, rfl⟩) (by simpa using hlast) (F c)
    (fun i => F (e i)) A (hF c) (fun i => hF (e i)) hA s t hs ht
  obtain ⟨hshort, -, -, hne⟩ := hflat (.inl rfl)
  obtain ⟨σ, hσ⟩ := hw.exists_room hm hw1 hang hst hne
  refine ⟨σ, fun y hy => ?_⟩
  obtain hyl | hyl := (hy (Fin.last l)).lt_or_gt
  swap
  · refine .inl (hfr.mem_fibreCone (fun j => hu.strictMono.monotone (Fin.le_last j)) ?_ hyl).1
    rw [(hF _).curve_ends.2]
    exact hlast.1.1
  -- the places of the arcs
  have hover (i : Fin l) : (F (e i.castSucc)).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i)), false)) := hF (e i.castSucc)
  obtain ⟨j, hj⟩ := hσ y hyl hy
  obtain ⟨q, hq, hq'⟩ := start_sub_sum (a := fun j => n * s j 0) (b := fun j => n * t j 0)
    (P := fun _ => True) (fun i => by
      obtain ⟨k, ⟨a, ha⟩, ⟨-, ⟨b, hb⟩, -⟩ | ⟨h3, -⟩⟩ := hends h K 0 i₀ hK S Θ hΘ' _ _ (hover i)
      · refine ⟨2 * (a - b - n * A i.castSucc.castSucc 0), fun _ => even_two_mul _, ?_⟩
        simp only [hs, ht, Fin.cons_succ, Pi.add_apply, turns]
        push_cast
        linear_combination ha - hb
      · exact absurd (hshort rfl i) (not_lt.2 (one_le_two.trans h3.1))) j
  obtain ⟨q, rfl⟩ := hq fun _ => trivial
  have htop : point r z ε i₀ (n * s 0 0) = c.finish.1 := by
    rw [hs, Fin.cons_zero, ← hK]
    exact (hF c).apply_left hc.2
  obtain ⟨-, q', hq''⟩ := eq_of_point_eq h.toIsConfLoop hε (htop.trans hθ.symm)
  have h2 (i) := (sin_slice_eq_zero_iff hm).1 (hst i).1
  have h3 (i) := (sin_slice_eq_zero_iff hm).1 (hst i).2
  have h5 := mem_Icc_of_abs_sub_le hm (σ := σ) (zero_mem _) (AddSubgroup.mem_zmultiples _)
    (sub_mem (h2 j) (sum_mem fun i (_ : i ∈ Finset.Iio j) => sub_mem (h3 i) (h2 i)))
    (hang.abs_sub_le (lift y)) (by
      convert hj using 2
      ring)
  rw [hq'] at h5
  have h6 : θ + σ * (σ * (n * lift y 0 - (n * s 0 0 + (q + q : ℤ) * Real.pi))) +
      (q + q' : ℤ) * (2 * Real.pi) = n * lift y 0 := by
    have h7 : (σ : ℝ) * σ = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    push_cast
    linear_combination (n * lift y 0 - (n * s 0 0 + (q + q) * Real.pi)) * h7 - hq''
  refine .inr ⟨(ρ ^ (q + q')) i₀, fun hl => ?_, _, h5, ?_⟩
  · subst hl
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    rw [show Finset.Iio (0 : Fin 1) = ∅ from rfl, Finset.sum_empty, sub_zero, left_eq_add,
      mul_eq_zero, or_iff_left Real.pi_ne_zero, Int.cast_eq_zero, add_self_eq_zero] at hq'
    subst hq'
    have h8 := eq_of_point_eq h.toIsConfLoop hε (t := θ) (t' := θ) (i := (ρ ^ (0 + q')) i₀) (j := i)
      (by rw [← point_add h.toIsConfLoop, hθ, ← htop, zero_add, ← hq'', add_sub_cancel])
    exact h.inj _ _ _ h8.1.1 h8.1.2
  · rw [← point_add h.toIsConfLoop, h6, ← hK]
    exact hwK y hyl hy

/-- **Where the boundaries of mixed discs lie.**  A disc of the quadric that joins a chord from the
origin to a thin knot to another such chord has its boundary over the origin or within one slice of
the end of its positive chord. -/
theorem IsSteep.eventually_mixed_boundary_mem (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder false) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = c.finish.1 → ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 = 0 ∨ (u y).1 ∈
          strandsOver r z ε (Icc (θ - Real.pi / (2 * m)) (θ + Real.pi / (2 * m))) := by
  filter_upwards [IsSteep.eventually_mixed_room (n := n) hm C hk hk₀ h1]
    with ε hroom ρ r z h hcrit K hK l x u c e hu hc hpure hlast i θ hθ y hy
  obtain ⟨σ, hσ⟩ := hroom h hcrit K hK l x u c e hu hc hpure hlast i θ hθ
  refine (hσ y hy).imp_right fun ⟨k, _, t, ht, hkt⟩ => mem_strandsOver.2 ⟨k, _, ?_, hkt⟩
  obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast <;> constructor <;>
    linarith [ht.1, ht.2]

/-- **Strips of the quadric between chords from the origin to a thin knot** have their boundary over
the origin or on one strand, between two neighbouring slices. -/
theorem IsSteep.eventually_mixed_strip_mem (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (x : ℝ) (u : ℂ → Phase) (c e : LinkChord K 0),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2))
        (fun _ : Fin 1 => x) u (c.cylinder false) (fun _ => e.cylinder false) →
      c.IsToKnot → e.IsToKnot → ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = c.finish.1 →
      ∃ σ : ℤˣ, ∀ y : ℝ, y ≠ x → (u y).1 = 0 ∨
        ∃ t ∈ Icc 0 (Real.pi / (2 * m)), point r z ε i (θ + σ * t) = (u y).1 := by
  filter_upwards [IsSteep.eventually_mixed_room (n := n) hm C hk hk₀ h1]
    with ε hroom ρ r z h hcrit K hK x u c e hu hc he i θ hθ
  obtain ⟨σ, hσ⟩ := hroom h hcrit K hK 0 _ u c _ hu hc (fun i => i.elim0) he i θ hθ
  exact ⟨σ, fun y hy => (hσ y fun _ => hy).imp_right fun ⟨k, hk, h⟩ => hk rfl ▸ h⟩

end Thin

end KnotContact
