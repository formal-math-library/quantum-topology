/-
The words of thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DirectStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Naming
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WideTops

/-!
# Direct words of thin knots on one strand

All chords of a thin knot on one strand go across the axis.  So a building of discs of the quadric
over a chord has at most one letter.  It is the chord itself or one at a narrow slice, and only the
chord itself if this is at a narrow slice.  So words with one letter are direct, and so is the empty
word for the chords at narrow slices.

## Main results

* `KnotContact.Thin.IsTame.eventually_isDirect`
* `KnotContact.Thin.IsTame.eventually_words`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

/-- The letters of a building are together not longer than the chord at its top, if this holds for
discs. -/
private theorem HasBuilding.sum_length_le {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : ∀ (c : ReebChord K) (k : ℕ) (e : Fin k → ReebChord K) (x : Fin k → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone K) J x u (stripCylinder (.ofReebChord c, false))
        (fun i => stripCylinder (.ofReebChord (e i), false)) → ∑ i, (e i).length ≤ c.length)
    {c : ReebChord K} {w : List (ReebChord K)} (h : HasBuilding J c w) :
    (w.map ReebChord.length).sum ≤ c.length := by
  suffices key : ∀ c (v : FreeMonoid (ReebChord K)), HasBuilding J c v.toList →
      (v.toList.map ReebChord.length).sum ≤ c.length from key c (.ofList w) h
  clear h
  intro c v h
  replace h : IsBuildingWord _ _ _ c v := h
  induction h with
  | letter c => simp
  | @disc c k e A v mem word ih =>
    obtain ⟨x, u, hu⟩ := mem
    rw [toList_arcWord, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn]
    exact (Finset.sum_le_sum fun i _ => ih i).trans (hJ c k e x u hu)

namespace Thin

/-- The letters of buildings over thin knots on one strand. -/
private theorem IsTame.eventually_letters {m : ℕ} (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : ReebChord K) (w : List (ReebChord K)),
        HasBuilding modelStructure c w → w = [] ∨ w = [c] ∨
          c.degree ≠ 1 ∧ ∃ y, w = [y] ∧ y.degree = 1 ∧ ∃ i a b, c.finish.1 = point r z ε i a ∧
            y.finish.1 = point r z ε i b ∧ |b - a| ≤ Real.pi / (2 * m) := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_building_turns hm C hk hk₀ hk₁,
    IsSteep.eventually_ends hm C one_pos, IsSteep.eventually_sum_length_le hm C hk hk₀,
    IsTame.eventually_exists_chords hm C] with ε (hε : 0 < ε) hturn hends hlen hchords ρ r z h K hK
  obtain ⟨-, -, name, hname⟩ := hchords h (fun i j => Subsingleton.elim i j ▸ .rfl) K hK
  replace hlen := hlen h.toIsSteep K hK
  obtain ⟨i₀, hi₀⟩ := hK
  obtain ⟨p, S, Θ, F, hΘ, hΘ', hF, -⟩ := exists_coordinates h.toIsConfLoop hε hi₀
  replace hturn := hturn h K p i₀ hi₀ S Θ hΘ hΘ' F hF
  replace hends (c) := hends h.toIsSteep K p i₀ hi₀ S Θ hΘ' c (F c) (hF c)
  have hangle {x : ℝ} {k : ℕ} (h : ∃ q : ℤ, x - (k * (Real.pi / (2 * m)) + Real.pi) =
      q * (2 * Real.pi)) : Real.sin (2 * m * x) = 0 ∧ Real.cos (2 * m * x) = (-1) ^ k := by
    obtain ⟨q, hq⟩ := h
    have h1 : 2 * m * x = k * Real.pi + ((m + 2 * m * q : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination 2 * m * hq + angle_mul hm k
    rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi]
    exact ⟨rfl, rfl⟩
  have hends' (c : Chord (conormalCone K)) : K 0 ((F c).right 0) = c.start.1 ∧
      K 0 ((F c).left 0) = c.start.1 + c.length • c.start.2 :=
    ⟨congrArg Prod.fst (torusPoint_ends (hF c)).1, congrArg Prod.fst (torusPoint_ends (hF c)).2⟩
  have hinj {c y : ReebChord K} (h : Chord.ofReebChord y = .ofReebChord c) : y = c :=
    ReebChord.ext (congrArg Chord.start h) (congrArg Chord.length h)
  -- all chords are long
  have hlong (c : Chord (conormalCone K)) : c.length ∈ Ico 2 3 ∧
      Real.sin (2 * m * ((1 : ℕ) * (F c).left 0)) = 0 := by
    obtain ⟨k, ⟨q, hq⟩, ⟨-, ⟨q', hq'⟩, -⟩ | ⟨h1, h2, -⟩⟩ := hends c
    · have h1 : K 0 ((F c).left 0) = K 0 ((F c).right 0) := by
        have h2 : (F c).left 0 = (F c).right 0 + (q' - q : ℤ) * (2 * Real.pi) := by
          push_cast at hq hq' ⊢
          linarith
        rw [h2]
        exact (K.periodic 0).int_mul _ _
      rw [(hends' c).1, (hends' c).2, add_eq_left, smul_eq_zero] at h1
      have h2 := c.norm_start
      rw [h1.resolve_left c.length_pos.ne', norm_zero] at h2
      exact absurd h2 zero_ne_one
    · exact ⟨h1, (hangle h2).1⟩
  -- those of degree one are at narrow slices
  have hnarrow (c : ReebChord K) :
      c.degree = 1 ↔ Real.cos (2 * m * ((1 : ℕ) * (F (.ofReebChord c)).left 0)) < 0 := by
    obtain ⟨x, rfl⟩ := name.surjective c
    obtain ⟨k, ⟨⟨i, j⟩, hij⟩⟩ | ⟨k, i, j⟩ := x
    · exact absurd (Subsingleton.elim i j) hij
    · have h1 := (hname (.long k i j)).2.2
      have h3 : point r z ε i₀ ((1 : ℕ) * (F (.ofReebChord (name (.long k i j)))).left 0) =
          point r z ε j (k * (Real.pi / (2 * m)) + Real.pi) := by
        rw [← hi₀, (hends' _).2]
        exact (hname _).2.1
      rw [(hangle (eq_of_point_eq h.toIsConfLoop hε h3).2).2, h1, ChordName.degree]
      by_cases h2 : Even (k : ℕ)
      · simp [h2]
      · simp [h2, (Nat.not_even_iff_odd.1 h2).neg_one_pow]
  intro c w hw
  obtain _ | ⟨y, _ | ⟨y', w⟩⟩ := w
  · exact .inl rfl
  · right
    rw [show [y] = List.ofFn fun _ : Fin 1 => y from rfl] at hw
    obtain ⟨A, hA⟩ := hw.exists_isBuildingWord fun c => hF c
    obtain ⟨-, h1, h2, h3⟩ := (hturn _ _ _ A hA _ _ rfl rfl).1
      (.inr ⟨0, one_le_two.trans (hlong (.ofReebChord y)).1.1⟩)
    by_cases hc : c.degree = 1
    · exact .inl (congrArg (fun c => [c]) (hinj ((h3 ((hnarrow c).1 hc)).2 0)))
    have h4 := h2 0
    rw [show Finset.Iic (0 : Fin (1 + 1)) = {0} from rfl, Finset.sum_singleton] at h4
    rw [Fin.sum_univ_two] at h1
    simp only [Fin.snoc, Fin.cons_zero, Fin.cons_one] at h1 h4
    simp at h1 h4
    by_cases hy : y.degree = 1
    · have h5 (a : ℝ) : K 0 a = point r z ε i₀ a := by simpa using hi₀ a
      refine .inr ⟨hc, y, rfl, hy, i₀, (F (.ofReebChord c)).left 0,
        (F (.ofReebChord y)).left 0 + turns (A 0) 0, ?_, ?_, h4⟩
      · exact (hends' (.ofReebChord c)).2.symm.trans (h5 _)
      · rw [← h5, turns, mul_comm, (K.periodic 0).int_mul]
        exact (hends' (.ofReebChord y)).2.symm
    rw [hnarrow] at hc hy
    have h5 : 2 * m * ((F (.ofReebChord y)).left 0 + turns (A 0) 0) =
        2 * m * ((1 : ℕ) * (F (.ofReebChord y)).left 0) +
          ((2 * m * A 0 0 : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [turns]
      push_cast
      ring
    have h6 := eq_of_wide hm (by simpa using (hlong (.ofReebChord c)).2)
      (by rw [h5, Real.sin_add_int_mul_two_pi]; exact (hlong (.ofReebChord y)).2)
      (by simpa using hc) (by rwa [h5, Real.cos_add_int_mul_two_pi]) h4
    rw [h6, sub_self, zero_add, sub_eq_zero] at h1
    exact .inl (congrArg (fun c => [c]) (hinj (eq_of_ends (hF _) (hF _) h6 h1)))
  · have h1 := hw.sum_length_le fun c k e x u hu => (hlen _ _ _ _ _ hu).1
    have h2 := (hlong (.ofReebChord c)).1.2
    have h3 := (hlong (.ofReebChord y)).1.1
    have h4 := (hlong (.ofReebChord y')).1.1
    have h5 : 0 ≤ (w.map ReebChord.length).sum := List.sum_nonneg fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact b.length_pos.le
    simp only [List.map_cons, List.sum_cons] at h1
    change c.length < 3 at h2
    change 2 ≤ y.length at h3
    change 2 ≤ y'.length at h4
    linarith

/-- **Words with one letter are direct for thin knots on one strand**, and the empty word for their
chords of degree one. -/
theorem IsTame.eventually_isDirect {m : ℕ} (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : ReebChord K) (w : List (ReebChord K)),
        w.length ≤ 1 → (w = [] → c.degree = 1) → IsDirect modelStructure c w := by
  filter_upwards [IsTame.eventually_letters hm C] with ε hε ρ r z h K hK c w hw hw' v u hv hu huw
  rcases hε h K hK c v hv with rfl | rfl | ⟨h1, y, rfl, h2, -⟩
  · cases hu
    exact .inr huw
  · exact .inl rfl
  · right
    rcases hu with _ | @⟨_, u₀, _, _, hu, _ | _⟩
    obtain rfl : u₀ = w := by simpa using huw
    rcases hε h K hK y u₀ hu with rfl | rfl | ⟨h3, -⟩
    · exact absurd (hw' rfl) h1
    · rfl
    · exact absurd h2 h3

/-- The narrow slices beside a wide one. -/
private theorem eq_or_eq_of_abs_le {m : ℕ} (hm : 0 < m) {s t : ZMod (2 * m)} {k : ℤ}
    (h : |narrowAngle t - wideAngle s - k * (2 * Real.pi)| ≤ Real.pi / (2 * m)) :
    t = s ∨ t = s + 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hpos : 0 < Real.pi / (2 * m) := by positivity
  have h1 : narrowAngle t - wideAngle s - k * (2 * Real.pi) =
      ((2 * (t.val - s.val - k * (2 * m : ℕ)) - 1 : ℤ) : ℝ) * (Real.pi / (2 * m)) := by
    rw [narrowAngle, wideAngle]
    push_cast
    field_simp
    ring
  rw [h1, abs_mul, abs_of_pos hpos, mul_le_iff_le_one_left hpos] at h
  replace h : |2 * (t.val - s.val - k * (2 * m : ℕ)) - 1| ≤ (1 : ℤ) := by exact_mod_cast h
  have h2 : (t.val : ℤ) = s.val + k * (2 * m : ℕ) ∨ (t.val : ℤ) = s.val + 1 + k * (2 * m : ℕ) := by
    rw [abs_le] at h
    omega
  have h3 := h2.imp (congrArg (Int.cast : ℤ → ZMod (2 * m)))
    (congrArg (Int.cast : ℤ → ZMod (2 * m)))
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * m), ZMod.natCast_self] at h3
  simpa using h3

/-- **The words of thin knots on one strand.**  The letter of a building is the chord at its top, or
it is at a narrow slice beside the wide one of this chord. -/
theorem IsTame.eventually_words {m : ℕ} (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (σ : ZMod (2 * m) → Equiv.Perm (Fin 1))
        (N : SlicedChord 1 m → ReebChord K), IsNaming r z ε σ N → ∀ x w,
          HasBuilding modelStructure (N x) (w.map N) → w = [x] ∨ w = [] ∨
            ∃ s, x = .e s 0 0 ∧ (w = [.c s 0 0] ∨ w = [.c (s + 1) 0 0]) := by
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_letters hm C] with ε (hε : 0 < ε) hword ρ r
    z h K hK σ N hN x w hw
  rcases hword h K hK (N x) _ hw with h1 | h1 | ⟨hx, y, hy, hy', i, a, b, ha, hb, hab⟩
  · exact .inr (.inl (List.map_eq_nil_iff.1 h1))
  · exact .inl (List.map_injective_iff.2 hN.bijective.1 h1)
  right
  right
  obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hy
  rw [hN.degree] at hx hy'
  have hp (p : NgDGA.OffDiag (Fin 1)) : False := p.2 (Subsingleton.elim _ _)
  obtain ⟨_, p⟩ | ⟨_, p⟩ | _ | ⟨s, i₀, j₀⟩ := x
  · exact (hp p).elim
  · exact (hp p).elim
  · exact absurd rfl hx
  obtain ⟨_, p⟩ | ⟨_, p⟩ | ⟨t, i₁, j₁⟩ | _ := y
  · exact (hp p).elim
  · exact (hp p).elim
  · obtain ⟨-, k, hk⟩ := eq_of_point_eq h.toIsConfLoop hε (ha.symm.trans (hN.finish _))
    obtain ⟨-, l, hl⟩ := eq_of_point_eq h.toIsConfLoop hε (hb.symm.trans (hN.finish _))
    have h1 := eq_or_eq_of_abs_le hm (s := opposite s) (t := opposite t) (k := k - l) (by
      convert hab using 2
      push_cast
      change a - wideAngle (opposite s) = _ at hk
      change b - narrowAngle (opposite t) = _ at hl
      linarith)
    rw [opposite, opposite, add_left_inj, add_right_comm, add_left_inj] at h1
    refine ⟨s, by congr <;> exact Subsingleton.elim _ _, h1.imp ?_ ?_⟩ <;> rintro rfl <;> congr <;>
      exact Subsingleton.elim _ _
  · exact absurd hy' (by simp [SlicedChord.degree])

end Thin

end KnotContact

end
