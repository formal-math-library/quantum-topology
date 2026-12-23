/-
Discs over the short chords of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectWords
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowSlices
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WideTops

/-!
# Strips over short chords

A disc of the quadric over a short chord of a thin knot has letters, and they are short.  If it has
only one, this is the chord itself, or the chord lies at a wide slice and the letter at a narrow one
beside it.  So buildings lead directly from short chords to all words with one letter.  The strands
need not be in general position at the slices.

## Main result

* `KnotContact.Thin.IsSteep.eventually_isDirect`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- **Words with at most one letter are direct for the short chords of thin knots.** -/
theorem IsSteep.eventually_isDirect {n m : ℕ} (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : ReebChord K) (w : List (ReebChord K)),
        c.length < 1 → w.length ≤ 1 → IsDirect modelStructure c w := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_turns hm C hk hk₀ hk₁,
    IsSteep.eventually_ends hm C one_pos, IsSteep.eventually_sum_length_le hm C hk hk₀,
    IsSteep.eventually_sin_left C] with ε (hε : 0 < ε) hturn hends hlen hsin ρ r z h K hK
  replace hlen := hlen h K hK
  obtain ⟨i₀, hi₀⟩ := hK
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i₀.pos.ne'
  obtain ⟨p, S, Θ, F, hΘ, hΘ', hF, hclass⟩ := exists_coordinates h.toIsConfLoop hε hi₀
  replace hturn := hturn h K p i₀ hi₀ S Θ hΘ hΘ' F hF
  replace hends (c) := hends h K p i₀ hi₀ S Θ hΘ' c (F c) (hF c)
  replace hsin (c) := hsin h K p i₀ hi₀ S c (F c) (hF c)
  have hdist (c : Chord (conormalCone K)) :
      dist (K 0 ((F c).left 0)) (K 0 ((F c).right 0)) = c.length := by
    rw [show K 0 ((F c).right 0) = c.start.1 from congrArg Prod.fst (torusPoint_ends (hF c)).1,
      show K 0 ((F c).left 0) = c.start.1 + c.length • c.start.2 from
        congrArg Prod.fst (torusPoint_ends (hF c)).2, dist_eq_norm, add_sub_cancel_left, norm_smul,
      c.norm_start, mul_one, Real.norm_of_nonneg c.length_pos.le]
  have hper (a : ℝ) (b : ℤ) : K 0 (a + 2 * Real.pi * b) = K 0 a := by
    rw [mul_comm]
    exact (K.periodic 0).int_mul b a
  have hinj {c y : ReebChord K} (h : Chord.ofReebChord y = .ofReebChord c) : y = c :=
    ReebChord.ext (congrArg Chord.start h) (congrArg Chord.length h)
  let narrow (c : Chord (conormalCone K)) : Prop := Real.cos (2 * m * (n * (F c).left 0)) < 0
  -- one disc
  have hdisc {c : Chord (conormalCone K)} (hc : c.length < 1) {k : ℕ}
      {e : Fin k → Chord (conormalCone K)} {x : Fin k → ℝ} {u : ℂ → Phase}
      (hu : IsDisc (conormalCone K) modelStructure x u (stripCylinder (c, false))
        fun i => stripCylinder (e i, false)) :
      k ≠ 0 ∧ (∀ i, (e i).length < 1) ∧ (k = 1 → ∀ i, e i = c ∨ ¬ narrow c ∧ narrow (e i)) := by
    obtain ⟨A, hA⟩ := (hclass hu).exists_hasClasses hu.strictMono
    obtain ⟨-, h1, h2, -⟩ := (hturn c k e x u A hu hA _ _ rfl rfl).1 (.inl hc)
    refine ⟨?_, fun i => ?_, ?_⟩
    · rintro rfl
      have h3 : (F c).right 0 + 2 * Real.pi * A 0 0 - (F c).left 0 = 0 := by
        simpa [turns, Fin.snoc, hn] using h1
      have h4 := hdist c
      rw [← sub_eq_zero.1 h3, hper, dist_self] at h4
      exact c.length_pos.ne h4
    · exact ((Finset.single_le_sum (f := fun i => (e i).length) (fun i _ => (e i).length_pos.le)
        (Finset.mem_univ i)).trans (hlen c k e x u hu).1).trans_lt hc
    · rintro rfl i
      obtain rfl := Subsingleton.elim i 0
      by_cases hc' : narrow c
      · left
        obtain ⟨y, hy⟩ : ∃ y, y = (F (e 0)).left 0 + 2 * Real.pi * A 0 0 - (F c).left 0 := ⟨_, rfl⟩
        rw [Fin.sum_univ_two, ← mul_add, mul_eq_zero, or_iff_right hn] at h1
        change (F (e 0)).left 0 + 2 * Real.pi * A 0 0 - (F c).left 0 +
          ((F c).right 0 + 2 * Real.pi * A 1 0 - (F (e 0)).right 0) = 0 at h1
        replace h2 := h2 0
        rw [show Finset.Iic (0 : Fin (1 + 1)) = {0} from rfl, Finset.sum_singleton] at h2
        change |n * ((F (e 0)).left 0 + 2 * Real.pi * A 0 0 - (F c).left 0)| ≤ _ at h2
        rw [← hy] at h1 h2
        obtain ⟨j, hj⟩ : ∃ j, ∀ a, K 0 ((F c).right 0 + a) =
            point r z ε j (n * (F c).left 0 + n * a) := by
          obtain ⟨k, ⟨q, hq⟩, ⟨-, ⟨q', hq'⟩, -⟩ | ⟨h3, -⟩⟩ := hends c
          · refine ⟨(ρ ^ (q - q')) i₀, fun a => ?_⟩
            rw [hi₀, ← point_add h.toIsConfLoop]
            congr 1
            push_cast
            linear_combination hq - hq'
          · exact absurd h3.1 (by linarith)
        have h3 (a) : K 0 ((F c).left 0 + a) = point r z ε i₀ (n * (F c).left 0 + n * a) := by
          rw [hi₀, mul_add]
        have h4 : dist (point r z ε i₀ (n * (F c).left 0)) (point r z ε j (n * (F c).left 0)) =
            c.length := by
          simpa using (congrArg₂ dist (h3 0) (hj 0)).symm.trans (by simpa using hdist c)
        have h5 : dist (point r z ε i₀ (n * (F c).left 0 + n * y))
            (point r z ε j (n * (F c).left 0 + n * y)) = (e 0).length := by
          rw [← h3, ← hj, ← hdist, ← hper ((F (e 0)).left 0) (A 0 0),
            ← hper ((F c).right 0 + y) (A 1 0)]
          congr 2 <;> linarith
        have h6 : y = 0 := by
          by_contra h6
          have h7 := h.dist_point_lt_add hε hm (hsin c) hc' h2 (mul_ne_zero hn h6)
            fun h7 : i₀ = j => c.length_pos.ne (by rw [← h4, h7, dist_self])
          rw [h4, h5] at h7
          exact h7.not_ge (by simpa using (hlen c 1 e x u hu).1)
        exact eq_of_ends (hF c) (hF (e 0)) (a := A 0) (b := A 1)
          (by simp only [Pi.add_apply, turns]; linarith)
          (by simp only [Pi.add_apply, turns]; linarith)
      by_cases he : narrow (e 0)
      · exact .inr ⟨hc', he⟩
      · exact .inl (eq_top_of_wide hm i₀.pos hF hsin rfl rfl h1 h2 hc' he)
  -- buildings
  have hword (c : ReebChord K) (hc : c.length < 1) (w : List (ReebChord K))
      (hw : HasBuilding modelStructure c w) : w ≠ [] ∧ (∀ y ∈ w, y.length < 1) ∧
        ∀ y, w = [y] → y = c ∨ ¬ narrow (.ofReebChord c) ∧ narrow (.ofReebChord y) := by
    suffices key : ∀ c (v : FreeMonoid (ReebChord K)), HasBuilding modelStructure c v.toList →
        c.length < 1 → v.toList ≠ [] ∧ (∀ y ∈ v.toList, y.length < 1) ∧ ∀ y, v.toList = [y] →
          y = c ∨ ¬ narrow (.ofReebChord c) ∧ narrow (.ofReebChord y) from key c (.ofList w) hw hc
    clear hc hw c w
    intro c v h hc
    replace h : IsBuildingWord _ _ _ c v := h
    induction h with
    | letter c => simp [hc]
    | @disc c k e A v mem word ih =>
      obtain ⟨x, u, hu⟩ := mem
      obtain ⟨h1, h2, h3⟩ := hdisc (c := .ofReebChord c) hc hu
      replace ih (i) := ih i (h2 i)
      rw [toList_arcWord]
      refine ⟨?_, fun y hy => ?_, fun y hy => ?_⟩
      · exact fun h4 => (ih ⟨0, Nat.pos_of_ne_zero h1⟩).1
          (List.flatten_eq_nil_iff.1 h4 _ (List.mem_ofFn.2 ⟨_, rfl⟩))
      · simp only [List.mem_flatten, List.mem_ofFn] at hy
        obtain ⟨_, ⟨i, rfl⟩, hy⟩ := hy
        exact (ih i).2.1 y hy
      · have h4 : k ≤ 1 := by
          have h5 := congrArg List.length hy
          rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, List.length_singleton] at h5
          refine (le_of_eq (by simp)).trans ((Finset.card_nsmul_le_sum Finset.univ _ 1 fun i _ =>
            List.length_pos_iff.2 (ih i).1).trans h5.le)
        obtain rfl : k = 1 := by omega
        rcases (ih 0).2.2 y (by simpa using hy) with rfl | h5
        · exact (h3 rfl 0).imp_left hinj
        · exact .inr ((h3 rfl 0).elim (fun h6 => ⟨h6 ▸ h5.1, h5.2⟩) fun h6 => absurd h6.2 h5.1)
  intro c w hc hw v u hv hu huw
  obtain ⟨h1, h2, h3⟩ := hword c hc v hv
  have hne {y u₀} (hy : y ∈ v) (hu : HasBuilding modelStructure y u₀) : 0 < u₀.length :=
    List.length_pos_iff.2 (hword y (h2 y hy) u₀ hu).1
  rcases hu with _ | @⟨y, u₀, v, u, h4, _ | @⟨y', u₁, v, u, h5, h⟩⟩
  · exact absurd rfl h1
  · obtain rfl : u₀ = w := by simpa using huw
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (hw.antisymm (hne (by simp) h4))
    rcases h3 y rfl with rfl | ⟨-, h6⟩
    · exact .inl rfl
    · rcases (hword y (h2 y (by simp)) _ h4).2.2 x rfl with rfl | ⟨h7, -⟩
      exacts [.inr rfl, absurd h6 h7]
  · have h6 := hne (by simp) h4
    have h7 := hne (by simp) h5
    rw [← huw, List.flatten_cons, List.flatten_cons, List.length_append, List.length_append] at hw
    omega

end KnotContact.Thin

end
