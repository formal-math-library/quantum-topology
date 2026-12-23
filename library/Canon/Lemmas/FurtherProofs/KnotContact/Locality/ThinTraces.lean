/-
Where the boundaries of buildings of discs over a thin knot lie.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Trace
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowTops

/-!
# Boundaries of buildings over a thin knot

The boundary of a disc of the quadric over a thin knot stays within one slice of the ends of its
positive chord, or of half of the circle.  The chords at the other ends lie at the same slices, if
these are narrow, and at most one slice away, so the boundary of a building stays nearly as close.

## Main definition

* `KnotContact.Thin.reach m θ`: how far the boundary of a building can get.

## Main result

* `KnotContact.Thin.IsTame.eventually_trace_subset`
-/

open Filter Set Braid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

/-- The point `q` lies over an angle that is within `a` of `θ + t` for some `t` in `X`. -/
private def IsNear (r z : Fin n → ℝ → ℝ) (ε : ℝ) (q : Space) (θ a : ℝ) (X : Set ℝ) : Prop :=
  ∃ i φ, point r z ε i φ = q ∧ ∃ t ∈ X, |φ - (θ + t)| ≤ a

private theorem IsNear.trans {q : Space} {θ θ' a a' t : ℝ} {X Y : Set ℝ}
    (h : IsNear r z ε q θ' a' Y) (ht : ∀ s ∈ Y, t + s ∈ X) (hab : a' + |θ' - (θ + t)| ≤ a) :
    IsNear r z ε q θ a X := by
  obtain ⟨i, φ, hq, s, hs, h1⟩ := h
  refine ⟨i, φ, hq, _, ht s hs, ?_⟩
  have h2 := abs_sub_le φ (θ' + s) (θ + (t + s))
  rw [show θ' + s - (θ + (t + s)) = θ' - (θ + t) by ring] at h2
  linarith

private theorem IsNear.mono {q : Space} {θ a a' : ℝ} {X Y : Set ℝ} (h : IsNear r z ε q θ a' Y)
    (hX : Y ⊆ X) (ha : a' ≤ a) : IsNear r z ε q θ a X := by
  obtain ⟨i, φ, hq, s, hs, h1⟩ := h
  exact ⟨i, φ, hq, s, hX hs, h1.trans ha⟩

private theorem IsNear.mem_over (h : IsConfLoop ρ r z) {q : Space} {θ a : ℝ} {X T : Set ℝ}
    (hq : IsNear r z ε q θ a X)
    (hT : ∀ t ∈ X, ∀ φ, |φ - (θ + t)| ≤ a → ∃ k : ℤ, φ + k * (2 * Real.pi) ∈ T) :
    q ∈ strandsOver r z ε T := by
  obtain ⟨i, φ, rfl, t, ht, h1⟩ := hq
  obtain ⟨k, hk⟩ := hT t ht φ h1
  refine mem_strandsOver.2 ⟨(ρ ^ (-k)) i, _, hk, ?_⟩
  rw [point_add h, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
    Equiv.Perm.one_apply]

/-- How far from its end the boundary of a building can get: one slice at a narrow slice, two at a
wide one. -/
def reach (m : ℕ) (θ : ℝ) : ℝ :=
  if Real.cos (2 * m * θ) < 0 then Real.pi / (2 * m) else 2 * (Real.pi / (2 * m))

theorem reach_mem (m : ℕ) (θ : ℝ) :
    reach m θ ∈ Icc (Real.pi / (2 * m)) (2 * (Real.pi / (2 * m))) := by
  have h : 0 ≤ Real.pi / (2 * m) := by positivity
  unfold reach
  split_ifs <;> constructor <;> linarith

/-- Next to a wide slice the slices are narrow. -/
theorem reach_add_le (hm : 0 < m) {θ θ' : ℝ} {j j' q : ℤ}
    (hθ : θ = j * (Real.pi / (2 * m))) (hθ' : θ' = j' * (Real.pi / (2 * m)))
    (hc : 0 ≤ Real.cos (2 * m * θ)) (h : |θ' - (θ + q * Real.pi)| ≤ Real.pi / (2 * m)) :
    reach m θ' + |θ' - (θ + q * Real.pi)| ≤ reach m θ := by
  have hw : 0 < Real.pi / (2 * m) := by positivity
  have h0 (j : ℤ) : 2 * m * (j * (Real.pi / (2 * m))) = j * Real.pi := by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have heven {j : ℤ} (hj : 0 ≤ Real.cos (2 * m * (j * (Real.pi / (2 * m))))) : Even j := by
    by_contra hodd
    rw [h0, Real.cos_int_mul_pi, (Int.not_even_iff_odd.1 hodd).neg_one_zpow] at hj
    linarith
  rw [reach, reach, if_neg hc.not_gt]
  split_ifs with h2
  · linarith
  · have h3 : θ' - (θ + q * Real.pi) = ((j' - j - q * (2 * m) : ℤ) : ℝ) * (Real.pi / (2 * m)) := by
      have h4 : Real.pi = 2 * m * (Real.pi / (2 * m)) := by
        have hm' : (m : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hθ, hθ']
      push_cast
      linear_combination (-q : ℝ) * h4
    have h5 : Even (j' - j - q * (2 * m)) :=
      ((heven (hθ' ▸ not_lt.1 h2)).sub (heven (hθ ▸ hc))).sub ((even_two_mul _).mul_left _)
    rw [h3, abs_mul, abs_of_pos hw] at h ⊢
    have h6 : |((j' - j - q * (2 * m) : ℤ) : ℝ)| ≤ 1 := by nlinarith
    have h7 : |j' - j - q * (2 * m)| ≤ 1 := by exact_mod_cast h6
    have h8 : j' - j - q * (2 * m) = 0 := by
      obtain ⟨l, hl⟩ := h5
      rw [abs_le] at h7
      omega
    rw [h8]
    simp

/-- Multiples of full turns. -/
private def fullTurns : Set ℝ := range fun k : ℤ => k * (2 * Real.pi)

/-- Multiples of half turns. -/
private def halfTurns : Set ℝ := range fun k : ℤ => k * Real.pi

/-- Half of the circle, from `0` in the direction `σ`. -/
private def halfCircle (σ : ℤˣ) : Set ℝ :=
  {t | ∃ k : ℤ, ∃ s ∈ Icc 0 Real.pi, σ * s + k * (2 * Real.pi) = t}

/-- Half a turn carries half of the circle to half of the circle. -/
private theorem exists_halfCircle (q : ℤ) (σ : ℤˣ) :
    ∃ τ : ℤˣ, ∀ t ∈ halfCircle σ, q * Real.pi + t ∈ halfCircle τ := by
  obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := q.even_or_odd
  · refine ⟨σ, ?_⟩
    rintro t ⟨k, s, hs, rfl⟩
    exact ⟨k + l, s, hs, by push_cast; ring⟩
  · refine ⟨-σ, ?_⟩
    rintro t ⟨k, s, hs, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or σ
    · exact ⟨k + l + 1, Real.pi - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by push_cast; ring⟩
    · exact ⟨k + l, Real.pi - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by push_cast; ring⟩

private theorem fullTurns_subset : fullTurns ⊆ halfTurns := by
  rintro t ⟨k, rfl⟩
  exact ⟨2 * k, by push_cast; ring⟩

private theorem add_mem_fullTurns {t s : ℝ} (ht : t ∈ fullTurns) (hs : s ∈ fullTurns) :
    t + s ∈ fullTurns := by
  obtain ⟨k, rfl⟩ := ht
  obtain ⟨l, rfl⟩ := hs
  exact ⟨k + l, by push_cast; ring⟩

private theorem add_mem_halfTurns {t s : ℝ} (ht : t ∈ halfTurns) (hs : s ∈ halfTurns) :
    t + s ∈ halfTurns := by
  obtain ⟨k, rfl⟩ := ht
  obtain ⟨l, rfl⟩ := hs
  exact ⟨k + l, by push_cast; ring⟩

private theorem add_mem_halfCircle {σ : ℤˣ} {t s : ℝ} (ht : t ∈ halfCircle σ)
    (hs : s ∈ fullTurns) : t + s ∈ halfCircle σ := by
  obtain ⟨k, a, ha, rfl⟩ := ht
  obtain ⟨l, rfl⟩ := hs
  exact ⟨k + l, a, ha, by push_cast; ring⟩

private theorem halfTurns_subset (σ : ℤˣ) : halfTurns ⊆ halfCircle σ := by
  rintro t ⟨k, rfl⟩
  obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := k.even_or_odd
  · exact ⟨l, 0, ⟨le_rfl, Real.pi_pos.le⟩, by push_cast; ring⟩
  · obtain rfl | rfl := Int.units_eq_one_or σ
    · exact ⟨l, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, by push_cast; ring⟩
    · exact ⟨l + 1, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, by push_cast; ring⟩

/-- The chords at the ends of a disc end over the same angles as the boundary lies over. -/
private theorem exists_end_near (h : IsConfLoop ρ r z) (hε : 0 < ε) {K : SpaceKnot} {p : Space}
    {S : LinkCoordinates K p} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {e : Fin k → S.FramedChord}
    {c : S.FramedChord} (hu : S.IsFramedDisc u x e c) (hx : StrictMono x) {θ w : ℝ} {T X : Set ℝ}
    (hT : IsCompact T) (hTX : ∀ φ ∈ T, ∃ t ∈ X, |φ - (θ + t)| ≤ w)
    (hX : ∀ t ∈ X, ∀ s ∈ fullTurns, t + s ∈ X)
    (hb : ∀ s : ℝ, (∀ j, s ≠ x j) → (u s).1 ∈ strandsOver r z ε T) (j : Fin k) {i : Fin n} {θ' : ℝ}
    (hj : point r z ε i θ' = ((e j).curve Real.pi).1) : ∃ t ∈ X, |θ' - (θ + t)| ≤ w := by
  have hc : IsClosed (strandsOver r z ε T) := isClosed_iUnion_of_finite fun i =>
    (hT.image (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_point h ε i t).continuousAt)).isClosed
  have h1 : ((e j).curve Real.pi).1 ∈ strandsOver r z ε T := by
    refine hc.mem_of_tendsto ((continuous_fst.tendsto _).comp (hu.tendsto_left_right j).1) ?_
    have h2 : ∀ᶠ s in 𝓝[<] x j, ∀ l, s ≠ x l := eventually_all.2 fun l => by
      obtain rfl | hl := eq_or_ne l j
      · filter_upwards [self_mem_nhdsWithin] with s hs using ne_of_lt hs
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hx.injective.ne hl.symm))
    exact h2.mono fun s hs => hb s hs
  obtain ⟨i', φ, hφ, h2⟩ := mem_strandsOver.1 h1
  obtain ⟨t, ht, h3⟩ := hTX φ hφ
  obtain ⟨-, q, hq⟩ := eq_of_point_eq h hε (hj.trans h2.symm)
  refine ⟨_, hX t ht _ ⟨q, rfl⟩, ?_⟩
  rwa [show θ' - (θ + (t + q * (2 * Real.pi))) = φ - (θ + t) by linear_combination hq]

/-- **Where the boundaries of buildings of discs of the quadric over a thin knot lie.**  Below a
short chord the boundary stays within two slices of its ends, or one if they are narrow, below a
long one with a long letter within two slices of the two ends, and below a long one with short
letters alone over half of the circle and five slices beyond. -/
theorem IsTame.eventually_trace_subset (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (c : Chord (conormalCone K)) (l : List (Chord (conormalCone K))) (B : Set Phase),
      IsTrace (quadricStructure fun q => k₀ (‖q‖ ^ 2)) c l B →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = (reebFlow c.length c.start).1 →
      let w := Real.pi / (2 * m)
      (c.length < 1 → ∀ y ∈ B, y.1 ∈ strandsOver r z ε (Icc (θ - reach m θ) (θ + reach m θ))) ∧
      ((∃ e ∈ l, 1 ≤ e.length) → ∀ y ∈ B, y.1 ∈ strandsOver r z ε
        (Icc (θ - 2 * w) (θ + 2 * w) ∪ Icc (θ + Real.pi - 2 * w) (θ + Real.pi + 2 * w))) ∧
      (1 ≤ c.length → (∀ e ∈ l, e.length < 1) → ∃ σ : ℤˣ, ∀ y ∈ B,
        y.1 ∈ strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-(5 * w)) (Real.pi + 5 * w))) := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_boundary_mem hm C hk hk₀ h1,
    IsTame.eventually_eq_top hm C hk hk₀ h1, IsSteep.eventually_ends hm C one_pos,
    IsTame.eventually_exists_chords hm C] with ε (hε : 0 < ε) hloc htop hends hch ρ r z h K hK
  replace hloc := hloc h.toIsSteep
  replace htop := htop h
  replace hends := hends h.toIsSteep
  replace hch := hch h (hK.sameCycle h.toIsConfLoop)
  obtain ⟨hndeg, -⟩ := hch K hK
  have hK' := hK
  obtain ⟨i₀, hi₀⟩ := hK'
  obtain ⟨p, S, Θ, F, hΘ, hΘ', hF, hdisc⟩ := exists_coordinates h.toIsConfLoop hε hi₀
  have hw : 0 < Real.pi / (2 * m) := by positivity
  have hπ : Real.pi = 2 * m * (Real.pi / (2 * m)) := by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
  -- the angles where the chords end
  set α : Chord (conormalCone K) → ℝ := fun d => n * (F d).left 0
  have hα (d : Chord (conormalCone K)) :
      point r z ε i₀ (α d) = (reebFlow d.length d.start).1 :=
    (hi₀ _).symm.trans (congrArg Prod.fst (torusPoint_ends (hF d)).2)
  have hβ (d : Chord (conormalCone K)) : point r z ε i₀ (n * (F d).right 0) = d.start.1 :=
    (hi₀ _).symm.trans (congrArg Prod.fst (torusPoint_ends (hF d)).1)
  have hd (d : Chord (conormalCone K)) : (∃ j : ℤ, α d = j * (Real.pi / (2 * m))) ∧
      (d.length < 1 ∧ (∃ q : ℤ, n * (F d).right 0 = α d + q * (2 * Real.pi)) ∨
        d.length ∈ Ico 2 3 ∧ ∃ q : ℤ, n * (F d).right 0 = α d + q * Real.pi) := by
    obtain ⟨k, ⟨q, hq⟩, ⟨hl, ⟨q', hq'⟩, -⟩ | ⟨hl, ⟨q', hq'⟩, -⟩⟩ :=
      hends K p i₀ hi₀ S Θ hΘ' d (F d) (hF d)
    · refine ⟨⟨k + q' * (4 * m), ?_⟩, .inl ⟨hl, q - q', ?_⟩⟩
      · push_cast
        linear_combination hq' + 2 * q' * hπ
      · push_cast
        linear_combination hq - hq'
    · refine ⟨⟨k + 2 * m + q' * (4 * m), ?_⟩, .inr ⟨hl, 2 * q - 2 * q' - 1, ?_⟩⟩
      · push_cast
        linear_combination hq' + (2 * q' + 1) * hπ
      · push_cast
        linear_combination hq - hq'
  have hcurve (d : Chord (conormalCone K)) :
      point r z ε i₀ (α d) = ((F d).curve Real.pi).1 := by
    have h1 := congrArg Prod.fst (hF d (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
    rw [hα]
    simpa [stripCylinder, flowCylinder, unitCovector, direction, reebFlow, Real.pi_ne_zero]
      using h1
  have key (c l B) (hB : IsTrace (quadricStructure fun q => k₀ (‖q‖ ^ 2)) c l B) :
      (∀ e ∈ l, e.length ≤ c.length) ∧
      (c.length < 1 → ∀ y ∈ B, IsNear r z ε y.1 (α c) (reach m (α c)) fullTurns) ∧
      ((∃ e ∈ l, 1 ≤ e.length) → ∀ y ∈ B, IsNear r z ε y.1 (α c) (reach m (α c)) halfTurns) ∧
      (1 ≤ c.length → (∀ e ∈ l, e.length < 1) → ∃ σ : ℤˣ, ∀ y ∈ B,
        IsNear r z ε y.1 (α c) (reach m (α c) + 2 * (Real.pi / (2 * m))) (halfCircle σ)) := by
    have hr (θ : ℝ) := reach_mem m θ
    induction hB with
    | chord c =>
      refine ⟨by simp, fun hc => ?_, fun hc => ?_, fun hc hc' => ?_⟩
      · rintro y (rfl | rfl)
        · obtain ⟨-, q, hq⟩ | ⟨h2, -⟩ := (hd c).2
          · exact ⟨i₀, _, hβ c, _, ⟨q, rfl⟩, by simpa [hq] using hw.le.trans (hr (α c)).1⟩
          · linarith [h2.1]
        · exact ⟨i₀, _, hα c, 0, ⟨0, by simp⟩, by simpa using hw.le.trans (hr (α c)).1⟩
      · have hc : 1 ≤ c.length := by simpa using hc
        rintro y (rfl | rfl)
        · obtain ⟨h2, -⟩ | ⟨-, q, hq⟩ := (hd c).2
          · linarith
          · exact ⟨i₀, _, hβ c, _, ⟨q, rfl⟩, by simpa [hq] using hw.le.trans (hr (α c)).1⟩
        · exact ⟨i₀, _, hα c, 0, ⟨0, by simp⟩, by simpa using hw.le.trans (hr (α c)).1⟩
      · linarith [hc' c (by simp)]
    | @disc c k x e u l B hu hpart ih =>
      have hsum := hu.sum_length_le hndeg hk hk₀
      have hle (j : Fin k) : (e j).length ≤ c.length :=
        (Finset.single_le_sum (fun i _ => (e i).length_pos.le) (Finset.mem_univ j)).trans hsum
      have hone {j j' : Fin k} (hj : 1 ≤ (e j).length) (hj' : 1 ≤ (e j').length) : j = j' := by
        by_contra hne
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j, j'})
          fun i _ _ => (e i).length_pos.le
        rw [Finset.sum_pair hne] at h2
        have h3 (d : Chord (conormalCone K)) (hd' : 1 ≤ d.length) : d.length ∈ Ico 2 3 := by
          obtain ⟨h3, -⟩ | ⟨h3, -⟩ := (hd d).2
          exacts [absurd h3 hd'.not_gt, h3]
        linarith [(h3 _ hj).1, (h3 _ hj').1, (h3 _ (hj.trans (hle j))).2]
      have hmem (d : Chord (conormalCone K)) : d ∈ (List.ofFn l).flatten ↔ ∃ j, d ∈ l j := by
        simp [List.mem_flatten, List.mem_ofFn]
      obtain ⟨h2, h3, h4⟩ := hloc K hK c k e x u hu i₀ (α c) (hα c)
      -- the ends of the disc lie next to its top
      have hend {T X : Set ℝ} (hT : IsCompact T)
          (hTX : ∀ φ ∈ T, ∃ t ∈ X, |φ - (α c + t)| ≤ Real.pi / (2 * m))
          (hX : ∀ t ∈ X, ∀ s ∈ fullTurns, t + s ∈ X)
          (hb : ∀ s : ℝ, (∀ j, s ≠ x j) → (u s).1 ∈ strandsOver r z ε T) :
          (∀ s : ℝ, (∀ j, s ≠ x j) → IsNear r z ε (u s).1 (α c) (Real.pi / (2 * m)) X) ∧
            ∀ j, ∃ t ∈ X, |α (e j) - (α c + t)| ≤ Real.pi / (2 * m) := by
        refine ⟨fun s hs => ?_, fun j => exists_end_near h.toIsConfLoop hε (hdisc hu) hu.strictMono
          hT hTX hX hb j (hcurve _)⟩
        obtain ⟨i, φ, hφ, h5⟩ := mem_strandsOver.1 (hb s hs)
        exact ⟨i, φ, h5, hTX φ hφ⟩
      have hnear (hs : c.length < 1 ∨ ∃ j, 1 ≤ (e j).length) {X : Set ℝ}
          (hX : X ⊆ halfTurns) (h0 : 0 ∈ X) (j : Fin k)
          (hj : ∃ t ∈ X, |α (e j) - (α c + t)| ≤ Real.pi / (2 * m)) :
          ∃ t ∈ X, reach m (α (e j)) + |α (e j) - (α c + t)| ≤ reach m (α c) := by
        by_cases hcos : Real.cos (2 * m * α c) < 0
        · obtain ⟨A, hA⟩ := (hdisc hu).exists_hasClasses hu.strictMono
          rw [(htop K p i₀ hi₀ S Θ hΘ hΘ' F hF c k e x u A hu hA hcos hs).2 j]
          exact ⟨0, h0, by simp⟩
        · obtain ⟨t, ht, h5⟩ := hj
          obtain ⟨q, rfl⟩ := hX ht
          exact ⟨_, ht, reach_add_le hm (hd c).1.choose_spec (hd (e j)).1.choose_spec
            (not_lt.1 hcos) h5⟩
      have hhalf (hl : ∃ j, 1 ≤ (e j).length) := hend (X := halfTurns)
        (isCompact_Icc.union isCompact_Icc) (by
          rintro φ (hφ | hφ)
          · exact ⟨0, ⟨0, by simp⟩, abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩
          · exact ⟨Real.pi, ⟨1, by simp⟩, abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩)
        (fun t ht s hs => add_mem_halfTurns ht (fullTurns_subset hs)) (h3 hl)
      refine ⟨fun d hd' => ?_, fun hc => ?_, fun ⟨d, hd', hdl⟩ => ?_, fun hc hc' => ?_⟩
      · obtain ⟨j, hj⟩ := (hmem d).1 hd'
        exact ((ih j).1 d hj).trans (hle j)
      · obtain ⟨h5, h6⟩ := hend (X := fullTurns) isCompact_Icc
          (fun φ hφ => ⟨0, ⟨0, by simp⟩, abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩⟩)
          (fun t ht s hs => add_mem_fullTurns ht hs) (h2 hc)
        rintro y (⟨s, hs, rfl⟩ | hy)
        · exact (h5 s hs).mono subset_rfl (hr _).1
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
          obtain ⟨t, ht, h7⟩ := hnear (.inl hc) fullTurns_subset ⟨0, by simp⟩ j (h6 j)
          exact ((ih j).2.1 ((hle j).trans_lt hc) y hj).trans
            (fun s hs => add_mem_fullTurns ht hs) h7
      · obtain ⟨j₀, hj₀⟩ := (hmem d).1 hd'
        have hj₁ : 1 ≤ (e j₀).length := hdl.trans ((ih j₀).1 d hj₀)
        obtain ⟨h5, h6⟩ := hhalf ⟨j₀, hj₁⟩
        rintro y (⟨s, hs, rfl⟩ | hy)
        · exact (h5 s hs).mono subset_rfl (hr _).1
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
          obtain ⟨t, ht, h7⟩ := hnear (.inr ⟨j₀, hj₁⟩) subset_rfl ⟨0, by simp⟩ j (h6 j)
          by_cases hjl : 1 ≤ (e j).length
          · obtain rfl := hone hjl hj₁
            exact ((ih j).2.2.1 ⟨d, hj₀, hdl⟩ y hj).trans
              (fun s hs => add_mem_halfTurns ht hs) h7
          · exact ((ih j).2.1 (not_le.1 hjl) y hj).trans
              (fun s hs => add_mem_halfTurns ht (fullTurns_subset hs)) h7
      · by_cases hl : ∃ j, 1 ≤ (e j).length
        · obtain ⟨h5, h6⟩ := hhalf hl
          have h7 (j : Fin k) := hnear (.inr hl) subset_rfl ⟨0, by simp⟩ j (h6 j)
          obtain ⟨j₀, hj₀⟩ := hl
          obtain ⟨t₀, ⟨q, rfl⟩, h8⟩ := h7 j₀
          obtain ⟨σ, hσ⟩ := (ih j₀).2.2.2 hj₀ fun d hd' => hc' d ((hmem d).2 ⟨j₀, hd'⟩)
          obtain ⟨τ, hτ⟩ := exists_halfCircle q σ
          refine ⟨τ, ?_⟩
          rintro y (⟨s, hs, rfl⟩ | hy)
          · exact (h5 s hs).mono (halfTurns_subset τ) (by linarith [(hr (α c)).1])
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
            obtain rfl | hne := eq_or_ne j j₀
            · exact (hσ y hj).trans hτ (by linarith)
            · obtain ⟨t, ht, h9⟩ := h7 j
              have hjl : (e j).length < 1 := not_le.1 fun h' => hne (hone h' hj₀)
              exact ((ih j).2.1 hjl y hj).trans (fun s hs => halfTurns_subset τ
                (add_mem_halfTurns ht (fullTurns_subset hs))) (by linarith)
        · push Not at hl
          obtain ⟨σ, h5⟩ := h4 hc hl
          obtain ⟨h6, h7⟩ := hend (X := halfCircle σ) (isCompact_Icc.image (by fun_prop)) (by
            rintro _ ⟨a, ha, rfl⟩
            refine ⟨_, ⟨0, max 0 (min a Real.pi), ⟨le_max_left _ _,
              max_le Real.pi_pos.le (min_le_right _ _)⟩, rfl⟩, ?_⟩
            have h6 : |a - max 0 (min a Real.pi)| ≤ Real.pi / (2 * m) := abs_le.2
              ⟨by linarith [max_le (by linarith [ha.1]) ((min_le_left a Real.pi).trans
                (le_add_of_nonneg_right hw.le)) (a := (0 : ℝ)) (b := min a Real.pi)],
              by linarith [(le_min (by linarith) (by linarith [ha.2]) :
                a - Real.pi / (2 * m) ≤ min a Real.pi).trans (le_max_right 0 _)]⟩
            obtain rfl | rfl := Int.units_eq_one_or σ
            · convert h6 using 2
              push_cast
              ring
            · rw [← abs_neg]
              convert h6 using 2
              push_cast
              ring) (fun t ht s hs => add_mem_halfCircle ht hs) h5
          refine ⟨σ, ?_⟩
          rintro y (⟨s, hs, rfl⟩ | hy)
          · exact (h6 s hs).mono subset_rfl (by linarith [(hr (α c)).1])
          · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
            obtain ⟨t, ht, h8⟩ := h7 j
            exact ((ih j).2.1 (hl j) y hj).trans (fun s hs => add_mem_halfCircle ht hs)
              (by linarith [(hr (α (e j))).2, (hr (α c)).1])
  intro c l B hB i θ hθ
  obtain ⟨-, h2, h3, h4⟩ := key c l B hB
  obtain ⟨-, q, hq⟩ := eq_of_point_eq h.toIsConfLoop hε (hθ.trans (hα c).symm)
  have hr := (reach_mem m (α c)).2
  have hreach : reach m θ = reach m (α c) := by
    rw [reach, reach, show 2 * m * θ = 2 * m * α c + (2 * m * q : ℤ) * (2 * Real.pi) by
      push_cast
      linear_combination 2 * m * hq, Real.cos_add_int_mul_two_pi]
  refine ⟨fun hc y hy => (h2 hc y hy).mem_over h.toIsConfLoop ?_,
    fun hc y hy => (h3 hc y hy).mem_over h.toIsConfLoop ?_, fun hc hc' => ?_⟩
  · rintro t ⟨k, rfl⟩ φ hφ
    rw [abs_le] at hφ
    rw [hreach]
    refine ⟨q - k, ?_, ?_⟩ <;> push_cast <;> linarith [hφ.1, hφ.2]
  · rintro t ⟨k, rfl⟩ φ hφ
    rw [abs_le] at hφ
    obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := k.even_or_odd
    · refine ⟨q - l, .inl ⟨?_, ?_⟩⟩ <;> push_cast at hφ ⊢ <;> linarith [hφ.1, hφ.2]
    · refine ⟨q - l, .inr ⟨?_, ?_⟩⟩ <;> push_cast at hφ ⊢ <;> linarith [hφ.1, hφ.2]
  · obtain ⟨σ, hσ⟩ := h4 hc hc'
    refine ⟨σ, fun y hy => (hσ y hy).mem_over h.toIsConfLoop ?_⟩
    rintro t ⟨k, s, hs, rfl⟩ φ hφ
    rw [abs_le] at hφ
    obtain rfl | rfl := Int.units_eq_one_or σ
    · refine ⟨q - k, φ + (q - k : ℤ) * (2 * Real.pi) - θ, ⟨?_, ?_⟩, ?_⟩ <;> push_cast at hφ ⊢ <;>
        linarith [hφ.1, hφ.2, hs.1, hs.2]
    · refine ⟨q - k, -(φ + (q - k : ℤ) * (2 * Real.pi) - θ), ⟨?_, ?_⟩, ?_⟩ <;>
        push_cast at hφ ⊢ <;> linarith [hφ.1, hφ.2, hs.1, hs.2]

/-- The same for strands without given bounds. -/
theorem IsSliced.eventually_trace_subset (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (c : Chord (conormalCone K)) (l : List (Chord (conormalCone K))) (B : Set Phase),
      IsTrace (quadricStructure fun q => k₀ (‖q‖ ^ 2)) c l B →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = (reebFlow c.length c.start).1 →
      let w := Real.pi / (2 * m)
      (c.length < 1 → ∀ y ∈ B, y.1 ∈ strandsOver r z ε (Icc (θ - reach m θ) (θ + reach m θ))) ∧
      ((∃ e ∈ l, 1 ≤ e.length) → ∀ y ∈ B, y.1 ∈ strandsOver r z ε
        (Icc (θ - 2 * w) (θ + 2 * w) ∪ Icc (θ + Real.pi - 2 * w) (θ + Real.pi + 2 * w))) ∧
      (1 ≤ c.length → (∀ e ∈ l, e.length < 1) → ∃ σ : ℤˣ, ∀ y ∈ B,
        y.1 ∈ strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-(5 * w)) (Real.pi + 5 * w))) := by
  obtain ⟨C, -, h⟩ := h.exists_isTame hm
  exact (IsTame.eventually_trace_subset hm C hk hk₀ h1).mono fun ε h' => h' h

end KnotContact.Thin

end
