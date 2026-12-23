/-
The time near the walls between two links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageCylinders
import Canon.Lemmas.FurtherProofs.SingularCube.ChangeTimes
import Canon.Lemmas.FurtherProofs.SingularCube.SliceFactors

/-!
# The time near the walls between two links

At a link between two others, the part between these has a long neck, if the changes before the link
come long before those after it.  There the time goes slower, and the terms of the link are those at
its places.

## Main results

* `FurtherProofs.Orbifold.softMax_changes`: the last of the changes.
* `FurtherProofs.Orbifold.IsClockCube.passageTime_eq_flow`: **the time at a long neck**.
* `FurtherProofs.Orbifold.IsClockCube.factors_eq`: the factors of the terms at a time.
* `FurtherProofs.Orbifold.IsClockCube.toFun_succ_eq_of_gap`: the metric at a long neck.
-/

open scoped Manifold Topology
open Set Manifold
open SingularInstanton (differing)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube
open InstantonKnot (Slab)

section Changes

variable {n : ℕ} {v w : Fin n → Fin 6}

/-- The last changes between two links. -/
private theorem changes_eq_product (hv : ∀ i, (v i : ℕ) ≤ 1) (h : w ≤ v) :
    changes v w = differing (resolution v) (resolution w) ×ˢ {0} := by
  ext ⟨i, j⟩
  rw [Finset.mem_product, Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h1 := mem_changes.1 hi
    have h2 := hv i
    have h3 : (w i : ℕ) ≤ v i := h i
    simp only at h1
    refine ⟨mem_differing.2 ?_, Fin.ext (show (j : ℕ) = 0 by omega)⟩
    simp only [resolution, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp <;> omega
  · obtain ⟨h1, rfl : j = 0⟩ := hi
    exact mem_changes_of_mem_differing h h1

/-- The last of the changes between two links. -/
theorem softMax_changes (hv : ∀ i, (v i : ℕ) ≤ 1) (h : w < v) (l : Fin n × Fin 5 → ℝ) :
    softMax (changes v w) l =
      lastTime (differing (resolution v) (resolution w)) (lastPieces l) := by
  have h1 := changes_eq_product hv h.le
  rw [lastTime, ← h1]
  refine (softMax_eq_add (changes_nonempty h) fun x hx => ?_).trans (add_zero _)
  rw [h1, Finset.mem_product, Finset.mem_singleton] at hx
  rw [lastPieces, add_zero, ← hx.2]

end Changes

variable {n : ℕ} {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ}
  {S : (Fin n → Fin 6) → FloerSlice} {B : Set (Fin n → Fin 6)}
  {K : ∀ v : B, Wall F (S v).datum r} {v s u : B} {t : M → ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
  {q : (Fin n → Fin 6) → M → ℝ} {L : Slab r}

/-- **The clock at a long neck.** -/
private theorem IsClockCube.cubeClock_of_mem_core (h : IsClockCube t g q K)
    (hf : L.IsNeckClock g f) (h₁ : u < s) (h₂ : s < v) {l : Times (changes v.1 u.1)} {a : ℝ}
    (ha : 0 ≤ a) (hl : gap (changes v.1 s.1) (changes s.1 u.1) l.1 = 4 * (r + 5) + a) {x : M}
    (hx : x ∈ (K s).core) :
    cubeClock t f q v u l x = t x + g (t x, q s x) +
      (L.flow (2 * (r + 5) + 3 / 4 + a) (q s x + r) - (q s x + r) +
        (softMax (changes v.1 s.1) l.1 + softMax (changes v.1 s.1) (-l.1))) := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have h3 {i} (hi : i ∈ changes v.1 s.1) :
      (part (changes v.1 s.1) l.1).1 i = l.1 i + -mean (changes v.1 s.1) l.1 :=
    part_apply_of_mem _ hi
  have h4 : cubeClock t f q v s (part _ l.1) x =
      t x + (softMax (changes v.1 s.1) l.1 + softMax (changes v.1 s.1) (-l.1)) := by
    have h5 : softMax (changes v.1 s.1) (-(part (changes v.1 s.1) l.1).1) =
        softMax (changes v.1 s.1) (-l.1) + mean (changes v.1 s.1) l.1 :=
      softMax_eq_add (changes_nonempty h₂) fun i hi => by
        rw [Pi.neg_apply, h3 hi, Pi.neg_apply, neg_add, neg_neg]
    rw [cubeClock, Finset.sum_congr rfl fun z hz => hf.eq_length
      (h.lt_of_mem_core_left hr (w := ⟨z, h.mem_of_mem_Ioo hz⟩) (Finset.mem_Ioo.1 hz).1 hx).le,
      sum_cutLength_Ioo (h.le_one v.2) h₂, softMax_eq_add (changes_nonempty h₂) fun i => h3, h5]
    ring
  have h5 : cubeClock t f q s u (part _ l.1) x = t x := by
    rw [cubeClock, Finset.sum_eq_zero fun z hz => hf.eq_zero (h.lt_of_mem_core hr
      (w' := ⟨z, h.mem_of_mem_Ioo hz⟩) (Finset.mem_Ioo.1 hz).2 hx).le, add_zero]
  rw [cubeClock_eq hf.zero_eq h₁ h₂ (by linarith), h4, h5, hl, hf.eq_add ha]
  ring

/-- **The time at a long neck**: it goes slower in the slab. -/
theorem IsClockCube.passageTime_eq_flow (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    (h₁ : u < s) (h₂ : s < v) {l : Times (changes v.1 u.1)} {a : ℝ} (ha : 0 ≤ a)
    (hl : gap (changes v.1 s.1) (changes s.1 u.1) l.1 = 4 * (r + 5) + a) {x : M}
    (hx : |q s x| ≤ r + 4) :
    passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) =
      softMax (changes v.1 s.1) l.1 + 41 / 8 +
        L.flow (2 * (r + 5) + 3 / 4 + a) (q s x + r) := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have h3 : x ∈ (K s).core := by
    rw [h.core_eq]
    exact hx.trans (by linarith)
  have h4 : softMax (changes v.1 u.1) (-l.1) = softMax (changes v.1 s.1) (-l.1) := by
    obtain ⟨j, hj⟩ := changes_nonempty h₂
    refine (congrArg (softMax · (-l.1)) (isCut_changes h₁ h₂).union_eq.symm).trans
      (softMax_union ⟨j, hj⟩ fun i hi => ⟨j, hj, ?_⟩)
    rw [Pi.neg_apply, Pi.neg_apply]
    linarith [add_one_le_of_le_gap (show 2 ≤ gap _ _ _ by linarith) hj hi]
  rw [h.passageTime_eq_cubeClock hr (h.lt_of_mem_core_left hr h₂ h3).le
    (h.lt_of_mem_core hr h₁ h3).le, h.cubeClock_of_mem_core hf h₁ h₂ ha hl h3,
    h.isWallClock.add_eq hx, h4]
  ring

/-- The time near the first wall is that before the changes. -/
private theorem IsClockCube.passageTime_eq_or_le_left (h : IsClockCube t g q K) (hr : 0 < r)
    (hf : L.IsNeckClock g f) (huv : u < v) {l : Times (changes v.1 u.1)} {x : M}
    (hx : -(r + 3) < q v x) (hx' : q v x < r + 4) :
    -passageTime t g f q r v u l x = r + 33 / 8 - q v x ∨
      1 ≤ -passageTime t g f q r v u l x ∧ 1 ≤ r + 33 / 8 - q v x := by
  rcases le_or_gt (-(r + 1)) (q v x) with h1 | h1
  · rw [h.passageTime_eq_left hr.le hf huv ⟨h1, hx'.le⟩]
    exact .inl (by ring)
  · have h2 : q v ((K v).map (-(r + 1), ((K v).map.symm x).2)) = -(r + 1) := by
      rw [← h.place_eq]
      exact (K v).place_map ((K v).source_eq.superset ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
    have h3 := h.passageTime_lt_left hr.le hf huv (l := l) hx (h1.trans_eq h2.symm) (by linarith)
    rw [h.passageTime_eq_left hr.le hf huv ⟨h2.ge, by linarith⟩, h2] at h3
    exact .inr ⟨by linarith, by linarith⟩

/-- The time near the last wall is that after the changes. -/
private theorem IsClockCube.passageTime_eq_or_le_right (h : IsClockCube t g q K) (hr : 0 < r)
    (hf : L.IsNeckClock g f) (huv : u < v) {l : Times (changes v.1 u.1)} {x : M}
    (hx : -(r + 4) < q u x) (hx' : q u x < r + 3) :
    passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) -
        softMax (changes v.1 u.1) l.1 - 1 = r + 33 / 8 + q u x ∨
      1 ≤ passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) -
        softMax (changes v.1 u.1) l.1 - 1 ∧ 1 ≤ r + 33 / 8 + q u x := by
  have h0 := sum_cutLength_Ioo (h.le_one v.2) huv l.1
  rcases le_or_gt (q u x) (r + 1) with h1 | h1
  · rw [h.passageTime_eq_right hr.le hf huv ⟨hx.le, h1⟩, h0]
    exact .inl (by ring)
  · have h2 : q u ((K u).map (r + 1, ((K u).map.symm x).2)) = r + 1 := by
      rw [← h.place_eq]
      exact (K u).place_map ((K u).source_eq.superset ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
    have h3 := h.passageTime_lt_right hr.le hf huv (l := l) (by linarith) (h2.trans_lt h1) hx'
    rw [h.passageTime_eq_right hr.le hf huv ⟨by linarith, h2.le⟩, h2, h0] at h3
    exact .inr ⟨by linarith, by linarith⟩

/-- The times after the changes before a link, and before those after it. -/
private theorem IsClockCube.times_eq_or_le (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    (h₁ : u < s) (h₂ : s < v) {l : Times (changes v.1 u.1)}
    (hl : 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) {x : M}
    (hx : |q s x| ≤ r + 4) {θ : ℝ}
    (hθ : passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) = θ) :
    (θ - softMax (changes v.1 s.1) l.1 - 1 = r + 33 / 8 + q s x ∨
      1 ≤ θ - softMax (changes v.1 s.1) l.1 - 1 ∧ 1 ≤ r + 33 / 8 + q s x) ∧
    (-softMax (changes s.1 u.1) (-l.1) - θ = r + 33 / 8 - q s x ∨
      1 ≤ -softMax (changes s.1 u.1) (-l.1) - θ ∧ 1 ≤ r + 33 / 8 - q s x) := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  obtain ⟨a, ha⟩ : ∃ a, gap (changes v.1 s.1) (changes s.1 u.1) l.1 = 4 * (r + 5) + a :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have h3 : 0 ≤ 2 * (r + 5) + 3 / 4 + a := by linarith
  have h4 : StrictMono (L.flow (2 * (r + 5) + 3 / 4 + a)) := (L.left _).strictMono
  rw [h.passageTime_eq_flow hf h₁ h₂ (by linarith) ha hx] at hθ
  rw [gap] at ha
  have h5 := L.nonneg
  have h6 := L.le
  constructor
  · rcases le_or_gt (q s x + r) L.lower with h7 | h7
    · rw [L.flow_of_le h7] at hθ
      exact .inl (by linarith)
    · have h8 := h4 h7
      rw [L.flow_of_le le_rfl] at h8
      exact .inr ⟨by linarith, by linarith⟩
  · rcases le_or_gt L.upper (q s x + r) with h7 | h7
    · rw [L.flow_of_ge h3 h7] at hθ
      exact .inl (by linarith)
    · have h8 := h4 h7
      rw [L.flow_of_ge h3 le_rfl] at h8
      exact .inr ⟨by linarith, by linarith⟩

/-- **The terms of a link at the time between the links** `v` and `u`: the factors and the
perturbations of pairs are those at its places. -/
theorem IsClockCube.factors_eq (h : IsClockCube t g q K) (hr : 0 < r) (hf : L.IsNeckClock g f)
    (huv : u < v) (hu : u ≤ s) (hv : s ≤ v) {l : Times (changes v.1 u.1)}
    (hl : u < s → s < v → 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) {R R' : ℝ}
    (hR : 1 ≤ R) {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}
    (hd : ∀ s w, resolution u.1 ≤ w → w < s → s ≤ resolution v.1 → (d s w).IsFor R' s w) {x : M}
    (hx : |q s x| < r + 4) (hxv : -(r + 3) < q v x) (hxu : q u x < r + 3) {θ : ℝ}
    (hθ : passageTime t g f q r v u l x - softMax (changes v.1 u.1) (-l.1) = θ) :
    vertexFactor R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1, θ) =
        vertexOnset R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
          (r + 33 / 8 + q s x) (r + 33 / 8 - q s x) ∧
      collarSum R (collarTerm d (resolution s.1)) (resolution v.1) (resolution s.1)
          (resolution u.1) (lastPieces l.1, θ) =
        pairSum d R (resolution v.1) (resolution s.1) (resolution u.1) (lastPieces l.1)
          (r + 33 / 8 + q s x) (r + 33 / 8 - q s x) := by
  have h1 := resolution_mono hv
  have h2 := resolution_mono hu
  have h3 (h3 : resolution s.1 < resolution v.1) :
      θ - lastTime (differing (resolution v.1) (resolution s.1)) (lastPieces l.1) - 1 =
        r + 33 / 8 + q s x ∨
      1 ≤ θ - lastTime (differing (resolution v.1) (resolution s.1)) (lastPieces l.1) - 1 ∧
        1 ≤ r + 33 / 8 + q s x := by
    have hv : s < v := hv.lt_of_ne fun h => h3.ne (h ▸ rfl)
    rw [← softMax_changes (h.le_one v.2) hv]
    rcases hu.eq_or_lt with rfl | hu
    · exact hθ ▸ h.passageTime_eq_or_le_right hr hf hv (abs_lt.1 hx).1 hxu
    · exact (h.times_eq_or_le hf hu hv (hl hu hv) hx.le hθ).1
  have h4 (h4 : resolution u.1 < resolution s.1) :
      -lastTime (differing (resolution s.1) (resolution u.1)) (-lastPieces l.1) - θ =
        r + 33 / 8 - q s x ∨
      1 ≤ -lastTime (differing (resolution s.1) (resolution u.1)) (-lastPieces l.1) - θ ∧
        1 ≤ r + 33 / 8 - q s x := by
    have hu : u < s := hu.lt_of_ne fun h => h4.ne (h ▸ rfl)
    have h5 := softMax_changes (h.le_one s.2) hu (-l.1)
    rw [show -lastPieces l.1 = lastPieces (-l.1) from rfl, ← h5]
    rcases hv.eq_or_lt with rfl | hv
    · have h6 := h.passageTime_eq_or_le_left hr hf hu (l := l) hxv (abs_lt.1 hx).2
      rw [← hθ]
      rwa [show ∀ a b : ℝ, -a - (b - a) = -b by intros; ring]
    · exact (h.times_eq_or_le hf hu hv (hl hu hv) hx.le hθ).2
  rw [vertexFactor_eq_vertexOnset, collarSum_eq_pairSum hR h1 h2]
  exact ⟨vertexOnset_eq_of_le h1 h2 h3 h4, pairSum_eq_of_le hd h1 h2 h3 h4⟩

/-- **The metric at a long neck**: the frames along the slices are those of the wall. -/
theorem IsClockCube.toFun_succ_eq_of_gap (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    (h₁ : u < s) (h₂ : s < v) {l : Times (changes v.1 u.1)}
    (hl : 4 * (r + 5) ≤ gap (changes v.1 s.1) (changes s.1 u.1) l.1) {G : T.Stretch}
    (hG : T.IsClock t (cubeClock t f q v u l) G univ) {x : M} (hx : |(K s).place x| < r + 4)
    (i : Fin 3) : G.toFun x i.succ = (K s).metric.toFun x i.succ := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have h3 : (fun x => t x + g (t x, q s x)) = fun x => t x + g (t x, (K s).place x) := by
    rw [h.place_eq]
  have h4 : {x | |q s x| ≤ r + 5} = {x | |(K s).place x| ≤ r + 5} := by rw [h.place_eq]
  rw [toFun_eq_of_flow (L := L) (a := 2 * (r + 5) + 3 / 4 + (gap (changes v.1 s.1)
    (changes s.1 u.1) l.1 - 4 * (r + 5))) (c := softMax (changes v.1 s.1) l.1 +
      softMax (changes v.1 s.1) (-l.1)) (h.place_eq s ▸ h.isSmoothFunction_place s.2)
    h.isSmoothFunction h.isWallClock (h3 ▸ h4 ▸ h.isClock s) hG (by linarith) (by linarith)]
  · funext j
    simp [Matrix.add_mul]
  · filter_upwards [(K s).map.open_target.mem_nhds ((K s).mem_target_iff.2 hx)] with y hy
    rw [h.place_eq]
    exact h.cubeClock_of_mem_core hf h₁ h₂ (sub_nonneg.2 hl) (by ring) ((K s).target_subset hy)

end FurtherProofs.Orbifold
