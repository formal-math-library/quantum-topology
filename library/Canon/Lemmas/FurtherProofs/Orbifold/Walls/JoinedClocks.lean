/-
Families whose metrics are those of clocks are joined in long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ClockCube
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces
import Canon.Lemmas.FurtherProofs.SingularCube.FaceCorners

/-!
# Joined clocks

The metrics between two walls of a cube are those of clocks, which become later by the lengths of
the cuts at the walls in between.  If one of these lengths is large, the metric is joined in the
neck at this wall from those on both sides.

## Main result

* `FurtherProofs.Orbifold.IsClockCube.isJoinedAlong`: **families with these metrics are joined**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SingularCube
open InstantonKnot (IsWallClock Slab)

section Clock

variable {n m : ℕ} {M : Type} {t : M → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {v w u : Fin n → Fin (m + 1)}

/-- **The clock of a long neck** is made of those on both sides. -/
theorem cubeClock_eq (hf : ∀ s a, f (0, s, a) = 0) (h₁ : u < w) (h₂ : w < v)
    {l : Times (changes v u)} (h : 2 ≤ gap (changes v w) (changes w u) l.1) (x : M) :
    cubeClock t f q v u l x = cubeClock t f q v w (part _ l.1) x +
      f (gap (changes v w) (changes w u) l.1, t x, q w x) +
        (cubeClock t f q w u (part _ l.1) x - t x) := by
  have hp {A : Finset (Fin n × Fin m)} {i} (hi : i ∈ A) :
      l.1 i = (part A l.1).1 i + mean A l.1 := by
    rw [part_apply_of_mem _ hi, sub_add_cancel]
  have h3 : Finset.Ioo w v ∪ insert w (Finset.Ioo u w) ⊆ Finset.Ioo u v := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo] at hz ⊢
    rcases hz with hz | rfl | hz
    exacts [⟨h₁.trans hz.1, hz.2⟩, ⟨h₁, h₂⟩, ⟨hz.1, hz.2.trans h₂⟩]
  have h4 {z} (hz : z ∈ Finset.Ioo w v) : cutLength (changes v z) (changes z u) l.1 =
      cutLength (changes v z) (changes z w) (part (changes v w) l.1).1 := by
    obtain ⟨hwz, hzv⟩ := Finset.mem_Ioo.1 hz
    have h5 := (isCut_changes hwz hzv).union_eq
    rw [← (isCut_changes h₁ hwz).union_eq, cutLength_union_right (changes_nonempty hwz) (h5 ▸ h)]
    exact cutLength_congr (fun i hi => hp (h5 ▸ Finset.mem_union_left _ hi))
      (fun i hi => hp (h5 ▸ Finset.mem_union_right _ hi)) (changes_nonempty hzv)
        (changes_nonempty hwz)
  have h5 {z} (hz : z ∈ Finset.Ioo u w) : cutLength (changes v z) (changes z u) l.1 =
      cutLength (changes w z) (changes z u) (part (changes w u) l.1).1 := by
    obtain ⟨huz, hzw⟩ := Finset.mem_Ioo.1 hz
    have h5 := (isCut_changes huz hzw).union_eq
    rw [← (isCut_changes hzw h₂).union_eq, cutLength_union_left (changes_nonempty hzw) (h5 ▸ h)]
    exact cutLength_congr (fun i hi => hp (h5 ▸ Finset.mem_union_left _ hi))
      (fun i hi => hp (h5 ▸ Finset.mem_union_right _ hi)) (changes_nonempty hzw)
        (changes_nonempty huz)
  have h6 := cutLength_eq_gap (changes_nonempty h₂) (changes_nonempty h₁) (.inr h)
  rw [cubeClock, ← Finset.sum_subset h3 fun z hz hz' => ?_, Finset.sum_union ?_, Finset.sum_insert
    (by simp), Finset.sum_congr rfl fun z hz => by rw [h4 hz],
    Finset.sum_congr (s₁ := Finset.Ioo u w) rfl fun z hz => by rw [h5 hz], h6, cubeClock, cubeClock]
  · ring
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    simp only [Finset.mem_insert, Finset.mem_Ioo] at hz hz'
    rcases hz' with rfl | hz'
    exacts [hz.1.ne rfl, (hz.1.trans hz'.2).ne rfl]
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo, not_or, not_and] at hz'
    obtain ⟨huz, hzv⟩ := Finset.mem_Ioo.1 hz
    rw [cutLength_eq_zero_of_not_le (Finset.mem_Ioo.2 ⟨h₁, h₂⟩) hz
      (fun h => hz'.1 (h.lt_of_ne' hz'.2.1) hzv) (fun h => hz'.2.2 huz (h.lt_of_ne hz'.2.1))
      (h6 ▸ h), hf]

end Clock

section Wall

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ} {N : SliceDatum (𝓡 3)}
  {W : Wall F N r} {t θ : M → ℝ} {g : ℝ × ℝ → ℝ} {G : T.Stretch} {L : Slab r}
  (hq : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) W.place)
include hq

/-- The place in the neighbourhood of a wall is the time of the cylinder. -/
private theorem frameDeriv_place {x : M} (hx : |W.place x| < r + 4) (i : Fin 4) :
    (T.stretch W.metric).frameDeriv i W.place x = (Pi.single 0 1 : Fin 4 → ℝ) i := by
  have h0 := W.mem_target_iff.2 hx
  have h1 := W.map.map_target h0
  have h2 := W.isIdentification.toIsIdentification.frameDeriv_comp h1 i (hq.isDiffFunctionAt _)
  rw [W.map.right_inv h0] at h2
  have h3 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun p : ℝ × N.Slice => p.1 := contMDiff_fst
  refine h2.symm.trans ((MetricFrame.frameDeriv_congr _ i (g := fun p : ℝ × N.Slice => p.1)
    ?_).trans (Fin.cases ?_ (fun i => ?_) i))
  · filter_upwards [W.map.open_source.mem_nhds h1] with p hp using W.place_map hp
  · refine (N.frame.frameDeriv_cylinder_zero (h3.isDiffFunctionAt _)).trans ?_
    simp
  · exact (N.frame.frameDeriv_cylinder_succ i (h3.isDiffFunctionAt _)).trans
      (N.frame.frameDeriv_fun_const i _ _)

/-- **The metric of a long neck**: the clock shows the place at a wall in a slab which has become
longer. -/
theorem toFun_eq_of_flow (ht : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) t)
    (hg : IsWallClock r g)
    (hW : T.IsClock t (fun x => t x + g (t x, W.place x)) W.metric {x | |W.place x| ≤ r + 5})
    (hG : T.IsClock t θ G univ) {a c : ℝ} (ha : 0 ≤ a) {x : M} (hx : |W.place x| ≤ r + 5)
    (hθ : θ =ᶠ[𝓝 x] fun y => t y + g (t y, W.place y) +
      (L.flow a (W.place y + r) - (W.place y + r) + c)) :
    G.toFun x = (1 + ((L.left a).slowness (W.place x + r) - 1) • Matrix.single 0 0 1) *
      W.metric.toFun x := by
  have hθ₁ : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun x => t x + g (t x, W.place x) :=
    ContMDiff.add ht (hg.contDiff.contMDiff.comp (ht.prodMk_space hq))
  have h0 : HasDerivAt (fun z => L.flow a (z + r) - (z + r) + c)
      (deriv (L.left a).toFun (W.place x + r) - 1) (W.place x) :=
    ((((L.left a).hasDerivAt (W.place x + r)).comp_add_const (W.place x) r).sub
      ((hasDerivAt_id (W.place x)).add_const r)).add_const c
  have h1 (i) : (T.stretch W.metric).frameDeriv i θ x =
      (T.stretch W.metric).frameDeriv i (fun x => t x + g (t x, W.place x)) x +
        (deriv (L.left a).toFun (W.place x + r) - 1) *
          (T.stretch W.metric).frameDeriv i W.place x := by
    have h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun y =>
        L.flow a (W.place y + r) - (W.place y + r) + c := by
      have h3 : ContDiff ℝ ∞ fun z => L.flow a (z + r) - (z + r) + c :=
        (((L.left a).contDiff_toFun.comp (contDiff_id.add contDiff_const)).sub
          (contDiff_id.add contDiff_const)).add contDiff_const
      exact h3.comp_contMDiff hq
    rw [MetricFrame.frameDeriv_congr _ i hθ, MetricFrame.frameDeriv_fun_add _ i
      (hθ₁.isDiffFunctionAt x) (h2.isDiffFunctionAt x), MetricFrame.frameDeriv_comp_real _ i
        (p := fun z => L.flow a (z + r) - (z + r) + c) h0.differentiableAt (hq.isDiffFunctionAt x),
      h0.deriv]
  have h2 := (hW.relative (G' := G) (θ' := θ) ⟨fun _ => hG.toFun_eq (mem_univ _),
    fun _ => hG.eq_or_pos (mem_univ _)⟩)
  have h3 : (W.metric.relative G).toFun x =
      1 + ((L.left a).slowness (W.place x + r) - 1) • Matrix.single 0 0 1 := by
    by_cases hx' : W.place x + r ∈ Ioo L.lower L.upper
    · have hd := (L.left a).deriv_pos (W.place x + r)
      have hx₁ : |W.place x| < r := abs_lt.2
        ⟨by linarith [hx'.1, L.nonneg], by linarith [hx'.2, L.le]⟩
      have h4 := frameDeriv_place hq (show |W.place x| < r + 4 by linarith)
      have h5 (i) : (T.stretch W.metric).frameDeriv i (fun x => t x + g (t x, W.place x)) x =
          (Pi.single 0 1 : Fin 4 → ℝ) i := by
        have h6 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun _ : M => r + 4 + 9 / 8 :=
          contMDiff_const
        rw [MetricFrame.frameDeriv_congr _ i (g := fun y => W.place y + (r + 4 + 9 / 8)),
          MetricFrame.frameDeriv_fun_add _ i (hq.isDiffFunctionAt x) (h6.isDiffFunctionAt x), h4,
          MetricFrame.frameDeriv_fun_const, add_zero]
        filter_upwards [W.continuous_place.abs.continuousAt.eventually_lt_const hx₁] with y hy
          using hg.add_eq (hy.le.trans (by linarith))
      rw [h2.toFun_eq hx]
      simp only [h1, h4, h5, InstantonKnot.TimeChange.slowness]
      generalize deriv (L.left a).toFun (W.place x + r) = d at hd
      have h6 : ∑ i, (Pi.single 0 1 : Fin 4 → ℝ) i * ((Pi.single 0 1 : Fin 4 → ℝ) i +
          (d - 1) * (Pi.single 0 1 : Fin 4 → ℝ) i) = d := by
        simp [Pi.single_apply]
      rw [h6]
      congr 1
      ext i j
      have := hd.ne'
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
      field_simp
    · have h4 := L.slowness_eq_one ha hx'
      have h5 := inv_eq_one.1 h4
      rw [h4, sub_self, zero_smul, add_zero]
      exact h2.toFun_eq_one hx fun i => by rw [h1, h5, sub_self, zero_mul, add_zero]
  rw [← h3]
  exact (Matrix.nonsing_inv_mul_cancel_right _ _ (W.metric.det_pos x).ne'.isUnit).symm

end Wall

section Neck

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N N' N'' : FloerSlice} {w : Wall F N.datum r}
  {w' : Wall F N'.datum r} {w'' : Wall F N''.datum r} {p : Passage w w''} {a : Passage w w'}
  {b : Passage w' w''}

/-- The metric of a longer neck at its places. -/
private theorem longer_eq (k : p.Neck a b) (L : Slab r) {s : ℝ} (hs : 0 ≤ s) (x : p.part) :
    (k.neck.longer L s).toFun x =
      1 + ((L.left s).slowness (w'.place x + r) - 1) • Matrix.single 0 0 1 := by
  have hr := k.neck.pos
  have h1 := k.time_lt_iff x
  have h2 := k.neg_time_lt_iff x
  rw [k.joinsEnds.longer_eq L hs]
  by_cases h3 : |w'.place x| < r
  · obtain ⟨h4, h5⟩ := abs_lt.1 h3
    have h6 : (x : M) ∈ a.part := k.mem_left_iff.2 ⟨x.2, by linarith⟩
    have h7 : (⟨x, h6⟩ : a.part) ∈ k.neck.left.source := (k.mem_source_left _).2 h5
    have h8 := k.neck.isNeckHalf_left.apply_eq _ (k.neck.isNeckHalf_left.source_eq.subset h7)
    have h9 : endPlace r (w'.place x + (r + 3)) = w'.place x := by
      rw [endPlace_of_le hr.le (by linarith), add_sub_cancel_right]
    have h10 := (endPlace r).left_inv (x := w'.place x + (r + 3))
      (endPlace_source hr.le ▸ show -1 < w'.place x + (r + 3) by linarith)
    rw [show k.neck.left ⟨x, h6⟩ = x from Subtype.ext (k.coe_left _ h7), placeTime,
      if_neg (by linarith)] at h8
    rw [h9] at h10
    rw [h8, h10, PropertyP.lateTime_of_ge (by linarith)]
    congr 4
    ring
  · have h4 {z : ℝ} (hz : ¬|z| < r) : (L.left s).slowness (z + r) = 1 :=
      L.slowness_eq_one hs fun h => hz (abs_lt.2
        ⟨by linarith [h.1, L.nonneg], by linarith [h.2, L.le]⟩)
    rw [h4 h3, h4 fun h => h3 (abs_lt.2 ⟨?_, ?_⟩)]
    · linarith [h2.1 (by linarith [(abs_lt.1 h).1])]
    · exact h1.1 (abs_lt.1 h).2

end Neck

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ}
  {S : (Fin n → Fin (m + 1)) → FloerSlice} {B : Set (Fin n → Fin (m + 1))} {t : M → ℝ}
  {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 1)) → M → ℝ}
  {K : ∀ v : B, Wall F (S v).datum r} {v w u : B} {L : Slab r}

section Half

variable (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
include h hf

private theorem isSmoothFunction_cubeClock (l : Times (changes v.1 u.1)) :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) (cubeClock t f q v u l) := by
  exact (h.contMDiff_cubeClock hf).comp (contMDiff_const.prodMk contMDiff_id)

/-- Off the core of a wall the clock becomes later by a constant. -/
private theorem exists_eventually_eq (w : B) (a : ℝ) {x : M} (hx : x ∉ (K w).core) :
    ∃ c, ∀ᶠ y in 𝓝 x, f (a, t y, q w y) = c := by
  have h1 := (h.isSmoothFunction_place w.2).continuous
  rw [h.core_eq, notMem_ofPred_iff, not_le, lt_abs] at hx
  rcases hx with hx | hx
  · exact ⟨a, (h1.continuousAt.eventually_const_lt hx).mono fun y hy => hf.eq_length hy.le⟩
  · exact ⟨0, (h1.continuousAt.eventually_lt_const (lt_neg_of_lt_neg hx)).mono fun y hy =>
      hf.eq_zero hy.le⟩

/-- Far from the walls in between the clock becomes later by a constant. -/
private theorem exists_cubeClock_eq (l : Times (changes v.1 u.1)) {x : M}
    (hx : ∀ z : B, u < z → z < v → x ∉ (K z).core) :
    ∃ c, cubeClock t f q v u l =ᶠ[𝓝 x] fun y => t y + c := by
  have h1 (z) (hz : z ∈ Finset.Ioo u.1 v.1) : ∃ c,
      ∀ᶠ y in 𝓝 x, f (cutLength (changes v.1 z) (changes z u.1) l.1, t y, q z y) = c := by
    have h2 := Finset.mem_Ioo.1 hz
    exact exists_eventually_eq h hf ⟨z, h.mem_of_mem_Ioo hz⟩ _ (hx _ h2.1 h2.2)
  choose! c hc using h1
  refine ⟨∑ z ∈ Finset.Ioo u.1 v.1, c z, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 hc] with y hy
  rw [cubeClock, Finset.sum_congr rfl hy]

/-- **The metric on one half of a long neck**, where the clock is `θ'` up to the neck. -/
private theorem toFun_eq_of_half (w : B) {θ θ' : M → ℝ} {G G' : T.Stretch}
    (hθ' : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ') (hG : T.IsClock t θ G univ)
    (hG' : T.IsClock t θ' G' univ) {a c : ℝ} (ha : 0 ≤ a) {x : M}
    (hθ : θ =ᶠ[𝓝 x] fun y => θ' y + (f (4 * (r + 5) + a, t y, q w y) + c))
    (hx : x ∈ (K w).core → ∃ c, θ' =ᶠ[𝓝 x] fun y => t y + c) :
    G.toFun x = (1 + ((L.left (2 * (r + 5) + 3 / 4 + a)).slowness (q w x + r) - 1) •
      Matrix.single 0 0 1) * (G'.toFun x * (K w).metric.toFun x) := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have hq := h.isSmoothFunction_place w.2
  have h1 {θ₁ θ₂ : M → ℝ} (h2 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) θ₂) {c : ℝ}
      (h3 : θ₁ =ᶠ[𝓝 x] fun y => θ₂ y + c) (i : Fin 4) :
      T.frameDeriv i θ₁ x = T.frameDeriv i θ₂ x := by
    have h4 : IsSmoothFunction (𝓘(ℝ, ℝ).prod (𝓡 3)) fun _ : M => c := contMDiff_const
    rw [MetricFrame.frameDeriv_congr _ i h3, MetricFrame.frameDeriv_fun_add _ i
      (h2.isDiffFunctionAt x) (h4.isDiffFunctionAt x), MetricFrame.frameDeriv_fun_const, add_zero]
  by_cases h2 : x ∈ (K w).core
  · obtain ⟨c', hc'⟩ := hx h2
    rw [hG'.toFun_eq_one (mem_univ x) (h1 h.isSmoothFunction hc'), one_mul, ← h.place_eq]
    rw [h.core_eq] at h2
    rw [← h.place_eq] at hq h2
    have h3 : |(K w).place x| ≤ r + 4 + 1 / 20 := h2
    refine toFun_eq_of_flow hq h.isSmoothFunction h.isWallClock (h.place_eq w ▸ h.isClock w) hG
      (c := c + c') (by linarith) (by linarith) ?_
    filter_upwards [hθ, hc'] with y hy hy'
    rw [hy, hy', hf.eq_add ha, h.place_eq]
    ring
  · obtain ⟨c', hc'⟩ := exists_eventually_eq h hf w (4 * (r + 5) + a) h2
    have h3 : θ =ᶠ[𝓝 x] fun y => θ' y + (c' + c) := by
      filter_upwards [hθ, hc'] with y hy hy'
      rw [hy, hy']
    rw [(K w).metric_eq_one h2, mul_one, L.slowness_eq_one (by linarith), sub_self, zero_smul,
      add_zero, one_mul, hG.toFun_eq (mem_univ x), hG'.toFun_eq (mem_univ x)]
    · simp only [h1 hθ' h3]
    · rw [h.core_eq] at h2
      refine fun h4 => h2 (show |q w x| ≤ _ from abs_le.2 ⟨?_, ?_⟩)
      · linarith [h4.1, L.nonneg]
      · linarith [h4.2, L.le]

/-- **The metric on both halves of a long neck** is that of the half, if the neck is longer. -/
private theorem toFun_eq_of_gap (h₁ : u < w) (h₂ : w < v) {l : Times (changes v.1 u.1)} {a : ℝ}
    (ha : 0 ≤ a) (hl : gap (changes v.1 w.1) (changes w.1 u.1) l.1 = 4 * (r + 5) + a)
    {G : T.Stretch} (hG : T.IsClock t (cubeClock t f q v u l) G univ) (x : M) :
    (q w x < r → ∀ G', T.IsClock t (cubeClock t f q v w (part _ l.1)) G' univ → G.toFun x =
      (1 + ((L.left (2 * (r + 5) + 3 / 4 + a)).slowness (q w x + r) - 1) •
        Matrix.single 0 0 1) * (G'.toFun x * (K w).metric.toFun x)) ∧
    (-q w x < r → ∀ G', T.IsClock t (cubeClock t f q w u (part _ l.1)) G' univ → G.toFun x =
      (1 + ((L.left (2 * (r + 5) + 3 / 4 + a)).slowness (q w x + r) - 1) •
        Matrix.single 0 0 1) * (G'.toFun x * (K w).metric.toFun x)) := by
  have hr : 0 ≤ r := by linarith [L.nonneg, L.lt, L.le]
  have h3 := cubeClock_eq (t := t) (q := q) (fun s a => hf.zero_eq s a) h₁ h₂ (l := l)
    (by linarith)
  have h4 (hx : x ∈ (K w).core) := exists_cubeClock_eq h hf (v := v) (u := w) (part _ l.1)
    (x := x) fun z hz _ hzx => disjoint_left.1 (h.areApart hz).disjoint_core hzx hx
  have h5 (hx : x ∈ (K w).core) := exists_cubeClock_eq h hf (v := w) (u := u) (part _ l.1)
    (x := x) fun z _ hz hzx => disjoint_left.1 (h.areApart hz).disjoint_core hx hzx
  refine ⟨fun hx G' hG' => ?_, fun hx G' hG' => ?_⟩
  · obtain ⟨c, hc⟩ := exists_cubeClock_eq h hf (v := w) (u := u) (part _ l.1) (x := x)
      fun z _ hz hzx => by
        have h6 := (h.areApart hz).le_place_of_mem_core hzx
        rw [h.place_eq] at h6
        linarith
    refine toFun_eq_of_half h hf w (isSmoothFunction_cubeClock h hf _) hG hG' ha (c := c) ?_ h4
    filter_upwards [hc] with y hy
    rw [h3, hy, hl]
    ring
  · obtain ⟨c, hc⟩ := exists_cubeClock_eq h hf (v := v) (u := w) (part _ l.1) (x := x)
      fun z hz _ hzx => by
        have h6 := (h.areApart hz).place_le_of_mem_core hzx
        rw [h.place_eq] at h6
        linarith
    refine toFun_eq_of_half h hf w (isSmoothFunction_cubeClock h hf _) hG hG' ha (c := c) ?_ h5
    filter_upwards [hc] with y hy
    rw [h3, hy, hl]
    ring

end Half

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Families with these metrics are joined**, as soon as their terms agree on both halves of the
necks. -/
theorem IsClockCube.isJoinedAlong (h : IsClockCube t g q K) (hf : L.IsNeckClock g f) (h₁ : u < w)
    (h₂ : w < v) {p : Passage (K v) (K u)} {a : Passage (K v) (K w)} {b : Passage (K w) (K u)}
    (k : p.Neck a b) {P : Family p.bundle (Times (changes v.1 u.1))}
    {P' : Family a.bundle (Times (changes v.1 w.1))}
    {P'' : Family b.bundle (Times (changes w.1 u.1))}
    (hP : ∀ l, p.HasClock t (cubeClock t f q v u l) (P.metric l))
    (hP' : ∀ l, a.HasClock t (cubeClock t f q v w l) (P'.metric l))
    (hP'' : ∀ l, b.HasClock t (cubeClock t f q w u l) (P''.metric l)) {c : ℝ} (hc : 0 ≤ c)
    (hcr : c < r) {g₀ : Times (changes v.1 w.1) × Times (changes w.1 u.1) → ℝ}
    (hg : IsFace (changes v.1 w.1) (changes w.1 u.1) id (isCut_changes h₁ h₂).equiv g₀) {t₀ : ℝ}
    (hl : ∀ l, t₀ ≤ gap (changes v.1 w.1) (changes w.1 u.1) l.1 →
      (∀ {A : p.part → PropertyP.FormSpace} {A' : a.part → PropertyP.FormSpace} {x : a.part},
        p.bundle.IsConnection A → a.bundle.IsConnection A' →
        placeTime r (q w x) < 2 * r - c →
        (∀ y : a.part, max c (placeTime r (q w y)) = max c (placeTime r (q w x)) →
          k.metric.components A (k.neck.left y) = A' y) →
        P.term l A (k.neck.left x) = P'.term ((isCut_changes h₁ h₂).equiv.symm l).1.1 A' x) ∧
      (∀ {A : p.part → PropertyP.FormSpace} {A' : b.part → PropertyP.FormSpace} {x : b.part},
        p.bundle.IsConnection A → b.bundle.IsConnection A' →
        placeTime r (-q w x) < 2 * r - c →
        (∀ y : b.part, max c (placeTime r (-q w y)) = max c (placeTime r (-q w x)) →
          k.metric.components A (k.neck.right y) = A' y) →
        P.term l A (k.neck.right x) = P''.term ((isCut_changes h₁ h₂).equiv.symm l).1.2 A' x)) :
    k.IsJoinedAlong L P P' P'' (isCut_changes h₁ h₂).equiv
      fun l => g₀ l + (2 * (r + 4) + 5 / 4) := by
  have hr := k.neck.pos
  refine ⟨max t₀ (2 * r + 43 / 4), fun s hs l' l'' => ?_⟩
  obtain ⟨hs₀, hs₁⟩ := max_le_iff.1 hs
  have hs₂ : 0 ≤ s := by linarith
  generalize hl₀ : faceMap (isCut_changes h₁ h₂).equiv
    (fun l => g₀ l + (2 * (r + 4) + 5 / 4)) s (l', l'') = l
  have h3 : ((isCut_changes h₁ h₂).equiv.symm l).1 = (l', l'') := hl₀ ▸ symm_faceMap_fst _ _
  have h4 : gap (changes v.1 w.1) (changes w.1 u.1) l.1 =
      4 * (r + 5) + (s - (2 * r + 43 / 4)) := by
    have h5 := faceTime_faceMap (isCut_changes h₁ h₂).equiv
      (g := fun l => g₀ l + (2 * (r + 4) + 5 / 4)) (t := s) (l', l'')
    rw [hl₀, faceTime_add_const] at h5
    have h6 := hg.time_eq l (.inl (by linarith))
    simp only [id_eq] at h6
    linarith
  obtain ⟨G, hG, hGx⟩ := hP l
  obtain ⟨G', hG', hGx'⟩ := hP' l'
  obtain ⟨G'', hG'', hGx''⟩ := hP'' l''
  have h5 := toFun_eq_of_gap h hf h₁ h₂ (sub_nonneg.2 hs₁) h4 hG
  have h6 : part _ l.1 = l' := congrArg Prod.fst h3
  have h7 : part _ l.1 = l'' := congrArg Prod.snd h3
  rw [h6, h7, show 2 * (r + 5) + 3 / 4 + (s - (2 * r + 43 / 4)) = s by ring] at h5
  -- the metric is joined from those of both halves, and then the neck becomes longer
  let R := k.neck.longer L s
  have hR (y : p.part) : IsUnit (R.toFun y).det := (R.det_pos y).ne'.isUnit
  let P₀ := P.inFrames p.ends k.metric_eq_one
  let Q : (p.frame.stretch k.metric).Stretch :=
    (⟨R.inv.toFun, R.inv.det_pos, R.inv.contMDiffOn⟩ : (p.frame.stretch k.metric).Stretch) *
      P₀.metric l
  have hQ {y : p.part} {D : Matrix (Fin 4) (Fin 4) ℝ} (h8 : G.toFun y =
      (1 + ((L.left s).slowness (q w y + r) - 1) • Matrix.single 0 0 1) *
        (D * (K w).metric.toFun y)) : Q.toFun y = D := by
    have h9 : Q.toFun y = (R.toFun y)⁻¹ * ((P.metric l).toFun y * (k.metric.toFun y)⁻¹) := rfl
    rw [← h.place_eq, ← longer_eq k L hs₂, ← hGx, ← k.metric_eq] at h8
    rw [h9, h8, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
      (k.metric.det_pos y).ne'.isUnit, Matrix.nonsing_inv_mul_cancel_left _ _ (hR y)]
  let q₀ : Family (p.bundle.stretch k.metric) Unit :=
    { P₀.comp (f := fun _ => l) contDiff_const with
      metric := fun _ => Q
      isSmoothFamily_metric := MetricFrame.isSmoothFamily_const _
      metric_eq_one := fun _ x hx => by
        have h8 : R.toFun x = 1 := k.joinsEnds.longer_eq_one_of_time_pos L hs₂ k.hasOuterEnds x
          ((not_le.1 fun h => hx (.inr h)).trans_eq
            ((congrFun k.isReindexed_outerEnds.time_eq x).trans (sub_zero _)).symm)
        rw [MetricFrame.Stretch.mul_toFun, P₀.metric_eq_one l hx, mul_one]
        exact (congrArg (·⁻¹) h8).trans inv_one }
  have hq {A : p.part → PropertyP.FormSpace} (hA : (p.bundle.stretch k.metric).IsConnection A) :
      ∃ A₀, p.bundle.IsConnection A₀ ∧ k.metric.components A₀ = A ∧ P.term l A₀ = q₀.term () A := by
    have h8 := k.metric.components_components_inv A
    refine ⟨k.metric.inv.components A, (p.bundle.isConnection_components k.metric).1 (h8.symm ▸ hA),
      h8, ?_⟩
    rw [← P.term_stretch (p.ends.isEndSystem.isCompact_le 0) fun x hx =>
      k.metric_eq_one x (not_le.1 hx), h8]
    rfl
  refine ⟨q₀, ⟨c, hc, hcr, ⟨fun {x} hx => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩,
    ⟨fun {x} hx => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩⟩,
    MetricFrame.Stretch.ext (funext fun y =>
      (Matrix.mul_nonsing_inv_cancel_left _ _ (hR y)).symm), fun _ _ => rfl⟩
  · have h8 : x ∈ k.neck.left.source :=
      k.neck.isNeckHalf_left.source_eq.superset (hx.trans_le (by linarith))
    have h9 := (k.mem_source_left x).1 h8
    rw [h.place_eq] at h9
    refine (hQ ?_).trans (hGx' x).symm
    rw [k.coe_left x h8]
    exact (h5 x).1 h9 G' hG'
  · obtain ⟨A₀, hA₀, rfl, h8⟩ := hq hA
    rw [← h8, ← show ((isCut_changes h₁ h₂).equiv.symm l).1.1 = l' from h6]
    exact (hl l (by linarith)).1 hA₀ hA' (by rwa [h.place_eq] at hx) fun y hy =>
      hAA' y (by simpa only [h.place_eq] using hy)
  · have h8 : x ∈ k.neck.right.source :=
      k.neck.isNeckHalf_right.source_eq.superset (hx.trans_le (by linarith))
    have h9 := (k.mem_source_right x).1 h8
    rw [h.place_eq] at h9
    refine (hQ ?_).trans (hGx'' x).symm
    rw [LongNeck.swap_left, k.coe_right x h8]
    exact (h5 x).2 h9 G'' hG''
  · obtain ⟨A₀, hA₀, rfl, h8⟩ := hq hA
    rw [← h8, ← show ((isCut_changes h₁ h₂).equiv.symm l).1.2 = l'' from h7]
    exact (hl l (by linarith)).2 hA₀ hA' (by rwa [h.place_eq] at hx) fun y hy =>
      hAA' y (by simpa only [h.place_eq] using hy)

end FurtherProofs.Orbifold
