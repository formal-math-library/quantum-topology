/-
Lines between discs across a recurrent flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insert

/-!
# Lines between discs

Given discs across a flow on a closed three-manifold, a line is an orbit from the inside of one disc
to the inside of another that meets no disc in between.  Lines are the edges of a directed graph on
the discs.  If the flow is recurrent, every edge of this graph lies on a closed path.

## Main definitions

* `RimField.FlowDiscs.disc`, `RimField.FlowDiscs.openDisc`: the discs and their insides;
* `RimField.FlowDiscs.IsLine`: the lines.

## Main results

* `RimField.FlowDiscs.IsLine.reflTransGen`: closed paths of lines;
* `RimField.FlowDiscs.IsLine.eventually_isLine`: the starting point of a line may be moved.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowDiscs

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (D : FlowDiscs M N)

/-- The closed disc of radius one in the `i`-th chart. -/
def disc (i : Fin N) : Set M :=
  {x ∈ (D.chart i).source | D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 ≤ 1 ∧ D.chart i x 2 = 0}

/-- The open disc of radius one in the `i`-th chart. -/
def openDisc (i : Fin N) : Set M :=
  {x ∈ (D.chart i).source | D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 < 1 ∧ D.chart i x 2 = 0}

/-- An orbit from the inside of one disc to the inside of another that meets no disc in between. -/
def IsLine (i j : Fin N) (x : M) (t : ℝ) : Prop :=
  x ∈ D.openDisc i ∧ 0 < t ∧ D.flow t x ∈ D.openDisc j ∧ ∀ s ∈ Ioo 0 t, ∀ k, D.flow s x ∉ D.disc k

variable {D} {i j : Fin N}

theorem openDisc_subset : D.openDisc i ⊆ D.disc i := fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

theorem eq_of_mem_disc {x : M} (h : x ∈ D.disc i) (h' : x ∈ D.disc j) : i = j :=
  by_contra fun hne => disjoint_left.1 (D.disjoint hne) h.1 h'.1

variable [T2Space M]

/-- In the charts the orbits are vertical lines. -/
theorem chart_flow {x : M} (hx : x ∈ (D.chart i).source)
    (h : D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 ≤ 4) (h2 : |D.chart i x 2| ≤ D.halfHeight) {u : ℝ}
    (hu : |D.chart i x 2 + u| ≤ D.halfHeight) : D.flow u x ∈ (D.chart i).source ∧
      D.chart i (D.flow u x) = D.chart i x + u • EuclideanSpace.single 2 1 := by
  set y := D.chart i x
  -- upward from any height
  have key : ∀ a b : ℝ, a ≤ b → |y 2 + a| ≤ D.halfHeight → |y 2 + b| ≤ D.halfHeight →
      D.flow (b - a) ((D.chart i).symm (y + a • EuclideanSpace.single 2 1)) =
        (D.chart i).symm (y + b • EuclideanSpace.single 2 1) := fun a b hab ha hb => by
    refine flow_symm (D.chart_mem i) D.contMDiff_field D.isFlow
      (W := fun _ => EuclideanSpace.single 2 1) (D.vertical i)
      (g := fun τ => y + τ • EuclideanSpace.single 2 1) (fun τ => ?_) hab fun τ hτ => ?_
    · simpa using
        ((hasDerivAt_id τ).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add y
    · refine D.disc_subset i ⟨by simpa using h, ?_⟩
      rw [abs_le] at ha hb ⊢
      simp
      constructor <;> linarith [hτ.1, hτ.2]
  have hmem : y + u • EuclideanSpace.single 2 1 ∈ (D.chart i).target :=
    D.disc_subset i ⟨by simpa using h, by simpa using hu⟩
  have hx' : (D.chart i).symm (y + (0 : ℝ) • EuclideanSpace.single 2 1) = x := by
    rw [zero_smul, add_zero]
    exact (D.chart i).left_inv hx
  have hflow : D.flow u x = (D.chart i).symm (y + u • EuclideanSpace.single 2 1) := by
    rcases le_total 0 u with hu0 | hu0
    · have h1 := key 0 u hu0 (by simpa using h2) hu
      rwa [sub_zero, hx'] at h1
    · have h1 := congrArg (D.flow u) (key u 0 hu0 hu (by simpa using h2))
      rwa [← D.isFlow.map_add, add_sub_cancel, D.isFlow.map_zero, hx', eq_comm] at h1
  rw [hflow]
  exact ⟨(D.chart i).map_target hmem, (D.chart i).right_inv hmem⟩

/-- An orbit through a disc meets no disc soon before or after. -/
theorem flow_notMem_disc {x : M} (hx : x ∈ D.disc i) {u : ℝ} (hu : u ≠ 0)
    (hu' : |u| ≤ D.halfHeight) (k : Fin N) : D.flow u x ∉ D.disc k := fun hk => by
  obtain ⟨h1, h2⟩ := chart_flow hx.1 (by linarith [hx.2.1]) (by simp [hx.2.2, D.halfHeight_pos.le])
    (u := u) (by simpa [hx.2.2] using hu')
  obtain rfl : k = i := by_contra fun hne => disjoint_left.1 (D.disjoint hne) hk.1 h1
  have h3 := hk.2.2
  rw [h2] at h3
  simp [hx.2.2] at h3
  exact hu h3

omit [T2Space M] in
/-- A closed part of a disc is compact. -/
theorem isCompact_part (i : Fin N) {P : Set Space} (hP : IsClosed P)
    (h : ∀ y ∈ P, y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ y 2 = 0) :
    IsCompact {x ∈ (D.chart i).source | D.chart i x ∈ P} := by
  have hsub : P ⊆ (D.chart i).target := fun y hy => D.disc_subset i
    ⟨by linarith [(h y hy).1], by simp [(h y hy).2, D.halfHeight_pos.le]⟩
  have he : {x ∈ (D.chart i).source | D.chart i x ∈ P} = (D.chart i).symm '' P := by
    ext x
    constructor
    · exact fun hx => ⟨D.chart i x, hx.2, (D.chart i).left_inv hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(D.chart i).map_target (hsub hy), ?_⟩
      rwa [(D.chart i).right_inv (hsub hy)]
  have hc : IsCompact P := by
    refine (isCompact_closedBall (0 : Space) 1).of_isClosed_subset hP fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    simpa [(h y hy).2] using (h y hy).1
  rw [he]
  exact hc.image_of_continuousOn ((D.chart i).continuousOn_symm.mono hsub)

/-- The discs are closed. -/
theorem isClosed_disc (i : Fin N) : IsClosed (D.disc i) := by
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  exact (isCompact_part i (P := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ y 2 = 0})
    ((isClosed_le (f := fun y : Space => y 0 ^ 2 + y 1 ^ 2) (((hc 0).pow 2).add ((hc 1).pow 2))
      continuous_const).inter (isClosed_eq (hc 2) continuous_const)) fun _ => id).isClosed

/-- Most orbits meet discs only in their insides. -/
theorem dense_setOf_mem_openDisc [CompactSpace M] :
    Dense {x | ∀ s k, D.flow s x ∈ D.disc k → D.flow s x ∈ D.openDisc k} := by
  have hδ := D.halfHeight_pos
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  set rim : Fin N → Set M := fun k => {x ∈ (D.chart k).source | D.chart k x ∈
    {y : Space | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 2 = 0}}
  have hrim : ∀ k, IsCompact (rim k) := fun k => isCompact_part k ((isClosed_eq
    (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      (isClosed_eq (hc 2) continuous_const)) fun y hy => ⟨hy.1.le, hy.2⟩
  set C : Fin N × ℤ → Set M := fun q => (fun p : ℝ × M => D.flow (-p.1) p.2) ''
    (Icc (q.2 * D.halfHeight) ((q.2 + 1) * D.halfHeight) ×ˢ rim q.1)
  have hflow : Continuous fun p : ℝ × M => D.flow (-p.1) p.2 :=
    D.isFlow.contMDiff.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have hC : ∀ q, IsClosed (C q) := fun q =>
    ((isCompact_Icc.prod (hrim q.1)).image hflow).isClosed
  have hd : ∀ q, Dense (C q)ᶜ := fun ⟨k, m⟩ => by
    refine dense_iff_inter_open.2 fun U hU ⟨x, hxU⟩ => ?_
    by_cases hx : x ∈ C (k, m)
    swap
    · exact ⟨x, hxU, hx⟩
    obtain ⟨⟨s, p⟩, ⟨hs, hp⟩, rfl⟩ := hx
    obtain ⟨y, hy⟩ : ∃ y, y = D.chart k p := ⟨_, rfl⟩
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy ▸ hp.2.1
    have hy2 : y 2 = 0 := hy ▸ hp.2.2
    have hmem : ∀ c ∈ Icc (1 : ℝ) 2, c • y ∈ (D.chart k).target := fun c hc => by
      refine D.disc_subset k ⟨?_, by simp [hy2, hδ.le]⟩
      have h1 : (c • y) 0 ^ 2 + (c • y) 1 ^ 2 = c ^ 2 := by
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination c ^ 2 * hy1
      rw [h1]
      nlinarith [hc.1, hc.2]
    -- a little outside the rim
    have h1 : ∀ᶠ c in 𝓝[>] (1 : ℝ), D.flow (-s) ((D.chart k).symm (c • y)) ∈ U := by
      have hp1 : (D.chart k).symm ((1 : ℝ) • y) = p := by
        rw [one_smul, hy]
        exact (D.chart k).left_inv hp.1
      have h2 : ContinuousAt (fun c : ℝ => (D.chart k).symm (c • y)) 1 :=
        ContinuousAt.comp (f := fun c : ℝ => c • y) ((D.chart k).continuousAt_symm
          (hmem 1 (by norm_num))) (by fun_prop)
      have h3 : ContinuousAt (fun c : ℝ => D.flow (-s) ((D.chart k).symm (c • y))) 1 :=
        ContinuousAt.comp (g := fun p : ℝ × M => D.flow (-p.1) p.2)
          (f := fun c : ℝ => (s, (D.chart k).symm (c • y))) hflow.continuousAt
          (continuousAt_const.prodMk h2)
      refine (h3.eventually (hU.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp only [hp1]
      exact hxU
    obtain ⟨c, hcU, hc1⟩ := (h1.and (Ioo_mem_nhdsGT one_lt_two)).exists
    refine ⟨_, hcU, ?_⟩
    rintro ⟨⟨s', p'⟩, ⟨hs', hp'⟩, he⟩
    have hc2 := hmem c ⟨hc1.1.le, hc1.2.le⟩
    have he' : p' = D.flow (s' - s) ((D.chart k).symm (c • y)) := by
      have h2 := congrArg (D.flow s') he
      simp only at h2
      rwa [← D.isFlow.map_add, ← D.isFlow.map_add, add_neg_cancel, D.isFlow.map_zero,
        ← sub_eq_add_neg] at h2
    have hr : (c • y) 0 ^ 2 + (c • y) 1 ^ 2 = c ^ 2 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination c ^ 2 * hy1
    have h2 := (D.chart k).right_inv hc2
    obtain ⟨-, h3⟩ := chart_flow ((D.chart k).map_target hc2) (u := s' - s)
      (by rw [h2, hr]; nlinarith [hc1.1, hc1.2]) (by rw [h2]; simp [hy2, hδ.le]) (by
        rw [h2]
        simp only [PiLp.smul_apply, hy2, smul_zero, zero_add, abs_le]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2])
    have h4 := hp'.2.1
    rw [he', h3, h2] at h4
    have h5 : c ^ 2 = 1 := by
      rw [← hr, ← h4]
      simp
    nlinarith [hc1.1]
  refine (dense_iInter_of_isOpen (fun q => (hC q).isOpen_compl) hd).mono fun x hx s k hk => ?_
  refine ⟨hk.1, hk.2.1.lt_of_ne fun h => ?_, hk.2.2⟩
  refine mem_iInter.1 hx (k, ⌊s / D.halfHeight⌋) ⟨(s, D.flow s x), ⟨⟨?_, ?_⟩, hk.1, h, hk.2.2⟩, ?_⟩
  · exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  · exact ((div_lt_iff₀ hδ).1 (Int.lt_floor_add_one _)).le
  · simp only
    rw [← D.isFlow.map_add, neg_add_cancel, D.isFlow.map_zero]

/-- **An orbit that meets discs only in their insides runs along lines.** -/
theorem reflTransGen_of_flow_mem {x : M} {a b : ℝ} (hab : a ≤ b) (ha : D.flow a x ∈ D.openDisc i)
    (hb : D.flow b x ∈ D.openDisc j)
    (h : ∀ s ∈ Icc a b, ∀ k, D.flow s x ∈ D.disc k → D.flow s x ∈ D.openDisc k) :
    Relation.ReflTransGen (fun k l => ∃ x t, D.IsLine k l x t) i j := by
  have hδ := D.halfHeight_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / D.halfHeight)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a i with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    linarith
  | succ n ih =>
    rcases hab.eq_or_lt with rfl | hab
    · rw [eq_of_mem_disc (openDisc_subset ha) (openDisc_subset hb)]
    have hflow : ∀ s, D.flow s x = D.flow (s - a) (D.flow a x) := fun s => by
      rw [← D.isFlow.map_add, sub_add_cancel]
    have hsoon : ∀ s, a < s → s ≤ a + D.halfHeight → ∀ k, D.flow s x ∉ D.disc k :=
      fun s hs hs' k => hflow s ▸ flow_notMem_disc (openDisc_subset ha) (by linarith)
        (by rw [abs_of_pos] <;> linarith) k
    -- the next disc
    set S : Set ℝ := Icc (a + D.halfHeight) b ∩ ⋃ k, {s | D.flow s x ∈ D.disc k}
    have hbS : b ∈ S := ⟨⟨not_lt.1 fun h => hsoon b hab h.le j (openDisc_subset hb), le_rfl⟩,
      mem_iUnion.2 ⟨j, openDisc_subset hb⟩⟩
    have hcont : Continuous fun t => D.flow t x :=
      D.isFlow.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
    have hS : IsCompact S := isCompact_Icc.inter_right
      (isClosed_iUnion_of_finite fun k => (isClosed_disc k).preimage hcont)
    obtain ⟨hc, hk⟩ := hS.sInf_mem ⟨b, hbS⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hk
    set c := sInf S
    have hc' := h c ⟨by linarith [hc.1], hc.2⟩ k hk
    refine .head ⟨D.flow a x, c - a, ha, by linarith [hc.1], hflow c ▸ hc', fun s hs l hl => ?_⟩
      (ih hc.2 hc' (fun s hs => h s ⟨by linarith [hc.1, hs.1], hs.2⟩) ?_)
    · rw [← D.isFlow.map_add] at hl
      have h1 : a + D.halfHeight < s + a := not_le.1 fun h1 => hsoon (s + a) (by linarith [hs.1])
        h1 l hl
      have h2 : c ≤ s + a := csInf_le hS.bddBelow
        ⟨⟨h1.le, by linarith [hs.2, hc.2]⟩, mem_iUnion.2 ⟨l, hl⟩⟩
      linarith [hs.2]
    · push_cast at hn
      linarith [hc.1]

/-- Above and below a disc, the orbits nearby pass its inside. -/
theorem eventually_flow_mem_openDisc {x : M} (hx : x ∈ D.openDisc i) {u : ℝ}
    (hu : |u| < D.halfHeight) (hu0 : u ≠ 0) : ∀ᶠ y in 𝓝 (D.flow u x), ∃ a, 0 < a * u ∧
      |a| < D.halfHeight ∧ D.flow (-a) y ∈ D.openDisc i := by
  have hc : ∀ l, Continuous fun y : Space => y l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  obtain ⟨h1, h2⟩ := chart_flow hx.1 (by linarith [hx.2.1]) (by simp [hx.2.2, D.halfHeight_pos.le])
    (u := u) (by simpa [hx.2.2] using hu.le)
  have h3 : ∀ {g : Space → ℝ}, Continuous g →
      ContinuousAt (fun y => g (D.chart i y)) (D.flow u x) := fun hg =>
    ContinuousAt.comp hg.continuousAt ((D.chart i).continuousAt h1)
  have h4 := (h3 (g := fun y => y 0 ^ 2 + y 1 ^ 2) (((hc 0).pow 2).add ((hc 1).pow 2)))
    |>.eventually_lt continuousAt_const (show _ < (1 : ℝ) by rw [h2]; simpa using hx.2.1)
  have h5 := continuousAt_const.eventually_lt (h3 (g := fun y => y 2 * u)
    ((hc 2).mul continuous_const))
      (show (0 : ℝ) < _ by rw [h2]; simpa [hx.2.2, ← sq] using sq_pos_of_ne_zero hu0)
  have h6 := (h3 (hc 2).abs).eventually_lt continuousAt_const
    (show _ < D.halfHeight by rw [h2]; simpa [hx.2.2] using hu)
  filter_upwards [h4, h5, h6, (D.chart i).open_source.mem_nhds h1] with y h4 h5 h6 h7
  obtain ⟨h8, h9⟩ := chart_flow h7 (by linarith) h6.le (u := -D.chart i y 2)
    (by simp [D.halfHeight_pos.le])
  refine ⟨D.chart i y 2, h5, h6, h8, ?_⟩
  rw [h9]
  simpa using h4

/-- Orbits near a line go to the same disc and meet no other before. -/
theorem IsLine.eventually [CompactSpace M] {x : M} {t : ℝ} (h : D.IsLine i j x t) {u : ℝ}
    (hu : 0 < u) (hu' : u < D.halfHeight) : ∀ᶠ y in 𝓝 (D.flow u x), ∃ b > 0,
      D.flow b y ∈ D.openDisc j ∧ ∀ s ∈ Ico 0 b, ∀ k, D.flow s y ∉ D.disc k := by
  obtain ⟨hx, ht, htx, hno⟩ := h
  have hδt : D.halfHeight < t := not_le.1 fun h =>
    flow_notMem_disc (openDisc_subset hx) ht.ne' (by rwa [abs_of_pos ht]) j (openDisc_subset htx)
  have hflow : Continuous fun p : ℝ × M => D.flow (-p.1) p.2 :=
    D.isFlow.contMDiff.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  obtain ⟨v, hv, hv'⟩ : ∃ v, 0 < v ∧ v < D.halfHeight - u := exists_between (by linarith)
  set c : ℝ := t - v - u
  have hc : 0 < c := by
    simp only [c]
    linarith
  have h2 : ∀ᶠ y in 𝓝 (D.flow u x), ∃ a, 0 < a * -v ∧ |a| < D.halfHeight ∧
      D.flow (-a) (D.flow c y) ∈ D.openDisc j := by
    have h := eventually_flow_mem_openDisc htx (u := -v) (by rw [abs_neg, abs_of_pos hv]; linarith)
      (neg_ne_zero.2 hv.ne')
    rw [← D.isFlow.map_add, show -v + t = c + u by simp only [c]; ring, D.isFlow.map_add] at h
    exact (D.isFlow.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt.eventually h
  have h3 : ∀ᶠ y in 𝓝 (D.flow u x), ∀ s ∈ Icc 0 c, ∀ k, D.flow s y ∉ D.disc k := by
    have hB : IsClosed ((fun p : ℝ × M => D.flow (-p.1) p.2) '' (Icc 0 c ×ˢ ⋃ k, D.disc k)) :=
      ((isCompact_Icc.prod (isClosed_iUnion_of_finite fun k =>
        isClosed_disc k).isCompact).image hflow).isClosed
    refine Eventually.mono (hB.isOpen_compl.mem_nhds ?_) ?_
    · rintro ⟨⟨s, p⟩, ⟨hs, hp⟩, he⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      have h4 : D.flow (s + u) x = p := by
        rw [D.isFlow.map_add, ← he, ← D.isFlow.map_add, add_neg_cancel, D.isFlow.map_zero]
      exact hno (s + u) ⟨by linarith [hs.1], by simp only [c] at hs; linarith [hs.2]⟩ k (h4 ▸ hk)
    · intro y hy s hs k hk
      refine hy ⟨(s, D.flow s y), ⟨hs, mem_iUnion.2 ⟨k, hk⟩⟩, ?_⟩
      simp only
      rw [← D.isFlow.map_add, neg_add_cancel, D.isFlow.map_zero]
  filter_upwards [h2, h3] with y ⟨a, ha, ha', haj⟩ hy
  have ha0 : a < 0 := by nlinarith
  rw [abs_of_neg ha0] at ha'
  rw [← D.isFlow.map_add, neg_add_eq_sub] at haj
  refine ⟨c - a, by linarith, haj, fun s hs k hk => ?_⟩
  rcases le_or_gt s c with h4 | h4
  · exact hy s ⟨hs.1, h4⟩ k hk
  · refine flow_notMem_disc (openDisc_subset haj) (u := s - (c - a)) (by linarith [hs.2]) ?_ k ?_
    · rw [abs_of_neg] <;> linarith [hs.2]
    · rwa [← D.isFlow.map_add, sub_add_cancel]

/-- **Every line lies on a closed path of lines**, if the flow is recurrent. -/
theorem IsLine.reflTransGen [CompactSpace M]
    (hrec : ∀ V : Set M, IsOpen V → V.Nonempty → ∀ T, ∃ x ∈ V, ∃ t ≥ T, D.flow t x ∈ V)
    {x : M} {t : ℝ} (h : D.IsLine i j x t) :
    Relation.ReflTransGen (fun k l => ∃ x t, D.IsLine k l x t) j i := by
  have hδ := D.halfHeight_pos
  obtain ⟨u, hu, hu'⟩ := exists_between hδ
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 ((eventually_flow_mem_openDisc h.1 (u := u)
    (by rwa [abs_of_pos hu]) hu.ne').and (h.eventually hu hu'))
  obtain ⟨y₀, hy₀, T, hT, hTy₀⟩ := hrec V hVo ⟨_, hxV⟩ D.halfHeight
  obtain ⟨y, ⟨hy, hTy⟩, hgen⟩ := dense_setOf_mem_openDisc (D := D) |>.inter_open_nonempty
    (V ∩ D.flow T ⁻¹' V) (hVo.inter (hVo.preimage (D.isFlow.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)))) ⟨y₀, hy₀, hTy₀⟩
  obtain ⟨-, b, hb, hbj, hno⟩ := hV y hy
  obtain ⟨⟨a, ha, ha', hai⟩, -⟩ := hV _ hTy
  have ha0 : 0 < a := pos_of_mul_pos_left ha hu.le
  rw [abs_of_pos ha0] at ha'
  rw [← D.isFlow.map_add, neg_add_eq_sub] at hai
  exact reflTransGen_of_flow_mem (not_lt.1 fun h =>
    hno _ ⟨by linarith, h⟩ i (openDisc_subset hai)) hbj hai fun s _ k => hgen s k

/-- Starting points of lines may be moved. -/
theorem IsLine.eventually_isLine [CompactSpace M] {x : M} {t : ℝ} (h : D.IsLine i j x t) :
    ∀ᶠ y in 𝓝 x, y ∈ D.openDisc i → ∃ t, D.IsLine i j y t := by
  obtain ⟨u, hu, hu'⟩ := exists_between D.halfHeight_pos
  have hc : Continuous (D.flow u) :=
    D.isFlow.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc.continuousAt.eventually (h.eventually hu hu')] with y ⟨b, hb, hbj, hno⟩ hy
  rw [← D.isFlow.map_add] at hbj
  refine ⟨b + u, hy, by linarith, hbj, fun s hs k hk => ?_⟩
  rcases le_or_gt s u with h1 | h1
  · exact flow_notMem_disc (openDisc_subset hy) hs.1.ne' (by rw [abs_of_pos hs.1]; linarith) k hk
  · refine hno (s - u) ⟨by linarith, by linarith [hs.2]⟩ k ?_
    rwa [← D.isFlow.map_add, sub_add_cancel]

end FurtherProofs.TautFoliation.RimField.FlowDiscs
