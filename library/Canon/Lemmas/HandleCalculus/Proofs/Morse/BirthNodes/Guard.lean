/-
A compact guard of the boxes and tubes of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Recut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# The guard of a node

The closed unit discs in the boxes of a node, thickened by a small radius, and the orbit segments
from their sides across the cut form a compact set, which avoids any given point whose orbit does
not end at a zero of index two.  A field which agrees with the old one on this set has narrowed
boxes at the old zeros of index two, with the shrunk tubes of the node as their crossings.

## Main definitions

* `HandleCalculus.Cerf.guardSet φ c T r`: the guard.
* `HandleCalculus.Cerf.IsGuard X φ N c T r`: the segments of the time `T` cross the cut of `N`.
* `HandleCalculus.Cerf.narrowBox c l`: the narrowed box.

## Main results

* `HandleCalculus.Cerf.exists_isGuard`: there is a guard avoiding a given point.
* `HandleCalculus.Cerf.IsGuard.exists_segment`: the segments from the sides of the narrowed boxes
  to the shrunk tubes run in the guard.
* `HandleCalculus.Cerf.IsGuard.persist`: the boxes and tubes persist.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M} {N : Node M}
  {c : Fin N.count → ℂ × ℂ → M} {T r l : ℝ} {f h : M → ℝ}

/-- The thickened discs of the boxes and the orbit segments of the time `T` from their sides. -/
def guardSet {m : ℕ} (φ : ℝ → M → M) (c : Fin m → ℂ × ℂ → M) (T r : ℝ) : Set M :=
  ⋃ i, c i '' (closedBall 0 1 ×ˢ closedBall 0 r) ∪
    (fun q : ℝ × ℂ × ℂ => φ q.1 (c i q.2)) '' (Icc (-T) T ×ˢ sphere 0 1 ×ˢ closedBall 0 r)

/-- The boxes `c` of the node `N` and a time and a radius in which the sides of radius `r` cross
the cut. -/
structure IsGuard (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (N : Node M)
    (c : Fin N.count → ℂ × ℂ → M) (T r : ℝ) : Prop where
  /-- They are boxes. -/
  isFlowBox : ∀ i, IsFlowBox φ (c i)
  /-- The boxes are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)
  /-- The centres are the zeros of index two. -/
  center : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p
  /-- The sides cross the cut in the tubes. -/
  side : ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) = N.tube i (s, w)
  /-- The time is positive. -/
  time_pos : 0 < T
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The radius is small. -/
  radius_le : r ≤ 1 / 2
  /-- The segments start below. -/
  below : ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → N.cut (φ (-T) (c i (u, v))) < 0
  /-- The segments end above. -/
  above : ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → 0 < N.cut (φ T (c i (u, v)))

/-- A box narrowed by halving the first coordinate and shrinking the second. -/
def narrowBox (c : ℂ × ℂ → M) (l : ℝ) (p : ℂ × ℂ) : M := c ((1 / 2 : ℝ) • p.1, (2 * l) • p.2)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
theorem narrowBox_zero (c : ℂ × ℂ → M) (l : ℝ) : narrowBox c l 0 = c 0 := by
  simp [narrowBox, Prod.mk_zero_zero]

/-- The flows of two fields agreeing on an orbit segment agree at its end. -/
theorem flow_eq_of_segment [T2Space M] (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) {x : M}
    {t : ℝ} (h : ∀ s ∈ uIcc 0 t, Y (φ s x) = X (φ s x)) : ψ t x = φ t x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hψ.map_zero, hφ.map_zero]
  set a := |t / 2| with ha
  have ha0 : 0 < a := abs_pos.2 (div_ne_zero ht two_ne_zero)
  set y := φ (t / 2) x
  have hmem : ∀ s ∈ Ioo (-a) a, s + t / 2 ∈ uIcc 0 t := fun s hs => by
    rcases le_or_gt 0 t with h0 | h0
    · rw [uIcc_of_le h0]
      rw [ha, abs_of_nonneg (div_nonneg h0 zero_le_two)] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [uIcc_of_ge h0.le]
      rw [ha, abs_of_neg (div_neg_of_neg_of_pos h0 two_pos)] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have heq : EqOn (fun s => ψ s y) (fun s => φ s y) (Ioo (-a) a) :=
    hφ.eqOn_of_forall_eq hψ hY ⟨neg_lt_zero.2 ha0, ha0⟩ fun s hs => by
      rw [← hφ.map_add]
      exact h _ (hmem s hs)
  have hcl := heq.closure (hψ.continuous.comp (continuous_id.prodMk continuous_const))
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  rw [closure_Ioo (by linarith : -a ≠ a)] at hcl
  have hb := abs_le.1 (le_refl |t / 2|)
  have h1 : ψ (-(t / 2)) y = x := by
    have e : ψ (-(t / 2)) y = φ (-(t / 2)) y := hcl ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [e]
    exact hφ.neg_apply _ _
  calc ψ t x = ψ (t / 2) (ψ (t / 2) (ψ (-(t / 2)) y)) := by
        rw [h1, ← hψ.map_add]; ring_nf
    _ = φ (t / 2) y := by
        rw [hψ.apply_neg]
        exact hcl ⟨hb.1, hb.2⟩
    _ = φ t x := by
        rw [← hφ.map_add]; ring_nf

/-- The guard is compact. -/
theorem IsGuard.isCompact_guardSet (hg : IsGuard X φ N c T r) (hφ : IsFlowOf φ X) :
    IsCompact (guardSet φ c T r) := by
  have hr := hg.radius_le
  refine isCompact_iUnion fun i => IsCompact.union ?_ ?_
  · refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn ?_
    intro p hp
    rw [mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff] at hp
    exact ((hg.isFlowBox i).isLocalDiffeomorphAt p
      ⟨hp.1.trans_lt one_lt_two, hp.2.trans_lt (by linarith)⟩).contMDiffAt.continuousAt
      |>.continuousWithinAt
  · refine (isCompact_Icc.prod ((isCompact_sphere _ _).prod
      (isCompact_closedBall _ _))).image_of_continuousOn ?_
    intro q hq
    rw [mem_prod, mem_prod, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff] at hq
    have hc : ContinuousAt (c i) q.2 := ((hg.isFlowBox i).isLocalDiffeomorphAt q.2
      ⟨hq.2.1.trans_lt one_lt_two, hq.2.2.trans_lt (by linarith)⟩).contMDiffAt.continuousAt
    exact (ContinuousAt.comp (x := q) (g := fun z : ℝ × M => φ z.1 z.2) hφ.continuous.continuousAt
      (continuousAt_fst.prodMk (hc.comp (x := q) continuousAt_snd))).continuousWithinAt

/-- The segments are strictly below and above at their ends. -/
theorem IsGuard.exists_margin (hg : IsGuard X φ N c T r) (hφ : IsFlowOf φ X)
    (hh : Continuous N.cut) : ∃ δ > 0, ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r →
      N.cut (φ (-T) (c i (u, v))) ≤ -δ ∧ δ ≤ N.cut (φ T (c i (u, v))) := by
  have hr := hg.radius_le
  have key : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r,
      N.cut (φ (-T) (c i q)) ≤ -δ ∧ δ ≤ N.cut (φ T (c i q)) := by
    intro i
    refine eventually_nhdsWithin_of_eventually_nhds
      (((isCompact_sphere _ _).prod
        (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually fun q hq => ?_)
    rw [mem_prod, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff] at hq
    have hc : ContinuousAt (c i) q := ((hg.isFlowBox i).isLocalDiffeomorphAt q
      ⟨hq.1.trans_lt one_lt_two, hq.2.trans_lt (by linarith)⟩).contMDiffAt.continuousAt
    have hcont : ∀ t, ContinuousAt (fun z : ℝ × ℂ × ℂ => N.cut (φ t (c i z.2))) (0, q) := fun t =>
      ContinuousAt.comp (x := ((0 : ℝ), q)) (g := fun y : M => N.cut (φ t y))
        (hh.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
        (hc.comp (x := ((0 : ℝ), q)) continuousAt_snd)
    have h1 : ∀ᶠ z : ℝ × ℂ × ℂ in 𝓝 ((0 : ℝ), q), N.cut (φ (-T) (c i z.2)) + z.1 < 0 :=
      ((hcont (-T)).add continuousAt_fst).eventually (eventually_lt_nhds (b := (0 : ℝ))
        (by simpa using hg.below i q.1 q.2 hq.1 hq.2))
    have h2 : ∀ᶠ z : ℝ × ℂ × ℂ in 𝓝 ((0 : ℝ), q), 0 < N.cut (φ T (c i z.2)) - z.1 :=
      ((hcont T).sub continuousAt_fst).eventually (eventually_gt_nhds (b := (0 : ℝ))
        (by simpa using hg.above i q.1 q.2 hq.1 hq.2))
    exact (h1.and h2).mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨δ, hδ, h0⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨δ, h0, fun i u v hu hv => hδ i (u, v)
    ⟨mem_sphere_zero_iff_norm.2 hu, mem_closedBall_zero_iff.2 hv⟩⟩

/-- The guard of a node guards the node at every cut which the segments cross too. -/
theorem IsGuard.recut (hg : IsGuard X φ N c T r) (hφ : IsFlowOf φ X)
    (hb : ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → h (φ (-T) (c i (u, v))) < 0)
    (ha : ∀ i u v, ‖u‖ = 1 → ‖v‖ ≤ r → 0 < h (φ T (c i (u, v)))) :
    IsGuard X φ (N.recut φ h) c T r where
  isFlowBox := hg.isFlowBox
  disjoint := hg.disjoint
  center := hg.center
  side i s w := by
    obtain ⟨t, ht⟩ := hg.side i s w
    exact ⟨-IsFlowCut.crossTime φ h (N.tube i (s, w)) + t, by rw [hφ.map_add, ht]; rfl⟩
  time_pos := hg.time_pos
  radius_pos := hg.radius_pos
  radius_le := hg.radius_le
  below := hb
  above := ha

/-- The shrunk tubes lie on the segments. -/
theorem IsGuard.exists_time (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N) (hl : 0 < l)
    (hlr : l ≤ r) (i : Fin N.count) (s : ℝ) (w : ℂ) :
    ∃ t ∈ Icc (-T) T, φ t (c i ((Circle.exp s : ℂ), l • squash w)) =
      (N.shrink l).tube i (s, w) := by
  have hl1 : l ≤ 1 := hlr.trans (hg.radius_le.trans (by norm_num))
  obtain ⟨t, ht⟩ := hg.side i s (shrinkDisc l w)
  rw [squash_shrinkDisc (pow_le_one₀ hl.le hl1)] at ht
  have h0 : N.cut (φ t (c i ((Circle.exp s : ℂ), l • squash w))) = 0 :=
    ht ▸ hN.isTubeSystem.mem i _
  have hv : ‖l • squash w‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (mul_le_of_le_one_right hl.le (norm_squash_lt_one w).le).trans hlr
  refine ⟨t, ⟨?_, ?_⟩, ht⟩
  · by_contra! hlt
    have := hN.isFlowCut.pos_of_lt hN.isFlow h0.ge hlt
    linarith [hg.below i _ _ (Circle.norm_coe (Circle.exp s)) hv]
  · by_contra! hlt
    have := hN.isFlowCut.pos_of_lt hN.isFlow
      (hg.above i _ _ (Circle.norm_coe (Circle.exp s)) hv).le hlt
    linarith

/-- The shrunk tubes lie in the guard. -/
theorem IsGuard.tube_mem (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N) (hl : 0 < l)
    (hlr : l ≤ r) (i : Fin N.count) (p : ℝ × ℂ) :
    (N.shrink l).tube i p ∈ guardSet φ c T r := by
  obtain ⟨t, ht, e⟩ := hg.exists_time hN hl hlr i p.1 p.2
  refine mem_iUnion.2 ⟨i, .inr ⟨(t, (Circle.exp p.1 : ℂ), l • squash p.2), ⟨ht,
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩, e⟩⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
  exact (mul_le_of_le_one_right hl.le (norm_squash_lt_one _).le).trans hlr

/-- From the side of a narrowed box to the shrunk tube the orbit runs in the guard. -/
theorem IsGuard.exists_segment (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N) (hl : 0 < l)
    (hlr : 4 * l ≤ r) (i : Fin N.count) (s : ℝ) (w : ℂ) :
    ∃ t, φ t (narrowBox (c i) l ((Circle.exp s : ℂ), squash w)) = (N.shrink l).tube i (s, w) ∧
      ∀ u ∈ uIcc 0 t,
        φ u (narrowBox (c i) l ((Circle.exp s : ℂ), squash w)) ∈ guardSet φ c T r := by
  have hr := hg.radius_le
  obtain ⟨t, ht, e⟩ := hg.exists_time hN hl (by linarith) i s w
  have hsq := (norm_squash_lt_one w).le
  have hσ : ‖((Circle.exp s : ℂ))‖ = 1 := Circle.norm_coe _
  set σ : ℂ := (Circle.exp s : ℂ)
  set v := squash w
  set y := narrowBox (c i) l (σ, v)
  have h2 : ‖(2 * l) • v‖ ≤ 2 * l := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * l)]
    exact mul_le_of_le_one_right (by positivity) hsq
  have hd : ((1 / 2 : ℝ) • σ, (2 * l) • v) ∈ boxDomain := by
    refine ⟨?_, h2.trans_lt (by linarith)⟩
    show ‖(1 / 2 : ℝ) • σ‖ < 2
    rw [norm_smul, hσ, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hmid : ∀ u ∈ uIcc 0 (-Real.log 2),
      boxFlow u ((1 / 2 : ℝ) • σ, (2 * l) • v) ∈ closedBall 0 1 ×ˢ closedBall 0 r := by
    intro u hu
    rw [uIcc_of_ge (neg_nonpos.2 (Real.log_nonneg one_le_two))] at hu
    have h1 : Real.exp (-u) ≤ 2 := by
      rw [← Real.exp_log two_pos]; exact Real.exp_le_exp.2 (by linarith [hu.1])
    simp only [boxFlow_apply, mem_prod, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      Real.abs_exp, hσ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one]
    refine ⟨by linarith, ?_⟩
    rw [norm_smul, Real.norm_eq_abs] at h2
    exact (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.2 hu.2)).trans (h2.trans (by linarith))
  have hin : ∀ u ∈ uIcc 0 (-Real.log 2), φ u y =
      c i (boxFlow u ((1 / 2 : ℝ) • σ, (2 * l) • v)) := fun u hu => by
    have := hmid u hu
    rw [mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff] at this
    exact (hg.isFlowBox i).flow_eq _ hd u ⟨this.1.trans_lt one_lt_two,
      this.2.trans_lt (by linarith)⟩
  have e1 : φ (-Real.log 2) y = c i (σ, l • v) := by
    rw [hin _ right_mem_uIcc]
    congr 1
    simp [boxFlow_apply, Real.exp_log two_pos, Real.exp_neg, smul_smul, -Complex.real_smul]
  refine ⟨t + -Real.log 2, by rw [hN.isFlow.map_add, e1, e], fun u hu => ?_⟩
  rcases (uIcc_subset_uIcc_union_uIcc (b := -Real.log 2)) hu with hu | hu
  · rw [hin u hu]
    exact mem_iUnion.2 ⟨i, .inl ⟨_, hmid u hu, rfl⟩⟩
  · have hu' : u - -Real.log 2 ∈ uIcc 0 t := by
      rcases mem_uIcc.1 hu with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
    have e2 : φ u y = φ (u - -Real.log 2) (c i (σ, l • v)) := by
      rw [← e1, ← hN.isFlow.map_add, sub_add_cancel]
    rw [e2]
    refine mem_iUnion.2 ⟨i, .inr ⟨(u - -Real.log 2, σ, l • v),
      ⟨?_, mem_sphere_zero_iff_norm.2 hσ, ?_⟩, rfl⟩⟩
    · exact uIcc_subset_Icc ⟨neg_nonpos.2 hg.time_pos.le, hg.time_pos.le⟩ ht hu'
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hl.le]
      exact (mul_le_of_le_one_right hl.le hsq).trans (by linarith)

/-- Between two times in the domain of the boxes a curve of the linear field stays in it. -/
theorem boxFlow_mem_boxDomain {p : ℂ × ℂ} (hp : p ∈ boxDomain) {t : ℝ}
    (ht : boxFlow t p ∈ boxDomain) {u : ℝ} (hu : u ∈ uIcc 0 t) : boxFlow u p ∈ boxDomain := by
  simp only [boxDomain, mem_ofPred_eq, boxFlow_apply, norm_smul, Real.norm_eq_abs,
    Real.abs_exp] at ht hp ⊢
  have key : ∀ {a b x : ℝ}, a ∈ uIcc 0 b → 0 ≤ x → x < 2 → Real.exp b * x < 2 →
      Real.exp a * x < 2 := fun {a b x} ha hx h1 h2 => by
    rcases (le_max_iff.1 (mem_uIcc.1 ha |>.elim (fun h => h.2.trans (le_max_right 0 b))
      fun h => h.2.trans (le_max_left 0 b))) with h | h
    · exact (mul_le_of_le_one_left hx (Real.exp_le_one_iff.2 h)).trans_lt h1
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) hx).trans_lt h2
  exact ⟨key (by simpa [mem_uIcc, and_comm, or_comm, neg_le, le_neg] using hu) (norm_nonneg _)
    hp.1 ht.1, key hu (norm_nonneg _) hp.2 ht.2⟩

/-- For a field agreeing with the old one on the guard the narrowed boxes are boxes, their sides
cross in the shrunk tubes. -/
theorem IsGuard.persist [T2Space M] (hg : IsGuard X φ N c T r) (hN : IsFieldNode X φ N)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hψ : IsFlowOf ψ Y) (hl : 0 < l) (hlr : 4 * l ≤ r) (hXY : EqOn Y X (guardSet φ c T r)) :
    (∀ i, IsFlowBox ψ (narrowBox (c i) l)) ∧
      (Pairwise fun i j =>
        Disjoint (narrowBox (c i) l '' boxDomain) (narrowBox (c j) l '' boxDomain)) ∧
      (∀ i, narrowBox (c i) l '' boxDomain ⊆ guardSet φ c T r) ∧
      ∀ i s w, ∃ t, ψ t (narrowBox (c i) l ((Circle.exp s : ℂ), squash w)) =
        (N.shrink l).tube i (s, w) := by
  have hr := hg.radius_le
  let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * l) (by positivity)))
  have hnorm : ∀ p : ℂ × ℂ, p ∈ boxDomain → ‖(L p).1‖ < 1 ∧ ‖(L p).2‖ < 4 * l := fun p hp => by
    show ‖(1 / 2 : ℝ) • p.1‖ < 1 ∧ ‖(2 * l) • p.2‖ < 4 * l
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * l)]
    exact ⟨by linarith [hp.1], by nlinarith [hp.2]⟩
  have hm : ∀ p ∈ boxDomain, L p ∈ (boxDomain : Set (ℂ × ℂ)) := fun p hp =>
    ⟨(hnorm p hp).1.trans one_lt_two, (hnorm p hp).2.trans_le (by linarith)⟩
  have hsub : ∀ i, narrowBox (c i) l '' boxDomain ⊆ guardSet φ c T r := by
    rintro i _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨i, .inl ⟨L p, ⟨mem_closedBall_zero_iff.2 (hnorm p hp).1.le,
      mem_closedBall_zero_iff.2 ((hnorm p hp).2.le.trans hlr)⟩, rfl⟩⟩
  have hbox : ∀ i, IsFlowBox φ (narrowBox (c i) l) := fun i =>
    isFlowBox_precomp (hg.isFlowBox i) L hm fun t p =>
      Prod.ext (smul_comm (Real.exp (-t)) (1 / 2 : ℝ) p.1) (smul_comm (Real.exp t) (2 * l) p.2)
  refine ⟨fun i => ⟨(hbox i).isLocalDiffeomorphAt, (hbox i).injOn, fun p hp t ht => ?_⟩,
    fun i j hij => (hg.disjoint hij).mono ?_ ?_, hsub, fun i s w => ?_⟩
  · rw [← (hbox i).flow_eq p hp t ht]
    refine flow_eq_of_segment hN.isFlow hψ hY fun u hu => hXY ?_
    have hmem := boxFlow_mem_boxDomain hp ht hu
    rw [(hbox i).flow_eq p hp u hmem]
    exact hsub i ⟨_, hmem, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨L p, hm p hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨L p, hm p hp, rfl⟩
  · obtain ⟨t, e, hseg⟩ := hg.exists_segment hN hl hlr i s w
    exact ⟨t, (flow_eq_of_segment hN.isFlow hψ hY fun u hu => hXY (hseg u hu)).trans e⟩

variable [T2Space M]

/-- A node has a guard avoiding any point whose orbit does not end at a zero of index two. -/
theorem exists_isGuard (hN : IsFieldNode X φ N) {x : M}
    (hx : ∀ p, IsLinearZero X p 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    ∃ (c : Fin N.count → ℂ × ℂ → M) (T r : ℝ), IsGuard X φ N c T r ∧ x ∉ guardSet φ c T r := by
  obtain ⟨c, hc, hdis, hcen, hside⟩ := hN.exists_boxes
  have hφ := hN.isFlow
  have hh := hN.isFlowCut
  set K : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 (1 / 2)
  have hKd : ∀ q ∈ K, q ∈ (boxDomain : Set (ℂ × ℂ)) ∧ ‖q.1‖ = 1 ∧ ‖q.2‖ ≤ 1 / 2 := fun q hq => by
    rw [mem_prod, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff] at hq
    exact ⟨⟨hq.1.trans_lt one_lt_two, hq.2.trans_lt (by norm_num)⟩, hq⟩
  have hcr : ∀ i, ∀ q ∈ K, c i q ∈ IsFlowCut.crossed φ N.cut := fun i q hq => by
    obtain ⟨-, h1, h2⟩ := hKd q hq
    obtain ⟨t, ht⟩ := hside i q.1.arg (unsquash q.2)
    have e : ((Circle.exp q.1.arg : ℂ), squash (unsquash q.2)) = q := by
      refine Prod.ext ?_ (squash_unsquash (h2.trans_lt (by norm_num)))
      have := Complex.norm_mul_exp_arg_mul_I q.1
      rw [h1, Complex.ofReal_one, one_mul] at this
      simp [this]
    rw [e] at ht
    exact ⟨t, ht ▸ hN.isTubeSystem.mem i _⟩
  choose B hB using fun i => ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) (1 / 2))).exists_bound_of_continuousOn
      (f := fun q => IsFlowCut.crossTime φ N.cut (c i q)) fun q hq =>
    (ContinuousAt.comp (x := q) (hh.contMDiffAt_crossTime hφ (hcr i q hq)).2.continuousAt
      ((hc i).isLocalDiffeomorphAt q (hKd q hq).1).contMDiffAt.continuousAt).continuousWithinAt
  set T := 1 + ∑ i, |B i|
  have hT0 : 0 < T := by positivity
  have hBT : ∀ i, B i < T := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i)
    linarith [le_abs_self (B i)]
  have hends : ∀ i, ∀ q ∈ K, N.cut (φ (-T) (c i q)) < 0 ∧ 0 < N.cut (φ T (c i q)) := by
    intro i q hq
    have hb : |IsFlowCut.crossTime φ N.cut (c i q)| < T := (hB i q hq).trans_lt (hBT i)
    rw [abs_lt] at hb
    have h0 := IsFlowCut.apply_crossTime (hcr i q hq)
    refine ⟨?_, hh.pos_of_lt hφ h0.ge (by linarith)⟩
    by_contra! hge
    exact (hh.pos_of_lt hφ hge (by linarith)).ne' h0
  have hfar : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ),
      (∀ u ∈ closedBall (0 : ℂ) 1, c i (u, v) ≠ x) ∧
        ∀ q ∈ Icc (-T) T ×ˢ sphere (0 : ℂ) 1, φ q.1 (c i (q.2, v)) ≠ x := by
    intro i
    have hzero : IsLinearZero X (c i 0) 2 := (hcen _).2 ⟨i, rfl⟩
    have hcore : ∀ u : ℂ, ‖u‖ < 2 → ∀ t, φ t (c i (u, 0)) ≠ x := fun u hu t e => hx _ hzero <|
      (((hc i).tendsto_fst hu).comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr
        fun s => by rw [← e, ← hφ.map_add]; rfl
    have hcont : ∀ u : ℂ, ‖u‖ < 2 → ContinuousAt (fun z : ℂ × ℂ => c i (z.2, z.1)) (0, u) :=
      fun u hu => ContinuousAt.comp (x := ((0 : ℂ), u))
        ((hc i).isLocalDiffeomorphAt (u, 0) ⟨hu, by simp⟩).contMDiffAt.continuousAt
        (continuousAt_snd.prodMk continuousAt_fst)
    refine ((isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun v u => c i (u, v) ≠ x) fun u hu => ?_).and
      ((isCompact_Icc.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
      (P := fun v q => φ q.1 (c i (q.2, v)) ≠ x) fun q hq => ?_)
    · have hu2 : ‖u‖ < 2 := (mem_closedBall_zero_iff.1 hu).trans_lt one_lt_two
      refine (hcont u hu2).eventually_ne ?_
      simpa [hφ.map_zero] using hcore u hu2 0
    · have hu2 : ‖q.2‖ < 2 := by rw [mem_sphere_zero_iff_norm.1 hq.2]; norm_num
      refine ContinuousAt.eventually_ne ?_ (hcore q.2 hu2 q.1)
      exact ContinuousAt.comp (x := ((0 : ℂ), q)) (g := fun z : ℝ × M => φ z.1 z.2)
        hφ.continuous.continuousAt (continuousAt_snd.fst.prodMk
          (ContinuousAt.comp (x := ((0 : ℂ), q)) (g := fun z : ℂ × ℂ => c i (z.2, z.1))
            (f := fun z : ℂ × ℝ × ℂ => (z.1, z.2.2)) (hcont q.2 hu2)
            (continuousAt_fst.prodMk continuousAt_snd.snd)))
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hfar)
  set r := min (ε / 2) (1 / 2)
  have hmemK : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ ≤ r → (u, v) ∈ K := fun u v hu hv =>
    ⟨mem_sphere_zero_iff_norm.2 hu, mem_closedBall_zero_iff.2 (hv.trans (min_le_right _ _))⟩
  refine ⟨c, T, r, ⟨hc, hdis, hcen, hside, hT0, by positivity, min_le_right _ _,
    fun i u v hu hv => (hends i _ (hmemK u v hu hv)).1,
    fun i u v hu hv => (hends i _ (hmemK u v hu hv)).2⟩, ?_⟩
  have hv : ∀ v : ℂ, v ∈ closedBall 0 r → dist v 0 < ε := fun v hv => by
    linarith [mem_closedBall.1 hv, min_le_left (ε / 2) (1 / 2 : ℝ)]
  intro hmem
  obtain ⟨i, (⟨⟨u, v⟩, hq, e⟩ | ⟨⟨t, u, v⟩, hq, e⟩)⟩ := mem_iUnion.1 hmem
  · exact (hεx (hv v hq.2) i).1 u hq.1 e
  · exact (hεx (hv v hq.2.2) i).2 (t, u) ⟨hq.1, hq.2.1⟩ e

end HandleCalculus.Cerf

end
