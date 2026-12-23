/-
The sign of the loops off a flat set of codimension two in a ball.
-/
import Canon.Lemmas.FundamentalGroup.CocycleExtension
import Canon.Lemmas.FundamentalGroup.CocycleLocalExtension
import Canon.Lemmas.FurtherNotions.SpinSurface.BoxInduction
import Canon.Lemmas.FurtherNotions.SpinSurface.FlatSign
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The sign character off a flat set in a ball

Let `C` be a closed subset of a finite-dimensional real space which is, near each of its points
in an open ball, a coordinate subspace of codimension two in a topological chart.  There is a
cocycle with values `±1` on the paths of the ball off `C` that has the value `-1` on small loops
round every point of `C`, and any two such cocycles agree on all loops.  The same is true in the
whole space.  No orientation of `C`
is needed.

## Main results

* `FurtherNotions.SpinSurface.eq_of_twistsAt`: uniqueness, in every convex open set.
* `FurtherNotions.SpinSurface.hasTwistedSign_ball`, `FurtherNotions.SpinSurface.hasTwistedSign_univ`:
  existence.
-/

open Set Topology unitInterval VanKampen

namespace FurtherNotions.SpinSurface

section Charts

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `C` is flat of codimension two at `x`: near `x` it is the locus `z = 0` in an open
subset with coordinates in `ℂ × E`. -/
def IsFlatAt (E : Type*) [NormedAddCommGroup E] (C : Set X) (x : X) : Prop :=
  ∃ ψ : ℂ × E → X, IsOpenEmbedding ψ ∧ (∀ q, ψ q ∈ C ↔ q.1 = 0) ∧ x ∈ range ψ

omit [NormedSpace ℝ E] in
/-- A set is flat at the points of its charts. -/
theorem isFlatAt_of_planeChart {C : Set X} (c : SimplyConnectedFour.PlaneChart E X C) {x : X}
    (hx : x ∈ c.source) : IsFlatAt E C x := by
  refine ⟨fun q => (c.toHomeomorph.symm q : X), c.isOpen_source.isOpenEmbedding_subtypeVal.comp
    c.toHomeomorph.symm.isOpenEmbedding, fun q => ?_, c.toHomeomorph ⟨x, hx⟩, by simp⟩
  rw [c.mem_iff, Homeomorph.apply_symm_apply]

/-- A flat set has arbitrarily small charts. -/
theorem IsFlatAt.exists_small {C : Set X} {x : X} (h : IsFlatAt E C x) (hx : x ∈ C) {N : Set X}
    (hN : N ∈ 𝓝 x) : ∃ ψ : ℂ × E → X, IsOpenEmbedding ψ ∧ (∀ q, ψ q ∈ C ↔ q.1 = 0) ∧
      x ∈ range ψ ∧ range ψ ⊆ N := by
  obtain ⟨ψ, hψ, hC, ⟨z, e⟩, rfl⟩ := h
  obtain rfl : z = 0 := (hC _).1 hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hψ.continuous.continuousAt.preimage_mem_nhds hN)
  have h1 := (OpenPartialHomeomorph.univBall (0 : ℂ) r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)
  have h2 := (OpenPartialHomeomorph.univBall e r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)
  have h0 : OpenPartialHomeomorph.univBall (0 : ℂ) r 0 = 0 :=
    OpenPartialHomeomorph.univBall_apply_zero _ _
  refine ⟨ψ ∘ Prod.map (OpenPartialHomeomorph.univBall (0 : ℂ) r)
    (OpenPartialHomeomorph.univBall e r), hψ.comp (h1.prodMap h2), fun q => ?_, ⟨0, ?_⟩, ?_⟩
  · rw [Function.comp_apply, hC]
    exact ⟨fun h => h1.injective (h.trans h0.symm), fun h => (congrArg _ h).trans h0⟩
  · exact congrArg ψ (Prod.ext h0 (OpenPartialHomeomorph.univBall_apply_zero _ _))
  · rintro _ ⟨q, rfl⟩
    refine hball ?_
    rw [← ball_prod_same]
    constructor
    · rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    · rw [← OpenPartialHomeomorph.univBall_target e hr]
      exact (OpenPartialHomeomorph.univBall e r).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

/-- The part of a chart off the flat set is path connected. -/
theorem isPathConnected_range_diff {ψ : ℂ × E → X} {C : Set X} (hψ : IsOpenEmbedding ψ)
    (hC : ∀ q, ψ q ∈ C ↔ q.1 = 0) : IsPathConnected (range ψ \ C) := by
  rw [range_diff_eq hC, show {q : ℂ × E | q.1 ≠ 0} = {0}ᶜ ×ˢ univ by ext; simp]
  exact ((isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) (0 : ℂ)).prod
      isPathConnected_univ).image hψ.continuous

end Charts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C O : Set V}

/-- **Uniqueness.**  In a convex open set, two cocycles with values `±1` on the paths off a
closed set which is flat of codimension two agree on all loops, if both have the value `-1` on
loops arbitrarily near every point of the set. -/
theorem eq_of_twistsAt (hC : IsClosed C) (hO : IsOpen O) (hOc : Convex ℝ O)
    (hflat : ∀ x ∈ O ∩ C, IsFlatAt E C x) {Φ Φ' : ∀ a b : V, Path a b → ℤˣ}
    (hΦ : IsCocycleOn (O \ C) Φ) (hΦ' : IsCocycleOn (O \ C) Φ')
    (h : ∀ x ∈ O ∩ C, TwistsAt C Φ x) (h' : ∀ x ∈ O ∩ C, TwistsAt C Φ' x) {a : V}
    (p : Path a a) (hp : ∀ t, p t ∈ O \ C) : Φ _ _ p = Φ' _ _ p := by
  have hball : ∀ x ∈ O \ C, ∀ N ∈ 𝓝 x, ∃ r > 0, Metric.ball x r ⊆ N ∩ (O \ C) := fun x hx N hN =>
    Metric.mem_nhds_iff.1 (Filter.inter_mem hN ((hO.sdiff hC).mem_nhds hx))
  have hΘ := hΦ.mul hΦ'
  obtain ⟨Ψ, hΨ, hΨΘ⟩ := hΘ.exists_extension_of_local (O := O) sdiff_subset
    (fun x hx => by
      by_cases hxC : x ∈ C
      · obtain ⟨ψ, hψ, hψC, hxψ, hψO⟩ := (hflat x ⟨hx, hxC⟩).exists_small hxC (hO.mem_nhds hx)
        refine ⟨_, hψ.isOpen_range.mem_nhds hxψ, fun p hp => ?_⟩
        have hsub : range ψ \ C ⊆ O \ C := sdiff_subset_sdiff_left hψO
        rw [eq_of_twistsAt_chart hψ hψC (hΦ.mono hsub) (hΦ'.mono hsub) hxψ hxψ
          (h x ⟨hx, hxC⟩) (h' x ⟨hx, hxC⟩) p fun t => ⟨(hp t).1, (hp t).2.2⟩]
        exact Int.units_mul_self _
      · obtain ⟨r, hr, hb⟩ := hball x ⟨hx, hxC⟩ univ Filter.univ_mem
        exact ⟨_, Metric.ball_mem_nhds x hr, fun p hp => hΘ.eq_one_of_convex (convex_ball x r)
          (fun y hy => (hb hy).2) p fun t => (hp t).1⟩)
    (fun x hx N hN => by
      by_cases hxC : x ∈ C
      · obtain ⟨ψ, hψ, hψC, hxψ, hψO⟩ := (hflat x ⟨hx, hxC⟩).exists_small hxC
          (Filter.inter_mem hN (hO.mem_nhds hx))
        refine ⟨_, hψ.isOpen_range.mem_nhds hxψ, fun y hy => (hψO hy).1, ?_⟩
        rw [show range ψ ∩ (O \ C) = range ψ \ C from Subset.antisymm
          (fun y hy => ⟨hy.1, hy.2.2⟩) fun y hy => ⟨hy.1, (hψO hy.1).2, hy.2⟩]
        exact isPathConnected_range_diff hψ hψC
      · obtain ⟨r, hr, hb⟩ := hball x ⟨hx, hxC⟩ N hN
        refine ⟨_, Metric.ball_mem_nhds x hr, fun y hy => (hb hy).1, ?_⟩
        rw [inter_eq_left.2 fun y hy => (hb hy).2]
        exact (convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩)
  have h1 := (hΨΘ p hp).symm.trans (hΨ.eq_one_of_convex hOc subset_rfl p fun t => (hp t).1)
  exact mul_eq_one_iff_eq_inv.1 h1 |>.trans (Int.units_inv_eq_self _)

/-- There is a cocycle with values `±1` on the paths inside `O` off `C` that has the value `-1`
on loops arbitrarily near every point of `C` in `O`. -/
def HasTwistedSign {X : Type*} [TopologicalSpace X] (C O : Set X) : Prop :=
  ∃ Φ : ∀ a b : X, Path a b → ℤˣ, IsCocycleOn (O \ C) Φ ∧ ∀ x ∈ O ∩ C, TwistsAt C Φ x

/-- Restriction to a smaller set. -/
theorem HasTwistedSign.mono {X : Type*} [TopologicalSpace X] {C O O' : Set X}
    (h : HasTwistedSign C O) (hO : O' ⊆ O) : HasTwistedSign C O' := by
  obtain ⟨Φ, hΦ, ht⟩ := h
  exact ⟨Φ, hΦ.mono (sdiff_subset_sdiff_left hO), fun x hx => ht x ⟨hO hx.1, hx.2⟩⟩

/-- Off the set there is nothing to do. -/
theorem HasTwistedSign.of_disjoint {X : Type*} [TopologicalSpace X] {C O : Set X}
    (h : Disjoint O C) : HasTwistedSign C O :=
  ⟨fun _ _ _ => 1, ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ _ _ _ => rfl⟩,
    fun _ hx => (disjoint_left.1 h hx.1 hx.2).elim⟩

/-- **Gluing.**  Twisted cocycles on two open sets with convex intersection glue. -/
theorem HasTwistedSign.union (hC : IsClosed C) {U W : Set V} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : Convex ℝ (U ∩ W)) (hflat : ∀ x ∈ U ∩ W ∩ C, IsFlatAt E C x) (h : HasTwistedSign C U)
    (h' : HasTwistedSign C W) : HasTwistedSign C (U ∪ W) := by
  obtain ⟨Φ, hΦ, ht⟩ := h
  obtain ⟨Φ', hΦ', ht'⟩ := h'
  have hΦi := hΦ.mono (sdiff_subset_sdiff_left inter_subset_left : (U ∩ W) \ C ⊆ U \ C)
  have hΦi' := hΦ'.mono (sdiff_subset_sdiff_left inter_subset_right : (U ∩ W) \ C ⊆ W \ C)
  obtain ⟨u, hu⟩ := (hΦi.mul hΦi').exists_potential_of_loops fun p hp => by
    rw [eq_of_twistsAt hC (hU.inter hW) hUW hflat hΦi hΦi' (fun x hx => ht x ⟨hx.1.1, hx.2⟩)
      (fun x hx => ht' x ⟨hx.1.2, hx.2⟩) p hp]
    exact Int.units_mul_self _
  obtain ⟨Ψ, hΨ, hΨU, hΨW⟩ := exists_isCocycleOn_union_of_eq (hU.sdiff hC) (hW.sdiff hC) hΦ
    (hΦ'.gauge u) fun {a b} p hp hp' => by
      have h1 := hu p fun t => ⟨⟨(hp t).1, (hp' t).1⟩, (hp t).2⟩
      rw [mul_right_comm, ← h1, mul_assoc, Int.units_mul_self, mul_one]
  rw [← union_sdiff_distrib] at hΨ
  refine ⟨Ψ, hΨ, ?_⟩
  rintro x ⟨hx | hx, hxC⟩
  · exact (ht x ⟨hx, hxC⟩).congr (hU.mem_nhds hx) fun p hp => hΨU p hp
  · refine (ht' x ⟨hx, hxC⟩).congr (hW.mem_nhds hx) fun p hp => (hΨW p hp).trans ?_
    rw [mul_right_comm, inv_mul_cancel, one_mul]

/-- **The union of an increasing sequence.**  Twisted cocycles on an increasing sequence of convex
open sets give one on the union. -/
theorem HasTwistedSign.iUnion (hC : IsClosed C) {K : ℕ → Set V} (hK : ∀ n, IsOpen (K n))
    (hKc : ∀ n, Convex ℝ (K n)) (hmono : Monotone K) (hflat : ∀ n, ∀ x ∈ K n ∩ C, IsFlatAt E C x)
    (h : ∀ n, HasTwistedSign C (K n)) : HasTwistedSign C (⋃ n, K n) := by
  classical
  choose Φ hΦ ht using h
  have hsub : ∀ {m n}, m ≤ n → K m \ C ⊆ K n \ C := fun h => sdiff_subset_sdiff_left (hmono h)
  -- successive cocycles differ by a gauge transformation
  have hstep : ∀ n, ∃ u : V → ℤˣ, ∀ {a b : V} (p : Path a b), (∀ t, p t ∈ K n \ C) →
      Φ n _ _ p * Φ (n + 1) _ _ p = (u a)⁻¹ * u b := fun n =>
    ((hΦ n).mul ((hΦ (n + 1)).mono (hsub n.le_succ))).exists_potential_of_loops fun p hp => by
      rw [eq_of_twistsAt hC (hK n) (hKc n) (hflat n) (hΦ n) ((hΦ (n + 1)).mono (hsub n.le_succ))
        (ht n) (fun x hx => ht (n + 1) x ⟨hmono n.le_succ hx.1, hx.2⟩) p hp]
      exact Int.units_mul_self _
  choose u hu using hstep
  let w : ℕ → V → ℤˣ := fun n x => ∏ i ∈ Finset.range n, u i x
  let Φ' : ℕ → ∀ a b : V, Path a b → ℤˣ := fun n a b p => (w n a)⁻¹ * Φ n a b p * w n b
  have hsucc : ∀ n {a b : V} (p : Path a b), (∀ t, p t ∈ K n \ C) →
      Φ' (n + 1) _ _ p = Φ' n _ _ p := by
    intro n a b p hp
    have h1 := hu n p hp
    have h2 : Φ (n + 1) _ _ p = Φ n _ _ p * ((u n a)⁻¹ * u n b) := by
      rw [← h1, ← mul_assoc, Int.units_mul_self, one_mul]
    simp only [Φ', w, Finset.prod_range_succ, h2, Int.units_inv_eq_self]
    have h3 := Int.units_mul_self (u n a)
    have h4 := Int.units_mul_self (u n b)
    calc _ = (∏ i ∈ Finset.range n, u i a) * Φ n a b p * (∏ i ∈ Finset.range n, u i b) *
          (u n a * u n a) * (u n b * u n b) := by ac_rfl
      _ = _ := by rw [h3, h4, mul_one, mul_one]
  have hle : ∀ {m n}, m ≤ n → ∀ {a b : V} (p : Path a b), (∀ t, p t ∈ K m \ C) →
      Φ' n _ _ p = Φ' m _ _ p := by
    intro m n hmn a b p hp
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hsucc n p fun t => hsub hmn (hp t)).trans ih
  let Θ : ∀ a b : V, Path a b → ℤˣ := fun _ _ p =>
    if h : ∃ n, ∀ t, p t ∈ K n then Φ' (Nat.find h) _ _ p else 1
  have hΘ : ∀ n {a b : V} (p : Path a b), (∀ t, p t ∈ K n \ C) → Θ _ _ p = Φ' n _ _ p := by
    intro n a b p hp
    have h : ∃ n, ∀ t, p t ∈ K n := ⟨n, fun t => (hp t).1⟩
    exact (dif_pos h).trans (hle (Nat.find_min' h fun t => (hp t).1) p
      fun t => ⟨Nat.find_spec h t, (hp t).2⟩).symm
  -- a compact set lies in a member of the sequence
  have hcpt : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] (f : Z → V), Continuous f →
      (∀ z, f z ∈ (⋃ n, K n) \ C) → ∃ n, ∀ z, f z ∈ K n \ C := by
    intro Z _ _ f hf hfK
    obtain ⟨n, hn⟩ := (isCompact_range hf).elim_directed_cover K hK
      (range_subset_iff.2 fun z => (hfK z).1) hmono.directed_le
    exact ⟨n, fun z => ⟨hn ⟨z, rfl⟩, (hfK z).2⟩⟩
  refine ⟨Θ, ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := hcpt p p.continuous hp
    obtain ⟨n, hn⟩ := hcpt q q.continuous hq
    have hm' := fun t => hsub (le_max_left m n) (hm t)
    have hn' := fun t => hsub (le_max_right m n) (hn t)
    rw [hΘ _ p hm', hΘ _ q hn', hΘ _ _ (Path.trans_mem hm' hn')]
    exact ((hΦ _).gauge _).1 p q hm' hn'
  · obtain ⟨F⟩ := hpq
    obtain ⟨n, hn⟩ := hcpt (fun z => (F z : V)) (continuous_subtype_val.comp F.continuous)
      fun z => (F z).2
    have hp' : ∀ t, p t ∈ K n \ C := fun t => by simpa using hn (0, t)
    have hq' : ∀ t, q t ∈ K n \ C := fun t => by simpa using hn (1, t)
    rw [hΘ _ p hp', hΘ _ q hq']
    refine ((hΦ _).gauge _).2 p q hp' hq' ⟨{
      toFun := fun z => ⟨F z, hn z⟩
      continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t h => Subtype.ext
        (show (F (s, t) : V) = p t from congrArg Subtype.val (F.prop' s t h)) }⟩
  · rintro x ⟨hx, hxC⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine (ht n x ⟨hn, hxC⟩).congr ((hK n).mem_nhds hn) fun {a} p hp => (hΘ n p hp).trans ?_
    exact (mul_right_comm _ _ _).trans (by rw [inv_mul_cancel, one_mul])

/-- **Existence.**  Off a closed set that is flat of codimension two in an open ball there is a
cocycle with values `±1` on the paths of the ball which has the value `-1` on loops arbitrarily
near every point of the set. -/
theorem hasTwistedSign_ball [FiniteDimensional ℝ V] (hC : IsClosed C) (c : V) (R : ℝ)
    (hflat : ∀ x ∈ Metric.ball c R ∩ C, IsFlatAt E C x) :
    HasTwistedSign C (Metric.ball c R) := by
  have hsmall : ∀ r < R, HasTwistedSign C (Metric.ball c r) := by
    intro r hr
    have key := of_isBounded_of_nhds (P := fun U => HasTwistedSign C (U ∩ Metric.ball c r))
      (fun hUW h => h.mono (inter_subset_inter_left _ hUW))
      (fun {U W} hU hW hUc hWc h h' => by
        rw [union_inter_distrib_right]
        refine HasTwistedSign.union (E := E) hC (hU.inter Metric.isOpen_ball)
          (hW.inter Metric.isOpen_ball) ((hUc.inter (convex_ball c r)).inter
            (hWc.inter (convex_ball c r))) (fun x hx => hflat x ⟨?_, hx.2⟩) h h'
        exact Metric.ball_subset_ball hr.le hx.1.1.2)
      (fun x => by
        by_cases hx : x ∈ Metric.ball c R
        · by_cases hxC : x ∈ C
          · obtain ⟨ψ, hψ, hψC, hxψ⟩ := hflat x ⟨hx, hxC⟩
            obtain ⟨Φ, hΦ, -, ht⟩ := exists_twisted_chart hψ hψC
            exact ⟨_, hψ.isOpen_range.mem_nhds hxψ,
              HasTwistedSign.mono ⟨Φ, hΦ, ht⟩ inter_subset_left⟩
          · exact ⟨_, hC.isOpen_compl.mem_nhds hxC, HasTwistedSign.of_disjoint
              (disjoint_compl_left.mono_left inter_subset_left)⟩
        · refine ⟨_, Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hx
            (Metric.closedBall_subset_ball hr h), HasTwistedSign.of_disjoint ?_⟩
          rw [(disjoint_compl_left.mono_right Metric.ball_subset_closedBall).inter_eq]
          exact empty_disjoint _)
      (Metric.isBounded_ball (x := c) (r := r))
    rwa [inter_self] at key
  have hlt : ∀ n : ℕ, R - 1 / ((n : ℝ) + 1) < R := fun n => sub_lt_self _ (by positivity)
  have hU : ⋃ n : ℕ, Metric.ball c (R - 1 / ((n : ℝ) + 1)) = Metric.ball c R := by
    refine Subset.antisymm (iUnion_subset fun n => Metric.ball_subset_ball (hlt n).le)
      fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 hx))
    exact mem_iUnion.2 ⟨n, Metric.mem_ball.2 (by linarith)⟩
  rw [← hU]
  refine HasTwistedSign.iUnion (E := E) hC (fun n => Metric.isOpen_ball) (fun n => convex_ball _ _)
    (fun m n hmn => Metric.ball_subset_ball (sub_le_sub_left ?_ R))
    (fun n x hx => hflat x ⟨Metric.ball_subset_ball (hlt n).le hx.1, hx.2⟩)
    fun n => hsmall _ (hlt n)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

/-- **Existence in the whole space.**  Off a closed set that is flat of codimension two in a
finite-dimensional space there is a cocycle with values `±1` which has the value `-1` on loops
arbitrarily near every point of the set. -/
theorem hasTwistedSign_univ [FiniteDimensional ℝ V] (hC : IsClosed C)
    (hflat : ∀ x ∈ C, IsFlatAt E C x) : HasTwistedSign C univ := by
  rw [← Metric.iUnion_ball_nat (0 : V)]
  exact HasTwistedSign.iUnion (E := E) hC (fun n => Metric.isOpen_ball) (fun n => convex_ball _ _)
    (fun m n hmn => Metric.ball_subset_ball (by exact_mod_cast hmn)) (fun n x hx => hflat x hx.2)
    fun n => hasTwistedSign_ball hC 0 n fun x hx => hflat x hx.2

end FurtherNotions.SpinSurface
