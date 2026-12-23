/-
Graphs with small edges.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Graph

/-!
# Graphs with small edges

The edges of a finite graph are divided into small pieces.

## Main results

* `HandleCalculus.Gompf.exists_small_balls`: a ball in dimension one is divided into small balls.
* `HandleCalculus.Gompf.IsGraph.exists_subdivision`: the edges are divided.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **An interval is divided into small intervals.** -/
theorem exists_small_balls {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r ∧ r < δ ∧
      (∀ j, ball (a j) r ⊆ ball 0 1) ∧
      (Pairwise fun i j => Disjoint (ball (a i) r) (ball (a j) r)) ∧
      (ball 0 1 \ ⋃ j, ball (a j) r).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hd : ∀ (x : EuclideanSpace ℝ (Fin 1)) (t s : ℝ), x ∈ ball (EuclideanSpace.single 0 t) s ↔
      t - s < x 0 ∧ x 0 < t + s := fun x t s => by
    rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one, PiLp.single_eq_same, Real.dist_eq,
      sq_abs, Real.sqrt_sq_eq_abs, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ ball 0 1 ↔ -1 < x 0 ∧ x 0 < 1 := fun x => by
    have h := hd x 0 1
    rwa [show EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 by simp, zero_sub, zero_add] at h
  -- the position of a point
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (x 0 + 1) * (n + 1) / 2
  let a : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) := fun j =>
    EuclideanSpace.single 0 ((2 * j + 1) / (n + 1) - 1)
  have hu : ∀ x j, x ∈ ball (a j) (1 / (n + 1)) ↔ (j : ℝ) < u x ∧ u x < j + 1 := fun x j => by
    have h1 : (2 * (j : ℝ) + 1) / (n + 1) - 1 - 1 / (n + 1) = 2 * j / (n + 1) - 1 := by ring
    have h2 : (2 * (j : ℝ) + 1) / (n + 1) - 1 + 1 / (n + 1) = 2 * (j + 1) / (n + 1) - 1 := by ring
    rw [hd, h1, h2, sub_lt_iff_lt_add, lt_sub_iff_add_lt, div_lt_iff₀ hn0, lt_div_iff₀ hn0,
      lt_div_iff₀ two_pos, div_lt_iff₀ two_pos, mul_comm 2, mul_comm 2]
  have hu0 : ∀ x, x ∈ ball 0 1 ↔ 0 < u x ∧ u x < n + 1 := fun x => by
    rw [h0, lt_div_iff₀ two_pos, div_lt_iff₀ two_pos, zero_mul, mul_pos_iff_of_pos_right hn0,
      mul_comm, mul_lt_mul_iff_right₀ hn0, neg_lt_iff_pos_add, ← lt_sub_iff_add_lt]
    norm_num
  have hj : ∀ j : Fin (n + 1), ((j : ℕ) : ℝ) + 1 ≤ n + 1 := fun j => by exact_mod_cast j.2
  refine ⟨n + 1, a, 1 / (n + 1), by positivity, hn, fun j x hx => ?_, fun i j hij =>
    disjoint_left.2 fun x hi hj => hij (Fin.ext ?_), ?_⟩
  · rw [hu] at hx
    exact (hu0 x).2 ⟨(Nat.cast_nonneg _).trans_lt hx.1, hx.2.trans_le (hj j)⟩
  · rw [hu] at hi hj
    have h1 : (i : ℝ) < j + 1 := hi.1.trans hj.2
    have h2 : (j : ℝ) < i + 1 := hj.1.trans hi.2
    norm_cast at h1 h2
    omega
  · refine (((Finset.range (n + 1)).image fun k : ℕ =>
      (EuclideanSpace.single 0 (2 * (k : ℝ) / (n + 1) - 1) :
        EuclideanSpace ℝ (Fin 1))).finite_toSet).subset fun x hx => ?_
    obtain ⟨h1, h2⟩ := (hu0 x).1 hx.1
    have h3 := Nat.floor_le h1.le
    have h4 : ⌊u x⌋₊ < n + 1 := (Nat.floor_lt h1.le).2 (by exact_mod_cast h2)
    have h5 : u x = ⌊u x⌋₊ := (h3.eq_or_lt).elim Eq.symm fun h => (hx.2 (mem_iUnion.2
      ⟨⟨_, h4⟩, (hu x _).2 ⟨h, Nat.lt_floor_add_one _⟩⟩)).elim
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⌊u x⌋₊, Finset.mem_range.2 h4, ?_⟩)
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0, PiLp.single_eq_same, ← h5]
    simp only [u]
    field_simp
    ring

open OpenPartialHomeomorph (univBall univBall_target contDiff_univBall contDiffOn_univBall_symm)

section Ball

variable {a : EuclideanSpace ℝ (Fin 1)} {r : ℝ}

/-- The standard maps of the line to a ball have values there. -/
theorem univBall_mem (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 1)) : univBall a r x ∈ ball a r := by
  rw [← univBall_target a hr]
  exact OpenPartialHomeomorph.map_source _ (by simp)

/-- The standard maps of the line to a ball have an inverse. -/
theorem univBall_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    (univBall a r).symm (univBall a r x) = x :=
  OpenPartialHomeomorph.left_inv _ (by simp)

/-- The standard maps of the line to a ball are onto. -/
theorem univBall_apply_symm (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ball a r) :
    univBall a r ((univBall a r).symm x) = x :=
  OpenPartialHomeomorph.right_inv _ ((univBall_target a hr).symm ▸ hx)

end Ball

namespace IsGraph

variable {N : ClosedFour} {ι κ : Type*} {S : Set N.carrier}
  {c : ι → EuclideanSpace ℝ (Fin 1) → N.carrier} {O : κ → Set N.carrier}

/-- **Short parts of an edge are small.** -/
theorem exists_forall_ball (h : IsGraph S c) (hO : ∀ a, IsOpen (O a)) (hcov : ⋃ a, O a = univ)
    (i : ι) : ∃ δ > 0, ∀ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ∃ a, ∀ x,
      univBall 0 1 x ∈ ball s δ → c i x ∈ O a := by
  have hOc : ∀ q, ∃ a, q ∈ O a := fun q => mem_iUnion.1 (hcov.superset (mem_univ q))
  have key : ∀ s : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ∃ ρ > 0, ∃ a, ∀ x,
      univBall 0 1 x ∈ ball (s : EuclideanSpace ℝ (Fin 1)) ρ → c i x ∈ O a := by
    rintro ⟨s, hs⟩
    by_cases hs1 : s ∈ ball 0 1
    · obtain ⟨a, ha⟩ := hOc (c i ((univBall 0 1).symm s))
      obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1
        ((contDiffOn_univBall_symm (n := 0)).continuousOn.isOpen_inter_preimage isOpen_ball
          ((hO a).preimage (h.contMDiff i).continuous)) s ⟨hs1, ha⟩
      refine ⟨ρ, hρ, a, fun x hx => ?_⟩
      have h1 := (hρO hx).2
      rwa [mem_preimage, univBall_symm_apply] at h1
    -- near an end of the edge
    obtain ⟨U, hU, hUd⟩ := h.finite.t2_separation
    choose a ha using hOc
    let W : N.carrier → Set N.carrier := fun v => U v ∩ O (a v)
    have hW : ∀ v, IsOpen (W v) := fun v => (hU v).2.inter (hO _)
    have hSW : ⋃ v ∈ S, W v ∈ 𝓝ˢ S := (isOpen_biUnion fun v _ => hW v).mem_nhdsSet.2 fun v hv =>
      mem_biUnion hv ⟨(hU v).1, ha v⟩
    obtain ⟨K, hK, hKW⟩ := mem_cocompact.1 (h.tendsto i hSW)
    obtain ⟨ρ, hρ1, hρ⟩ := exists_lt_subset_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)
      (hK.image (contDiff_univBall (n := 0) (c := 0) (r := 1)).continuous).isClosed (by
        rintro _ ⟨x, -, rfl⟩
        exact univBall_mem one_pos x)
    let D : Set (EuclideanSpace ℝ (Fin 1)) := (univBall 0 1).symm '' (ball 0 1 ∩ ball s (1 - ρ))
    have hD : ∀ x, univBall 0 1 x ∈ ball s (1 - ρ) → x ∈ D := fun x hx =>
      ⟨_, ⟨univBall_mem one_pos x, hx⟩, univBall_symm_apply x⟩
    have hDc : IsPreconnected (c i '' D) :=
      (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
        ((contDiffOn_univBall_symm (n := 0)).continuousOn.mono inter_subset_left)).image _
          (h.contMDiff i).continuous.continuousOn
    have hDW : c i '' D ⊆ ⋃ v ∈ S, W v := by
      rintro _ ⟨_, ⟨t, ⟨ht1, ht⟩, rfl⟩, rfl⟩
      refine hKW fun hc => ?_
      have h1 := hρ (mem_image_of_mem (univBall 0 1) hc)
      rw [univBall_apply_symm one_pos ht1, mem_ball_zero_iff] at h1
      have h2 := mem_ball_iff_norm.1 ht
      have h3 := norm_sub_norm_le s t
      rw [norm_sub_rev] at h3
      rw [mem_ball_zero_iff, not_lt] at hs1
      linarith
    rcases D.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · exact ⟨1 - ρ, sub_pos.2 hρ1, a (c i 0), fun x hx => (h0.subset (hD x hx)).elim⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (hDW (mem_image_of_mem _ hx₀))
    have h1 : c i '' D ⊆ W v := by
      refine hDc.subset_left_of_subset_union (hW v) (isOpen_biUnion fun w _ => hW w)
        (v := ⋃ w ∈ S \ {v}, W w) ?_ (hDW.trans fun q hq => ?_) ⟨_, mem_image_of_mem _ hx₀, hxv⟩
      · exact disjoint_iUnion₂_right.2 fun w hw => (hUd hv hw.1 (Ne.symm hw.2)).mono
          inter_subset_left inter_subset_left
      · obtain ⟨w, hw, hqw⟩ := mem_iUnion₂.1 hq
        by_cases hwv : w = v
        · exact .inl (hwv ▸ hqw)
        · exact .inr (mem_biUnion ⟨hw, hwv⟩ hqw)
    exact ⟨1 - ρ, sub_pos.2 hρ1, a v, fun x hx => (h1 (mem_image_of_mem _ (hD x hx))).2⟩
  choose ρ hρ a ha using key
  obtain ⟨δ, hδ, hδρ⟩ := lebesgue_number_lemma_of_metric
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (c := fun s : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => ball s.1 (ρ s))
    (fun s => isOpen_ball) fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self (hρ ⟨s, hs⟩)⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨t, ht⟩ := hδρ s hs
  exact ⟨a t, fun x hx => ha t x (ht hx)⟩

/-- **The edges of a finite graph are divided into small edges.** -/
theorem exists_subdivision [Finite ι] (h : IsGraph S c) (hO : ∀ a, IsOpen (O a))
    (hcov : ⋃ a, O a = univ) :
    ∃ (n : ℕ) (S' : Set N.carrier) (c' : ι × Fin n → EuclideanSpace ℝ (Fin 1) → N.carrier),
      IsGraph S' c' ∧ graph S c ⊆ graph S' c' ∧ ∀ e, ∃ a, range (c' e) ⊆ O a := by
  choose δ hδ hδO using h.exists_forall_ball hO hcov
  obtain ⟨δ₀, hδ₀δ, hδ₀⟩ : ∃ δ₀, (∀ i, δ₀ < δ i) ∧ 0 < δ₀ :=
    ((eventually_all.2 fun i => (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨n, a, r, hr, hrδ, ha, had, hF⟩ := exists_small_balls hδ₀
  set F := ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ ⋃ j, ball (a j) r with hFdef
  -- the new parameters
  let β : Fin n → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun j x =>
    (univBall 0 1).symm (univBall (a j) r x)
  have hβ : ∀ j x, univBall 0 1 (β j x) = univBall (a j) r x := fun j x =>
    univBall_apply_symm one_pos (ha j (univBall_mem hr x))
  have hβs : ∀ j, ContDiff ℝ ∞ (β j) := fun j =>
    contDiffOn_univBall_symm.comp_contDiff contDiff_univBall fun x => ha j (univBall_mem hr x)
  have hβi : ∀ j x, Injective (fderiv ℝ (β j) x) := fun j x => by
    have h1 : DifferentiableAt ℝ (fun y => (univBall (a j) r).symm (univBall 0 1 y)) (β j x) :=
      ((contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds
        (hβ j x ▸ univBall_mem hr x))).comp _ contDiff_univBall.contDiffAt).differentiableAt
          (n := ∞) (by simp)
    have h2 := h1.hasFDerivAt.comp x ((hβs j).differentiable (by simp) x).hasFDerivAt
    have h3 : (fun y => (univBall (a j) r).symm (univBall 0 1 y)) ∘ β j = id := funext fun y => by
      simp only [comp_apply, hβ, univBall_symm_apply, id]
    rw [h3] at h2
    exact LeftInverse.injective fun v => DFunLike.congr_fun (h2.unique (hasFDerivAt_id x)) v
  let c' : ι × Fin n → EuclideanSpace ℝ (Fin 1) → N.carrier := fun e => c e.1 ∘ β e.2
  let S' : Set N.carrier := S ∪ ⋃ i, c i '' ((univBall 0 1).symm '' F)
  have hS' : ∀ i x, univBall 0 1 x ∈ F → c i x ∈ S' := fun i x hx =>
    .inr (mem_iUnion.2 ⟨i, x, ⟨_, hx, univBall_symm_apply x⟩, rfl⟩)
  refine ⟨n, S', c', ⟨?_, fun e => ?_, fun e x => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact h.finite.union (finite_iUnion fun i => (hF.image _).image _)
  · exact (h.contMDiff e.1).comp (hβs e.2).contMDiff
  · rw [mfderiv_comp x ((h.contMDiff e.1).mdifferentiableAt (by simp))
      ((hβs e.2).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.injective_mfderiv _ _).comp (hβi e.2 x)
  · rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, x'⟩ he
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (@h.injective (i, β j x) (i', β j' x') he)
    have h3 : univBall (a j) r x = univBall (a j') r x' := by
      rw [← hβ, ← hβ]
      exact congrArg _ h2
    obtain rfl : j = j' := by_contra fun hj =>
      disjoint_left.1 (had hj) (univBall_mem hr x) (h3 ▸ univBall_mem hr x')
    have h4 := congrArg (univBall (a j) r).symm h3
    rw [univBall_symm_apply, univBall_symm_apply] at h4
    rw [h4]
  · rintro e x (hx | hx)
    · exact h.notMem _ _ hx
    · obtain ⟨i, _, ⟨t, ht, rfl⟩, he⟩ := mem_iUnion.1 hx
      have h1 := Prod.ext_iff.1 (@h.injective (i, (univBall 0 1).symm t) (e.1, β e.2 x) he)
      have h2 : t = univBall (a e.2) r x := by
        rw [← hβ, ← univBall_apply_symm one_pos ht.1]
        exact congrArg _ h1.2
      exact ht.2 (mem_iUnion.2 ⟨e.2, h2 ▸ univBall_mem hr x⟩)
  · intro e U hU
    obtain ⟨U', hU', hSU', hU'U⟩ := mem_nhdsSet_iff_exists.1 hU
    obtain ⟨K₀, hK₀, hK₀U⟩ := mem_cocompact.1
      (h.tendsto e.1 (hU'.mem_nhdsSet.2 (subset_union_left.trans hSU')))
    have hK : IsCompact (c e.1 ⁻¹' U'ᶜ) := hK₀.of_isClosed_subset
      (hU'.isClosed_compl.preimage (h.contMDiff e.1).continuous)
      fun x hx => by_contra fun hc => hx (hK₀U hc)
    have hL : IsCompact (univBall 0 1 '' (c e.1 ⁻¹' U'ᶜ) ∩ closedBall (a e.2) r) :=
      (hK.image (contDiff_univBall (n := 0)).continuous).inter_right isClosed_closedBall
    have hLr : univBall 0 1 '' (c e.1 ⁻¹' U'ᶜ) ∩ closedBall (a e.2) r ⊆ ball (a e.2) r := by
      rintro _ ⟨⟨x, hx, rfl⟩, hxr⟩
      by_contra hxb
      refine hx (hSU' (hS' e.1 x ⟨univBall_mem one_pos x, fun hc => ?_⟩))
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      rw [← closure_ball _ hr.ne'] at hxr
      obtain ⟨t, ht, ht'⟩ := mem_closure_iff.1 hxr _ isOpen_ball hj
      obtain rfl : j = e.2 := by_contra fun hje => disjoint_left.1 (had hje) ht ht'
      exact hxb hj
    exact mem_cocompact.2 ⟨_, hL.image_of_continuousOn
      ((contDiffOn_univBall_symm (n := 0)).continuousOn.mono hLr), fun x hx => hU'U (by_contra
        fun hc => hx ⟨univBall (a e.2) r x, ⟨⟨β e.2 x, hc, hβ _ _⟩,
          ball_subset_closedBall (univBall_mem hr x)⟩, univBall_symm_apply x⟩)⟩
  · rintro q (hq | hq)
    · exact .inl (.inl hq)
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hq
    by_cases h1 : univBall 0 1 x ∈ ⋃ j, ball (a j) r
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      refine .inr (mem_iUnion.2 ⟨(i, j), (univBall (a j) r).symm (univBall 0 1 x), ?_⟩)
      show c i ((univBall 0 1).symm (univBall (a j) r _)) = _
      rw [univBall_apply_symm hr hj, univBall_symm_apply]
    · exact .inl (hS' i x ⟨univBall_mem one_pos x, h1⟩)
  · intro e
    obtain ⟨b, hb⟩ := hδO e.1 (a e.2) (ball_subset_closedBall (ha e.2 (mem_ball_self hr)))
    refine ⟨b, range_subset_iff.2 fun x => hb _ ?_⟩
    rw [hβ]
    exact ball_subset_ball (hrδ.trans (hδ₀δ _)).le (univBall_mem hr x)

end IsGraph

end HandleCalculus.Gompf
