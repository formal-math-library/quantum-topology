/-
The tree of the pieces into which disjoint separating collared sets cut a space.
-/
import Canon.Lemmas.Topology.CollarSides

/-!
# The tree of separating collared sets

Let finitely many compact connected sets with disjoint collars lie in a connected Hausdorff space
whose circle valued functions have logarithms.  Then each of them cuts the space into two sides.  A
piece, a component of the complement of all of them, has a collared end at each set next to it, and
behind the end the closed far side of this set; the far sides are disjoint and fill the complement
of the piece.  So the pieces make a tree, and what passes from the other far sides of a piece to
each closed near side holds for all closed sides.

## Main definition and results

* `GraphManifold.HasEnds P c W`: the piece `P` has the collared ends `c` with the far sides `W`.
* `GraphManifold.exists_isHeight`: a collared set as the zero set of a function.
* `GraphManifold.exists_hasEnds`: the piece of a point.
* `GraphManifold.side_induction`: the induction over the tree.
-/

open Set Function Topology

noncomputable section

namespace FurtherProofs.GraphManifold

open CollarSides

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]

/-- The open set `P` has the collared ends `c j`, and its complement consists of disjoint closed
connected sets `W j`, one behind each end. -/
structure HasEnds {J : Type*} (P : Set X) (c : J → K × ℝ → X) (W : J → Set X) : Prop where
  isOpenEmbedding (j : J) : IsOpenEmbedding (c j)
  isClosed (j : J) : IsClosed (W j)
  isPreconnected (j : J) : IsPreconnected (W j)
  pairwise_disjoint : Pairwise (Disjoint on W)
  mem_iff (j : J) (p : K × ℝ) : c j p ∈ W j ↔ 0 ≤ p.2
  mem_or (j : J) (p : K × ℝ) : c j p ∈ P ∨ c j p ∈ W j
  interior_eq (j : J) : interior (W j) = W j \ range fun k => c j (k, 0)
  compl_eq : Pᶜ = ⋃ j, W j

/-- The collared set is the frontier of the far side. -/
theorem HasEnds.frontier_eq {J : Type*} {P : Set X} {c : J → K × ℝ → X} {W : J → Set X}
    (h : HasEnds P c W) (j : J) : frontier (W j) = range fun k => c j (k, 0) := by
  rw [(h.isClosed j).frontier_eq, h.interior_eq, sdiff_sdiff_cancel_left]
  rintro _ ⟨k, rfl⟩
  exact (h.mem_iff j _).2 le_rfl

/-- The collared set is the frontier of the open far side, too. -/
theorem HasEnds.frontier_interior {J : Type*} {P : Set X} {c : J → K × ℝ → X} {W : J → Set X}
    (h : HasEnds P c W) (j : J) : frontier (interior (W j)) = range fun k => c j (k, 0) := by
  refine (frontier_interior_subset.trans (h.frontier_eq j).subset).antisymm ?_
  rintro _ ⟨k, rfl⟩
  have h1 : Filter.Tendsto (fun s : ℝ => c j (k, s)) (𝓝[>] 0) (𝓝 (c j (k, 0))) :=
    (((h.isOpenEmbedding j).continuous.comp (.prodMk_right k)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine ⟨mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_), ?_⟩
  · rw [h.interior_eq]
    exact ⟨(h.mem_iff j _).2 hs.le, fun ⟨k', hk'⟩ =>
      hs.ne (congrArg Prod.snd ((h.isOpenEmbedding j).injective hk'))⟩
  · rw [interior_interior, h.interior_eq]
    exact fun h => h.2 ⟨k, rfl⟩

variable [T2Space X] [CompactSpace K] [ConnectedSpace K]

/-- The function `g` has the level `0` exactly at the middle of the collar `c` and has there the
sign of the height. -/
structure IsHeight (c : K × ℝ → X) (g : C(X, ℝ)) : Prop where
  exists_eq (x : X) : g x = 0 → ∃ k, c (k, 0) = x
  apply_zero (k : K) : g (c (k, 0)) = 0
  sign (k : K) (s : ℝ) : (0 < s → 0 < g (c (k, s))) ∧ (s < 0 → g (c (k, s)) < 0)

/-- **The height.**  If circle valued functions have logarithms, then each collared set is the zero
set of a function that has the sign of the height in the collar: the logarithm of the function that
winds once across the collar. -/
theorem exists_isHeight (hlog : ∀ Θ : C(X, Circle), ∃ f : C(X, ℝ), ∀ x, Circle.exp (f x) = Θ x)
    {c : K × ℝ → X} (hc : IsOpenEmbedding c) : ∃ g, IsHeight c g := by
  classical
  let χ : ℝ → ℝ := fun s => max (-1) (min 1 s)
  have hχ : Continuous χ := by fun_prop
  have hχ0 : ∀ s, (0 < s → 0 < χ s) ∧ (s < 0 → χ s < 0) := fun s =>
    ⟨fun h => lt_max_of_lt_right (lt_min one_pos h), fun h =>
      max_lt (by norm_num) (min_lt_of_right_lt h)⟩
  let θ : X → Circle := extend c (fun p => Circle.exp (Real.pi * χ p.2)) fun _ => Circle.exp Real.pi
  have hon : ∀ p, θ (c p) = Circle.exp (Real.pi * χ p.2) := hc.injective.extend_apply _ _
  have hoff : EqOn θ (fun _ => Circle.exp Real.pi) (c '' (univ ×ˢ Icc (-1) 1))ᶜ := fun x hx => by
    by_cases h : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hon]
      by_cases h1 : p.2 < -1
      · rw [show χ p.2 = -1 from max_eq_left ((min_le_right _ _).trans h1.le), mul_neg_one]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · have h2 : 1 ≤ p.2 := le_of_not_gt fun h2 => hx ⟨p, ⟨trivial, not_lt.1 h1, h2.le⟩, rfl⟩
        rw [show χ p.2 = 1 by simp [χ, h2], mul_one]
    · exact extend_apply' _ _ x h
  have hθ : Continuous θ := continuous_iff_continuousAt.2 fun x => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      refine hc.continuousAt_iff.1 (Continuous.continuousAt ?_)
      rw [show θ ∘ c = fun p => Circle.exp (Real.pi * χ p.2) from funext hon]
      fun_prop
    · exact continuousAt_const.congr_of_eventuallyEq (hoff.eventuallyEq_of_mem
        (((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed.isOpen_compl.mem_nhds
          fun hx => h (image_subset_range _ _ hx)))
  obtain ⟨f, hf⟩ := hlog ⟨θ, hθ⟩
  have hf : ∀ x, Circle.exp (f x) = θ x := hf
  -- the logarithm is the height up to a constant
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  set a := f (c (k₀, 0))
  have ha : Circle.exp a = 1 := by simp [a, hf, hon, χ]
  have hval : ∀ p, f (c p) - a = Real.pi * χ p.2 := fun p => by
    have hb : Continuous fun p => f (c p) - Real.pi * χ p.2 :=
      (f.continuous.comp hc.continuous).sub (by fun_prop)
    have h := Circle.isCoveringMap_exp.const_of_comp hb (fun q r => by
      simp [Circle.exp_sub, hf, hon]) p (k₀, 0)
    have h0 : χ 0 = 0 := by simp [χ]
    simp only [h0, mul_zero, sub_zero] at h
    linarith
  refine ⟨⟨fun x => f x - a, by fun_prop⟩, fun x (hx : f x - a = 0) => ?_, fun k => ?_,
    fun k s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases h : x ∈ range c
    · obtain ⟨⟨k, s⟩, rfl⟩ := h
      refine ⟨k, ?_⟩
      rw [hval, mul_eq_zero, or_iff_right Real.pi_ne_zero] at hx
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact absurd hx ((hχ0 s).2 h).ne
      · rfl
      · exact absurd hx ((hχ0 s).1 h).ne'
    · have h1 := hoff fun h' => h (image_subset_range _ _ h')
      rw [← hf, sub_eq_zero.1 hx, ha] at h1
      have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
      norm_num at h2
  · exact (hval (k, 0)).trans (by simp [χ])
  · exact (mul_pos Real.pi_pos ((hχ0 s).1 hs)).trans_eq (hval (k, s)).symm
  · exact (hval (k, s)).trans_lt (mul_neg_of_pos_of_neg Real.pi_pos ((hχ0 s).2 hs))

omit [T2Space X] [CompactSpace K] [ConnectedSpace K] in
/-- The collared set is the frontier of its two closed sides. -/
theorem IsHeight.frontier_eq {c : K × ℝ → X} {g : C(X, ℝ)} (h : IsHeight c g) (hc : Continuous c)
    {ε : ℝ} (hε : ε ≠ 0) : frontier {x | 0 ≤ ε * g x} = range fun k => c (k, 0) := by
  refine Subset.antisymm (fun x hx => h.exists_eq x ?_) ?_
  · exact (mul_eq_zero.1
      (frontier_le_subset_eq continuous_const (by fun_prop) hx).symm).resolve_left hε
  · rintro _ ⟨k, rfl⟩
    refine ⟨subset_closure (by simp [h.apply_zero]), ?_⟩
    rw [← mem_compl_iff, ← closure_compl]
    have h1 : Filter.Tendsto (fun s : ℝ => c (k, -ε * s)) (𝓝[>] 0) (𝓝 (c (k, 0))) := by
      have h2 : Continuous fun s : ℝ => c (k, -ε * s) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
    refine not_le.2 (?_ : ε * g (c (k, -ε * s)) < 0)
    rcases hε.lt_or_gt with h0 | h0
    · exact mul_neg_of_neg_of_pos h0 ((h.sign k _).1 (mul_pos (neg_pos.2 h0) hs))
    · exact mul_neg_of_pos_of_neg h0 ((h.sign k _).2 (by nlinarith))

variable [ConnectedSpace X] {ι : Type*} [Finite ι] {d : ι → K × ℝ → X}

omit [T2Space X] [CompactSpace K] in
/-- **The piece of a point.**  The component of a point off the sets has collared ends, and behind
each end the closed far side of the set there.  If the point lies in a collar, this collar belongs
to one of the ends. -/
theorem exists_hasEnds (hd : ∀ i, IsOpenEmbedding (d i))
    (hdd : Pairwise (Disjoint on fun i => range (d i))) {g : ι → C(X, ℝ)}
    (hg : ∀ i, IsHeight (d i) (g i)) {x₀ : X} (hx₀ : x₀ ∉ ⋃ i, range fun k => d i (k, 0)) :
    ∃ (J : Set ι) (σ : ι → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ i, σ i * g i x₀ < 0) ∧
      (∀ i, x₀ ∈ range (d i) → i ∈ J) ∧
      HasEnds (connectedComponentIn (⋃ i, range fun k => d i (k, 0))ᶜ x₀)
        (fun (j : J) p => d j (p.1, σ j * p.2)) fun j => {x | 0 ≤ σ j * g j x} := by
  classical
  have hne : ∀ i, g i x₀ ≠ 0 := fun i h => hx₀ (mem_iUnion.2 ⟨i, (hg i).exists_eq _ h⟩)
  let σ : ι → ℝ := fun i => if g i x₀ < 0 then 1 else -1
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    by_cases h : g i x₀ < 0 <;> simp [σ, h]
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hσx : ∀ i, σ i * g i x₀ < 0 := fun i => by
    by_cases h : g i x₀ < 0
    · simp [σ, h]
    · simpa [σ, h] using lt_of_le_of_ne (not_lt.1 h) (hne i).symm
  let c : ι → K × ℝ → X := fun i p => d i (p.1, σ i * p.2)
  let A : ι → Set X := fun i => {x | σ i * g i x < 0}
  let Ω : ι → Set X := fun i => {x | 0 < σ i * g i x}
  have hc0 : ∀ i k, c i (k, 0) = d i (k, 0) := fun i k => by simp [c]
  have hc : ∀ i, IsOpenEmbedding (c i) := fun i =>
    (hd i).comp ((Homeomorph.refl K).prodCongr (Homeomorph.mulLeft₀ _ (hσ0 i))).isOpenEmbedding
  have hcr : ∀ i, range (c i) = range (d i) := fun i => Subset.antisymm
    (range_subset_iff.2 fun p => mem_range_self _) (range_subset_iff.2 fun p =>
      ⟨(p.1, σ i * p.2), by simp [c, ← mul_assoc, hσσ]⟩)
  have hcd : Pairwise (Disjoint on fun i => range (c i)) := fun i j hij => by
    simpa only [Function.onFun, hcr] using hdd hij
  have hA : ∀ i, IsOpen (A i) := fun i => isOpen_lt (by fun_prop) continuous_const
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => isOpen_lt continuous_const (by fun_prop)
  have hdis : ∀ i, Disjoint (A i) (Ω i) := fun i => disjoint_left.2 fun x h h' =>
    lt_asymm (show σ i * g i x < 0 from h) h'
  have hzero : ∀ i x, σ i * g i x = 0 → ∃ k, c i (k, 0) = x := fun i x h => by
    simpa only [hc0] using (hg i).exists_eq x ((mul_eq_zero.1 h).resolve_left (hσ0 i))
  have hzero' : ∀ i k, σ i * g i (c i (k, 0)) = 0 := fun i k => by
    rw [hc0, (hg i).apply_zero, mul_zero]
  have hun : ∀ i, A i ∪ Ω i = (range fun k => c i (k, 0))ᶜ := fun i => by
    ext x
    refine ⟨?_, fun h => lt_or_gt_of_ne fun he => h (hzero i x he)⟩
    rintro h ⟨k, rfl⟩
    rcases h with h | h
    · exact (hzero' i k).not_lt h
    · exact (hzero' i k).symm.not_lt h
  have hside : ∀ i k s, (0 < s → c i (k, s) ∈ Ω i) ∧ (s < 0 → c i (k, s) ∈ A i) := by
    intro i k s
    have h := (hg i).sign k (σ i * s)
    show (0 < s → 0 < σ i * g i (d i (k, σ i * s))) ∧ (s < 0 → σ i * g i (d i (k, σ i * s)) < 0)
    rcases hσ i with h1 | h1 <;> rw [h1] at h ⊢
    · simpa using h
    · constructor
      · intro hs
        have := h.2 (by linarith)
        linarith
      · intro hs
        have := h.1 (by linarith)
        linarith
  have hΩc : ∀ i, IsPreconnected (Ω i) := fun i => by
    let G : C(X, ℝ) := ⟨fun x => σ i * g i x, by fun_prop⟩
    exact isPreconnected_side (hc i) (g := G) (fun x h => hzero i x h) (fun k => hzero' i k)
      (ε := 1) (fun k s hs => (hside i k s).1 (by simpa using hs))
      (fun k s hs => (hside i k s).2 (by simpa using hs)) one_ne_zero
  have hAc : ∀ i, IsPreconnected (A i) := fun i => by
    let G : C(X, ℝ) := ⟨fun x => -(σ i * g i x), by fun_prop⟩
    convert isPreconnected_side (hc i) (g := G) (fun x h => hzero i x (neg_eq_zero.1 h))
      (fun k => neg_eq_zero.2 (hzero' i k)) (ε := -1)
      (fun k s hs => neg_pos.2 ((hside i k s).2 (by linarith)))
      (fun k s hs => neg_neg_iff_pos.2 ((hside i k s).1 (by linarith))) (by norm_num) using 1
    ext x
    show σ i * g i x < 0 ↔ 0 < -(σ i * g i x)
    exact neg_pos.symm
  have hxA : ∀ i, x₀ ∈ A i := hσx
  have hmid : ∀ i, (range fun k => c i (k, 0)) = range fun k => d i (k, 0) := fun i =>
    congrArg range (funext (hc0 i))
  -- a collar lies on one side of another set
  have hcol : ∀ {i j}, i ≠ j → range (c i) ⊆ A j ∨ range (c i) ⊆ Ω j := fun {i j} hij =>
    subset_or_subset hA hΩ hdis hun (isPreconnected_range (hc i).continuous) fun k hk =>
      disjoint_left.1 (hcd hij) hk (mem_range_self _)
  have hnest : ∀ {i j}, i ≠ j → ∀ {x}, x ∈ Ω i → x ∈ Ω j → Ω i ⊆ Ω j ∨ Ω j ⊆ Ω i :=
    fun {i j} hij {x} hi hj => subset_or_superset hc hcd hA hΩ hdis hun hside hAc hΩc hxA hij hi hj
  -- if the far side of `i` lies in that of `j`, so does the collar
  have hsub : ∀ {i j}, i ≠ j → Ω i ⊆ Ω j → range (c i) ⊆ Ω j := fun {i j} hij h =>
    (hcol hij).resolve_left fun h' => by
      obtain ⟨k⟩ := (inferInstance : Nonempty K)
      exact disjoint_left.1 (hdis j) (h' (mem_range_self (k, 1))) (h ((hside i k 1).1 one_pos))
  let J : Set ι := {i | ∀ j, j ≠ i → ¬ Ω i ⊆ Ω j}
  let W : ι → Set X := fun i => {x | 0 ≤ σ i * g i x}
  have hΩW : ∀ i, Ω i ⊆ W i := fun i x h => le_of_lt (show 0 < σ i * g i x from h)
  have hW : ∀ i x, x ∈ W i ↔ x ∈ Ω i ∨ ∃ k, c i (k, 0) = x := fun i x => by
    constructor
    · exact fun h => (lt_or_eq_of_le (show 0 ≤ σ i * g i x from h)).imp id fun h =>
        hzero i x h.symm
    · rintro (h | ⟨k, rfl⟩)
      · exact hΩW i h
      · exact (hzero' i k).ge
  have hWA : ∀ i x, x ∈ W i ↔ x ∉ A i := fun i x => by
    show 0 ≤ σ i * g i x ↔ ¬ σ i * g i x < 0
    exact not_lt.symm
  have hmem : ∀ i p, c i p ∈ W i ↔ 0 ≤ p.2 := fun i p => by
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact iff_of_false (fun hw => (hWA i _).1 hw ((hside i p.1 p.2).2 h)) h.not_ge
    · refine iff_of_true ?_ h.ge
      rw [show p = (p.1, 0) from Prod.ext rfl h]
      exact (hzero' i p.1).ge
    · exact iff_of_true (hΩW i ((hside i p.1 p.2).1 h)) h.le
  -- a larger far side has a larger closed far side
  have hWsub : ∀ {i j}, i ≠ j → Ω i ⊆ Ω j → W i ⊆ Ω j := fun {i j} hij h x hx => by
    rcases (hW i x).1 hx with hx | ⟨k, rfl⟩
    · exact h hx
    · exact hsub hij h (mem_range_self _)
  -- every far side lies in a maximal one
  have hmax : ∀ i, ∃ j ∈ J, W i ⊆ W j := fun i => by
    obtain ⟨j, ⟨hij, hj⟩⟩ := (Set.toFinite {j | W i ⊆ W j}).exists_maximalFor W _ ⟨i, Subset.rfl⟩
    refine ⟨j, fun k hkj hjk => ?_, hij⟩
    have h1 : W j ⊆ Ω k := hWsub hkj.symm hjk
    have h2 : W k ⊆ W j := hj (hij.trans (h1.trans (hΩW k))) (h1.trans (hΩW k))
    obtain ⟨q⟩ := (inferInstance : Nonempty K)
    have h3 : c k (q, 0) ∈ Ω k := h1 (h2 ((hW k _).2 (.inr ⟨q, rfl⟩)))
    exact (hzero' k q).symm.not_lt h3
  have hdisW : ∀ {i j}, i ∈ J → j ∈ J → i ≠ j → Disjoint (W i) (W j) := by
    intro i j hi hj hij
    have hΩΩ : ∀ x, x ∈ Ω i → x ∉ Ω j := fun x hxi hxj =>
      (hnest hij hxi hxj).elim (hi j hij.symm) (hj i hij)
    refine disjoint_left.2 fun x hxi hxj => ?_
    rcases (hW i x).1 hxi with hxi | ⟨k, rfl⟩
    · rcases (hW j x).1 hxj with hxj | ⟨k, rfl⟩
      · exact hΩΩ x hxi hxj
      · rcases hcol hij.symm with h | h
        · exact disjoint_left.1 (hdis i) (h (mem_range_self _)) hxi
        · exact hΩΩ _ (h (mem_range_self (k, 1))) ((hside j k 1).1 one_pos)
    · rcases (hW j _).1 hxj with hxj | ⟨k', hk'⟩
      · rcases hcol hij with h | h
        · exact disjoint_left.1 (hdis j) (h (mem_range_self _)) hxj
        · exact hΩΩ _ ((hside i k 1).1 one_pos) (h (mem_range_self (k, 1)))
      · exact disjoint_left.1 (hcd hij) (mem_range_self _) ⟨_, hk'⟩
  -- the piece is the common part of the near sides
  have hP : connectedComponentIn (⋃ i, range fun k => d i (k, 0))ᶜ x₀ = ⋂ i, A i := by
    refine Subset.antisymm (subset_iInter fun i => ?_) ?_
    · refine (subset_or_subset hA hΩ hdis hun (i := i) isPreconnected_connectedComponentIn
        fun k hk => ?_).resolve_right fun h => disjoint_left.1 (hdis i) (hxA i)
          (h (mem_connectedComponentIn hx₀))
      exact connectedComponentIn_subset _ _ hk (mem_iUnion.2 ⟨i, k, (hc0 i k).symm⟩)
    · cases nonempty_fintype ι
      refine IsPreconnected.subset_connectedComponentIn ?_ (mem_iInter.2 hxA) fun x hx h => ?_
      · simpa using isPreconnected_iInter hc hcd hA hΩ hdis hun hside hxA Finset.univ
      · obtain ⟨i, k, rfl⟩ := mem_iUnion.1 h
        exact (hzero' i k).not_lt (hc0 i k ▸ mem_iInter.1 hx i)
  refine ⟨J, σ, hσ, hσx, fun i hi j hji hij => ?_, fun j => hc j, fun j => ?_, fun j => ?_,
    fun i j hij => hdisW i.2 j.2 (Subtype.coe_injective.ne hij), fun j p => ?_, fun j p => ?_,
    fun j => ?_, ?_⟩
  · rw [← hcr] at hi
    exact disjoint_left.1 (hdis j) (hxA j) (hsub hji.symm hij hi)
  · exact isClosed_le continuous_const (by fun_prop)
  · refine (hΩc j).subset_closure (hΩW j) fun x hx => ?_
    rcases (hW j x).1 hx with hx | hx
    · exact subset_closure hx
    · exact (middle_subset_closure hc hside j hx).2
  · exact hmem j p
  · rcases le_or_gt 0 p.2 with h | h
    · exact .inr ((hmem j p).2 h)
    · refine .inl (hP ▸ mem_iInter.2 fun i => ?_)
      rcases eq_or_ne i j with rfl | hij
      · exact (hside j p.1 p.2).2 h
      refine (hcol hij.symm).elim (fun h' => h' (mem_range_self p)) fun h' => ?_
      rcases hnest hij.symm ((hside j p.1 1).1 one_pos) (h' (mem_range_self (p.1, 1))) with h1 | h1
      · exact absurd h1 (j.2 i hij)
      · exact absurd (h1 (h' (mem_range_self p))) (disjoint_left.1 (hdis j) ((hside j p.1 p.2).2 h))
  · refine Subset.antisymm (fun x hx => ⟨interior_subset hx, fun hx' => ?_⟩) fun x hx =>
      interior_maximal (hΩW j) (hΩ j) (((hW j x).1 hx.1).resolve_right hx.2)
    obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 (middle_subset_closure hc hside j hx').1 _
      isOpen_interior hx
    exact (hWA j y).1 (interior_subset hy) hyA
  · rw [hP]
    ext x
    simp only [mem_compl_iff, mem_iInter, mem_iUnion, not_forall]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj, hij⟩ := hmax i
      exact ⟨⟨j, hj⟩, hij ((hWA i x).2 hi)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (hWA j x).1 hj⟩

/-- **Induction over the tree.**  Suppose that for each piece and each of its ends a property of
closed sets passes from the other far sides to the near side of that end.  Then both closed sides
of each of the sets have it. -/
theorem side_induction (hd : ∀ i, IsOpenEmbedding (d i))
    (hdd : Pairwise (Disjoint on fun i => range (d i)))
    (hlog : ∀ Θ : C(X, Circle), ∃ f : C(X, ℝ), ∀ x, Circle.exp (f x) = Θ x) {S : Set X → Prop}
    (step : ∀ (x : X) (J : Set ι) (σ : ι → ℝ) (W : J → Set X) (j₀ : J),
      x ∉ ⋃ i, range (fun k => d i (k, 0)) → (∀ i, σ i = 1 ∨ σ i = -1) →
      HasEnds (connectedComponentIn (⋃ i, range fun k => d i (k, 0))ᶜ x)
        (fun (j : J) p => d j (p.1, σ j * p.2)) W →
      (∀ j, j ≠ j₀ → S (W j)) → S (interior (W j₀))ᶜ) (i : ι) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧
      A ∩ B = range (fun k => d i (k, 0)) ∧ frontier A = range (fun k => d i (k, 0)) ∧
        frontier B = range (fun k => d i (k, 0)) ∧ S A ∧ S B := by
  choose g hg using fun i => exists_isHeight hlog (hd i)
  suffices key : ∀ (n : ℕ) (i : ι) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      {j | ∀ k, 0 < ε * g i (d j (k, 0))}.ncard = n → S {x | 0 ≤ ε * g i x} by
    refine ⟨{x | 0 ≤ 1 * g i x}, {x | 0 ≤ -1 * g i x}, isClosed_le continuous_const (by fun_prop),
      isClosed_le continuous_const (by fun_prop), ?_, ?_,
      (hg i).frontier_eq (hd i).continuous one_ne_zero,
      (hg i).frontier_eq (hd i).continuous (by norm_num), key _ i 1 (.inl rfl) rfl,
      key _ i (-1) (.inr rfl) rfl⟩
    · refine eq_univ_of_forall fun x => (le_total 0 (g i x)).imp (fun h => ?_) fun h => ?_
      · show 0 ≤ 1 * g i x
        linarith
      · show 0 ≤ -1 * g i x
        linarith
    · refine Subset.antisymm (fun x ⟨h1, h2⟩ => (hg i).exists_eq x ?_) ?_
      · have h1 : 0 ≤ 1 * g i x := h1
        have h2 : 0 ≤ -1 * g i x := h2
        linarith
      · rintro _ ⟨k, rfl⟩
        constructor
        · show 0 ≤ 1 * g i (d i (k, 0))
          rw [(hg i).apply_zero, mul_zero]
        · show 0 ≤ -1 * g i (d i (k, 0))
          rw [(hg i).apply_zero, mul_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i ε hε hn
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  -- a point beside the set
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hx₀ : d i (k₀, ε) ∉ ⋃ j, range fun k => d j (k, 0) := fun h => by
    obtain ⟨j, k, hk⟩ := mem_iUnion.1 h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdd hij) (mem_range_self _) ⟨_, hk⟩
    exact hε0 (congrArg Prod.snd ((hd i).injective hk)).symm
  obtain ⟨J, σ, hσ, hσx, hJ, hP⟩ := exists_hasEnds hd hdd hg hx₀
  have hσi : σ i = -ε := by
    have h1 := hσx i
    have h2 := (hg i).sign k₀ ε
    rcases hε with rfl | rfl <;> rcases hσ i with h | h <;> rw [h] at h1 ⊢
    · have := h2.1 one_pos
      linarith
    · norm_num
    · have := h2.2 (by norm_num)
      linarith
  have hS := step _ J σ _ ⟨i, hJ i (mem_range_self _)⟩ hx₀ hσ hP fun j hj => ?_
  · convert hS using 1
    rw [hP.interior_eq]
    ext x
    show 0 ≤ ε * g i x ↔ ¬ (0 ≤ σ i * g i x ∧ x ∉ range fun k => d i (k, σ i * 0))
    rw [hσi, mul_zero]
    constructor
    · rintro h ⟨h1, h2⟩
      refine h2 ((hg i).exists_eq x ((mul_eq_zero.1 (?_ : ε * g i x = 0)).resolve_left hε0))
      linarith
    · intro h
      by_contra h1
      refine h ⟨by linarith, fun ⟨k, hk⟩ => h1 ?_⟩
      rw [← hk, (hg i).apply_zero, mul_zero]
  · have hpos : ∀ x, 0 ≤ σ j * g j x → 0 < ε * g i x := fun x hx => by
      by_contra h
      refine disjoint_left.1 (hP.pairwise_disjoint hj) hx (show 0 ≤ σ i * g i x from ?_)
      rw [hσi]
      linarith
    refine ih _ ?_ j (σ j) (hσ j) rfl
    rw [← hn]
    refine ncard_lt_ncard ⟨fun k hk q => hpos _ (hk q).le, fun h => ?_⟩ (toFinite _)
    have h1 : ∀ k, 0 < σ j * g j (d j (k, 0)) := h fun k => hpos _ (by
      rw [(hg j).apply_zero, mul_zero])
    have h2 := h1 k₀
    rw [(hg j).apply_zero, mul_zero] at h2
    exact lt_irrefl _ h2

end FurtherProofs.GraphManifold
