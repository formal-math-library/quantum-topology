/-
Extension of maps over collared compact sets.
-/
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Extension over collared sets

Let `K` be a finite union of disjoint compact sets with collars in a space `X`, for instance
spheres or properly embedded discs in a three-manifold, and let `g` be continuous off `K`.  If `g`
converges at either side of each of the sets, to points which are joined by a path, then `g` can be
changed near `K` to a continuous map.

## Main results

* `UniversalPairing.exists_continuous_eqOn_of_collars`.
-/

open Set Topology Filter Function

noncomputable section

namespace UniversalPairing

section Collar

variable {F Y : Type*} [TopologicalSpace F] [TopologicalSpace Y] {ψ : F × ℝ → Y} {y y' : Y}

private theorem continuous_extend (hψ : ContinuousOn ψ {p | 0 < p.2})
    (hy : Tendsto ψ (comap Prod.snd (𝓝[>] 0)) (𝓝 y)) :
    Continuous fun p : F × ℝ => if 0 < p.2 then ψ p else y := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_trichotomy p.2 0 with h | h | h
  · refine (continuousAt_const (y := y)).congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
    rw [if_neg (not_lt.2 (le_of_lt hq))]
  · intro V hV
    replace hV : V ∈ 𝓝 y := by simpa [h] using hV
    obtain ⟨W, hW, hWV⟩ := hy hV
    obtain ⟨U, hU, hUW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hW
    refine mem_map.2 ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (h.symm ▸ hU)] with q hq
    show (if 0 < q.2 then ψ q else y) ∈ V
    split_ifs with h0
    · exact hWV (hUW ⟨hq, h0⟩)
    · exact mem_of_mem_nhds hV
  · have ho : IsOpen {p : F × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    refine (hψ.continuousAt (ho.mem_nhds h)).congr ?_
    filter_upwards [ho.mem_nhds h] with q hq
    rw [if_pos hq]

/-- A map off the middle of a product with the line which converges at both sides to points joined
by a path can be changed near the middle to a continuous map. -/
theorem exists_continuous_collar (hψ : ContinuousOn ψ {p | p.2 ≠ 0})
    (hy : Tendsto ψ (comap Prod.snd (𝓝[>] 0)) (𝓝 y))
    (hy' : Tendsto ψ (comap Prod.snd (𝓝[<] 0)) (𝓝 y')) (hj : Joined y' y) :
    ∃ h : F × ℝ → Y, Continuous h ∧ ∀ p, 1 ≤ |p.2| → h p = ψ p := by
  obtain ⟨γ⟩ := hj
  have h1 : Continuous fun p : F × ℝ => if 0 < p.2 then ψ p else y :=
    continuous_extend (hψ.mono fun p hp => ne_of_gt hp) hy
  have h2 : Continuous fun p : F × ℝ => if 0 < p.2 then ψ (p.1, -p.2) else y' := by
    refine continuous_extend (ψ := fun p => ψ (p.1, -p.2)) ?_ ?_
    · exact hψ.comp (by fun_prop) fun p hp => neg_ne_zero.2 (ne_of_gt hp)
    · refine hy'.comp (tendsto_comap_iff.2 ?_)
      have : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
        simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
      exact this.comp tendsto_comap
  refine ⟨fun p => if 1 / 2 ≤ p.2 then
      (fun p : F × ℝ => if 0 < p.2 then ψ p else y) (p.1, min p.2 (2 * p.2 - 1)) else
    if p.2 ≤ -(1 / 2) then
      (fun p : F × ℝ => if 0 < p.2 then ψ (p.1, -p.2) else y') (p.1, min (-p.2) (-2 * p.2 - 1))
    else γ.extend (p.2 + 1 / 2), ?_, fun p hp => ?_⟩
  · refine Continuous.if_le (h1.comp (by fun_prop)) (Continuous.if_le (h2.comp (by fun_prop))
      (by fun_prop) continuous_snd continuous_const fun p hp => ?_) continuous_const
      continuous_snd fun p hp => ?_
    · simp only [hp]
      norm_num
    · simp only [← hp]
      norm_num
  · rcases le_abs.1 hp with h | h
    · have hm : min p.2 (2 * p.2 - 1) = p.2 := min_eq_left (by linarith)
      simp only [hm, if_pos (show 1 / 2 ≤ p.2 by linarith), if_pos (show 0 < p.2 by linarith)]
    · have hm : min (-p.2) (-2 * p.2 - 1) = -p.2 := min_eq_left (by linarith)
      simp only [hm, if_neg (show ¬ 1 / 2 ≤ p.2 by linarith),
        if_pos (show p.2 ≤ -(1 / 2) by linarith), if_pos (show 0 < -p.2 by linarith), neg_neg]

/-- A thin collar of a compact set misses a closed set that the compact set misses. -/
theorem exists_pos_forall_notMem [CompactSpace F] {c : F × ℝ → Y} (hc : Continuous c) {Q : Set Y}
    (hQ : IsClosed Q) (h : ∀ u, c (u, 0) ∉ Q) : ∃ ε > 0, ∀ p : F × ℝ, |p.2| < ε → c p ∉ Q := by
  obtain ⟨W, V, -, hV, hW, hV0, hWV⟩ := generalized_tube_lemma (isCompact_univ (X := F))
    (isCompact_singleton (x := (0 : ℝ))) (hQ.isOpen_compl.preimage hc) (fun q hq => by
      rw [show q = (q.1, 0) from Prod.ext rfl hq.2]
      exact h q.1)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hV0 (mem_singleton 0)))
  exact ⟨ε, hε, fun p hp => hWV ⟨hW trivial, hεV (Metric.mem_ball.2 (by rwa [Real.dist_0_eq_abs]))⟩⟩

end Collar

variable {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
  [∀ i, CompactSpace (F i)] {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  {c : ∀ i, F i × ℝ → X} {g : X → Y} {y y' : ι → Y}

private theorem exists_continuous_of_collars (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hg : ContinuousOn g (⋃ i, range fun u => c i (u, 0))ᶜ)
    (hy : ∀ i, Tendsto (g ∘ c i) (comap Prod.snd (𝓝[>] 0)) (𝓝 (y i)))
    (hy' : ∀ i, Tendsto (g ∘ c i) (comap Prod.snd (𝓝[<] 0)) (𝓝 (y' i)))
    (hj : ∀ i, Joined (y' i) (y i)) :
    ∃ r : X → Y, Continuous r ∧ ∀ x, (∀ i p, c i p = x → 1 ≤ |p.2|) → r x = g x := by
  classical
  have hmem : ∀ i (p : F i × ℝ), p.2 ≠ 0 → c i p ∈ (⋃ i, range fun u => c i (u, 0))ᶜ := by
    intro i p hp h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, hu⟩ ⟨p, rfl⟩
    exact hp (congrArg Prod.snd ((hc j).injective hu)).symm
  have hK : IsOpen (⋃ i, range fun u => c i (u, 0))ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((hc i).continuous.comp (Continuous.prodMk_left 0))).isClosed).isOpen_compl
  choose h hh hhg using fun i => exists_continuous_collar
    (hg.comp (hc i).continuous.continuousOn fun p hp => hmem i p hp) (hy i) (hy' i) (hj i)
  let r : X → Y := fun x => if H : ∃ q : Σ i, F i × ℝ, c q.1 q.2 = x
    then h H.choose.1 H.choose.2 else g x
  have hr : ∀ i p, r (c i p) = h i p := by
    intro i p
    have H : ∃ q : Σ i, F i × ℝ, c q.1 q.2 = c i p := ⟨⟨i, p⟩, rfl⟩
    have : H.choose = ⟨i, p⟩ := by
      obtain ⟨⟨j, q⟩, hq⟩ : ∃ z, z = H.choose := ⟨_, rfl⟩
      have hs := H.choose_spec
      rw [← hq] at hs ⊢
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hs⟩ ⟨p, rfl⟩
      exact congrArg (Sigma.mk j) ((hc j).injective hs)
    simp only [r, dif_pos H]
    rw [this]
  have hrg : ∀ x, (∀ i p, c i p = x → 1 ≤ |p.2|) → r x = g x := by
    intro x hx
    by_cases H : ∃ q : Σ i, F i × ℝ, c q.1 q.2 = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := H
      exact (hr i p).trans (hhg i p (hx i p rfl))
    · exact dif_neg H
  refine ⟨r, continuous_iff_continuousAt.2 fun x => ?_, hrg⟩
  by_cases H : ∃ q : Σ i, F i × ℝ, c q.1 q.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := H
    rw [← (hc i).continuousAt_iff]
    exact (hh i).continuousAt.congr (.of_forall fun q => (hr i q).symm)
  · have hQ : IsClosed (⋃ i, c i '' {p | |p.2| ≤ 1}) := by
      refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
      have : {p : F i × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1) 1 := by
        ext p
        simp [abs_le]
      rw [this]
      exact (isCompact_univ.prod isCompact_Icc).image (hc i).continuous
    have hx : x ∈ (⋃ i, c i '' {p | |p.2| ≤ 1})ᶜ := fun hx =>
      let ⟨i, p, _, hp⟩ := mem_iUnion.1 hx
      H ⟨⟨i, p⟩, hp⟩
    have hxK : x ∈ (⋃ i, range fun u => c i (u, 0))ᶜ := fun hx =>
      let ⟨i, u, hu⟩ := mem_iUnion.1 hx
      H ⟨⟨i, u, 0⟩, hu⟩
    refine (hg.continuousAt (hK.mem_nhds hxK)).congr ?_
    filter_upwards [hQ.isOpen_compl.mem_nhds hx] with z hz
    refine (hrg z fun i p hp => ?_).symm
    by_contra hlt
    exact hz (mem_iUnion.2 ⟨i, p, le_of_lt (not_le.1 hlt), hp⟩)

/-- **Extension over collared sets.**  A map off finitely many disjoint collared compact sets,
which converges at the two sides of each to points joined by a path, agrees on any closed set off
these sets with a continuous map. -/
theorem exists_continuous_eqOn_of_collars (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hg : ContinuousOn g (⋃ i, range fun u => c i (u, 0))ᶜ)
    (hy : ∀ i, Tendsto (g ∘ c i) (comap Prod.snd (𝓝[>] 0)) (𝓝 (y i)))
    (hy' : ∀ i, Tendsto (g ∘ c i) (comap Prod.snd (𝓝[<] 0)) (𝓝 (y' i)))
    (hj : ∀ i, Joined (y' i) (y i)) {Q : Set X} (hQ : IsClosed Q)
    (hcQ : ∀ i u, c i (u, 0) ∉ Q) : ∃ r : X → Y, Continuous r ∧ EqOn r g Q := by
  -- thinner collars miss the closed set
  choose ε hε hεQ using fun i => exists_pos_forall_notMem (hc i).continuous hQ (hcQ i)
  let s : ∀ i, F i × ℝ ≃ₜ F i × ℝ := fun i =>
    (Homeomorph.refl (F i)).prodCongr (Homeomorph.mulLeft₀ (ε i) (hε i).ne')
  have hs : ∀ i u t, s i (u, t) = (u, ε i * t) := fun _ _ _ => rfl
  have hlim : ∀ i, Tendsto (s i) (comap Prod.snd (𝓝[>] 0)) (comap Prod.snd (𝓝[>] 0)) ∧
      Tendsto (s i) (comap Prod.snd (𝓝[<] 0)) (comap Prod.snd (𝓝[<] 0)) := by
    intro i
    have h0 : Tendsto (fun t : ℝ => ε i * t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (ε i)).tendsto 0
    have h1 : Tendsto (fun t : ℝ => ε i * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => mul_pos (hε i) ht⟩
    have h2 : Tendsto (fun t : ℝ => ε i * t) (𝓝[<] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t ht => mul_neg_of_pos_of_neg (hε i) ht⟩
    exact ⟨tendsto_comap_iff.2 (h1.comp tendsto_comap), tendsto_comap_iff.2 (h2.comp tendsto_comap)⟩
  obtain ⟨r, hr, hrg⟩ := exists_continuous_of_collars (c := fun i => c i ∘ s i)
    (fun i => (hc i).comp (s i).isOpenEmbedding)
    (fun i j hij => (hd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    (by simpa only [comp_apply, hs, mul_zero] using hg) (fun i => (hy i).comp (hlim i).1)
    (fun i => (hy' i).comp (hlim i).2) hj
  refine ⟨r, hr, fun x hx => hrg x fun i p hp => ?_⟩
  by_contra hlt
  refine hεQ i (s i p) ?_ (by rwa [show c i (s i p) = x from hp])
  rw [show (s i p).2 = ε i * p.2 from rfl, abs_mul, abs_of_pos (hε i)]
  exact mul_lt_of_lt_one_right (hε i) (not_le.1 hlt)

end UniversalPairing
