/-
The number of vertices of a compact three-orbifold.
-/
import Canon.Lemmas.ComplementaryLemmas.WebEnds.Star
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexGroups

/-!
# The number of vertices is even

Near a point whose local group has order two the singular set of a three-orbifold is an arc.  Near a
vertex, where the local group has order four, it consists of three arcs which start at the vertex.
So a compact three-orbifold has an even number of vertices: each arc between them has two ends.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.proj_mem_singularSet_iff`: singular points in a chart.
* `FurtherProofs.Orbifold.IsLinearChart.nonempty_star`: the singular set near a point.
* `FurtherProofs.Orbifold.MetricFrame.even_ncard_setOf_not_isDoubleAt`: the number of vertices.
-/

open scoped Manifold Topology
open Filter Metric Set ComplementaryLemmas.WebEnds

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- If points with the same image have the same norm, then a set which near the image of the origin
is the image of `n` rays is a star there. -/
private theorem nonempty_star_of_rays {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] {f : V → X} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (ball 0 R))
    (hf' : ∀ r ≤ R, IsOpen (f '' ball 0 r)) (hnorm : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R,
      f a = f b → ‖a‖ = ‖b‖) {n : ℕ} {u : Fin n → V} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : ∀ i j, ∀ t ∈ Ioo 0 R, f (t • u i) = f (t • u j) → i = j) {K : Set X}
    (hK : ∀ a ∈ ball 0 R, a ≠ 0 → (f a ∈ K ↔ ∃ i, f a = f (‖a‖ • u i))) {x : K} (hx : f 0 = x) :
    Nonempty (Star x n) := by
  let τ : ℝ → ℝ := fun t => R / 2 * projIcc 0 1 zero_le_one t
  have hτ : Continuous τ := continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)
  have hτ0 (t : ℝ) : 0 ≤ τ t := mul_nonneg (half_pos hR).le (projIcc 0 1 zero_le_one t).2.1
  have hτ' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : τ t = R / 2 * t := by
    simp only [τ, projIcc_of_mem zero_le_one ht]
  have hτR (t : ℝ) : τ t < R :=
    (mul_le_of_le_one_right (half_pos hR).le (projIcc 0 1 zero_le_one t).2.2).trans_lt
      (half_lt_self hR)
  have hn (i) (t : ℝ) : ‖τ t • u i‖ = τ t := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hτ0 t)]
  have hb (i) (t : ℝ) : τ t • u i ∈ ball 0 R := by
    rw [mem_ball_zero_iff, hn]
    exact hτR t
  have hmem (i) (t : ℝ) : f (τ t • u i) ∈ K := by
    by_cases h0 : τ t • u i = 0
    · rw [h0, hx]
      exact x.2
    · exact (hK _ (hb i t) h0).2 ⟨i, by rw [hn]⟩
  refine ⟨⟨fun i t => ⟨f (τ t • u i), hmem i t⟩, fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · exact (hf.comp_continuous (hτ.smul continuous_const) (hb i)).subtype_mk _
  · refine Subtype.ext ?_
    simp only [hτ' (left_mem_Icc.2 zero_le_one), mul_zero, zero_smul, hx]
  · intro i j s t hs ht h
    have h1 : f (τ s • u i) = f (τ t • u j) := congrArg Subtype.val h
    have h2 := hnorm _ (hb i s) _ (hb j t) h1
    rw [hn, hn] at h2
    have h3 : s = t := by
      rw [hτ' hs, hτ' ht] at h2
      exact mul_left_cancel₀ (half_pos hR).ne' h2
    subst h3
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => hinj i j _ ⟨?_, hτR s⟩ h1⟩
    rw [hτ' hs]
    exact mul_pos (half_pos hR) (lt_of_le_of_ne hs.1 (Ne.symm h0))
  · intro s hs
    convert (hf' (R / 2 * s) ((mul_le_of_le_one_right (half_pos hR).le hs.2).trans
      (half_le_self hR.le))).preimage continuous_subtype_val using 1
    have hτs {t : ℝ} (ht : t ∈ Ioo 0 s) : τ t = R / 2 * t := hτ' ⟨ht.1.le, ht.2.le.trans hs.2⟩
    ext q
    simp only [mem_insert_iff, mem_iUnion, mem_preimage]
    constructor
    · rintro (rfl | ⟨i, t, ht, rfl⟩)
      · exact ⟨0, by simpa using mul_pos (half_pos hR) hs.1, hx⟩
      · refine ⟨_, ?_, rfl⟩
        rw [mem_ball_zero_iff, hn, hτs ht]
        exact mul_lt_mul_of_pos_left ht.2 (half_pos hR)
    · rintro ⟨a, ha, haq⟩
      rw [mem_ball_zero_iff] at ha
      by_cases ha0 : a = 0
      · refine .inl (Subtype.ext ?_)
        rw [← haq, ha0, hx]
      · have haR : a ∈ ball 0 R := by
          rw [mem_ball_zero_iff]
          exact ha.trans_le ((mul_le_of_le_one_right (half_pos hR).le hs.2).trans
            (half_le_self hR.le))
        obtain ⟨i, hi⟩ := (hK a haR ha0).1 (haq ▸ q.2)
        have ht : ‖a‖ / (R / 2) ∈ Ioo 0 s :=
          ⟨div_pos (norm_pos_iff.2 ha0) (half_pos hR), (div_lt_iff₀' (half_pos hR)).2 ha⟩
        refine .inr ⟨i, _, ht, Subtype.ext ?_⟩
        show f (τ _ • u i) = q
        rw [hτs ht, mul_div_cancel₀ _ (half_pos hR).ne', ← hi, haq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

section

variable {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- **The singular points** in a linear chart are those which a move keeps. -/
theorem IsLinearChart.proj_mem_singularSet_iff [I.Boundaryless] (h : IsLinearChart T k p r R θ s L)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) :
    proj (p a : Cover I X) ∈ singularSet I X ↔ ∃ m ∈ s, L m ≠ 1 ∧ L m a = a := by
  obtain ⟨e, he, he1⟩ := h.exists_isometry_eq (a := 1) fun z hz => rfl
  rw [proj_mem_singularSet]
  constructor
  · contrapose!
    intro h1
    have h2 : ∀ᶠ q in 𝓝 a ×ˢ 𝓝 a, ∀ m ∈ s, L m a ≠ a → L m q.1 ≠ q.2 := by
      refine (eventually_all_finset s).2 fun m hm => eventually_imp_distrib_left.2 fun hma => ?_
      rw [← nhds_prod_eq]
      exact (isOpen_ne_fun ((L m).continuous.comp continuous_fst) continuous_snd).mem_nhds hma
    obtain ⟨N, hN, h3⟩ := (eventually_prod_self_iff
      (r := fun x y => ∀ m ∈ s, L m a ≠ a → L m x ≠ y)).1 h2
    have h4 : r ⁻¹' N ∩ p '' ball 0 R ∈ 𝓝 (p a) := by
      have h5 := h.isOpen_image.mem_nhds (mem_image_of_mem p ha)
      have h6 := h.contMDiffOn_inv.continuousOn.continuousAt h5
      refine inter_mem (h6 ?_) h5
      rwa [h.left_inv a ha]
    refine ⟨_, (T.cover.piece k).isOpenEmbedding'.isOpenMap.image_mem_nhds h4, ?_⟩
    rintro _ ⟨_, ⟨hz, z, hzR, rfl⟩, rfl⟩ _ ⟨_, ⟨hw, w, hwR, rfl⟩, rfl⟩ hzw
    rw [mem_preimage, h.left_inv _ hzR] at hz
    rw [mem_preimage, h.left_inv _ hwR] at hw
    obtain ⟨m, hm, h5⟩ := (h.proj_eq_iff hwR hzR).1 hzw
    have h6 : L m = 1 := by
      by_contra h6
      exact h3 w hw z hz m hm (h1 m hm h6) h5
    rw [← h5, h6]
    rfl
  · rintro ⟨m, hm, hm1, hma⟩ W hW hi
    have hc := (h.contMDiffAt_val ha).continuousAt
    have h1 : ∀ᶠ z in 𝓝 a, z ∈ ball 0 R ∧ (p z : Cover I X) ∈ W ∧ (p (L m z) : Cover I X) ∈ W := by
      refine (isOpen_ball.eventually_mem ha).and ((hc.eventually_mem hW).and ?_)
      refine ((L m).continuous.tendsto a).eventually (p := fun z => (p z : Cover I X) ∈ W) ?_
      rw [hma]
      exact hc hW
    obtain ⟨z, ⟨hz, hz1, hz2⟩, -, hzr⟩ := mem_closure_iff_nhds.1 (h.subset_closure ha) _ h1
    have hLz : L m z ∈ ball 0 R := by simpa using hz
    have h2 := hi hz2 hz1 ((h.proj_eq_iff hz hLz).2 ⟨m, hm, rfl⟩)
    refine hm1 ((congrArg L (h.isUniformized.injOn ⟨z, hz, rfl⟩ hzr hm he ?_)).trans he1)
    show move m (p z) = move e (p z)
    rw [← h.apply_isometry hm hz, ← h.apply_isometry he hz, he1, h2]
    rfl

/-- **Near a singular point** the singular set is a star.  It has a leg for each orbit of unit
vectors which some move keeps. -/
theorem IsLinearChart.nonempty_star [I.Boundaryless] (h : IsLinearChart T k p r R θ s L) {l : ℕ}
    {u : Fin l → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, ‖u i‖ = 1)
    (hfix : ∀ i, ∃ m ∈ s, L m ≠ 1 ∧ L m (u i) = u i)
    (hinj : ∀ i j, ∀ m ∈ s, L m (u i) = u j → i = j)
    (hsurj : ∀ v, ‖v‖ = 1 → ∀ m ∈ s, L m ≠ 1 → L m v = v → ∃ i, ∃ m' ∈ s, L m' (u i) = v)
    {x : singularSet I X} (hx : proj (p 0 : Cover I X) = x) : Nonempty (Star x l) := by
  have hb {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) (i) : ‖a‖ • u i ∈ ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, hu, mul_one, norm_norm]
    exact mem_ball_zero_iff.1 ha
  refine nonempty_star_of_rays (f := fun a => proj (p a : Cover I X)) h.pos (fun a ha =>
    (continuous_proj.continuousAt.comp (h.contMDiffAt_val ha).continuousAt).continuousWithinAt)
    (fun ρ hρ => isOpen_iff_mem_nhds.2 ?_) (fun a ha b hb e => ?_) hu (fun i j t ht e => ?_)
    (fun a ha ha0 => ⟨fun h1 => ?_, ?_⟩) hx
  · rintro _ ⟨a, ha, rfl⟩
    rw [← h.map_nhds (ball_subset_ball hρ ha)]
    exact image_mem_map (isOpen_ball.mem_nhds ha)
  · obtain ⟨m, -, rfl⟩ := (h.proj_eq_iff hb ha).1 e
    exact (L m).norm_map b
  · have h1 (i) : t • u i ∈ ball 0 R := by
      rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2
    obtain ⟨m, hm, h2⟩ := (h.proj_eq_iff (h1 j) (h1 i)).1 e
    rw [map_smul] at h2
    exact (hinj j i m hm (smul_right_injective _ ht.1.ne' h2)).symm
  · have ha1 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha0
    obtain ⟨m, hm, hm1, hma⟩ := (h.proj_mem_singularSet_iff ha).1 h1
    obtain ⟨i, m', hm', h2⟩ := hsurj (‖a‖⁻¹ • a) (norm_smul_inv_norm ha0) m hm hm1
      (by rw [map_smul, hma])
    refine ⟨i, (h.proj_eq_iff (hb ha i) ha).2 ⟨m', hm', ?_⟩⟩
    rw [map_smul, h2, smul_inv_smul₀ ha1]
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm, hm1, h1⟩ := hfix i
    simp only [hi]
    exact (h.proj_mem_singularSet_iff (hb ha i)).2 ⟨m, hm, hm1, by rw [map_smul, h1]⟩

end

section

variable [I.Boundaryless] {T : MetricFrame I X 3} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin 3) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin 3)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- Where the local group has order two, the singular set is an arc. -/
theorem IsLinearChart.nonempty_star_two (h : IsLinearChart T k p r R θ s L) (hs : s.card ≤ 2)
    {x : singularSet I X} (hx : proj (p 0 : Cover I X) = x) : Nonempty (Star x 2) := by
  obtain ⟨e, he, he1⟩ := h.exists_isometry_eq (a := 1) fun z hz => rfl
  obtain ⟨m, hm, hm1, -⟩ := (h.proj_mem_singularSet_iff (mem_ball_self h.pos)).1 (hx ▸ x.2)
  obtain ⟨u, hu1, hu, hu'⟩ := exists_axis (by simp) (h.det_isometry hm) hm1
  have hfix (i : Fin 2) {m'} (hm' : m' ∈ s) : L m' (![u, -u] i) = ![u, -u] i := by
    rcases h.eq_one_or_eq hs hm hm1 hm' with h1 | h1 <;> rw [h1]
    · rfl
    · fin_cases i <;> simp [hu]
  refine h.nonempty_star (u := ![u, -u]) (fun i => by fin_cases i <;> simp [hu1])
    (fun i => ⟨m, hm, hm1, hfix i hm⟩) (fun i j m' hm' h1 => ?_)
    (fun v hv m' hm' h1 h2 => ?_) hx
  · rw [hfix i hm'] at h1
    have h2 : u ≠ -u := fun h2 => by
      have h3 := sub_eq_zero.2 h2
      rw [sub_neg_eq_add, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h3
      rw [h3, norm_zero] at hu1
      exact zero_ne_one hu1
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [(h.eq_one_or_eq hs hm hm1 hm').resolve_left h1] at h2
    obtain ⟨c, rfl⟩ := hu' v h2
    rw [norm_smul, hu1, mul_one, Real.norm_eq_abs] at hv
    rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
    · exact ⟨0, e, he, by rw [he1]; simp⟩
    · exact ⟨1, e, he, by rw [he1]; simp⟩

/-- At a vertex the singular set is a star with three legs. -/
theorem IsLinearChart.nonempty_star_three [IsNearlyDouble I X] (h : IsLinearChart T k p r R θ s L)
    (hp : ¬IsDoubleAt I (p 0 : Cover I X)) {x : singularSet I X} (hx : proj (p 0 : Cover I X) = x) :
    Nonempty (Star x 3) := by
  obtain ⟨b, hb, hb'⟩ := h.exists_signs hp
  have hneg {v : EuclideanSpace ℝ (Fin 3)} (hv : v = ((-1 : ℤˣ) : ℤ) • v) : v = 0 := by
    rw [Units.val_neg, Units.val_one, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hv
    exact (smul_eq_zero.1 hv).resolve_left two_ne_zero
  have h0 : ∀ i : Fin 3, ∏ j, (if j = i then 1 else -1 : ℤˣ) = 1 := by decide
  refine h.nonempty_star (u := b) b.norm_eq_one (fun i => ?_) (fun i j m hm h1 => ?_)
    (fun v hv m hm h1 h2 => ?_) hx
  · obtain ⟨m, hm, h1⟩ := hb' _ (h0 i)
    refine ⟨m, hm, fun h2 => ?_, by simpa using h1 i⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h3 := h1 j
    rw [h2, if_neg hj] at h3
    exact b.toBasis.ne_zero j (hneg (by simpa using h3))
  · obtain ⟨ε, -, h2⟩ := hb m hm
    rw [h2] at h1
    by_contra hij
    have h3 := congrArg (inner ℝ (b j)) h1
    rw [inner_smul_right, b.orthonormal.2 (Ne.symm hij), mul_zero, real_inner_self_eq_norm_sq,
      b.norm_eq_one] at h3
    norm_num at h3
  · obtain ⟨ε, hε, h3⟩ := hb m hm
    have h4 : ∀ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 → ε ≠ 1 → ∃ j, ∀ i ≠ j, ε i = -1 := by decide
    obtain ⟨j, hj⟩ := h4 ε hε fun h5 => h1 (b.toBasis.ext_linearIsometryEquiv fun i => by
      simpa [h5] using h3 i)
    have h5 : v = b.repr v j • b j := by
      nth_rw 1 [← b.sum_repr v]
      refine Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)
      have h6 := (L m).inner_map_map (b i) v
      rw [h2, h3, hj i hij, inner_smul_left, ← b.repr_apply_apply] at h6
      have h7 : -b.repr v i = b.repr v i := by simpa using h6
      rw [show b.repr v i = 0 by linarith, zero_smul]
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, v = c • b j := ⟨_, h5⟩
    rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs] at hv
    rcases eq_or_eq_neg_of_abs_eq hv with rfl | rfl
    · obtain ⟨m', hm', h6⟩ := hb' 1 (by simp)
      exact ⟨j, m', hm', by simpa using h6 j⟩
    · obtain ⟨i, hi⟩ := exists_ne j
      obtain ⟨m', hm', h6⟩ := hb' _ (h0 i)
      exact ⟨j, m', hm', by simpa [hi.symm] using h6 j⟩

end

/-- **The number of vertices** of a compact three-orbifold is even. -/
theorem MetricFrame.even_ncard_setOf_not_isDoubleAt [I.Boundaryless] [CompactSpace X] [T2Space X]
    [IsNearlyDouble I X] (T : MetricFrame I X 3) :
    Even {x : X | ¬IsDoubleAt I (lift x : Cover I X)}.ncard := by
  classical
  obtain ⟨P, hP, hPd⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
  have hfin : {x : X | ¬IsDoubleAt I (lift x : Cover I X)}.Finite := hP.subset fun x hx => by
    by_contra h
    exact hx (hPd _ (by rwa [proj_lift]))
  have : CompactSpace (singularSet I X) :=
    isCompact_iff_compactSpace.1 isClosed_singularSet.isCompact
  let n (x : singularSet I X) : ℕ := if IsDoubleAt I (lift x.1 : Cover I X) then 2 else 3
  have hS (x : singularSet I X) : Nonempty (Star x (n x)) := by
    obtain ⟨k, hk⟩ : ∃ k, lift x.1 ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
    obtain ⟨p, r, R, s, L, h, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
    have hx : proj (p 0 : Cover I X) = x.1 := by rw [hp0, proj_lift]
    by_cases h1 : IsDoubleAt I (lift x.1 : Cover I X)
    · simp only [n, if_pos h1]
      refine h.nonempty_star_two (Nat.le_of_dvd two_pos ?_) hx
      exact h.card_dvd (mem_ball_self h.pos) (fun m _ => map_zero _)
        (hasOrderAt_two_iff.2 (by rwa [hp0]))
    · simp only [n, if_neg h1]
      exact h.nonempty_star_three (by rwa [hp0]) hx
  have hfin' : (((↑) : singularSet I X → X) ⁻¹' {x | ¬IsDoubleAt I (lift x : Cover I X)}).Finite :=
    Finite.preimage Subtype.val_injective.injOn hfin
  obtain ⟨V, hV, hV'⟩ := exists_even_sum (fun x => (hS x).some) hfin'.toFinset
  rw [← Finset.sum_sdiff hV, Nat.even_add] at hV'
  have h1 : ∑ x ∈ hfin'.toFinset, n x = 3 * {x : X | ¬IsDoubleAt I (lift x : Cover I X)}.ncard := by
    have hn : ∀ x ∈ hfin'.toFinset, n x = 3 := fun x hx => if_neg (hfin'.mem_toFinset.1 hx)
    rw [Finset.sum_congr rfl hn, Finset.sum_const, smul_eq_mul, mul_comm,
      ← ncard_eq_toFinset_card _ hfin',
      ncard_preimage_of_injective_subset_range Subtype.val_injective]
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    by_contra h2
    exact hx (hasOrderAt_two_iff.1 ((hasOrderAt_one_iff.2 (by rwa [proj_lift])).of_dvd (one_dvd 2)))
  have h2 := hV'.1 (Finset.even_sum _ fun x hx => ?_)
  · rw [h1, Nat.even_mul] at h2
    exact h2.resolve_left (by decide)
  · have h3 : IsDoubleAt I (lift x.1 : Cover I X) := by
      by_contra h3
      exact (Finset.mem_sdiff.1 hx).2 (hfin'.mem_toFinset.2 h3)
    simp only [n, if_pos h3, even_two]

end FurtherProofs.Orbifold
