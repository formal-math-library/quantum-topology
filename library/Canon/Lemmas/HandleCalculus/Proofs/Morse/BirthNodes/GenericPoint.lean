/-
Points at which a birth can be put into a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Cuts
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide

/-!
# Generic points for a node

The points whose orbit runs from a zero of index at most one to one of index at least three are
dense: the others lie in countably many closed sets without interior.  Each of them is put below
or above a cut of the field, or on one which near it is the function less its value there.

## Main results

* `HandleCalculus.Cerf.dense_setOf_crossed_of_limits`: the generic points are dense, granted a
  criterion for crossing;
* `HandleCalculus.Cerf.dense_setOf_crossed`: they are dense on a closed manifold;
* `HandleCalculus.Cerf.exists_cut_eq_sub_nhds`: a cut which near a point is the function less
  its value;
* `HandleCalculus.Cerf.IsFieldNode.exists_cut_eq_sub_of_finite`: the cut through a crossed
  point, of the signs of the moved cut of the node off a compact set;
* `HandleCalculus.Cerf.IsFieldNode.exists_cut_eq_sub`: the same on a closed manifold.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {N : Node M} {f : M → ℝ}

/-- The points tending to a linear zero in a direction of time in which some coordinate grows
lie in countably many closed sets without interior. -/
theorem exists_isClosed_cover {p : M} {i : ℕ}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hp : IsLinearZero X p i) {d : ℝ} (hd : d = 1 ∨ d = -1) {l : Fin 4}
    (hl : morseSign i l = d) : ∃ L : ℕ → Set M, (∀ k, IsClosed (L k)) ∧
      (∀ k, interior (L k) = ∅) ∧
      ∀ x, Tendsto (fun t => φ (d * t) x) atTop (𝓝 p) → ∃ k, x ∈ L k := by
  obtain ⟨χ, hχ⟩ := hp.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have : Nonempty {l : Fin 4 // morseSign i l = d} := ⟨⟨l, hl⟩⟩
  have : Nontrivial (Expanded 4 i d) := inferInstance
  set R := linearRestPoint hχ hφ hX hd (half_pos hr)
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub)
  set B : Set M := R.toFun '' ({(0 : Expanded 4 i d)} ×ˢ closedBall 0 R.radius)
  have hB : IsClosed B := ((isCompact_singleton.prod (isCompact_closedBall _ _)).image
    R.isOpenEmbedding.continuous).isClosed
  refine ⟨fun k => directedFlow hφ d k ⁻¹' B, fun k => hB.preimage
    ((directedFlow hφ d).continuous_toFun _), fun k => ?_, fun x hx => ?_⟩
  · exact (((directedFlow hφ d).toHomeomorph (k : ℝ)).preimage_interior _).symm.trans
      (by rw [R.interior_contracted_eq_empty, preimage_empty])
  · obtain ⟨T, b, hb, e⟩ := R.exists_eq_of_tendsto hx
    exact ⟨T, (0, b), ⟨rfl, hb⟩, e.symm⟩

/-- If the orbits which neither come from a zero of index at least two nor go to one of index at
most two are crossed, the crossed points whose orbit does not end at a zero of index two are
dense. -/
theorem dense_setOf_crossed_of_limits (hN : IsFieldNode X φ N) (hfin : {p : M | X p = 0}.Finite)
    (hcr : ∀ x,
      (∀ p i, IsLinearZero X p i → 2 ≤ i → ¬Tendsto (fun t => φ t x) atBot (𝓝 p)) →
      (∀ p i, IsLinearZero X p i → i ≤ 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)) →
      x ∈ IsFlowCut.crossed φ N.cut) :
    Dense {x | x ∈ IsFlowCut.crossed φ N.cut ∧
      ∀ p, IsLinearZero X p 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)} := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := M)
  let ι := {q : M × Bool // ∃ i, IsLinearZero X q.1 i ∧ if q.2 then i ≤ 2 else 2 ≤ i}
  have : Finite ι := ((hfin.prod (@finite_univ Bool _)).subset
    fun q hq => ⟨IsLinearZero.field_eq_zero hq.choose_spec.1, trivial⟩).to_subtype
  have hL : ∀ q : ι, ∃ L : ℕ → Set M, (∀ k, IsClosed (L k)) ∧ (∀ k, interior (L k) = ∅) ∧
      ∀ x, Tendsto (fun t => φ ((if q.1.2 then 1 else -1) * t) x) atTop (𝓝 q.1.1) →
        ∃ k, x ∈ L k := by
    rintro ⟨⟨p, d⟩, i, hp, hi⟩
    cases d
    · refine exists_isClosed_cover hN.contMDiff_field hN.isFlow hp (.inr rfl) (l := 0) ?_
      simp only [Bool.false_eq_true, if_false] at hi ⊢
      exact if_pos (show ((0 : Fin 4) : ℕ) < i by simp; omega)
    · refine exists_isClosed_cover hN.contMDiff_field hN.isFlow hp (.inl rfl) (l := 3) ?_
      simp only [if_true] at hi ⊢
      exact if_neg (show ¬((3 : Fin 4) : ℕ) < i by simp; omega)
  choose L hLc hLi hLx using hL
  refine (dense_iInter_of_isOpen (f := fun z : ι × ℕ => (L z.1 z.2)ᶜ)
    (fun z => (hLc z.1 z.2).isOpen_compl)
    fun z => interior_eq_empty_iff_dense_compl.1 (hLi z.1 z.2)).mono fun x hx => ?_
  have key : ∀ q : ι, ¬Tendsto (fun t => φ ((if q.1.2 then 1 else -1) * t) x) atTop
      (𝓝 q.1.1) := fun q h => by
    obtain ⟨k, hk⟩ := hLx q x h
    exact mem_iInter.1 hx (q, k) hk
  have hlow : ∀ p i, IsLinearZero X p i → i ≤ 2 →
      ¬Tendsto (fun t => φ t x) atTop (𝓝 p) := fun p i hp hi h =>
    key ⟨(p, true), i, hp, by simpa using hi⟩ (by simpa using h)
  exact ⟨hcr x (fun p i hp hi h => key ⟨(p, false), i, hp, by simpa using hi⟩
    (by simpa [comp_def] using h.comp tendsto_neg_atTop_atBot)) hlow,
    fun p hp => hlow p 2 hp le_rfl⟩

/-- Near a point at which a function with finitely many critical points is not critical, some cut
of a pseudo-gradient is the difference with the value there; no compactness is needed. -/
theorem exists_cut_eq_sub_nhds [SigmaCompactSpace M] (hX : IsPseudoGradient f X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hφ : IsFlowOf φ X)
    (hC : {q | IsCriticalPoint (𝓡 4) f q}.Finite) {p : M} (hp : ¬IsCriticalPoint (𝓡 4) f p) :
    ∃ k, IsFlowCut X k ∧ k =ᶠ[𝓝 p] fun x => f x - f p := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := M)
  obtain ⟨Z, hZp, hZsub, hZ⟩ := local_compact_nhds (hC.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := Z)).isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h => h (mem_interior_iff_mem_nhds.2 hZp))
  set df := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) f x (X x)
  set dχ := fun x => differential (𝓡 4) 𝓘(ℝ, ℝ) χ x (X x)
  have hcf : Continuous df := continuous_differential_apply hX.contMDiff_field hf
  have hcχ : Continuous dχ := continuous_differential_apply hX.contMDiff_field χ.contMDiff
  -- a small lift off the compact set keeps the slope positive there and leaves no critical zero
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ Z, 0 < df x - c * dχ x :=
    hZ.eventually_forall_of_forall_eventually fun x hx =>
      (((hcf.comp continuous_snd).sub (continuous_fst.mul (hcχ.comp continuous_snd))).tendsto
        ((0 : ℝ), x)).eventually (eventually_gt_nhds (by simpa using hX.pos x (hZsub hx)))
  have h2 : ∀ᶠ c in 𝓝[≠] (0 : ℝ), c ∉ (fun q => f p - f q) '' {q | IsCriticalPoint (𝓡 4) f q} :=
    ((hC.image _).eventually_cofinite_notMem).filter_mono (nhdsNE_le_cofinite (0 : ℝ))
  obtain ⟨c, hc1, hc2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  have hout : ∀ x ∉ Z, χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx =>
    eventually_nhdsSet_iff_forall.1 hχ0 x fun h => hx (interior_subset h)
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => f x - f p + c * (1 - χ x) :=
    (hf.sub contMDiff_const).add (contMDiff_const.mul (contMDiff_const.sub χ.contMDiff))
  refine ⟨_, ⟨hsm, fun x hx => ?_⟩, ?_⟩
  · have d1 := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0
    have d2 := hφ.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at d1 d2
    rw [hφ.differential_eq_of_hasDerivAt hsm
      ((d1.sub_const (f p)).fun_add ((d2.const_sub 1).const_mul c))]
    by_cases hxZ : x ∈ Z
    · have := hc1 x hxZ
      simp only [df, dχ] at this
      linarith
    · have e : dχ x = 0 := by
        simp only [dχ, differential, (hout x hxZ).mfderiv_eq, mfderiv_const]
        rfl
      simp only [dχ] at e
      rw [e, neg_zero, mul_zero, add_zero]
      refine hX.pos x fun hcr => hc2 ⟨x, hcr, ?_⟩
      rw [(hout x hxZ).eq_of_nhds] at hx
      linarith
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 p rfl] with y hy
    simp [hy]

/-- Through a crossed point there is a cut of the field, dividing the zeros as that of the node
does, which near the point is the function less its value, and off a compact set has the signs of
the cut of the node moved by the flow. -/
theorem IsFieldNode.exists_cut_eq_sub_of_finite [SigmaCompactSpace M] (hN : IsFieldNode X φ N)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hX : IsPseudoGradient f X)
    (hC : {q | IsCriticalPoint (𝓡 4) f q}.Finite) {p : M}
    (hp : p ∈ IsFlowCut.crossed φ N.cut) :
    ∃ h, IsFlowCut X h ∧ (∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) ∧
      (∃ (t : ℝ) (K : Set M), IsCompact K ∧ ∀ x ∉ K,
        (h x < 0 ↔ N.cut (φ t x) < 0) ∧ (h x = 0 ↔ N.cut (φ t x) = 0)) ∧
      h =ᶠ[𝓝 p] fun x => f x - f p := by
  have hφ := hN.isFlow
  have hpc : ¬IsCriticalPoint (𝓡 4) f p := fun hc =>
    hN.isFlowCut.field_ne_zero hX.contMDiff_field hφ hp (hX.eq_zero p hc)
  obtain ⟨k, hk, hkf⟩ := exists_cut_eq_sub_nhds hX hf hφ hC hpc
  set t := -IsFlowCut.crossTime φ N.cut p
  have h1 : IsFlowCut X fun x => N.cut (φ t x) := hN.isFlowCut.comp_flow hφ t
  have hkp : k p = 0 := hkf.eq_of_nhds.trans (sub_self _)
  obtain ⟨h₂, h2, hq2, -, ⟨K, hK, he₂⟩, hev⟩ := exists_retimed_off h1 hk hX.contMDiff_field hφ
    (p := p) ⟨0, by rw [hφ.map_zero]; exact IsFlowCut.apply_crossTime hp⟩ hkp (N := ∅) isClosed_empty
    (by simp) (by simp) (Set.notMem_empty p)
  obtain ⟨h', h3, hsgn, he⟩ := exists_blend_sign h2 hk hφ hev
  refine ⟨h', h3, fun q hq => ?_, ⟨t, K, hK, fun x hx => he₂ x hx ▸ hsgn x⟩, he.trans hkf⟩
  rw [(hsgn q).1, hq2 q hq, hφ.eq_self_of_field_eq_zero hX.contMDiff_field hq]

variable [CompactSpace M]

/-- The crossed points whose orbit does not end at a zero of index two are dense. -/
theorem dense_setOf_crossed (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) :
    Dense {x | x ∈ IsFlowCut.crossed φ N.cut ∧
      ∀ p, IsLinearZero X p 2 → ¬Tendsto (fun t => φ t x) atTop (𝓝 p)} := by
  refine dense_setOf_crossed_of_limits hN (hX.isLyapunovFlow hf hN.isFlow).finite
    fun x hlo hhi => ?_
  obtain ⟨⟨a, ha, hta⟩, b, hb, htb⟩ := exists_limits hf hX hN.isFlow x
  obtain ⟨i, hi⟩ := hN.isLinearZero a ha
  obtain ⟨k, hk⟩ := hN.isLinearZero b hb
  refine (hN.isFlowCut.mem_crossed_iff hN.isFlow ha hb hta htb).2
    ⟨(hN.neg_iff a i hi).2 (by_contra fun h => hlo a i hi (by omega) hta),
    (hN.isFlowCut.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h => ?_⟩
  exact hhi b k hk (by have := (hN.neg_iff b k hk).1 h; omega) htb

/-- Through a crossed point there is a cut of the field, dividing the zeros as that of the node
does, which near the point is the function less its value. -/
theorem IsFieldNode.exists_cut_eq_sub (hN : IsFieldNode X φ N) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) {p : M} (hp : p ∈ IsFlowCut.crossed φ N.cut) :
    ∃ h, IsFlowCut X h ∧ (∀ q, X q = 0 → (h q < 0 ↔ N.cut q < 0)) ∧
      h =ᶠ[𝓝 p] fun x => f x - f p :=
  let ⟨h, hh, hz, _, he⟩ :=
    hN.exists_cut_eq_sub_of_finite hf.1 hX hf.finite_setOf_isCriticalPoint hp
  ⟨h, hh, hz, he⟩

end HandleCalculus.Cerf

end
