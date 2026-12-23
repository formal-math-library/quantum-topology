/-
A simple loop that carries a given invariant of loops.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Simple loops with a given property

The paths of a manifold have values in a group, multiplicative and invariant under homotopies.  If
some loop has a value other than one, then so has a simple loop.

The sets in which the value of a path depends on its end points alone grow by one disc after
another, if the simple loops have value one: an arc from the disc to itself leaves the disc finitely
often, and each time it closes up to a simple loop in the disc.

## Main results

* `IsPathHom.exists_simple_loop`
-/

open Set Filter Topology unitInterval

namespace FurtherProofs.TautFoliation

variable {X V G : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- Values of the paths of a space in a group that are multiplicative and invariant under
homotopies. -/
structure IsPathHom (τ : ∀ ⦃a b : X⦄, Path a b → G) : Prop where
  trans {a b c : X} (p : Path a b) (q : Path b c) : τ (p.trans q) = τ p * τ q
  eq_of_homotopic {a b : X} {p q : Path a b} : p.Homotopic q → τ p = τ q

/-- The values of the paths in `U` are the quotients of the values of `f` at their end points. -/
def IsPotential (τ : ∀ ⦃a b : X⦄, Path a b → G) (f : X → G) (U : Set X) : Prop :=
  ∀ ⦃a b : X⦄ (p : Path a b), range p ⊆ U → f a * τ p = f b

variable {τ : ∀ ⦃a b : X⦄, Path a b → G} {U : Set X} {f : X → G} {a b : X}

/-- Two arcs with common ends that do not meet otherwise form a simple loop. -/
theorem injOn_trans {p : Path a b} {q : Path b a} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : range p ∩ range q ⊆ {a, b}) : InjOn (p.trans q) {1}ᶜ := by
  have key : ∀ s t : I, (s : ℝ) ≤ 1 / 2 → ¬ (t : ℝ) ≤ 1 / 2 → t ≠ 1 →
      p.trans q s ≠ p.trans q t := fun s t hs ht h1 he => by
    rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at he
    rcases h ⟨⟨_, he⟩, mem_range_self _⟩ with h | h
    · refine h1 (Subtype.ext ?_)
      have := congrArg Subtype.val (hq (h.trans q.target.symm))
      simp only [Icc.coe_one] at this ⊢
      linarith
    · have := congrArg Subtype.val (hq (h.trans q.source.symm))
      simp only [Icc.coe_zero] at this
      exact ht (by linarith)
  intro s hs t ht he
  by_cases h1 : (s : ℝ) ≤ 1 / 2 <;> by_cases h2 : (t : ℝ) ≤ 1 / 2
  · rw [Path.trans_apply, Path.trans_apply, dif_pos h1, dif_pos h2] at he
    have := congrArg Subtype.val (hp he)
    exact Subtype.ext (by simpa using this)
  · exact absurd he (key s t h1 h2 ht)
  · exact absurd he.symm (key t s h2 h1 hs)
  · rw [Path.trans_apply, Path.trans_apply, dif_neg h1, dif_neg h2] at he
    have := congrArg Subtype.val (hq he)
    exact Subtype.ext (by simpa using this)

omit [Group G] in
theorem cast_eq {a' b' : X} (p : Path a b) (ha : a' = a) (hb : b' = b) :
    τ (p.cast ha hb) = τ p := by
  subst ha hb
  rfl

omit [NormedSpace ℝ V] in
/-- A path in a disc is the image of a path of the plane. -/
theorem exists_map_eq {j : V → X} (hj : IsOpenEmbedding j) {u v : V} (p : Path (j u) (j v))
    (hp : range p ⊆ range j) : ∃ q : Path u v, q.map hj.continuous = p := by
  let e := hj.isEmbedding.toHomeomorph
  refine ⟨⟨⟨fun t => e.symm ⟨p t, hp (mem_range_self t)⟩, by fun_prop⟩, ?_, ?_⟩, ?_⟩
  · refine e.injective (Subtype.ext ?_)
    simp [e]
  · refine e.injective (Subtype.ext ?_)
    simp [e]
  · ext t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p t, hp (mem_range_self t)⟩)

omit [Group G] in
/-- Two points of an open subset of a manifold that are joined by a path are joined by an arc. -/
theorem exists_injective_path [T2Space X]
    (hX : ∀ x : X, ∃ j : V → X, IsOpenEmbedding j ∧ x ∈ range j) (hU : IsOpen U) (w : Path a b)
    (hw : range w ⊆ U) (hab : a ≠ b) : ∃ c : Path a b, Function.Injective c ∧ range c ⊆ U := by
  have key : a = b ∨ ∃ A ⊆ U, Jordan.IsArc A a b := by
    refine (isPreconnected_range w.continuous).induction₂'
      (fun x y => x = y ∨ ∃ A ⊆ U, Jordan.IsArc A x y) (fun x hx => ?_) (fun x y z _ _ _ h h' => ?_)
      ⟨0, w.source⟩ ⟨1, w.target⟩
    · obtain ⟨j, hj, u, rfl⟩ := hX x
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hj.continuous) u (hw hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hj.isOpenMap.image_mem_nhds
        (Metric.ball_mem_nhds u hr))]
      rintro _ ⟨v, hv, rfl⟩
      by_cases huv : u = v
      · exact ⟨.inl (congrArg j huv), .inl (congrArg j huv.symm)⟩
      have harc := (Jordan.isArc_segment huv).image hj.continuous.continuousOn hj.injective.injOn
      have hsub : j '' segment ℝ u v ⊆ U := image_subset_iff.2
        (((convex_ball u r).segment_subset (Metric.mem_ball_self hr) hv).trans hball)
      exact ⟨.inr ⟨_, hsub, harc⟩, .inr ⟨_, hsub, harc.symm⟩⟩
    · obtain rfl | ⟨A, hA, hAarc⟩ := h
      · exact h'
      obtain rfl | ⟨B, hB, hBarc⟩ := h'
      · exact .inr ⟨A, hA, hAarc⟩
      by_cases hxz : x = z
      · exact .inl hxz
      obtain ⟨C, hC, hCarc⟩ := hAarc.exists_subset_union hBarc hxz
      exact .inr ⟨C, hC.trans (union_subset hA hB), hCarc⟩
  obtain ⟨A, hA, γ, hγ, hi, rfl, rfl, rfl⟩ := key.resolve_left hab
  refine ⟨⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 hγ⟩, rfl, rfl⟩,
    fun s t h => Subtype.ext (hi s.2 t.2 h), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hA (mem_image_of_mem γ t.2)

namespace IsPathHom

variable (hτ : IsPathHom τ)
include hτ

theorem refl (a : X) : τ (Path.refl a) = 1 := by
  have h := hτ.trans (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  exact mul_eq_left.1 h.symm

theorem symm (p : Path a b) : τ p.symm = (τ p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hτ.trans, ← hτ.refl a]
  exact hτ.eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm p).symm⟩

theorem subpath_mul (p : Path a b) (r s t : I) :
    τ (p.subpath r s) * τ (p.subpath s t) = τ (p.subpath r t) := by
  rw [← hτ.trans]
  exact hτ.eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath p r s t⟩

/-- Local quotients of values are global ones. -/
theorem isPotential_of_forall (h : ∀ z ∈ U, ∃ W ∈ 𝓝 z, IsPotential τ f W) : IsPotential τ f U := by
  intro a b p hp
  have hl : IsLocallyConstant fun t => f a * τ (p.subpath 0 t) * (f (p t))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      obtain ⟨W, hW, hf⟩ := h (p t) (hp (mem_range_self t))
      have hu : Tendsto (fun s => uIcc t s) (𝓝 t) (𝓝 t).smallSets :=
        tendsto_const_nhds.uIcc tendsto_id
      filter_upwards [hu.eventually (eventually_smallSets.2 ⟨_, p.continuous.continuousAt hW,
        fun _ h => h⟩)] with s hs
      rw [← hτ.subpath_mul p 0 t s, ← hf (p.subpath t s) (by
        rw [p.range_subpath]
        exact image_subset_iff.2 hs)]
      group
  have h := hl.apply_eq_of_preconnectedSpace 0 1
  rw [Path.subpath_self, hτ.refl, Path.subpath_zero_one, cast_eq (τ := τ), p.source, p.target,
    mul_one, mul_inv_cancel, eq_comm, mul_inv_eq_one] at h
  exact h

/-- In a disc the value of a path depends on its end points alone. -/
theorem exists_isPotential_range {j : V → X} (hj : IsOpenEmbedding j) :
    ∃ f, IsPotential τ f (range j) := by
  refine ⟨Function.extend j (fun v => τ ((Path.segment 0 v).map hj.continuous)) 1,
    fun a b p hp => ?_⟩
  obtain ⟨u, rfl⟩ : a ∈ range j := hp ⟨0, p.source⟩
  obtain ⟨v, rfl⟩ : b ∈ range j := hp ⟨1, p.target⟩
  obtain ⟨q, rfl⟩ := exists_map_eq hj p hp
  rw [hj.injective.extend_apply, hj.injective.extend_apply, ← hτ.trans, ← Path.map_trans]
  exact hτ.eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨j, hj.continuous⟩)

/-- If the simple loops have value one, then an arc from a disc to itself has the same value as the
paths of the disc. -/
theorem mul_eq_of_injective [T2Space X] [ProperSpace V]
    (h1 : ∀ ⦃a : X⦄ (w : Path a a), InjOn w {1}ᶜ → τ w = 1) {j : V → X} (hj : IsOpenEmbedding j)
    (hf : IsPotential τ f (range j)) {c : Path a b} (hc : Function.Injective c)
    (ha : a ∈ range j) (hb : b ∈ range j) : f a * τ c = f b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  set B := j '' Metric.closedBall 0 (max ‖u‖ ‖v‖)
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hj.continuous).isClosed
  have hBj : B ⊆ range j := image_subset_range _ _
  let P : I → Prop := fun t => f (c 0) * τ (c.subpath 0 t) = f (c t)
  have hP (t : I) (ht : c t ∈ B) : ∀ᶠ s in 𝓝 t, (P s ↔ P t) := by
    have hu : Tendsto (fun s => uIcc t s) (𝓝 t) (𝓝 t).smallSets :=
      tendsto_const_nhds.uIcc tendsto_id
    filter_upwards [hu.eventually (eventually_smallSets.2 ⟨_, c.continuous.continuousAt
      (hj.isOpen_range.mem_nhds (hBj ht)), fun _ h => h⟩)] with s hs
    have h := hf (c.subpath t s) (by
      rw [c.range_subpath]
      exact image_subset_iff.2 hs)
    show f (c 0) * τ (c.subpath 0 s) = f (c s) ↔ f (c 0) * τ (c.subpath 0 t) = f (c t)
    rw [← hτ.subpath_mul c 0 t s, ← h, ← mul_assoc, mul_left_inj]
  have hcl (Q : I → Prop) (hQ : ∀ t, c t ∈ B → ∀ᶠ s in 𝓝 t, (Q s ↔ Q t)) :
      IsCompact {t | c t ∈ B ∧ Q t} := by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_))
    by_cases h : c t ∈ B
    · filter_upwards [hQ t h] with s hs hs'
      exact ht ⟨h, hs.1 hs'.2⟩
    · filter_upwards [c.continuous.continuousAt (hB.isOpen_compl.mem_nhds h)] with s hs hs'
      exact hs hs'.1
  suffices h : P 1 by
    have h' : f (c 0) * τ (c.subpath 0 1) = f (c 1) := h
    rwa [Path.subpath_zero_one, cast_eq (τ := τ), c.source, c.target] at h'
  have hBs : c 0 ∈ B ∧ c 1 ∈ B := by
    rw [c.source, c.target]
    exact ⟨⟨u, by simp, rfl⟩, v, by simp, rfl⟩
  by_contra h
  obtain ⟨s', ⟨hs'B, hs'P⟩, hs'⟩ := (hcl (fun t => ¬ P t) fun t ht => (hP t ht).mono fun s hs =>
    not_congr hs).exists_isLeast ⟨1, hBs.2, h⟩
  obtain ⟨s, ⟨⟨hsB, hsP⟩, hss'⟩, hs⟩ := ((hcl P hP).inter_right (isClosed_Iic (a := s'))
    ).exists_isGreatest ⟨0, ⟨hBs.1, by simp [P, hτ.refl]⟩, s'.2.1⟩
  have hne : s ≠ s' := fun h => hs'P (h ▸ hsP)
  obtain ⟨w, hw, hws⟩ := hsB
  obtain ⟨w', hw', hws'⟩ := hs'B
  let k : Path (c s') (c s) := ((Path.segment w' w).map hj.continuous).cast hws'.symm hws.symm
  have hkB : range k ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact mem_image_of_mem j ((convex_closedBall 0 _).segment_subset hw' hw
      (Path.range_segment w' w ▸ mem_range_self t))
  have hloop := h1 ((c.subpath s s').trans k) (injOn_trans (hc.comp fun r t h => ?_)
    (hj.injective.comp (Path.segment_injective_of_ne fun h => hne (hc ?_))) ?_)
  · refine hs'P ?_
    have hk := hf k (hkB.trans hBj)
    rw [hτ.trans] at hloop
    show f (c 0) * τ (c.subpath 0 s') = f (c s')
    rw [← hτ.subpath_mul c 0 s s', ← mul_assoc, show f (c 0) * τ (c.subpath 0 s) = f (c s) from hsP,
      ← hk, mul_assoc, mul_eq_one_comm.1 hloop, mul_one]
  · have h' := congrArg Subtype.val h
    rw [Icc.coe_convexComb, Icc.coe_convexComb] at h'
    refine Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 (Subtype.coe_injective.ne hne)) ?_)
    linarith
  · rw [← hws, ← hws', h]
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    have h' : Icc.convexComb s s' t ∈ Icc s s' :=
      ⟨Icc.le_convexComb hss' t, Icc.convexComb_le hss' t⟩
    by_cases hr : P (Icc.convexComb s s' t)
    · exact .inl (congrArg c ((hs ⟨⟨hkB ht, hr⟩, h'.2⟩).antisymm h'.1))
    · exact .inr (congrArg c (h'.2.antisymm (hs' ⟨hkB ht, hr⟩)))

/-- If the simple loops have value one, then a disc may be added to an open set in which the value
of a path depends on its end points alone. -/
theorem exists_isPotential_union [T2Space X] [ProperSpace V]
    (hX : ∀ x : X, ∃ j : V → X, IsOpenEmbedding j ∧ x ∈ range j)
    (h1 : ∀ ⦃a : X⦄ (w : Path a a), InjOn w {1}ᶜ → τ w = 1) (hU : IsOpen U)
    (hf : IsPotential τ f U) {j : V → X} (hj : IsOpenEmbedding j) :
    ∃ f', IsPotential τ f' (U ∪ range j) := by
  obtain ⟨g, hg⟩ := hτ.exists_isPotential_range hj
  have key {a b : X} (w : Path a b) (hw : range w ⊆ U) (ha : a ∈ range j) (hb : b ∈ range j) :
      g a * τ w = g b := by
    obtain rfl | hab := eq_or_ne a b
    · rw [mul_eq_left.1 (hf w hw), mul_one]
    obtain ⟨c, hc, hcU⟩ := exists_injective_path hX hU w hw hab
    rw [← hτ.mul_eq_of_injective h1 hj hg hc ha hb,
      mul_left_cancel ((hf w hw).trans (hf c hcU).symm)]
  have htr {a b c : X} {p : Path a b} {q : Path b c} (hp : range p ⊆ U) (hq : range q ⊆ U) :
      range (p.trans q) ⊆ U := by
    rw [Path.trans_range]
    exact union_subset hp hq
  have hsy {a b : X} {p : Path a b} (hp : range p ⊆ U) : range p.symm ⊆ U := by
    rwa [Path.symm_range]
  have hv (z : X) : ∃ v, (∀ d ∈ range j, ∀ w : Path z d, range w ⊆ U → v * τ w = g d) ∧
      (z ∈ range j → v = g z) ∧ ((∀ d ∈ range j, ∀ w : Path z d, ¬ range w ⊆ U) →
        z ∉ range j → v = f z) := by
    by_cases hz : z ∈ range j
    · exact ⟨g z, fun d hd w hw => key w hw hz hd, fun _ => rfl, fun _ h => absurd hz h⟩
    by_cases h : ∃ d ∈ range j, ∃ w : Path z d, range w ⊆ U
    · obtain ⟨d, hd, w, hw⟩ := h
      refine ⟨g d * (τ w)⁻¹, fun d' hd' w' hw' => ?_, fun h => absurd h hz,
        fun h => absurd hw (h d hd w)⟩
      rw [mul_assoc, ← hτ.symm, ← hτ.trans]
      exact key _ (htr (hsy hw) hw') hd hd'
    · push Not at h
      exact ⟨f z, fun d hd w hw => absurd hw (h d hd w), fun h => absurd h hz, fun _ _ => rfl⟩
  choose f' h2 h3 h4 using hv
  refine ⟨f', hτ.isPotential_of_forall fun z hz => ?_⟩
  rcases hz with hz | hz
  · refine ⟨U, hU.mem_nhds hz, fun a b p hp => ?_⟩
    by_cases h : ∃ d ∈ range j, ∃ w : Path b d, range w ⊆ U
    · obtain ⟨d, hd, w, hw⟩ := h
      refine mul_right_cancel (b := τ w) ?_
      rw [h2 b d hd w hw, mul_assoc, ← hτ.trans, h2 a d hd _ (htr hp hw)]
    · push Not at h
      rw [h4 b h fun hb => h b hb (Path.refl b) ?_, h4 a (fun d hd w hw => h d hd _
        (htr (hsy hp) hw)) fun ha => h a ha _ (hsy hp), hf p hp]
      rintro _ ⟨t, rfl⟩
      exact hp ⟨1, p.target⟩
  · refine ⟨range j, hj.isOpen_range.mem_nhds hz, fun a b p hp => ?_⟩
    rw [h3 a (hp ⟨0, p.source⟩), h3 b (hp ⟨1, p.target⟩), hg p hp]

/-- **Simple loops with a given property.**  If the value of some loop of a manifold is not one,
then neither is the value of some simple loop. -/
theorem exists_simple_loop [T2Space X] [ProperSpace V]
    (hX : ∀ x : X, ∃ j : V → X, IsOpenEmbedding j ∧ x ∈ range j) (δ : Path a a) (hδ : τ δ ≠ 1) :
    ∃ (b : X) (w : Path b b), InjOn w {1}ᶜ ∧ τ w ≠ 1 := by
  by_contra! h1
  choose j hj hxj using hX
  have key (t : Finset X) : ∃ f, IsPotential τ f (⋃ x ∈ t, range (j x)) := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨1, fun a b p hp => absurd (hp ⟨0, p.source⟩) (by simp)⟩
    | insert x t _ ih =>
      obtain ⟨f, hf⟩ := ih
      rw [Finset.set_biUnion_insert, union_comm]
      exact hτ.exists_isPotential_union (fun x => ⟨j x, hj x, hxj x⟩) h1
        (isOpen_biUnion fun x _ => (hj x).isOpen_range) hf (hj x)
  obtain ⟨t, ht⟩ := (isCompact_range δ.continuous).elim_finite_subcover (fun x => range (j x))
    (fun x => (hj x).isOpen_range) fun x _ => mem_iUnion.2 ⟨x, hxj x⟩
  obtain ⟨f, hf⟩ := key t
  exact hδ (mul_eq_left.1 (hf δ ht))

end IsPathHom

end FurtherProofs.TautFoliation
