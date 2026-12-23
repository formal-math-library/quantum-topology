/-
The times during which the closed curves of a normal system run through its normal arcs.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Links2.Proofs.NormalCurve.System
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.SubCurve
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Published2.NormalCurve.Arcs
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The times of normal arcs

The normal arcs of a system are pieces of its closed curves.  Each arc is run through by one of
these curves, forwards or backwards, during an interval of times, and wherever an arc ends the
closed curve goes on with exactly one other arc.

## Main definitions

* `Published2.Links.NormalCurve.IsTimes γ α j u d`: the curve `γ (j p)` runs through the arc `α p`
  at the times `u p`, in the direction `d p`.

## Main results

* `Published2.Links.NormalCurve.exists_isTimes`: the arcs of a system have such times.
* `Published2.Links.NormalCurve.IsTimes.eq_of_end`: an end of an arc is determined by its time and
  the direction in which the arc starts there.
* `Published2.Links.NormalCurve.IsTimes.exists_mate`: the closed curve goes on at every end.
* `Published2.Links.NormalCurve.IsTimes.finite`: there are finitely many arcs.
-/

open scoped Manifold ContDiff Topology
open Set Surface Filter

namespace Published2.Links.NormalCurve

/-! ### Functions on the unit interval -/

section Line

/-- **Paths on a simple closed curve.**  A path on the curve `γ` is the image under `γ` of a path
of times. -/
theorem exists_time {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hγ : Continuous γ) (hper : Function.Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) {α : ℝ → X} (hα : ContinuousOn α (Icc 0 1))
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ range γ) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ (u t) = α t := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hg : Topology.IsClosedEmbedding hper.lift := by
    refine Continuous.isClosedEmbedding (continuous_coinduced_dom.2 hγ) fun x y hxy => ?_
    induction x using QuotientAddGroup.induction_on with | H s => ?_
    induction y using QuotientAddGroup.induction_on with | H t => ?_
    obtain ⟨k, rfl⟩ := hinj s t hxy
    refine (sub_eq_zero.1 ?_).symm
    exact (AddCircle.coe_sub (p := 1) (s + k) s).symm.trans
      ((AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩)
  choose! v hv using hsub
  let c : C(unitInterval, AddCircle (1 : ℝ)) := ⟨fun t => (v t : AddCircle (1 : ℝ)),
    hg.isInducing.continuous_iff.2 ((continuousOn_iff_continuous_domRestrict.1 hα).congr
      fun t => (hv t t.2).symm)⟩
  let u := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath c (v 0) rfl
  have hu : ∀ t, ((u t : ℝ) : AddCircle (1 : ℝ)) = v t := fun t =>
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts c (v 0) rfl) t
  refine ⟨IccExtend zero_le_one u, u.continuous.Icc_extend'.continuousOn, fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ ht, ← hv t ht]
  exact congrArg hper.lift (hu ⟨t, ht⟩)

/-- A path on the line which takes the values inside only once runs forwards or backwards. -/
theorem exists_direction {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hi : InjOn u (Ioo 0 1))
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, u t ≠ u 0) (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, u t ≠ u 1) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ StrictMonoOn (fun t => d * u t) (Icc 0 1) := by
  have h01 : u 0 ≠ u 1 := by
    intro h
    have hm : u (1 / 2) ≠ u 0 := h0 _ (by norm_num)
    set c := (u 0 + u (1 / 2)) / 2 with hc
    have hc' : c ≠ u 0 ∧ c ≠ u (1 / 2) := by
      constructor <;> intro h' <;> apply hm <;> rw [hc] at h' <;> linarith
    have hmem : c ∈ uIcc (u 0) (u (1 / 2)) := by
      rw [mem_uIcc]
      rcases le_total (u 0) (u (1 / 2)) with h' | h'
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hsc⟩ := intermediate_value_uIcc
      (hu.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))) hmem
    obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc (a := 1) (b := 1 / 2)
      (hu.mono (by rw [uIcc_of_ge (by norm_num)]; exact Icc_subset_Icc_left (by norm_num)))
      (h ▸ hmem)
    rw [uIcc_of_le (by norm_num)] at hs
    rw [uIcc_of_ge (by norm_num)] at ht
    have hs0 : s ≠ 0 := by rintro rfl; exact hc'.1 hsc.symm
    have hs1 : s ≠ 1 / 2 := by rintro rfl; exact hc'.2 hsc.symm
    have ht1 : t ≠ 1 := by rintro rfl; exact hc'.1 (htc.symm.trans h.symm)
    have hs2 : s < 1 / 2 := lt_of_le_of_ne hs.2 hs1
    have := hi (x₁ := s) (x₂ := t) ⟨lt_of_le_of_ne hs.1 hs0.symm, by linarith⟩
      ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩ (hsc.trans htc.symm)
    linarith [ht.1]
  have hinj : InjOn u (Icc 0 1) := by
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → u s ≠ u t := by
      intro s hs t ht hst h
      rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.2.eq_or_lt with rfl | ht1
      · exact h01 h
      · exact h0 t ⟨hst, ht1⟩ h.symm
      · exact h1 s ⟨hs0, hst⟩ h
      · exact hst.ne (hi ⟨hs0, hst.trans ht1⟩ ⟨hs0.trans hst, ht1⟩ h)
    intro s hs t ht h
    rcases lt_trichotomy s t with h' | h' | h'
    exacts [absurd h (key s hs t ht h'), h', absurd h.symm (key t ht s hs h')]
  rcases hu.strictMonoOn_of_injOn_Icc' zero_le_one hinj with h | h
  · exact ⟨1, .inl rfl, by simpa using h⟩
  · exact ⟨-1, .inr rfl, by simpa using h.neg⟩

/-- Two increasing functions on the unit interval with the same values at the ends differ by a
change of parameters. -/
theorem exists_orderIso {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hgm : StrictMonoOn g (Icc 0 1)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∃ h : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 1, f t = g (h t) := by
  have e : f '' Icc 0 1 = g '' Icc 0 1 := by
    rw [hf.image_Icc_of_monotoneOn zero_le_one hfm.monotoneOn,
      hg.image_Icc_of_monotoneOn zero_le_one hgm.monotoneOn, h0, h1]
  let φ := (hfm.orderIso f _).trans ((OrderIso.setCongr _ _ e).trans (hgm.orderIso g _).symm)
  refine ⟨φ, fun t => ?_⟩
  have : hgm.orderIso g _ (φ t) = OrderIso.setCongr _ _ e (hfm.orderIso f _ t) :=
    (hgm.orderIso g _).apply_symm_apply _
  exact (congrArg Subtype.val this).symm

/-- A change of parameters keeps the first end. -/
theorem coe_eq_zero_iff (κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1) (x : Icc (0 : ℝ) 1) :
    (κ x : ℝ) = 0 ↔ (x : ℝ) = 0 :=
  (Subtype.ext_iff (a2 := ⊥)).symm.trans ((map_eq_bot_iff κ).trans Subtype.ext_iff)

/-- A change of parameters keeps the second end. -/
theorem coe_eq_one_iff (κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1) (x : Icc (0 : ℝ) 1) :
    (κ x : ℝ) = 1 ↔ (x : ℝ) = 1 :=
  (Subtype.ext_iff (a2 := ⊤)).symm.trans ((map_eq_top_iff κ).trans Subtype.ext_iff)

/-- A change of parameters keeps the times between the ends. -/
theorem coe_mem_Ioo (κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1) {x : Icc (0 : ℝ) 1}
    (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) : (κ x : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne (κ x).2.1 fun h => hx.1.ne' ((coe_eq_zero_iff κ x).1 h.symm),
    lt_of_le_of_ne (κ x).2.2 fun h => hx.2.ne ((coe_eq_one_iff κ x).1 h)⟩

/-- Finitely many intervals of given lengths can be run through in the unit time, at unit speed
near the ends. -/
theorem exists_speed {P : Type*} [Finite P] {L : P → ℝ} (hL : ∀ p, 0 < L p) :
    ∃ (ρ : ℝ) (ψ : P → ℝ → ℝ), 0 < ρ ∧ ρ < 1 ∧ ∀ p, ContDiff ℝ ∞ (ψ p) ∧
      (∀ t, 0 < deriv (ψ p) t) ∧ (∀ t, t ≤ ρ → ψ p t = t) ∧
      ∀ t, 1 - ρ ≤ t → ψ p t = L p - (1 - t) := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p, 2 * ρ < L p := by
    rw [eventually_all]
    intro p
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hL p))] with ρ hρ
    linarith [hρ.2]
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have h2 : ∀ p, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ ρ → φ t = 1 * t + 0) ∧ ∀ t, 1 - ρ ≤ t → φ t = 1 * t + (L p - 1) := fun p =>
    SmoothReparam.exists_contDiff_deriv_pos_eq_affine (by linarith) one_pos one_pos
      (by linarith [hρ p])
  choose ψ h3 h4 h5 h6 using h2
  refine ⟨ρ, ψ, hρ0, by linarith, fun p => ⟨h3 p, h4 p, fun t ht => ?_, fun t ht => ?_⟩⟩
  · rw [h5 p t ht]; ring
  · rw [h6 p t ht]; ring

end Line

/-! ### The ends of the arcs -/

/-- The end `β` of an arc as a time. -/
def endTime : Bool → ℝ
  | false => 0
  | true => 1

/-- The direction in which an arc, run through in the direction `d`, starts at its end `β`. -/
def inward (d : ℝ) : Bool → ℝ
  | false => d
  | true => -d

theorem endTime_mem (β : Bool) : endTime β ∈ Icc (0 : ℝ) 1 := by
  cases β <;> simp [endTime]

variable {S : Type*} {F E P : Type*} {n : ℕ} {γ : Fin n → ℝ → S} {α : P → ℝ → S} {j : P → Fin n}
  {u : P → ℝ → ℝ} {d : P → ℝ}

/-- The closed curve `γ (j p)` runs through the arc `α p` at the times `u p`, forwards if `d p` is
`1` and backwards if `d p` is `-1`. -/
structure IsTimes (γ : Fin n → ℝ → S) (α : P → ℝ → S) (j : P → Fin n) (u : P → ℝ → ℝ)
    (d : P → ℝ) : Prop where
  /-- There are two directions. -/
  direction : ∀ p, d p = 1 ∨ d p = -1
  /-- The times change continuously. -/
  continuousOn : ∀ p, ContinuousOn (u p) (Icc 0 1)
  /-- The times run in the given direction. -/
  strictMonoOn : ∀ p, StrictMonoOn (fun t => d p * u p t) (Icc 0 1)
  /-- The closed curve runs through the arc. -/
  apply_eq : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, γ (j p) (u p t) = α p t

namespace IsTimes

theorem inward_eq (h : IsTimes γ α j u d) (p : P) (β : Bool) :
    inward (d p) β = 1 ∨ inward (d p) β = -1 := by
  rcases h.direction p with h | h <;> rw [h] <;> cases β <;> simp [inward]

/-- Seen from an end, the times inside an arc lie in the inward direction. -/
theorem inward_mul_pos (h : IsTimes γ α j u d) (p : P) (β : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < inward (d p) β * (u p t - u p (endTime β)) := by
  have h0 := h.strictMonoOn p (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have h1 := h.strictMonoOn p (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
  cases β <;> simp only [inward, endTime] at h0 h1 ⊢ <;> linarith

/-- The times between an end and a time inside an arc are times inside the arc. -/
theorem exists_eq_of_lt (h : IsTimes γ α j u d) (p : P) (β : Bool) {t c : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h0 : 0 < inward (d p) β * (c - u p (endTime β)))
    (h1 : inward (d p) β * (c - u p (endTime β)) < inward (d p) β * (u p t - u p (endTime β))) :
    ∃ s ∈ Ioo (0 : ℝ) 1, u p s = c := by
  have h2 := h.strictMonoOn p (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have h3 := h.strictMonoOn p (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
  have hc : d p * u p 0 < d p * c ∧ d p * c < d p * u p 1 := by
    cases β <;> simp only [inward, endTime] at h0 h1 h2 h3 <;> constructor <;> linarith
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc zero_le_one
    (continuousOn_const.mul (h.continuousOn p))
    (show d p * c ∈ Icc (d p * u p 0) (d p * u p 1) from ⟨hc.1.le, hc.2.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, ?_⟩
  · rintro rfl
    exact hc.1.ne hsc
  · rintro rfl
    exact hc.2.ne' hsc
  · exact mul_left_cancel₀ (by rcases h.direction p with h | h <;> rw [h] <;> norm_num) hsc

/-- **An end is determined by its time and its direction.** -/
theorem eq_of_end (h : IsTimes γ α j u d) (hα : ∀ i i', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      α i s = α i' t → i = i' ∧ s = t) (hper : ∀ i, Function.Periodic (γ i) 1) {q q' : P × Bool}
    (hj : j q.1 = j q'.1) {k : ℤ} (hk : u q'.1 (endTime q'.2) = u q.1 (endTime q.2) + k)
    (hdir : inward (d q.1) q.2 = inward (d q'.1) q'.2) : q = q' := by
  obtain ⟨p, β⟩ := q
  obtain ⟨p', β'⟩ := q'
  dsimp only at hj hk hdir
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- a time shortly behind the end lies inside both arcs
  have h1 := h.inward_mul_pos p β hm
  have h1' := h.inward_mul_pos p' β' hm
  set δ := inward (d p) β with hδ
  have hδδ : δ * δ = 1 := by
    rcases h.inward_eq p β with h | h <;> rw [hδ, h] <;> norm_num
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min h1 (hdir ▸ h1'))
  rw [lt_min_iff] at hx'
  obtain ⟨s, hs, hsx⟩ := h.exists_eq_of_lt p β (c := u p (endTime β) + δ * x) hm
    (by rw [← hδ]; linear_combination hx - x * hδδ)
    (by rw [← hδ]; linear_combination hx'.1 + x * hδδ)
  obtain ⟨t, ht, htx⟩ := h.exists_eq_of_lt p' β' (c := u p' (endTime β') + δ * x) hm
    (by rw [← hdir]; linear_combination hx - x * hδδ)
    (by rw [← hdir]; linear_combination hx'.2 + x * hδδ)
  obtain ⟨h3, rfl⟩ := hα p p' s hs t ht (by
    rw [← h.apply_eq _ s (Ioo_subset_Icc_self hs), ← h.apply_eq _ t (Ioo_subset_Icc_self ht), htx,
      hk, ← hj, add_right_comm, ← hsx]
    simpa using ((hper (j p)).int_mul k (u p s)).symm)
  subst h3
  refine Prod.ext rfl ?_
  have h5 := (h.strictMonoOn p).injOn (endTime_mem β') (endTime_mem β)
    (congrArg (d p * ·) (add_right_cancel (htx.symm.trans hsx)))
  cases β <;> cases β' <;> first | rfl | exact absurd h5 (by simp [endTime])

end IsTimes

/-! ### The arcs of a normal system -/

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {T : Surface.IdealTriangulation S F E}

/-- The points of a normal arc on the edges are its ends. -/
theorem mem_edges_iff {f : F} {α : ℝ → S} (h : Published2.NormalCurve.IsFaceArc (𝓡∂ 2) T f α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : α t ∈ ⋃ e, T.edgeSet e ↔ t = 0 ∨ t = 1 := by
  obtain ⟨k, l, η, -, -, hf, hpos, h0, h1⟩ := h.exists_passage
  rw [mem_iUnion, ← hf t ht]
  constructor
  · rintro ⟨e, he⟩
    by_contra! h'
    exact T.faceMap_notMem_edgeSet_of_pos
      (hpos t ⟨lt_of_le_of_ne ht.1 h'.1.symm, lt_of_le_of_ne ht.2 h'.2⟩) e he
  · rintro (rfl | rfl)
    exacts [⟨_, T.faceMap_mem_edgeSet h0⟩, ⟨_, T.faceMap_mem_edgeSet h1⟩]

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A normal system has finitely many points on the edges. -/
theorem finite_edgePoints (hγ : Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) T γ) :
    ((⋃ j, range (γ j)) ∩ ⋃ e, T.edgeSet e).Finite :=
  IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet (isNormalSystem_iff.2 hγ).1
    (isNormalSystem_iff.2 hγ).3

/-- **There are finitely many arcs**: each of them starts at one of the finitely many points on the
edges, and at most two of them start at the same point. -/
theorem IsTimes.finite (h : IsTimes γ α j u d) (hα : Published2.NormalCurve.IsArcSystem (𝓡∂ 2) T α)
    (hγ : Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) T γ)
    (hr : ⋃ j, range (γ j) = ⋃ i, α i '' Icc 0 1) : Finite P := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine finite_univ_iff.1 (Finite.of_finite_image (f := fun p => (α p 0, d p))
    (((finite_edgePoints hγ).prod (toFinite {1, -1})).subset ?_) fun p _ p' _ hp => ?_)
  · rintro _ ⟨p, -, rfl⟩
    obtain ⟨f, hf⟩ := hα.exists_isFaceArc p
    exact ⟨⟨hr ▸ mem_iUnion.2 ⟨p, mem_image_of_mem _ h0⟩, (mem_edges_iff hf h0).2 (.inl rfl)⟩,
      h.direction p⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    rw [← h.apply_eq p 0 h0, ← h.apply_eq p' 0 h0] at h1
    obtain ⟨hj, k, hk⟩ := hγ.eq_of_apply_eq _ _ _ _ h1
    exact congrArg Prod.fst (h.eq_of_end hα.eq_of_apply_eq hγ.periodic (q := (p, false))
      (q' := (p', false)) hj hk h2)

variable [T2Space S]

/-- **The arcs on the closed curves.**  Each arc of a system is run through, forwards or backwards,
by one of the closed curves which the arcs form. -/
theorem exists_isTimes (h : Published2.NormalCurve.IsArcSystem (𝓡∂ 2) T α)
    (hγ : Published2.NormalCurve.IsCurveSystem (𝓡∂ 2) γ)
    (hr : ⋃ j, range (γ j) = ⋃ i, α i '' Icc 0 1) : ∃ j u d, IsTimes γ α j u d := by
  have key : ∀ p, ∃ (j : Fin n) (u : ℝ → ℝ) (d : ℝ), (d = 1 ∨ d = -1) ∧
      ContinuousOn u (Icc 0 1) ∧ StrictMonoOn (fun t => d * u t) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ j (u t) = α p t := by
    intro p
    obtain ⟨f, hf⟩ := h.exists_isFaceArc p
    have hc : ContinuousOn (α p) (Icc 0 1) := hf.contMDiffOn.continuousOn
    obtain ⟨j, hj⟩ := TangleB.exists_subset_of_isPreconnected (isPreconnected_Icc.image _ hc)
      ((nonempty_Icc.2 zero_le_one).image _) (C := fun j => range (γ j))
      (fun j => (isCurveSystem_iff.2 hγ).isClosed_range j)
      (fun i j hij => disjoint_left.2 (by
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact hij (hγ.eq_of_apply_eq j i t s ht).1.symm))
      (hr ▸ subset_iUnion (fun i => α i '' Icc 0 1) p)
    obtain ⟨u, hu, huα⟩ := exists_time (hγ.contMDiff j).continuous (hγ.periodic j)
      (fun s t hst => (hγ.eq_of_apply_eq j j s t hst).2) hc fun t ht => hj (mem_image_of_mem _ ht)
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, α p s ∈ ⋃ e, T.edgeSet e →
        u t ≠ u s := by
      intro t ht s hs hse hts
      rw [← huα s hs, ← hts, huα t (Ioo_subset_Icc_self ht),
        mem_edges_iff hf (Ioo_subset_Icc_self ht)] at hse
      rcases hse with rfl | rfl
      exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
    obtain ⟨d, hd, hmono⟩ := exists_direction hu (fun s hs t ht hst =>
        (h.eq_of_apply_eq p p s hs t ht (by
          rw [← huα s (Ioo_subset_Icc_self hs), ← huα t (Ioo_subset_Icc_self ht), hst])).2)
      (fun t ht => hne t ht 0 h01.1 ((mem_edges_iff hf h01.1).2 (.inl rfl)))
      (fun t ht => hne t ht 1 h01.2 ((mem_edges_iff hf h01.2).2 (.inr rfl)))
    exact ⟨j, u, d, hd, hu, hmono, huα⟩
  choose j u d h1 h2 h3 h4 using key
  exact ⟨j, u, d, h1, h2, h3, h4⟩

/-- A curve of a normal system meets the edges at isolated times. -/
theorem eventually_notMem (hγ : Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) T γ)
    (i : Fin n) (v : ℝ) : ∀ᶠ t in 𝓝[≠] v, γ i t ∉ ⋃ e, T.edgeSet e := by
  have h1 := (hγ.contMDiff i).continuous.continuousAt.eventually_mem
    (((finite_edgePoints hγ).sdiff (t := {γ i v})).isClosed.isOpen_compl.mem_nhds (x := γ i v)
      fun h => h.2 rfl)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds v one_pos)] with t ht htv hball hmem
  refine ht ⟨⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, hmem⟩, fun h => htv ?_⟩
  obtain ⟨-, k, hk⟩ := hγ.eq_of_apply_eq i i t v h
  rw [Metric.mem_ball, Real.dist_eq, hk, sub_add_cancel_left, abs_neg] at hball
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hball)
  simp [hk, this]

namespace IsTimes

/-- **The closed curve goes on at every end**, with an arc which starts there in the opposite
direction. -/
theorem exists_mate (h : IsTimes γ α j u d)
    (hα : ∀ p, ∃ f, Published2.NormalCurve.IsFaceArc (𝓡∂ 2) T f (α p))
    (hγ : Published2.NormalCurve.IsNormalSystem (𝓡∂ 2) T γ)
    (hr : ⋃ j, range (γ j) = ⋃ i, α i '' Icc 0 1) (q : P × Bool) :
    ∃ q' : P × Bool, j q'.1 = j q.1 ∧
      (∃ k : ℤ, u q'.1 (endTime q'.2) = u q.1 (endTime q.2) + k) ∧
      inward (d q'.1) q'.2 = -inward (d q.1) q.2 := by
  set v := u q.1 (endTime q.2) with hv'
  set δ := inward (d q.1) q.2 with hδ
  have hδ1 : δ = 1 ∨ δ = -1 := h.inward_eq _ _
  have hδδ : δ * δ = 1 := by rcases hδ1 with h | h <;> rw [h] <;> norm_num
  have hend : ∀ p β, γ (j p) (u p (endTime β)) ∈ ⋃ e, T.edgeSet e := by
    intro p β
    obtain ⟨f, hf⟩ := hα p
    rw [h.apply_eq _ _ (endTime_mem _), mem_edges_iff hf (endTime_mem _)]
    cases β <;> simp [endTime]
  have hper : ∀ (i : Fin n) (x : ℝ) (k : ℤ), γ i (x + k) = γ i x := fun i x k => by
    simpa using (hγ.periodic i).int_mul k x
  -- just before the end the closed curve does not meet the edges
  obtain ⟨ε, hε, hεe⟩ : ∃ ε > 0, ∀ x, 0 < x → x ≤ ε →
      γ (j q.1) (v - δ * x) ∉ ⋃ e, T.edgeSet e := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_notMem hγ (j q.1) v)
    refine ⟨ε / 2, half_pos hε, fun x hx hxε => h ⟨?_, fun h' => ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul]
      rcases hδ1 with h | h <;> rw [h] <;> simp [abs_of_pos hx] <;> linarith
    · have h' : δ * x = 0 := by simpa using h'
      rcases hδ1 with h | h <;> rw [h] at h' <;> linarith
  -- an arc contains this point of the curve
  obtain ⟨p, hp⟩ := mem_iUnion.1 (hr ▸ mem_iUnion.2 ⟨j q.1, mem_range_self (v - δ * ε)⟩ :
    γ (j q.1) (v - δ * ε) ∈ ⋃ i, α i '' Icc 0 1)
  obtain ⟨t, ht, htα⟩ := hp
  obtain ⟨f, hf⟩ := hα p
  have hεt := hεe ε hε le_rfl
  rw [← htα, mem_edges_iff hf ht, not_or] at hεt
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hεt.1), lt_of_le_of_ne ht.2 hεt.2⟩
  rw [← h.apply_eq p t ht] at htα
  obtain ⟨hj, k, hk⟩ := hγ.eq_of_apply_eq _ _ _ _ htα.symm
  -- its end in the direction of the given end is the end looked for
  obtain ⟨β, hβ⟩ : ∃ β, inward (d p) β = -δ := by
    rcases h.direction p with h | h <;> rcases hδ1 with h' | h' <;> rw [h, h']
    exacts [⟨true, rfl⟩, ⟨false, by simp [inward]⟩, ⟨false, rfl⟩, ⟨true, rfl⟩]
  refine ⟨(p, β), hj.symm, ⟨k, ?_⟩, hβ⟩
  have h1 := h.inward_mul_pos p β ht'
  rw [hβ, hk] at h1
  show u p (endTime β) = v + k
  set w := u p (endTime β) with hw
  have h2 : δ * w = δ * (v + k) := by
    rcases lt_trichotomy (δ * w) (δ * (v + k)) with h' | h' | h'
    · refine absurd (hend p β) ?_
      have h3 := hεe (δ * (v + k) - δ * w) (by linarith) (by linear_combination h1 + ε * hδδ)
      rw [← hper _ _ k, hj] at h3
      convert h3 using 3
      linear_combination (v + k - w) * hδδ
    · exact h'
    · obtain ⟨s, hs, hsv⟩ := h.exists_eq_of_lt p β (c := v + k) ht'
        (by rw [hβ]; linarith) (by rw [hβ, hk]; linear_combination hε - ε * hδδ)
      refine absurd (hend q.1 q.2) ?_
      rw [← hv', ← hper _ _ k, hj, ← hsv, h.apply_eq p s (Ioo_subset_Icc_self hs),
        mem_edges_iff hf (Ioo_subset_Icc_self hs)]
      rintro (rfl | rfl)
      exacts [lt_irrefl _ hs.1, lt_irrefl _ hs.2]
  exact mul_left_cancel₀ (by rcases hδ1 with h | h <;> rw [h] <;> norm_num) h2

end IsTimes

end Published2.Links.NormalCurve
