/-
Maps which squeeze the ends of a manifold.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic

/-!
# Squeezing the ends of a manifold

A change of the time on the cylindrical ends of a manifold is extended by the identity.  In this way
the manifold is mapped to the part of it where the times are bounded, by a local diffeomorphism.

## Main definition

* `FurtherProofs.MonopoleKnot.latePart e r`: the points of the ends `e` at the times from `r` on.

## Main results

* `FurtherProofs.MonopoleKnot.exists_changeOfTime`: changes of the time.
* `FurtherProofs.MonopoleKnot.exists_squeeze`: the map to the part with bounded times.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : Type*} {Z : κ → FramedSlice} {ε : κ → ℝ}
  (e : ∀ k, (Z k).EndOf T (ε k)) {r s : ℝ}

/-- The points of the ends at the times from `r` on. -/
def latePart (r : ℝ) : Set M := {x | ∃ k t y, r ≤ t ∧ (e k).map (ε k * t, y) = x}

variable {e} in
/-- Later parts are smaller. -/
theorem latePart_anti (h : r ≤ s) : latePart e s ⊆ latePart e r := by
  rintro _ ⟨k, t, y, ht, rfl⟩
  exact ⟨k, t, y, h.trans ht, rfl⟩

/-- Functions on disjoint sets make up one. -/
theorem exists_eqOn_of_pairwise_disjoint {α β : Type*} {A : κ → Set α}
    (hA : Pairwise (onFun Disjoint A)) (f : κ → α → β) (g : α → β) :
    ∃ F : α → β, (∀ k, EqOn F (f k) (A k)) ∧ EqOn F g (⋃ k, A k)ᶜ := by
  classical
  refine ⟨fun x => if h : ∃ k, x ∈ A k then f h.choose x else g x, fun k x hx => ?_, fun x hx =>
    dif_neg fun h => hx (mem_iUnion.2 h)⟩
  have h : ∃ k, x ∈ A k := ⟨k, hx⟩
  have h1 : h.choose = k := by_contra fun h1 => (hA h1).notMem_of_mem_left h.choose_spec hx
  simp only [dif_pos h]
  rw [h1]

/-- A change of the time on a cylinder. -/
private theorem exists_time_cylinder {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    {a : ℝ} (ha : a * a = 1) (Y : FramedSlice) :
    ∃ τ : OpenPartialHomeomorph (ℝ × Y.Slice) (ℝ × Y.Slice), τ.source = univ ∧
      (∀ p, τ p = (a * f (a * p.1), p.2)) ∧ Y.metric.cylinder.IsPositive Y.metric.cylinder τ := by
  have h1 : ContDiff ℝ ∞ fun t => a * f (a * t) :=
    contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
  have h2 (t : ℝ) : 0 < deriv (fun t => a * f (a * t)) t := by
    have h2 := (hf.differentiable (by simp) (a * t)).hasDerivAt
    refine (hd (a * t)).trans_eq
      (((h2.comp t ((hasDerivAt_id t).const_mul a)).const_mul a).deriv.trans ?_).symm
    rw [mul_one, mul_comm, mul_assoc, ha, mul_one]
  obtain ⟨τ, hτ, -, h3, h4⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    h1.contDiffOn fun t _ => h2 t
  refine ⟨τ.prod (.refl _), ?_, fun p => congrArg (·, p.2) (congrFun h3 p.1),
    MetricFrame.isPositive_prod (h3 ▸ h1.contDiffOn) h4 contMDiff_id.contMDiffOn
      contMDiff_id.contMDiffOn fun t _ y _ => ⟨1, ?_, fun i => ?_⟩⟩
  · simp [hτ]
  · rw [h3, Matrix.det_one, mul_one]
    exact h2 t
  · show mfderiv (𝓡 3) (𝓡 3) id y (Y.metric.frame i y) = _
    rw [mfderiv_id]
    simp [Matrix.one_apply]
    rfl

variable {e} (hε : ∀ k, ε k * ε k = 1)
include hε

/-- The points of an end are those at positive times. -/
theorem map_mem_source_iff {k : κ} {t : ℝ} {y : (Z k).Slice} :
    (ε k * t, y) ∈ (e k).map.source ↔ 0 < t := by
  rw [(e k).mem_source_map, ← mul_assoc, hε, one_mul]

/-- The late parts belong to the ends. -/
theorem latePart_subset (hr : 0 < r) : latePart e r ⊆ ⋃ k, (e k).map.target := by
  rintro _ ⟨k, t, y, ht, rfl⟩
  exact mem_iUnion.2 ⟨k, (e k).map.map_source ((map_mem_source_iff hε).2 (hr.trans_le ht))⟩

variable (he : Pairwise (onFun Disjoint fun k => (e k).map.target))
include he

/-- The points of an end at late times. -/
theorem map_mem_latePart_iff (hr : 0 < r) {k : κ} {p : ℝ × (Z k).Slice}
    (hp : p ∈ (e k).map.source) : (e k).map p ∈ latePart e r ↔ r ≤ ε k * p.1 := by
  refine ⟨?_, fun h => ⟨k, _, p.2, h, by rw [← mul_assoc, hε, one_mul]⟩⟩
  rintro ⟨l, t, y, ht, h⟩
  have h1 : (ε l * t, y) ∈ (e l).map.source := (map_mem_source_iff hε).2 (hr.trans_le ht)
  obtain rfl : l = k := by_contra fun h2 =>
    (he h2).notMem_of_mem_left ((e l).map.map_source h1) (h ▸ (e k).map.map_source hp)
  rw [← (e l).map.injOn h1 hp h, ← mul_assoc, hε, one_mul]
  exact ht

omit he in
/-- The late parts of finitely many ends are closed. -/
theorem isClosed_latePart [T2Space M] [Finite κ] (hr : 0 < r) (hrs : r ≤ s)
    (hs : IsClosed (latePart e s)) : IsClosed (latePart e r) := by
  have h : latePart e r = latePart e s ∪ ⋃ k,
      (fun p : ℝ × (Z k).Slice => (e k).map (ε k * p.1, p.2)) '' (Icc r s ×ˢ univ) := by
    ext x
    simp only [latePart, mem_union, mem_iUnion]
    constructor
    · rintro ⟨k, t, y, ht, rfl⟩
      rcases le_total s t with h | h
      · exact .inl ⟨k, t, y, h, rfl⟩
      · exact .inr ⟨k, (t, y), ⟨⟨ht, h⟩, trivial⟩, rfl⟩
    · rintro (⟨k, t, y, ht, rfl⟩ | ⟨k, p, hp, rfl⟩)
      exacts [⟨k, t, y, hrs.trans ht, rfl⟩, ⟨k, p.1, p.2, hp.1.1, rfl⟩]
  rw [h]
  refine hs.union (isClosed_iUnion_of_finite fun k => ((isCompact_Icc.prod
    isCompact_univ).image_of_continuousOn ?_).isClosed)
  exact (e k).map.continuousOn.comp (by fun_prop) fun p hp =>
    (map_mem_source_iff hε).2 (hr.trans_le hp.1.1)

/-- **Changes of the time on the ends.**  They are the identity at small times. -/
theorem exists_changeOfTime (hs : 0 < s) (hc : IsClosed (latePart e s)) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t) (h0 : ∀ t ≤ s, f t = t) :
    ∃ ψ : M → M, (∀ x ∉ latePart e s, ψ x = x) ∧
      (∀ k t y, 0 < t → 0 < f t ∧ ψ ((e k).map (ε k * t, y)) = (e k).map (ε k * f t, y)) ∧
      ∀ x, ∃ φ : OpenPartialHomeomorph M M, x ∈ φ.source ∧ EqOn φ ψ φ.source ∧
        T.IsPositive T φ := by
  choose τ hτs hτ hτ' using fun k => exists_time_cylinder hf hd (hε k) (Z k)
  let φ k : OpenPartialHomeomorph M M := (e k).map.symm.trans ((τ k).trans (e k).map)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_eqOn_of_pairwise_disjoint he (fun k => φ k) id
  have hf0 {t : ℝ} (ht : 0 < t) : 0 < f t :=
    (h0 0 hs.le).symm.trans_lt (strictMono_of_deriv_pos hd ht)
  have h1 {k} {p : ℝ × (Z k).Slice} (hp : p ∈ (e k).map.source) :
      τ k p ∈ (e k).map.source ∧ ψ ((e k).map p) = (e k).map (τ k p) := by
    refine ⟨?_, (hψ k ((e k).map.map_source hp)).trans
      (congrArg (fun q => (e k).map (τ k q)) ((e k).map.left_inv hp))⟩
    rw [hτ, map_mem_source_iff hε]
    exact hf0 (((e k).mem_source_map p).1 hp)
  have h2 (x : M) :
      (∃ k, ∃ p ∈ (e k).map.source, (e k).map p = x) ∨ x ∉ ⋃ k, (e k).map.target := by
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 h)
    exact ⟨k, _, (e k).map.map_target hk, (e k).map.right_inv hk⟩
  have h3 (x) (hx : x ∉ latePart e s) : ψ x = x := by
    rcases h2 x with ⟨k, p, hp, rfl⟩ | h
    · rw [map_mem_latePart_iff hε he hs hp, not_le] at hx
      rw [(h1 hp).2, hτ, h0 _ hx.le, ← mul_assoc, hε, one_mul]
    · exact hψ' h
  refine ⟨ψ, h3, fun k t y ht => ⟨hf0 ht, ?_⟩, fun x => ?_⟩
  · rw [(h1 ((map_mem_source_iff hε).2 ht)).2, hτ, ← mul_assoc, hε, one_mul]
  · rcases h2 x with ⟨k, p, hp, rfl⟩ | h
    · refine ⟨φ k, ⟨(e k).map.map_source hp, (hτs k).ge trivial, ?_⟩, fun x hx => (hψ k hx.1).symm,
        (e k).isIdentification.symm.isPositive.trans
          ((hτ' k).trans (e k).isIdentification.isPositive)⟩
      exact (congrArg (fun q => τ k q ∈ (e k).map.source) ((e k).map.left_inv hp)).mpr (h1 hp).1
    · exact ⟨.ofSet _ hc.isOpen_compl, fun h' => h (latePart_subset hε hs h'),
        fun x hx => (h3 x hx).symm, ((MetricFrame.isIdentification_iff_of_eqOn fun _ _ => rfl).2
          fun _ _ _ => rfl).isPositive⟩

/-- **Squeezing the ends.** -/
theorem exists_squeeze (hr : 0 < r) (hc : IsClosed (latePart e (r / 4))) : ∃ ψ : M → M,
    (∀ x, ψ x ∉ latePart e r) ∧ (∀ x ∉ latePart e (r / 4), ψ x = x) ∧
      (∀ k, MapsTo ψ (e k).map.target (e k).map.target) ∧
      ∀ x, ∃ φ : OpenPartialHomeomorph M M, x ∈ φ.source ∧ EqOn φ ψ φ.source ∧
        T.IsPositive T φ := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_changeOfTime hε he (by positivity) hc
    (SmoothReparam.contDiff_shrink r) (SmoothReparam.deriv_shrink_pos hr)
      fun t => SmoothReparam.shrink_of_le hr
  have h4 {k} {x : M} (hx : x ∈ (e k).map.target) : ∃ t y, 0 < t ∧ (e k).map (ε k * t, y) = x := by
    have h4 := ((e k).mem_source_map _).1 ((e k).map.map_target hx)
    refine ⟨_, ((e k).map.symm x).2, h4, ?_⟩
    rw [← mul_assoc, hε, one_mul]
    exact (e k).map.right_inv hx
  refine ⟨ψ, fun x => ?_, h1, fun k x hx => ?_, h3⟩
  · by_cases hx : x ∈ ⋃ k, (e k).map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨t, y, ht, rfl⟩ := h4 hk
      obtain ⟨h5, h6⟩ := h2 k t y ht
      rw [h6, map_mem_latePart_iff hε he hr ((map_mem_source_iff hε).2 h5), ← mul_assoc, hε,
        one_mul, not_le]
      exact SmoothReparam.shrink_lt hr t
    · have h5 {r : ℝ} (hr : 0 < r) : x ∉ latePart e r := fun h => hx (latePart_subset hε hr h)
      exact (h1 x (h5 (by positivity))).symm ▸ h5 hr
  · obtain ⟨t, y, ht, rfl⟩ := h4 hx
    obtain ⟨h5, h6⟩ := h2 k t y ht
    exact h6 ▸ (e k).map.map_source ((map_mem_source_iff hε).2 h5)

end FurtherProofs.MonopoleKnot
