/-
Isomorphisms of bundles over orbifolds with ends, from isomorphisms near each point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Defect
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Sections

/-!
# Isomorphisms of bundles over orbifolds with ends

Two quaternionic bundles over a four-dimensional orbifold with cylindrical ends are isomorphic if
they are so near each point and the isomorphisms differ by smooth functions.  Far out on the ends
the isomorphism is a given one, up to gauge transformations of the slices.  For the zeros of a
section which fits to the local isomorphisms can be moved far out, and there they are cut off.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.isSmoothAt_comp_iff`: the sections of isomorphic
  bundles.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.mem_singularSet_iff`: local diffeomorphisms keep
  the singular points.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_norm_eq_one`: global sections without
  zeros.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Covered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {x : X'}

/-- Local diffeomorphisms carry singular points to singular points. -/
private theorem map_mem_singularSet {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    (h : IsLift j x e) (hx : x ∈ singularSet I' X') : j x ∈ singularSet I X := fun W hW hi =>
  hx (e.source ∩ e ⁻¹' W) (Filter.inter_mem (e.open_source.mem_nhds h.lift_mem_source)
    (h.tendsto_lift hW)) fun y hy z hz hyz => e.injOn hy.1 hz.1 (hi hy.2 hz.2 (by
      rw [h.proj_apply hy.1, h.proj_apply hz.1, hyz]))

/-- Local diffeomorphisms keep the singular points. -/
theorem OrbifoldSpace.IsLift.mem_singularSet_iff
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (h : IsLift j x e) :
    j x ∈ singularSet I X ↔ x ∈ singularSet I' X' := by
  refine ⟨fun hx => ?_, map_mem_singularSet h⟩
  have h1 := map_mem_singularSet h.symm hx
  rwa [j.left_inv h.mem_source] at h1

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U : X' → V ≃ₗᵢ[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- Sections over a cylinder remain smooth if the time is changed. -/
private theorem isSmoothAt_comp_time {f : ℝ × X → V} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {p : ℝ × X} (hf : F.cylinder.IsSmoothAt f (θ p.1, p.2)) :
    F.cylinder.IsSmoothAt (fun q => f (θ q.1, q.2)) p :=
  ContMDiffAt.comp (g := F.cylinder.cover.read (T.cylinder.cover.index (lift (θ p.1, p.2)))
    (f ∘ proj)) (f := fun q : ℝ × Cover I X => (θ q.1, q.2)) (p.1, (lift p.2 : Cover I X)) hf
      ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

namespace MetricBundle.IsCovered

/-- Isomorphisms of bundles are smooth. -/
theorem isFibreMap (h : F'.IsCovered F j U) : F'.IsFibreMap F j fun y => (U y).symm :=
  fun x hx => by
    obtain ⟨e, W, he⟩ := h x hx
    have hk : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) :=
      he.apply_lift ▸ T.cover.mem_source_index _
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
        (F'.cover.readMap F.cover e W (T.cover.index (lift (j x))) (T'.cover.index (lift x))
          (lift x)) := contDiffAt_map_inverse _
    refine ⟨e, fun y => (W y).symm, he.toIsLift, ⟨_, h1.comp_contMDiffAt (he.isCovered _ _ _
      he.lift_mem_source hk (T'.cover.mem_source_index _)), .of_forall fun y v => ?_⟩,
        fun hy hy' => by rw [he.apply_eq hy hy']⟩
    rw [Function.comp_apply, InstantonKnot.MetricBundle.readMap, ContinuousLinearMap.inverse_equiv]
    simp

/-- **The sections of isomorphic bundles.** -/
theorem isSmoothAt_comp_iff [I.Boundaryless] [I'.Boundaryless]
    (h : F'.IsCovered F j fun _ => .refl ℝ V) {f : X → V} (hx : x ∈ j.source) :
    F'.IsSmoothAt (f ∘ j) x ↔ F.IsSmoothAt f (j x) := by
  refine ⟨fun hf => ?_, h.isFibreMap.isSmoothAt hx⟩
  refine (h.symm.isFibreMap.isSmoothAt (s := f ∘ j) (j.map_source hx)
    (by rwa [j.left_inv hx])).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
  exact congrArg f (j.right_inv hy).symm

end MetricBundle.IsCovered

end Covered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → Type*}
  [∀ k, TopologicalSpace (N k)]

section Ends

variable {e : ∀ k, OpenPartialHomeomorph (ℝ × N k) X}

/-- Functions on the ends extend to the space. -/
private theorem exists_apply_eq (hd : Pairwise fun k l => Disjoint (e k).target (e l).target)
    {Z : Type*} (w : X → Z) (v : ∀ k, ℝ × N k → Z) : ∃ f : X → Z,
      (∀ k, ∀ p ∈ (e k).source, f (e k p) = v k p) ∧ ∀ x, (∀ k, x ∉ (e k).target) → f x = w x := by
  classical
  refine ⟨fun x => if h : ∃ k, x ∈ (e k).target then v h.choose ((e h.choose).symm x) else w x,
    fun k p hp => ?_, fun x hx => dif_neg (not_exists.2 hx)⟩
  have h : ∃ l, e k p ∈ (e l).target := ⟨k, (e k).map_source hp⟩
  have h1 (l : κ) (hl : e k p ∈ (e l).target) : v l ((e l).symm (e k p)) = v k p := by
    obtain rfl := hd.eq (not_disjoint_iff.2 ⟨_, hl, (e k).map_source hp⟩)
    rw [(e l).left_inv hp]
  exact (dif_pos h).trans (h1 _ h.choose_spec)

/-- The late parts of the ends are closed. -/
private theorem isClosed_late [T2Space X] [Finite κ] [∀ k, CompactSpace (N k)]
    (he : ∀ k, (e k).source = {p | 0 < p.1}) (hc : ∀ k, IsClosed (e k '' {p | 1 ≤ p.1})) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) : IsClosed (⋃ k, e k '' {p | r ≤ p.1}) := by
  refine isClosed_iUnion_of_finite fun k => ?_
  have h1 : {p : ℝ × N k | r ≤ p.1} = Icc r 1 ×ˢ univ ∪ {p | 1 ≤ p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_Icc, mem_univ, and_true]
    exact ⟨fun h => (le_total p.1 1).imp (fun h' => ⟨h, h'⟩) id, fun h => h.elim And.left hr'.trans⟩
  rw [h1, image_union]
  refine IsClosed.union (((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    ((e k).continuousOn.mono fun p hp => ?_)).isClosed) (hc k)
  rw [he]
  exact hr.trans_le hp.1.1

end Ends

variable [I.Boundaryless] [T2Space X] [OrbifoldSpace I X] {T : MetricFrame I X 4} [J.Boundaryless]
  [Finite κ] [∀ k, CompactSpace (N k)] [∀ k, OrbifoldSpace J (N k)] {S : ∀ k, MetricFrame J (N k) 3}

/-- **Global sections without zeros.**  Local isomorphisms of two bundles are given by the functions
`g i`, over the sets `A i`.  Far out on the ends the function `f₀` fits to them.  Then there is a
global function without zeros which fits; far out on the ends it differs from `f₀` by gauge
transformations of the slices. -/
theorem QuaternionBundle.exists_forall_norm_eq_one (F : QuaternionBundle T)
    (h : IsLocallyDouble I X) {ι : Type*} {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (hAX : ∀ x, ∃ i, x ∈ A i) {g : ι → X → ℍ[ℝ]} (hg : ∀ i x, ‖g i x‖ = 1)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x)
    {F' : ∀ k, QuaternionBundle (S k)} {e : ∀ k, OpenPartialHomeomorph (ℝ × N k) X}
    (he : ∀ k, (e k).source = {p | 0 < p.1})
    (hF : ∀ k, (F' k).cylinder.toMetricBundle.IsCovered F.toMetricBundle (e k)
      fun _ => .refl ℝ ℍ[ℝ])
    (hd : Pairwise fun k l => Disjoint (e k).target (e l).target)
    (hc : ∀ k, IsClosed (e k '' {p | 1 ≤ p.1})) (hK : IsCompact (⋃ k, e k '' {p | 1 < p.1})ᶜ)
    (hS : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (∃ k, (C ∩ (e k).target).Nonempty) ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X)
    {f₀ : X → ℍ[ℝ]} (h1 : ∀ k p, 0 < p.1 → ‖f₀ (e k p)‖ = 1)
    (h0 : ∀ i, ∀ x ∈ A i, (∃ k, x ∈ (e k).target) → F.IsSmoothAt (fun y => g i y * f₀ y) x) :
    ∃ f : X → ℍ[ℝ], (∀ x, ‖f x‖ = 1) ∧ (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) ∧
      ∀ k, ∃ u ∈ (F' k).gaugeGroup, ∃ R, ∀ p, R < p.1 → f (e k p) = f₀ (e k p) * u p.2 := by
  have hg0 (i : ι) (x : X) : g i x ≠ 0 := norm_ne_zero_iff.1 ((hg i x).trans_ne one_ne_zero)
  have hf0 (k : κ) (p : ℝ × N k) (hp : 0 < p.1) : f₀ (e k p) ≠ 0 :=
    norm_ne_zero_iff.1 ((h1 k p hp).trans_ne one_ne_zero)
  have hs (k : κ) (p : ℝ × N k) (hp : 0 < p.1) : p ∈ (e k).source := by rwa [he]
  have hor (x : X) : (∀ k, x ∉ (e k).target) ∨ ∃ k p, 0 < p.1 ∧ e k p = x := by
    refine or_iff_not_imp_left.2 fun h => ?_
    push Not at h
    obtain ⟨k, hk⟩ := h
    have h2 := (e k).map_target hk
    rw [he] at h2
    exact ⟨k, _, h2, (e k).right_inv hk⟩
  have hp {k l : κ} {p : ℝ × N k} {q : ℝ × N l} (hp : 0 < p.1) (hq : 0 < q.1)
      (hpq : e k p = e l q) : p.1 = q.1 := by
    obtain rfl := hd.eq (not_disjoint_iff.2 ⟨_, (e k).map_source (hs k p hp),
      hpq ▸ (e l).map_source (hs l q hq)⟩)
    rw [(e k).injOn (hs k p hp) (hs k q hq) hpq]
  -- sections which agree with smooth ones except far out
  have hclose {f f' : X → ℍ[ℝ]} {x : X} (hx : ∀ k, x ∉ (e k).target) {r : ℝ} (hr : 0 < r)
      (hr' : r ≤ 1) (h3 : ∀ x, (∀ k, x ∉ (e k).target) → f' x = f x)
      (h4 : ∀ k p, 0 < p.1 → p.1 < r → f' (e k p) = f (e k p)) : f' =ᶠ[𝓝 x] f := by
    filter_upwards [(isClosed_late he hc hr hr').isOpen_compl.mem_nhds fun h5 => by
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h5
      exact hx k ((e k).map_source (hs k p (hr.trans_le hp)))] with y hy
    obtain h5 | ⟨k, p, hp, rfl⟩ := hor y
    · exact h3 y h5
    · exact h4 k p hp (not_le.1 fun h => hy (mem_iUnion.2 ⟨k, p, h, rfl⟩))
  -- the given section, cut off
  obtain ⟨f₁, hf₁, hf₁'⟩ := exists_apply_eq hd 0 fun k p =>
    Real.smoothTransition (3 * p.1 - 1) • f₀ (e k p)
  have hf₁s (i : ι) (x : X) (hi : x ∈ A i) : F.IsSmoothAt (fun y => g i y * f₁ y) x := by
    obtain h3 | ⟨k, p, hp, rfl⟩ := hor x
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hclose (f := 0) (f' := f₁) h3 (r := 1 / 3) (by norm_num) (by norm_num) hf₁'
        fun k p hp hp' => by rw [hf₁ k p (hs k p hp), Real.smoothTransition.zero_of_nonpos
          (by linarith), zero_smul, Pi.zero_apply]] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
    · have h4 := ((hF k).isSmoothAt_comp_iff (hs k p hp)).2 (h0 i _ hi ⟨k, (e k).map_source
        (hs k p hp)⟩)
      refine ((hF k).isSmoothAt_comp_iff (hs k p hp)).1 ?_
      have h5 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun q : ℝ × N k =>
          Real.smoothTransition (3 * q.1 - 1) := (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp contMDiff_fst
      refine (h4.smul (h5.isSmoothFunctionAt p)).congr_of_eventuallyEq ?_
      filter_upwards [(e k).open_source.mem_nhds (hs k p hp)] with q hq
      rw [Function.comp_apply, hf₁ k q hq, mul_smul_comm, Function.comp_apply]
  have hQ : IsOpen (⋃ k, e k '' {p | p.1 ∈ Ioo 2 3}) := isOpen_iUnion fun k =>
    (e k).isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_fst) fun p hp =>
      hs k p (two_pos.trans hp.1)
  have hQS (x : X) : ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧
      (C ∩ ⋃ k, e k '' {p | p.1 ∈ Ioo 2 3}).Nonempty ∧
        ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X := by
    obtain ⟨C, hC, hxC, ⟨k, z, hzC, hz⟩, hCS⟩ := hS x
    obtain ⟨⟨t, y⟩, ht, rfl⟩ : ∃ p : ℝ × N k, 0 < p.1 ∧ e k p = z := by
      have h3 := (e k).map_target hz
      rw [he] at h3
      exact ⟨_, h3, (e k).right_inv hz⟩
    have h3 {s : ℝ} (hs' : s ∈ uIcc t (5 / 2)) : 0 < s :=
      (lt_min ht (by norm_num)).trans_le hs'.1
    have h4 {s : ℝ} (hs' : 0 < s) : e k (s, y) ∈ singularSet I X ↔ y ∈ singularSet J (N k) := by
      obtain ⟨d, W, hd⟩ := hF k (s, y) (hs k (s, y) hs')
      rw [hd.toIsLift.mem_singularSet_iff, singularSet_prod, mem_prod, and_iff_right (mem_univ _)]
    refine ⟨C ∪ e k '' (uIcc t (5 / 2) ×ˢ {y}), hC.union (e k (t, y)) hzC
      ⟨_, ⟨left_mem_uIcc, mem_singleton y⟩, rfl⟩ ((isPreconnected_uIcc.prod
        isPreconnected_singleton).image _ ((e k).continuousOn.mono fun p hp => hs k p (h3 hp.1))),
      .inl hxC, ⟨e k (5 / 2, y), .inr ⟨_, ⟨right_mem_uIcc, mem_singleton y⟩, rfl⟩,
        mem_iUnion.2 ⟨k, _, ?_, rfl⟩⟩, ?_⟩
    · constructor <;> norm_num
    · rintro z (hz | ⟨⟨s, y'⟩, ⟨hs', rfl⟩, rfl⟩)
      · exact hCS z hz
      · rw [h4 (h3 hs'), ← h4 ht, hCS _ hzC]
  obtain ⟨f₂, hf₂, -, h2⟩ := F.exists_forall_zero_mem h hA hAX hg0 hgA hQ hQS hf₁s hK
    fun x hx h3 => by
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      have hp0 : 0 < p.1 := one_pos.trans hp
      rw [hf₁ k p (hs k p hp0), Real.smoothTransition.one_of_one_le
        (by linarith [show 1 < p.1 from hp]), one_smul] at h3
      exact absurd h3 (hf0 k p hp0)
  -- its zeros are cut off
  have hf₂0 (k : κ) (p : ℝ × N k) (hp0 : 0 < p.1) (hp2 : p.1 < 2) : f₂ (e k p) ≠ 0 := fun h3 => by
    obtain ⟨l, q, hq, hpq⟩ := mem_iUnion.1 (h2 _ h3)
    exact (hp (two_pos.trans hq.1) hp0 hpq ▸ hq.1).not_gt hp2
  let v (k : κ) (p : ℝ × N k) : ℍ[ℝ] := (f₀ (e k p))⁻¹ * f₂ (e k p)
  have hv (k : κ) (p : ℝ × N k) (hp : 0 < p.1) : (F' k).cylinder.IsSmoothAt (v k) p := by
    obtain ⟨i, hi⟩ := hAX (e k p)
    refine ((hF k).isSmoothAt_comp_iff (f := fun x => (f₀ x)⁻¹ * f₂ x) (hs k p hp)).2 ?_
    have h3 := isSmoothAt_mul (isSmoothAt_inv (h0 i _ hi ⟨k, (e k).map_source (hs k p hp)⟩)
      (mul_ne_zero (hg0 i _) (hf0 k p hp))) (hf₂ i _ hi)
    refine h3.congr_of_eventuallyEq (.of_forall fun y => ?_)
    beta_reduce
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (hg0 i y)]
  let θ (t : ℝ) : ℝ := t + Real.smoothTransition (t - 1 / 2) * (1 - t)
  have hθ : ContDiff ℝ ∞ θ := contDiff_id.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id))
  have hθ0 {t : ℝ} (ht : t < 1 / 2) : θ t = t := by
    simp only [θ, Real.smoothTransition.zero_of_nonpos (show t - 1 / 2 ≤ 0 by linarith), zero_mul,
      add_zero]
  have hθ1 {t : ℝ} (ht : 3 / 2 < t) : θ t = 1 := by
    simp only [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 / 2 by linarith), one_mul,
      add_sub_cancel]
  have hθt {t : ℝ} (ht : 0 < t) : 0 < θ t ∧ θ t < 2 := by
    rcases lt_or_ge (3 / 2) t with h5 | h5
    · rw [hθ1 h5]
      norm_num
    · have h3 := Real.smoothTransition.nonneg (t - 1 / 2)
      have h4 := Real.smoothTransition.le_one (t - 1 / 2)
      constructor <;> simp only [θ] <;> nlinarith
  obtain ⟨f₃, hf₃, hf₃'⟩ := exists_apply_eq hd f₂ fun k p => f₀ (e k p) * v k (θ p.1, p.2)
  have hv0 (k : κ) (p : ℝ × N k) (hp : 0 < p.1) : v k (θ p.1, p.2) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hf0 k _ (hθt hp).1)) (hf₂0 k _ (hθt hp).1 (hθt hp).2)
  have hf₃s (i : ι) (x : X) (hi : x ∈ A i) : F.IsSmoothAt (fun y => g i y * f₃ y) x := by
    obtain h3 | ⟨k, p, hp, rfl⟩ := hor x
    · refine (hf₂ i x hi).congr_of_eventuallyEq ?_
      filter_upwards [hclose h3 (r := 1 / 2) (by norm_num) (by norm_num) hf₃' fun k p hp hp' => by
        rw [hf₃ k p (hs k p hp), hθ0 hp']
        exact mul_inv_cancel_left₀ (hf0 k p hp) _] with y hy
      rw [hy]
    · have h4 := ((hF k).isSmoothAt_comp_iff (hs k p hp)).2 (h0 i _ hi ⟨k, (e k).map_source
        (hs k p hp)⟩)
      refine ((hF k).isSmoothAt_comp_iff (hs k p hp)).1 ?_
      refine (isSmoothAt_mul h4 (isSmoothAt_comp_time hθ (hv k (θ p.1, p.2) (hθt hp).1))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(e k).open_source.mem_nhds (hs k p hp)] with q hq
      rw [Function.comp_apply, hf₃ k q hq, ← mul_assoc, Function.comp_apply]
  have h3 (x : X) : f₃ x ≠ 0 := by
    obtain h4 | ⟨k, p, hp, rfl⟩ := hor x
    · rw [hf₃' x h4]
      intro h5
      obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (h2 x h5)
      exact h4 k ((e k).map_source (hs k p (two_pos.trans hp.1)))
    · rw [hf₃ k p (hs k p hp)]
      exact mul_ne_zero (hf0 k p hp) (hv0 k p hp)
  have hv1 (k : κ) (y : N k) : v k (1, y) ≠ 0 := mul_ne_zero (inv_ne_zero (hf0 k _ one_pos))
    (hf₂0 k _ one_pos one_lt_two)
  refine ⟨fun x => ‖f₃ x‖⁻¹ • f₃ x, fun x => norm_smul_inv_norm (h3 x), fun i x hi => ?_,
    fun k => ⟨fun y => ‖v k (1, y)‖⁻¹ • v k (1, y), ⟨MetricBundle.isSmooth_iff.2 fun y => ?_,
      fun y => norm_smul_inv_norm ?_⟩, 3 / 2, fun p hp => ?_⟩⟩
  · refine (isSmoothAt_inv_norm_smul (hf₃s i x hi) (mul_ne_zero (hg0 i x) (h3 x))).2
      |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
    beta_reduce
    rw [norm_mul, hg, one_mul, mul_smul_comm]
  · exact (isSmoothAt_inv_norm_smul (F := F' k) (hv k (1, y) one_pos).slice (hv1 k y)).2
  · exact hv1 k y
  · have hp0 : 0 < p.1 := (by norm_num : (0 : ℝ) < 3 / 2).trans hp
    beta_reduce
    rw [hf₃ k p (hs k p hp0), hθ1 hp, norm_mul, h1 k p hp0, one_mul, mul_smul_comm]

end FurtherProofs.Orbifold
