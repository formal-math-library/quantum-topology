/-
Two four-orbifolds one of which is the other, joined with a line.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.FibresPair
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.KeptMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndTerm
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds

/-!
# Orbifolds which are joined with a line

An isomorphism of four-orbifolds with bundles and with cylindrical ends may keep all ends but one.
If the other end of the target lies in the image of the late part of that of the source, then the
target is the source, joined with a line over the slice of this end.  The metric and the connection
of the line are products on its two ends.

## Main result

* `FurtherProofs.Orbifold.exists_isJoin_line`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter
open FurtherProofs.PropertyP (lateTime contDiff_lateTime hasDerivAt_lateTime lateTime_of_ge
  lateTime_of_nonpos monotone_lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The places on a neck at the times of the first part.  The neck is at the place `1 / 2`. -/
private theorem exists_leftPlace : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
    (∀ t ≤ 1 / 8, f t = t) ∧ (∀ t ≥ 1, f t = 1 / 2 + (Real.arctan (t - 3) - Real.pi / 2) / 16) ∧
      f '' Ioi 0 = Ioo 0 (1 / 2) := by
  let χ (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1)
  let q (t : ℝ) : ℝ := 1 / 2 + (Real.arctan (t - 3) - Real.pi / 2) / 16
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχm : Monotone χ := fun s t h => Real.smoothTransition.monotone (by linarith)
  have hχ1 {t : ℝ} (ht : 1 / 4 ≤ t) : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    (((Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hq' (t : ℝ) : HasDerivAt q (1 / (1 + (t - 3) ^ 2) * 1 / 16) t :=
    ((((Real.hasDerivAt_arctan _).comp t ((hasDerivAt_id t).sub_const 3)).sub_const _).div_const
      16).const_add _
  have hq1 (t : ℝ) : 1 / 4 < q t ∧ q t < 1 / 2 := by
    have h1 := Real.neg_pi_div_two_lt_arctan (t - 3)
    have h2 := Real.arctan_lt_pi_div_two (t - 3)
    have h3 := Real.pi_le_four
    constructor <;> simp only [q] <;> linarith
  let f (t : ℝ) : ℝ := t + χ t * (q t - t)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (hχ.mul (hq.sub contDiff_id))
  have hf0 {t : ℝ} (ht : t ≤ 1 / 8) : f t = t := by
    simp only [f, χ, Real.smoothTransition.zero_of_nonpos (show 8 * t - 1 ≤ 0 by linarith),
      zero_mul, add_zero]
  have hf1 {t : ℝ} (ht : 1 / 4 ≤ t) : f t = q t := by
    simp only [f, hχ1 ht, one_mul, add_sub_cancel]
  have hf' (t : ℝ) : 0 < deriv f t := by
    have h1 : HasDerivAt f (1 + (deriv χ t * (q t - t) +
        χ t * (1 / (1 + (t - 3) ^ 2) * 1 / 16 - 1))) t :=
      (hasDerivAt_id t).add ((hχ.differentiable (by simp) t).hasDerivAt.mul
        ((hq' t).sub (hasDerivAt_id t)))
    rw [h1.deriv]
    have h2 : 0 ≤ deriv χ t * (q t - t) := by
      rcases le_or_gt t (1 / 4) with h | h
      · exact mul_nonneg hχm.deriv_nonneg (by linarith [(hq1 t).1])
      · have h3 : χ =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h] with s hs using hχ1 (le_of_lt hs)
        rw [h3.deriv_eq, deriv_const, zero_mul]
    have h3 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have h4 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have h5 : 0 < 1 / (1 + (t - 3) ^ 2) * 1 / 16 := by positivity
    rcases h3.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_pos h h5]
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  refine ⟨f, hf, hf', fun t => hf0, fun t ht => hf1 (by linarith), ext fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(hf0 (by norm_num)).symm.trans_lt (hm ht), (hm.monotone (le_max_left t 1)).trans_lt ?_⟩
    exact (hf1 (by linarith [le_max_right t 1])).trans_lt (hq1 _).2
  · rintro ⟨h0, h1⟩
    have h2 : Tendsto q atTop (𝓝 (1 / 2 + (Real.pi / 2 - Real.pi / 2) / 16)) :=
      (((((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_atTop_add_const_right _ (-3) tendsto_id)).sub_const _).div_const 16).const_add _)
    rw [sub_self, zero_div, add_zero] at h2
    obtain ⟨t, ht, ht1⟩ := ((h2.eventually_const_lt h1).and (eventually_ge_atTop 1)).exists
    rw [← hf1 (by linarith)] at ht
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith : (0 : ℝ) ≤ t)
      hf.continuous.continuousOn (show s ∈ Ioo (f 0) (f t) from ⟨by rwa [hf0 (by norm_num)], ht⟩)
    exact ⟨u, hu.1, rfl⟩

/-- The places on a neck at the times of a line.  The neck is at the place `1 / 2`. -/
private theorem exists_rightPlace : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
    (∀ t ≤ 4, g t = 1 / 2 + (Real.arctan (t - 1) + Real.pi / 2) / 16) ∧ range g = Ioi (1 / 2) := by
  let q (t : ℝ) : ℝ := 1 / 2 + (Real.arctan (t - 1) + Real.pi / 2) / 16
  have hq : ContDiff ℝ ∞ q := contDiff_const.add
    (((Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).add contDiff_const).div_const _)
  have hq' (t : ℝ) : HasDerivAt q (1 / (1 + (t - 1) ^ 2) * 1 / 16) t :=
    ((((Real.hasDerivAt_arctan _).comp t ((hasDerivAt_id t).sub_const 1)).add_const _).div_const
      16).const_add _
  have hq1 (t : ℝ) : 1 / 2 < q t := by
    have h1 := Real.neg_pi_div_two_lt_arctan (t - 1)
    simp only [q]
    linarith
  let g (t : ℝ) : ℝ := q t + (lateTime (t - 4) + 1)
  have hg : ContDiff ℝ ∞ g :=
    hq.add ((contDiff_lateTime.comp (contDiff_id.sub contDiff_const)).add contDiff_const)
  have hg0 {t : ℝ} (ht : t ≤ 4) : g t = q t := by
    simp only [g, lateTime_of_nonpos (sub_nonpos.2 ht), neg_add_cancel, add_zero]
  refine ⟨g, hg, fun t => ?_, fun t => hg0, ext fun s => ⟨?_, fun hs => ?_⟩⟩
  · have h1 : HasDerivAt g (1 / (1 + (t - 1) ^ 2) * 1 / 16 +
        Real.smoothTransition ((t - 4) / 2)) t :=
      (hq' t).add (((hasDerivAt_lateTime (t - 4)).comp_sub_const t 4).add_const 1)
    rw [h1.deriv]
    exact add_pos_of_pos_of_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · rintro ⟨t, rfl⟩
    have h1 := monotone_lateTime (min_le_left (t - 4) 0)
    rw [lateTime_of_nonpos (min_le_right _ _)] at h1
    exact (hq1 t).trans_le (le_add_of_nonneg_right (by linarith))
  · have h2 : Tendsto q atBot (𝓝 (1 / 2 + (-(Real.pi / 2) + Real.pi / 2) / 16)) :=
      (((((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (tendsto_atBot_add_const_right _ (-1) tendsto_id)).add_const _).div_const 16).const_add _)
    rw [neg_add_cancel, zero_div, add_zero] at h2
    obtain ⟨t, ht, ht1⟩ := ((h2.eventually_lt_const hs).and (eventually_le_atBot 4)).exists
    rw [← hg0 ht1] at ht
    refine mem_range_of_exists_le_of_exists_ge hg.continuous ⟨t, ht.le⟩ ⟨max s 0 + 6, ?_⟩
    have h3 := hq1 (max s 0 + 6)
    have h4 := lateTime_of_ge (show 2 ≤ max s 0 + 6 - 4 by linarith [le_max_right s 0])
    simp only [g]
    linarith [le_max_left s 0]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I L] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {m : ℕ} {T : MetricFrame I L (m + 1)}
  {F : MetricBundle T V} {S : MetricFrame J N m} {B : MetricBundle S V}

/-- An end of an orbifold is pushed together. -/
private theorem exists_pushedEnd {e : OpenPartialHomeomorph (ℝ × N) L}
    (hs : ∀ p, p ∈ e.source ↔ 0 < p.1) (he : B.cylinder.AgreesAlong F e) {δ : ℝ} (hδ : 0 < δ)
    (hC : IsClosed (e '' {p | δ ≤ p.1})) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hf0 : ∀ t ≤ δ, f t = t) :
    ∃ i : OpenPartialHomeomorph L L, i.source = univ ∧ F.AgreesAlong F i ∧
      (∀ x ∉ e.target, i x = x) ∧ ∀ p, 0 < p.1 → i (e p) = e (f p.1, p.2) := by
  classical
  cases isEmpty_or_nonempty L
  · exact ⟨.refl L, rfl, .refl F, fun _ _ => rfl, fun p => isEmptyElim (e p)⟩
  obtain ⟨φ, hφ, hφ', h1⟩ := exists_agreesAlong_cylinder B isOpen_univ convex_univ hf.contDiffOn
    fun t _ => hf' t
  have hφs {p : ℝ × N} (hp : p ∈ e.source) : φ p ∈ e.source := by
    rw [hs] at hp ⊢
    rw [hφ']
    exact (hf0 0 hδ.le).symm.trans_lt (strictMono_of_deriv_pos hf' hp)
  let g (x : L) : L := if x ∈ e.target then e (φ (e.symm x)) else x
  have hg {p : ℝ × N} (hp : p ∈ e.source) : g (e p) = e (φ p) := by
    simp only [g, if_pos (e.map_source hp), e.left_inv hp]
  have hg' {x : L} (hx : x ∉ e.target) : g x = x := if_neg hx
  have he' {x : L} (hx : x ∈ e.target) : ∃ p ∈ e.source, e p = x :=
    ⟨e.symm x, e.map_target hx, e.right_inv hx⟩
  have h2 : InjOn g univ := fun x _ y _ hxy => by
    by_cases hx : x ∈ e.target <;> by_cases hy : y ∈ e.target
    · obtain ⟨p, hp, rfl⟩ := he' hx
      obtain ⟨q, hq, rfl⟩ := he' hy
      rw [hg hp, hg hq] at hxy
      exact congrArg e (φ.injOn ((hφ p).2 trivial) ((hφ q).2 trivial)
        (e.injOn (hφs hp) (hφs hq) hxy))
    · obtain ⟨p, hp, rfl⟩ := he' hx
      rw [hg hp, hg' hy] at hxy
      exact absurd (hxy ▸ e.map_source (hφs hp)) hy
    · obtain ⟨q, hq, rfl⟩ := he' hy
      rw [hg hq, hg' hx] at hxy
      exact absurd (hxy ▸ e.map_source (hφs hq)) hx
    · rwa [hg' hx, hg' hy] at hxy
  obtain ⟨i, h3, h4, h5⟩ := MetricBundle.exists_agreesAlong_of_agreesAt (F' := F) (F := F)
    isOpen_univ h2 fun x _ => by
      by_cases hx : x ∈ e.target
      · obtain ⟨p, hp, rfl⟩ := he' hx
        refine .of_comp_eq (he.agreesAt hp) ((he.agreesAt (hφs hp)).comp
          (h1.agreesAt ((hφ p).2 trivial))) ?_
        filter_upwards [e.open_source.mem_nhds hp] with z hz using hg hz
      · refine ((MetricBundle.AgreesAlong.refl F).agreesAt (mem_univ x)).congr ?_
        have hxC : x ∉ e '' {p | δ ≤ p.1} := fun ⟨p, hp, hpx⟩ =>
          hx (hpx ▸ e.map_source ((hs p).2 (hδ.trans_le hp)))
        filter_upwards [hC.isOpen_compl.mem_nhds hxC] with z hz
        by_cases hze : z ∈ e.target
        · obtain ⟨p, hp, rfl⟩ := he' hze
          rw [hg hp, hφ', hf0 p.1 (not_le.1 fun h => hz ⟨p, h, rfl⟩).le]
          rfl
        · exact hg' hze
  refine ⟨i, h3, h5, fun x hx => (h4 x).trans (hg' hx), fun p hp => ?_⟩
  rw [h4, hg ((hs p).2 hp), hφ']

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*}
  {K : SliceDatum J} {N : κ → SliceDatum J} {ε : κ → ℝ}

section

variable {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hp : T'.IsPositive T j)
  (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
  (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
include hp hU hmul

omit [J.Boundaryless] in
/-- A bundle which is isomorphic to `F` and which has the sections of `F'` over the open set `s` and
those of `F` over `B`.  Far out the metric and the connection are those of `F`. -/
private theorem exists_isEquivalence_agreesAlong [T2Space M] (W : F.Ends N ε) {s : Set L}
    (hs : IsOpen s) {B : Set M} (hB : IsOpen B) (hsB : ∀ x ∈ j.source ∩ s, j x ∉ B)
    (hW : ∀ x ∉ B, 0 < W.time x → ∃ z ∈ j.source ∩ s, j z = x ∧
      U =ᶠ[𝓝 z] fun _ => .refl ℝ ℍ[ℝ]) :
    ∃ (F₂ : QuaternionBundle T) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F₂.IsEquivalence F (.refl M) V {x | W.time x ≤ 4} ∧
      F'.AgreesAlong F₂.toMetricBundle (j.restrOpen s hs) ∧
      F.AgreesAlong F₂.toMetricBundle (.ofSet B hB) ∧
      ∀ z ∈ j.source ∩ s, lift z ∈ (regular : Set (Cover I₁ L)) → V (j z) = U z := by
  let c := j.restrOpen s hs
  obtain ⟨F₀, R₀, hR₀, hF₀, h1⟩ := F.exists_withFibres (η := Unit) (Z := fun _ => L)
    (S := fun _ => T') (fun _ => F') (c := fun _ => c) (m := fun _ => U) (fun _ => hp.restrOpen hs)
    (fun _ => hmul) (fun _ => .of_forall fun x hx => ⟨U, .rfl, j, hx.1, .rfl, hU⟩)
    (fun _ _ h => absurd rfl h)
  have hr {A : Set M} (hA : IsOpen A) : F.AgreesAlong F.toMetricBundle (.ofSet A hA) :=
    (MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn (subset_univ _) fun _ _ => rfl
  obtain ⟨F₁, R, hR, hF₁, ⟨h2, h3⟩, h4, h5⟩ := F.exists_withFibres_pair F₀ F (U := R₀)
    (U' := fun _ => .refl ℝ ℍ[ℝ]) (hr c.open_target).isPositive (hr hB).isPositive hR₀
    (fun _ _ _ => rfl)
    (.of_forall fun x _ => ⟨_, .rfl, .refl M, trivial, .of_forall fun _ => rfl, hF₀⟩)
    (hr hB).isCovered (disjoint_left.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := c.image_source_eq_target.symm ▸ hx
      exact hsB y hy)
  have h6 : F'.AgreesAlong F₁.toMetricBundle c :=
    ((h1 ()).1.trans h2).of_eqOn (fun y hy => ⟨hy, c.map_source hy⟩) fun _ _ => rfl
  have h7 (x : M) (hx : 0 < W.time x) : F₁.AgreesAt F.toMetricBundle id x ∧
      (lift x ∈ (regular : Set (Cover I M)) → R x = .refl ℝ ℍ[ℝ]) := by
    by_cases hxB : x ∈ B
    · exact ⟨(h4.symm.agreesAt hxB).congr (.of_forall fun _ => rfl), h5.apply hxB⟩
    obtain ⟨z, hz, rfl, hzU⟩ := hW x hxB hx
    obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hzU
    have h8 : F'.AgreesAlong F.toMetricBundle (j.restrOpen O hOo) :=
      ⟨hp.restrOpen hOo, .of_forall fun y hy =>
        ⟨U, (hOo.eventually_mem hy.2).mono hO, j, hy.1, .rfl, hU⟩⟩
    refine ⟨.of_comp_eq (h6.agreesAt hz) (h8.agreesAt ⟨hz.1, hzO⟩) (.of_forall fun _ => rfl),
      fun hr => ?_⟩
    have h9 : R (c z) = R₀ (c z) := h3.apply (c.map_source hz) hr
    have h10 : R₀ (c z) = U z := (h1 ()).2.apply hz ((hp.lift_mem_regular_iff hz.1).1 hr)
    exact h9.trans (h10.trans (hO z hzO))
  have hτ := W.isEndSystem.contMDiff.continuous
  obtain ⟨G, V, hV, hGV, hVR, hG, hid⟩ := QuaternionBundle.exists_agreesAlong_of_conj
    (F' := F₁) (F := F) (j := .refl M) (U := R) (O := {x | 0 < W.time x})
    (C := {x | 1 ≤ W.time x}) (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive rfl
    hR hF₁ (isOpen_lt continuous_const hτ) (isClosed_le continuous_const hτ)
    (fun x (hx : 1 ≤ W.time x) => one_pos.trans_le hx) QuaternionBundle.isSmooth_one
    (fun _ _ => norm_one) (fun x _ hx => (h7 x hx).1) fun x _ hx hr q => by
      rw [(h7 x hx).2 hr, inv_one, mul_one, one_mul]
      rfl
  have h8 : G.IsCovered F.toMetricBundle (.refl M) fun y => (V y).symm :=
    MetricBundle.IsCovered.symm fun y _ => (hGV y).imp fun _ => .imp fun _ => And.left
  have h9 : G.IsIdentification F.toMetricBundle
      (.ofSet {x | 4 < W.time x} (isOpen_lt continuous_const hτ)) :=
    (hid _ (isOpen_lt continuous_const hτ) fun x (hx : 4 < W.time x) =>
      (show 1 ≤ W.time x by linarith)).symm
  refine ⟨G, fun x => if 4 < W.time x then .refl ℝ ℍ[ℝ] else (V x).symm, ⟨rfl, rfl,
    (MetricBundle.AgreesAlong.refl G.toMetricBundle).isPositive, .of_regular fun x _ => ?_,
    fun x p q => ?_, W.isEndSystem.isCompact_le 4, h9.of_eqOnSource ⟨?_, fun _ _ => rfl⟩,
    fun hx => if_pos (not_le.1 hx)⟩,
    (h6.trans hG).of_eqOn (fun y hy => ⟨hy, trivial⟩) fun _ _ => rfl,
    (h4.trans hG).of_eqOn (fun y hy => ⟨hy, trivial⟩) fun _ _ => rfl, fun z hz hr => ?_⟩
  · rcases le_or_gt (W.time x) 4 with hx | hx
    · refine ⟨.refl M, _, h8, trivial, .rfl, (if_neg hx.not_gt).symm, .of_forall fun y hy => ?_⟩
      by_cases hy4 : 4 < W.time y
      · have h10 : V y = (R y).symm := hVR.apply trivial hy
        rw [if_pos hy4, h10, (h7 y (four_pos.trans hy4)).2 hy]
        rfl
      · exact (if_neg hy4).symm
    · refine ⟨_, _, h9.isCovered, hx, .rfl, (if_pos hx).symm, ?_⟩
      filter_upwards [(isOpen_lt continuous_const hτ).mem_nhds hx] with y hy _ using
        (if_pos hy).symm
  · split_ifs
    · rfl
    · exact (V x).injective (by simp [hV])
  · have h10 : {x | W.time x ≤ 4}ᶜ = {x | 4 < W.time x} := ext fun x => not_le (α := ℝ)
    rw [OpenPartialHomeomorph.restr_source, h10, (isOpen_lt continuous_const hτ).interior_eq]
    exact univ_inter _
  · have hr' := (hp.lift_mem_regular_iff hz.1).2 hr
    have h10 : R (j z) = U z := (h3.apply (c.map_source hz) hr').trans ((h1 ()).2.apply hz hr)
    have h11 : V (j z) = (R (j z)).symm := hVR.apply trivial hr'
    show (if 4 < W.time (j z) then _ else (V (j z)).symm) = U z
    rw [h11, h10]
    split_ifs with h
    · exact ((h7 _ (four_pos.trans h)).2 hr').symm.trans h10
    · rfl

omit [I₁.Boundaryless] in
/-- A bundle is carried back along an open embedding. -/
private theorem exists_agreesAlong_of_isCovered :
    ∃ (F'' : QuaternionBundle T') (R : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F''.AgreesAlong F.toMetricBundle j ∧ (∀ x p q, R x (p * q) = R x p * R x q) ∧
        F'.IsCovered F''.toMetricBundle (.refl L) R ∧
          ∀ x ∈ j.source, lift x ∈ (regular : Set (Cover I₁ L)) → R x = U x := by
  obtain ⟨F'', R, hR, h1, h2⟩ := F'.exists_withFibres (η := Unit) (Z := fun _ => M)
    (S := fun _ => T) (fun _ => F) (c := fun _ => j.symm) (m := fun _ y => (U (j.symm y)).symm)
    (fun _ => hp.symm) (fun _ y p q => (U (j.symm y)).injective (by simp [hmul]))
    (fun _ => hU.symm) (fun _ _ h => absurd rfl h)
  refine ⟨F'', fun x => (R x).symm, j.symm_symm ▸ (h2 ()).1.symm,
    fun x p q => (R x).injective (by simp [hR]), h1.symm, fun x hx hr => ?_⟩
  have h3 : R (j.symm (j x)) = (U (j.symm (j x))).symm :=
    (h2 ()).2.apply (j.map_source hx) ((hp.lift_mem_regular_iff hx).2 hr)
  rw [j.left_inv hx] at h3
  exact congrArg LinearIsometryEquiv.symm h3

end

/-- **A line in an orbifold** after the place `1 / 2` of an end.  The map `d` is an end with another
bundle, which is the given one before the place `1`, and the image of the end `e` is after this
place. -/
private theorem exists_line {d e : OpenPartialHomeomorph (ℝ × K.Slice) M}
    {U : ℝ × K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hds : ∀ p, p ∈ d.source ↔ 0 < p.1)
    (hes : ∀ p, p ∈ e.source ↔ 0 < p.1) (hp : K.frame.cylinder.IsPositive T d)
    (hU : K.bundle.cylinder.IsCovered F.toMetricBundle d U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU1 : ∀ p ∈ d.source, p.1 < 1 →
      lift p ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice))) → U p = .refl ℝ ℍ[ℝ])
    (hd : K.bundle.cylinder.AgreesAlong F.toMetricBundle
      (d.restrOpen {p | p.1 < 1} (isOpen_lt continuous_fst continuous_const)))
    (he : K.bundle.cylinder.AgreesAlong F.toMetricBundle e) (hde : e.target ⊆ d '' {p | 1 < p.1})
    (hC : IsClosed (e '' {p | 1 ≤ p.1}))
    (hK : ∀ t > 0, ∀ r ≥ 0, IsCompact (d '' {p | t ≤ p.1} \ e '' {p | r < p.1})) :
    ∃ (T'' : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice) 4) (F'' : QuaternionBundle T'')
      (U₀ : ℝ × K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) fun _ : Fin 1 => K)
        (Sum.elim (fun _ => -1) fun _ => 1)) (b : OpenPartialHomeomorph (ℝ × K.Slice) M),
      K.frame.cylinder.IsPositive T'' (.refl _) ∧
      K.bundle.cylinder.IsCovered F''.toMetricBundle (.refl _) U₀ ∧
      (∀ x p q, U₀ x (p * q) = U₀ x p * U₀ x q) ∧
      (∀ t y, t < 0 → (W''.endAt (.inl 0)).map (t, y) = (t, y) ∧ U₀ (t, y) = .refl ℝ ℍ[ℝ]) ∧
      b.source = univ ∧ b.target = d '' {p | 1 / 2 < p.1} ∧ F''.AgreesAlong F.toMetricBundle b ∧
      (∀ t > 0, ∀ y, b (-t, y) = d (1 / 2 + Real.arctan (1 + t)⁻¹ / 16, y)) ∧
      ∀ t > 0, ∀ y, b ((W''.endAt (.inr 0)).map (t, y)) = e (t + 4, y) := by
  obtain ⟨g, hg, hg', hg0, hgr⟩ := exists_rightPlace
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hgi (t : ℝ) : 1 / 2 < g t := hgr.subset ⟨t, rfl⟩
  have hgp (t : ℝ) : 0 < g t := (half_pos one_pos).trans (hgi t)
  have hg1 {t : ℝ} (ht : t ≤ 4) : g t < 1 := by
    rw [hg0 t ht]
    linarith [Real.arctan_lt_pi_div_two (t - 1), Real.pi_le_four]
  obtain ⟨φ, h1, h2, h3⟩ := exists_agreesAlong_cylinder K.bundle.toMetricBundle isOpen_univ
    convex_univ hg.contDiffOn fun t _ => hg' t
  have hφ (p : ℝ × K.Slice) : φ p ∈ d.source := (hds _).2 ((h2 p).symm ▸ hgp p.1)
  let b : OpenPartialHomeomorph (ℝ × K.Slice) M := φ.trans d
  have hb (p : ℝ × K.Slice) : b p = d (g p.1, p.2) := congrArg d (h2 p)
  have hbs (p : ℝ × K.Slice) : p ∈ b.source := ⟨(h1 p).2 trivial, hφ p⟩
  have hbt {p : ℝ × K.Slice} (hp : 1 / 2 < p.1) : ∃ t, g t = p.1 ∧ b (t, p.2) = d p := by
    obtain ⟨t, ht⟩ : p.1 ∈ range g := hgr.ge hp
    exact ⟨t, ht, (hb _).trans (congrArg (fun s => d (s, p.2)) ht)⟩
  have hbc : Continuous b := continuousOn_univ.1 (eq_univ_of_forall hbs ▸ b.continuousOn)
  obtain ⟨B, R, hB, hR, hBR, hRU⟩ := exists_agreesAlong_of_isCovered (F := F)
    (F' := K.bundle.cylinder) (h3.isPositive.trans hp) (h3.isCovered.trans hU) fun x => hmul _
  -- before the time `4` the bundle is that of the slices
  have h4 : IsOpen {p : ℝ × K.Slice | p.1 < 4} := isOpen_lt continuous_fst continuous_const
  have hBK : K.bundle.cylinder.AgreesAlong B.toMetricBundle (.ofSet _ h4) :=
    ((h3.trans hd).trans hB.symm).of_eqOn (fun p hp => ⟨⟨(h1 p).2 trivial, hφ p,
      (congrArg Prod.fst (h2 p)).trans_lt (hg1 (le_of_lt hp))⟩, b.map_source (hbs p)⟩)
        fun p _ => (b.left_inv (hbs p)).symm
  have hR4 {p : ℝ × K.Slice} (hp4 : p.1 < 4)
      (hr : lift p ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice)))) :
      R p = .refl ℝ ℍ[ℝ] := by
    rw [hRU p (hbs p) hr, hU1 _ (hφ p) ((congrArg Prod.fst (h2 p)).trans_lt (hg1 hp4.le))
      ((h3.isPositive.lift_mem_regular_iff ((h1 p).2 trivial)).2 hr)]
    rfl
  have heb {p : ℝ × K.Slice} (hp : 0 < p.1) : ∃ q : ℝ × K.Slice, 4 < q.1 ∧ b q = e p := by
    obtain ⟨q, hq, hqp⟩ := hde (e.map_source ((hes p).2 hp))
    have hq : 1 < q.1 := hq
    obtain ⟨t, ht, htq⟩ := hbt (by linarith : 1 / 2 < q.1)
    exact ⟨(t, q.2), lt_of_not_ge fun h => (hg1 h).not_gt (ht ▸ hq), htq.trans hqp⟩
  have het {p : ℝ × K.Slice} (hp : 0 < p.1) : e p ∈ b.target :=
    let ⟨q, _, h⟩ := heb hp
    h ▸ b.map_source (hbs q)
  have hbe {p q : ℝ × K.Slice} (hp : 0 < p.1) : b.symm (e p) = q ↔ b q = e p :=
    ⟨fun h => h ▸ b.right_inv (het hp), fun h => h ▸ b.left_inv (hbs q)⟩
  -- the ends of the line
  obtain ⟨ψ, hψ, hψ', h5⟩ := exists_agreesAlong_cylinder K.bundle.toMetricBundle (f := (· + 4))
    isOpen_Iio (convex_Iio 0) (contDiff_id.add contDiff_const).contDiffOn fun t _ => by
      rw [((hasDerivAt_id' t).add_const 4).deriv]
      exact one_pos
  have hψs (q : ℝ × K.Slice) : ψ (q.1 - 4, q.2) = q :=
    (hψ' _).trans (Prod.ext (sub_add_cancel q.1 4) rfl)
  have hψf (p : ℝ × K.Slice) : (ψ p).1 = p.1 + 4 := congrArg Prod.fst (hψ' p)
  let i : ∀ k : Fin 1 ⊕ Fin 1, OpenPartialHomeomorph
      (ℝ × (Sum.elim (fun _ : Fin 1 => K) (fun _ : Fin 1 => K) k).Slice) (ℝ × K.Slice) := fun
    | .inl _ => ψ
    | .inr _ => e.trans b.symm
  have h6 : Disjoint ψ.target (e.trans b.symm).target := by
    rw [← ψ.image_source_eq_target, ← (e.trans b.symm).image_source_eq_target]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    obtain ⟨r, hr, hrq⟩ := heb ((hes q).1 hq.1)
    have h7 := congrArg Prod.fst (((hbe ((hes q).1 hq.1)).2 hrq).symm.trans hqp)
    rw [hψf] at h7
    linarith [show p.1 < 0 from (hψ p).1 hp]
  obtain ⟨T₁, F₁, W₁, h7, h8, -⟩ := B.exists_lateEnds_of_agreesAlong (κ := Fin 1 ⊕ Fin 1) le_rfl
    (N := Sum.elim (fun _ : Fin 1 => K) fun _ : Fin 1 => K) (ε := Sum.elim (fun _ => -1) fun _ => 1)
    (by rintro (k | k) <;> norm_num) (e := i)
    (by
      rintro (k | k) p
      · refine (hψ p).trans ?_
        show p.1 < 0 ↔ 0 < -1 * p.1
        rw [neg_one_mul, neg_pos]
      · show p ∈ e.source ∩ e ⁻¹' b.target ↔ 0 < 1 * p.1
        rw [one_mul]
        exact ⟨fun h => (hes p).1 h.1, fun h => ⟨(hes p).2 h, het h⟩⟩)
    (by
      rintro (k | k)
      · refine (h5.trans hBK).of_eqOn (fun p hp => ⟨hp, ?_⟩) fun _ _ => rfl
        show (ψ p).1 < 4
        rw [hψf]
        linarith [show p.1 < 0 from (hψ p).1 hp]
      · exact he.trans hB.symm)
    (by
      rintro (k | k)
      · convert (isClosed_le continuous_fst continuous_const :
          IsClosed {q : ℝ × K.Slice | q.1 ≤ 3}) using 1
        ext q
        constructor
        · rintro ⟨p, hp : 1 ≤ -1 * p.1, rfl⟩
          exact (hψf p).trans_le (by linarith)
        · intro (hq : q.1 ≤ 3)
          refine ⟨(q.1 - 4, q.2), ?_, hψs q⟩
          show 1 ≤ -1 * (q.1 - 4)
          linarith
      · convert hC.preimage hbc using 1
        ext q
        simp only [mem_preimage, mem_image]
        refine exists_congr fun p => ?_
        show 1 ≤ 1 * p.1 ∧ b.symm (e p) = q ↔ _
        rw [one_mul]
        exact and_congr_right fun hp => (hbe (one_pos.trans_le hp)).trans eq_comm)
    (by
      rintro (k | k) (l | l) hkl
      · exact (hkl (congrArg _ (Subsingleton.elim k l))).elim
      · exact h6
      · exact h6.symm
      · exact (hkl (congrArg _ (Subsingleton.elim k l))).elim)
    (fun r hr => by
      convert (hK _ (hgp (4 - r)) r hr).image_of_continuousOn (b.continuousOn_symm.mono ?_) using 1
      · ext q
        constructor
        · intro hq
          refine ⟨b q, ⟨⟨(g q.1, q.2), ?_, (hb q).symm⟩, ?_⟩, b.left_inv (hbs q)⟩
          · by_contra h
            refine hq (mem_iUnion.2 ⟨.inl 0, (q.1 - 4, q.2), ?_, hψs q⟩)
            show r < -1 * (q.1 - 4)
            linarith [hgm.lt_iff_lt.1 (not_le (α := ℝ).1 h)]
          · rintro ⟨p, hp, hpq⟩
            refine hq (mem_iUnion.2 ⟨.inr 0, p, ?_, (hbe (hr.trans_lt hp)).2 hpq.symm⟩)
            exact hp.trans_eq (one_mul p.1).symm
        · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hpe⟩, rfl⟩ hq
          obtain ⟨t, ht, htp⟩ := hbt ((hgi (4 - r)).trans_le hp)
          rw [← htp, b.left_inv (hbs _)] at hq
          obtain ⟨k | k, q, hq', hqp⟩ := mem_iUnion.1 hq
          · have h7 : r < -1 * q.1 := hq'
            have h8 : q.1 + 4 = t := (hψf q).symm.trans (congrArg Prod.fst hqp)
            linarith [hgm.le_iff_le.1 (hp.trans_eq ht.symm)]
          · have h7 : r < q.1 := hq'.trans_eq (one_mul q.1)
            exact hpe ⟨q, h7, ((hbe (hr.trans_lt h7)).1 hqp).symm.trans htp⟩
      · rintro _ ⟨⟨p, hp, rfl⟩, -⟩
        obtain ⟨t, -, htp⟩ := hbt ((hgi (4 - r)).trans_le hp)
        exact htp ▸ b.map_source (hbs _))
  let U₀ (p : ℝ × K.Slice) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if p.1 < 4 then .refl ℝ ℍ[ℝ] else R p
  have h9 : K.bundle.cylinder.IsCovered B.toMetricBundle (.refl _) U₀ := .of_regular fun p _ => by
    rcases lt_or_ge p.1 4 with hp4 | hp4
    · refine ⟨_, _, hBK.isCovered, hp4, .rfl, (if_pos hp4).symm, ?_⟩
      filter_upwards [h4.mem_nhds hp4] with q hq _ using (if_pos hq).symm
    · refine ⟨_, R, hBR, trivial, .rfl, (if_neg hp4.not_gt).symm, .of_forall fun q hq => ?_⟩
      by_cases hq4 : q.1 < 4
      · exact (hR4 hq4 hq).trans (if_pos hq4).symm
      · exact (if_neg hq4).symm
  refine ⟨T₁, F₁, U₀, W₁.late zero_le_four, b, h7.isPositive, ?_, fun p x y => ?_, fun t y ht =>
    ⟨?_, if_pos (ht.trans four_pos)⟩, eq_univ_of_forall hbs, ?_, (h7.symm.trans hB).of_eqOn
      (fun p hp => ⟨trivial, hp⟩) fun _ _ => rfl, fun t ht y => ?_, fun t ht y => ?_⟩
  · simpa only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] using
      h9.trans h7.isCovered
  · simp only [U₀]
    split_ifs
    exacts [rfl, hR p x y]
  · have h10 : 0 + 4 ≤ -1 * (t + -1 * 4) := by linarith
    refine (h8 (.inl 0) (t + -1 * 4, y) h10).trans ((hψ' _).trans (Prod.ext ?_ rfl))
    show t + -1 * 4 + 4 = t
    ring
  · rw [← b.image_source_eq_target]
    ext x
    constructor
    · rintro ⟨p, -, rfl⟩
      exact ⟨_, hgi p.1, (hb p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨t, -, htp⟩ := hbt hp
      exact ⟨_, hbs _, htp⟩
  · have h10 : -t - 1 = -(1 + t) := by ring
    rw [hb, hg0 _ (by linarith), h10, Real.arctan_neg, neg_add_eq_sub,
      Real.arctan_inv_of_pos (by linarith)]
  · have h10 : 0 + 4 ≤ 1 * (t + 1 * 4) := by linarith
    refine (congrArg b (h8 (.inr 0) (t + 1 * 4, y) h10)).trans ((b.right_inv (het ?_)).trans
      (congrArg (fun s : ℝ => e (t + s, y)) (one_mul 4)))
    show 0 < t + 1 * 4
    linarith

omit [I.Boundaryless] [J.Boundaryless] in
/-- The late parts of an end are closed. -/
private theorem isClosed_image (W : F.Ends N ε) {k : κ} (hk : ε k = 1) {t : ℝ} (ht : 0 < t) :
    IsClosed ((W.endAt k).map '' {p | t ≤ p.1}) := by
  have h1 {p : ℝ × (N k).Slice} (hp : 0 < p.1) : p ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map p).2 (by rwa [hk, one_mul])
  have h2 {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      W.time ((W.endAt k).map p) = p.1 :=
    (W.isEndSystem.apply_map k p hp).trans (by
      show ε k * p.1 = p.1
      rw [hk, one_mul])
  convert W.isEndSystem.isClosed_inter k ht using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h3 := h1 (ht.trans_le hp)
    exact ⟨(W.endAt k).map.map_source h3, hp.trans_eq (h2 h3).symm⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.symm ▸ hx
    exact ⟨p, hx'.trans_eq (h2 hp), rfl⟩

/-- **Two orbifolds which only differ by one end.**  The first one is the second one, joined with a
line over the slice.  The bundle on the line is isomorphic to that of the cylinder, and near one end
the metrics and the bundles are the same. -/
theorem exists_isJoin_line [T2Space M]
    (W : F.Ends (Sum.elim N fun _ : Fin 1 => K) (Sum.elim ε fun _ => 1))
    (W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε))
    {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hs : j.source = univ)
    (ht : j.target = univ) (hp : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hN : ∀ k t y, 0 < ε k * t →
      j ((W'.endAt (.inr k)).map (t, y)) = (W.endAt (.inl k)).map (t, y) ∧
        U ((W'.endAt (.inr k)).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hK : ∀ t y, 0 < t → ∃ s z, 1 < s ∧
      j ((W'.endAt (.inl 0)).map (s, z)) = (W.endAt (.inr 0)).map (t, y)) :
    ∃ (r : ℝ) (hr : 0 ≤ r) (F₂ : QuaternionBundle T) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (T'' : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice) 4) (F'' : QuaternionBundle T'')
      (W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) fun _ : Fin 1 => K)
        (Sum.elim (fun _ => -1) fun _ => 1))
      (a : OpenPartialHomeomorph L M) (a' : OpenPartialHomeomorph (ℝ × K.Slice) M)
      (c : Fin 1 → OpenPartialHomeomorph (ℝ × K.Slice) M),
      IsJoin F₂ (W'.late hr) W'' a a' c ∧
      F₂.IsEquivalence F (.refl M) V {x | (W.late hr).time x ≤ 0} ∧
      (∀ k t y, 0 < ε k * t → ((W.late hr).endAt (.inl k)).map (t, y) =
        a (((W'.late hr).endAt (.inr k)).map (t, y))) ∧
      (∀ t y, 0 < t → ((W.late hr).endAt (.inr 0)).map (t, y) =
        a' ((W''.endAt (.inr 0)).map (t, y))) ∧
      (∀ φ ∈ neckSlices (W'.late hr) W'' a a' (fun k => c k) 0, ∀ y, ∃ s z, 0 < s ∧
        φ y = j ((W'.endAt (.inl 0)).map (s, z))) ∧
      K.frame.cylinder.IsPositive T'' (.refl _) ∧ ∃ U₀ : ℝ × K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
        K.bundle.cylinder.IsCovered F''.toMetricBundle (.refl _) U₀ ∧
        (∀ x p q, U₀ x (p * q) = U₀ x p * U₀ x q) ∧
        ∀ t y, t < 0 → (W''.endAt (.inl 0)).map (t, y) = (t, y) ∧ U₀ (t, y) = .refl ℝ ℍ[ℝ] := by
  obtain ⟨f, hf, hf', hf0, hf1, hfr⟩ := exists_leftPlace
  have hjs (x : L) : x ∈ j.source := hs ▸ mem_univ x
  have hji {x y : L} (h : j x = j y) : x = y := j.injOn (hjs x) (hjs y) h
  -- the two ends which differ
  let e : OpenPartialHomeomorph (ℝ × K.Slice) L := (W'.endAt (.inl 0)).map
  let e₁ : OpenPartialHomeomorph (ℝ × K.Slice) M := (W.endAt (.inr 0)).map
  have hes (p : ℝ × K.Slice) : p ∈ e.source ↔ 0 < p.1 :=
    ((W'.endAt (.inl 0)).mem_source_map p).trans (iff_of_eq (congrArg (0 < ·) (one_mul p.1)))
  have hes₁ (p : ℝ × K.Slice) : p ∈ e₁.source ↔ 0 < p.1 :=
    ((W.endAt (.inr 0)).mem_source_map p).trans (iff_of_eq (congrArg (0 < ·) (one_mul p.1)))
  have hea : K.bundle.cylinder.AgreesAlong F'.toMetricBundle e :=
    have h := (W'.endAt (.inl 0)).isIdentification
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  have hea₁ : K.bundle.cylinder.AgreesAlong F.toMetricBundle e₁ :=
    have h := (W.endAt (.inr 0)).isIdentification
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  have hC {t : ℝ} (ht : 0 < t) : IsClosed (e '' {p | t ≤ p.1}) :=
    isClosed_image W' (k := .inl 0) rfl ht
  have hNe {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      (W'.endAt (.inr k)).map p ∈ (W'.endAt (.inr k)).map.target ∧
        (W'.endAt (.inr k)).map p ∉ e.target :=
    have h := (W'.endAt (.inr k)).map.map_source (((W'.endAt (.inr k)).mem_source_map p).2 hp)
    ⟨h, fun h' => disjoint_left.1 (W'.isEndSystem.disjoint (i := .inl 0) (j := .inr k) (by simp))
      h' h⟩
  obtain ⟨F₂, V, hF₂, h1, h2, hV⟩ := exists_isEquivalence_agreesAlong hp hU hmul W
    (hC one_pos).isOpen_compl e₁.open_target (fun x hx hx' => by
      obtain ⟨p, hp', h3⟩ := e₁.image_source_eq_target.symm ▸ hx'
      obtain ⟨s, z, hs1, h4⟩ := hK p.1 p.2 ((hes₁ p).1 hp')
      exact hx.2 ⟨(s, z), hs1.le, hji (h4.trans h3)⟩)
    fun x hx hx0 => by
      obtain ⟨k | k, p, hp', rfl⟩ := W.isEndSystem.exists_map_eq hx0
      · have h3 := ((W.endAt (.inl k)).mem_source_map p).1 hp'
        obtain ⟨h4, h5⟩ := hNe h3
        refine ⟨_, ⟨hjs _, fun ⟨q, hq, hqp⟩ => h5 (hqp ▸ e.map_source ((hes q).2
          (one_pos.trans_le hq)))⟩, (hN k _ _ h3).1, ?_⟩
        filter_upwards [(W'.endAt (.inr k)).map.open_target.mem_nhds h4] with z hz
        obtain ⟨q, hq, rfl⟩ := (W'.endAt (.inr k)).map.image_source_eq_target.symm ▸ hz
        exact (hN k _ _ (((W'.endAt (.inr k)).mem_source_map q).1 hq)).2
      · obtain rfl := Subsingleton.elim 0 k
        exact (hx (e₁.map_source hp')).elim
  -- the first part
  obtain ⟨i, hi, hi1, hi2, hi3⟩ := exists_pushedEnd hes hea (δ := 1 / 8) (by norm_num)
    (hC (by norm_num)) hf hf' hf0
  have hiD {x : L} {p : ℝ × K.Slice} (hp : 1 / 2 ≤ p.1) : i x ≠ e p := fun h => by
    have hp0 : 0 < p.1 := (half_pos one_pos).trans_le hp
    by_cases hx : x ∈ e.target
    · obtain ⟨q, hq, rfl⟩ := e.image_source_eq_target.symm ▸ hx
      have h3 := hfr.subset ⟨q.1, (hes q).1 hq, rfl⟩
      have h4 := e.injOn ((hes _).2 h3.1) ((hes p).2 hp0) ((hi3 q ((hes q).1 hq)).symm.trans h)
      exact hp.not_gt (h4 ▸ h3.2)
    · exact hx ((hi2 x hx).symm.trans h ▸ e.map_source ((hes p).2 hp0))
  -- the end in the first orbifold
  let d : OpenPartialHomeomorph (ℝ × K.Slice) M := e.trans j
  have hds (p : ℝ × K.Slice) : p ∈ d.source ↔ 0 < p.1 := (and_iff_left (hjs _)).trans (hes p)
  have heC {p : ℝ × K.Slice} (hp : p ∈ e.source) (hp1 : p.1 < 1) : e p ∉ e '' {p | 1 ≤ p.1} :=
    fun ⟨q, hq, hqp⟩ =>
      (e.injOn ((hes q).2 (one_pos.trans_le hq)) hp hqp ▸ hq : 1 ≤ p.1).not_gt hp1
  have hd : K.bundle.cylinder.AgreesAlong F₂.toMetricBundle
      (d.restrOpen {p | p.1 < 1} (isOpen_lt continuous_fst continuous_const)) :=
    (hea.trans h1).of_eqOn (fun p hp' => ⟨hp'.1.1, hjs _, heC hp'.1.1 hp'.2⟩) fun _ _ => rfl
  have hj : F'.IsCovered F₂.toMetricBundle j fun x => (U x).trans (V (j x)).symm :=
    (j.trans_refl ▸ hU.trans hF₂.isCovered.symm : _)
  have hjm (x : L) (p q : ℍ[ℝ]) : (V (j x)).symm (U x (p * q)) =
      (V (j x)).symm (U x p) * (V (j x)).symm (U x q) :=
    (V (j x)).injective (by simp [hmul, hF₂.map_mul])
  obtain ⟨T'', F'', U₀, W'', b, hT, hU₀, hm, hW, h3, h4, h5, h6, h7⟩ := exists_line (F := F₂) hds
    hes₁ (hea.isPositive.trans hp) (hea.isCovered.trans hj) (fun x => hjm (e x))
    (fun p hp' hp1 hr => by
      rw [hV _ ⟨hjs _, heC hp'.1 hp1⟩ ((hea.isPositive.lift_mem_regular_iff hp'.1).2 hr)]
      exact LinearIsometryEquiv.self_trans_symm _) hd
    ((hea₁.trans h2).of_eqOn (fun p hp => ⟨hp, e₁.map_source hp⟩) fun _ _ => rfl) (fun x hx => by
      obtain ⟨p, hp', rfl⟩ := e₁.image_source_eq_target.symm ▸ hx
      obtain ⟨s, z, hs1, h⟩ := hK p.1 p.2 ((hes₁ p).1 hp')
      exact ⟨(s, z), hs1, h⟩) (isClosed_image W (k := .inr 0) rfl one_pos) fun t ht0 r hr => by
      have h3 : IsClosed (d '' {p | t ≤ p.1}) := by
        have h3 := (j.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht).isClosedMap _ (hC ht0)
        rwa [image_image] at h3
      have h4 : IsOpen (e₁ '' {p | r < p.1}) := e₁.isOpen_image_of_subset_source
        (isOpen_lt continuous_const continuous_fst) fun p hp => (hes₁ p).2 (hr.trans_lt hp)
      refine (W.isEndSystem.isCompact_le r).of_isClosed_subset (h3.inter h4.isClosed_compl) ?_
      rintro _ ⟨⟨p, hp', rfl⟩, hpe⟩
      by_contra h
      have h := not_le (α := ℝ).1 h
      obtain ⟨k | k, q, hq, hqx⟩ := W.isEndSystem.exists_map_eq (hr.trans_lt h)
      · have h5 := ((W.endAt (.inl k)).mem_source_map q).1 hq
        exact (hNe h5).2 (hji ((hN k _ _ h5).1.trans hqx) ▸
          e.map_source ((hes p).2 (ht0.trans_le hp')))
      · obtain rfl := Subsingleton.elim 0 k
        have h5 : W.time (e₁ q) = 1 * q.1 := W.isEndSystem.apply_map (.inr 0) q hq
        rw [one_mul] at h5
        exact hpe ⟨q, (h.trans_eq (congrArg W.time hqx.symm)).trans_eq h5, hqx⟩
  -- the neck
  obtain ⟨φ, h8, h9, h10⟩ := exists_agreesAlong_cylinder K.bundle.toMetricBundle
    (f := fun u => 1 / 2 + Real.arctan u / 16) isOpen_univ convex_univ
    (contDiff_const.add (Real.contDiff_arctan.div_const _)).contDiffOn fun t _ => by
      rw [(((Real.hasDerivAt_arctan t).div_const 16).const_add (1 / 2)).deriv]
      positivity
  let c : OpenPartialHomeomorph (ℝ × K.Slice) M :=
    φ.trans (d.restrOpen {p | p.1 < 1} (isOpen_lt continuous_fst continuous_const))
  have hc (p : ℝ × K.Slice) : c p = d (1 / 2 + Real.arctan p.1 / 16, p.2) := congrArg d (h9 p)
  have hc0 (y : K.Slice) : c (0, y) = d (1 / 2, y) := by
    rw [hc, Real.arctan_zero, zero_div, add_zero]
  have hcs (y : K.Slice) : (0, y) ∈ c.source := by
    have h11 : φ (0, y) = (1 / 2, y) := by rw [h9, Real.arctan_zero, zero_div, add_zero]
    have h12 : φ (0, y) ∈ d.source ∩ {p | p.1 < 1} :=
      mem_of_eq_of_mem h11 ⟨(hds _).2 (half_pos one_pos), (half_lt_self one_pos : (1 / 2 : ℝ) < 1)⟩
    exact ⟨(h8 _).2 trivial, h12⟩
  let a : OpenPartialHomeomorph L M := i.trans j
  have has (x : L) : x ∈ a.source := ⟨hi.ge (mem_univ x), hjs _⟩
  have hat {p : ℝ × K.Slice} (hp : 1 / 2 ≤ p.1) : d p ∉ a.target := fun h =>
    hiD hp (hji (a.right_inv h))
  refine ⟨4, zero_le_four, F₂, V, T'', F'', W'', a, b, fun _ => c, ⟨eq_univ_of_forall has, h3,
    (hi1.trans h1).of_eqOn (fun x hx => ⟨hx.1, hjs _, fun ⟨p, hp, hpx⟩ => ?_⟩) fun _ _ => rfl, h5,
    disjoint_right.2 fun x hx => ?_, fun _ => hcs, fun _ => h10.trans hd,
    fun k => ⟨0, fun t ht y => ?_⟩, fun k => ⟨0, fun t ht y => ?_⟩, ?_, ?_⟩, ?_,
    fun k t y hk => ?_, fun t y hy => ?_, ?_, hT, U₀, hU₀, hm, hW⟩
  · exact hiD ((half_le_self zero_le_one).trans hp) hpx.symm
  · obtain ⟨p, hp, rfl⟩ := h4 ▸ hx
    exact hat (le_of_lt hp)
  · obtain rfl := Subsingleton.elim 0 k
    have h11 : 0 < t + 1 * 4 := by linarith
    have h12 : t + 1 * 4 - 3 = 1 + t := by ring
    refine (hc _).trans (congrArg j (Eq.trans ?_ (hi3 (t + 1 * 4, y) h11).symm))
    refine congrArg (fun s => e (s, y)) ?_
    rw [hf1 _ (by linarith), Real.arctan_neg, Real.arctan_inv_of_pos (by linarith), h12, neg_sub]
  · obtain rfl := Subsingleton.elim 0 k
    exact (hc _).trans ((h6 t ht y).symm.trans (congrArg b (hW (-t) y (neg_lt_zero.2 ht)).1.symm))
  · rintro ⟨k, y⟩ ⟨l, z⟩ h
    obtain rfl := Subsingleton.elim k l
    exact congrArg (Sigma.mk k) (congrArg Prod.snd (c.injOn (hcs y) (hcs z) h))
  · refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun _ => ?_)
    · obtain ⟨z, rfl⟩ : ∃ z, j z = x := ⟨_, j.right_inv (ht ▸ mem_univ x)⟩
      have h11 {z' : L} (h : i z' = z) : False := hx (.inl (h ▸ a.map_source (has z')))
      by_cases hz : z ∈ e.target
      · obtain ⟨⟨s, y⟩, hs0, rfl⟩ := e.image_source_eq_target.symm ▸ hz
        rcases lt_trichotomy s (1 / 2) with h | rfl | h
        · obtain ⟨t, ht0, rfl⟩ : s ∈ f '' Ioi 0 := hfr.ge ⟨(hes _).1 hs0, h⟩
          exact (h11 (hi3 (t, y) ht0)).elim
        · exact mem_iUnion.2 ⟨0, y, hc0 y⟩
        · exact (hx (.inr (h4.ge ⟨(s, y), h, rfl⟩))).elim
      · exact (h11 (hi2 z hz)).elim
    · rintro _ ⟨y, rfl⟩ (h | h)
      · exact hat (p := (1 / 2, y)) le_rfl (mem_of_eq_of_mem (hc0 y).symm h)
      · obtain ⟨p, hp, hpy⟩ := h4.subset h
        exact hp.ne' (congrArg Prod.fst (d.injOn ((hds p).2 ((half_pos one_pos).trans hp))
          ((hds (1 / 2, y)).2 (half_pos one_pos)) (hpy.trans (hc0 y))))
  · simpa only [W.time_late, sub_nonpos] using hF₂
  · have h11 : ε k * ε k = 1 := W.sign_mul_self (.inl k)
    have h12 : 0 < ε k * (t + ε k * 4) := by
      rw [mul_add, ← mul_assoc, h11]
      linarith
    exact (hN k _ y h12).1.symm.trans
      (congrArg j (hi2 _ (hNe (p := (t + ε k * 4, y)) h12).2).symm)
  · exact (congrArg (fun s : ℝ => e₁ (t + s, y)) (one_mul 4)).trans (h7 t hy y).symm
  · rintro φ (rfl | ⟨t, ht0, rfl | rfl⟩) y
    · exact ⟨1 / 2, y, half_pos one_pos, hc0 y⟩
    · have h11 : 0 < t + 1 * 4 := by linarith
      exact ⟨_, y, (hfr.subset ⟨_, h11, rfl⟩).1, congrArg j (hi3 (t + 1 * 4, y) h11)⟩
    · obtain ⟨⟨s, z⟩, hs0, h⟩ := h4.subset
        (b.map_source (h3.ge (mem_univ ((W''.endAt (.inl 0)).map (-t, y)))))
      exact ⟨s, z, (half_pos one_pos).trans hs0, h.symm⟩

end FurtherProofs.Orbifold
