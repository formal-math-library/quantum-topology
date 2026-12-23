/-
Metrics on four-orbifolds with ends which do not depend on the time on a part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticTerm

/-!
# Metrics which do not depend on the time on a part

A four-orbifold with ends contains the product of the line and an open set `O` of a closed
three-orbifold, which runs from an incoming to an outgoing end.  Then there are a metric and a
connection which are products on the ends and near a given closed set in `O`, for all times.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_staticEnds`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (deriv_pos_of_strictMonoOn exists_timeShift)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The ends of an orbifold as ends of a bundle which is the same on them. -/
private def Ends.change {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁} (W : F.Ends N ε)
    {D : Set M} (hD : IsOpen D) (h : F.toMetricBundle.IsIdentification F₁.toMetricBundle
      (OpenPartialHomeomorph.ofSet D hD)) (hW : ∀ x, 0 < W.time x → x ∈ D) : F₁.Ends N ε where
  endAt k :=
    { map := (W.endAt k).map
      mem_source_map := (W.endAt k).mem_source_map
      isIdentification := ((W.endAt k).isIdentification.trans h).of_eqOnSource
        ⟨ext fun p => ⟨fun hp => ⟨hp, hW _ ((((W.endAt k).mem_source_map p).1 hp).trans_eq
          (W.isEndSystem.apply_map k p hp).symm)⟩, And.left⟩, fun _ _ => rfl⟩ }
  sign_mul_self := W.sign_mul_self
  time := W.time
  isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
    W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩

variable [T2Space M] [Finite κ]

/-- **Metrics and connections which are products on the ends and on a static part**, for all times.
-/
theorem exists_staticEnds (hε : ∀ k, ε k * ε k = 1)
    {e : ∀ k, OpenPartialHomeomorph (ℝ × (N k).Slice) M}
    (hs : ∀ k p, p ∈ (e k).source ↔ 0 < ε k * p.1)
    (he : ∀ k, (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (e k))
    (hC : ∀ k, IsClosed (e k '' {p | 1 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ)
    {Y : SliceDatum J} {O' : Set Y.Slice} {j : OpenPartialHomeomorph (ℝ × Y.Slice) M}
    (hjs : j.source = univ ×ˢ O') (hj : Y.bundle.cylinder.AgreesAlong F.toMetricBundle j)
    {l : Bool → κ} (hl : ∀ b, ε (l b) = cond b 1 (-1))
    {i : ∀ b, OpenPartialHomeomorph Y.Slice (N (l b)).Slice} (his : ∀ b, O' ⊆ (i b).source)
    (hi : ∀ b, Y.bundle.IsIdentification (N (l b)).bundle.toMetricBundle (i b))
    (hij : ∀ b t, ∀ y ∈ O', 0 < ε (l b) * t → e (l b) (t, i b y) = j (t + ε (l b), y))
    (hj0 : ∀ t, ∀ y ∈ O', |t| ≤ 1 → ∀ k, j (t, y) ∉ (e k).target)
    {C : Set Y.Slice} (hCY : IsClosed C) (hCO' : C ⊆ O') :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (W : F₁.Ends N ε) (O : Set Y.Slice)
      (j₁ : OpenPartialHomeomorph (ℝ × Y.Slice) M) (γ : ℝ → ℝ) (r : ℝ),
      F.AgreesAlong F₁.toMetricBundle (.refl M) ∧ IsOpen O ∧ C ⊆ O ∧ O ⊆ O' ∧
      j₁.source = univ ×ˢ O ∧
      Y.bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle j₁ ∧
      ContDiff ℝ ∞ γ ∧ (∀ t, 0 < deriv γ t) ∧ range γ = univ ∧ (∀ t y, j₁ (t, y) = j (γ t, y)) ∧
      (∀ b t, ∀ y ∈ O, 0 < ε (l b) * t → (W.endAt (l b)).map (t, i b y) = j₁ (t + ε (l b), y)) ∧
      (∀ t, ∀ y ∈ O, |t| ≤ 1 → W.time (j₁ (t, y)) ≤ 0) ∧ IsClosed (j₁ '' (univ ×ˢ C)) ∧
      0 ≤ r ∧ ∀ k t y, 0 < ε k * t → (W.endAt k).map (t, y) = e k (t + ε k * r, y) := by
  obtain ⟨T₀, F₀, W₀, hF₀, hW₀, -⟩ := exists_lateEnds_of_agreesAlong le_rfl hε hs he hC hd hK
  simp only [zero_add] at hW₀
  -- the change of the time
  obtain ⟨τ, hτs, hτt, hτm, hτ, hτ', hτ1, hτ2⟩ := exists_timeShift (c := 4) (by norm_num)
  have hr (t : ℝ) : τ (τ.symm t) = t := τ.right_inv (hτt ▸ mem_univ t)
  have hm : StrictMono τ.symm := fun s t h => by rwa [← hτm.lt_iff_lt, hr, hr]
  have h1 {t : ℝ} (ht : t ≤ -1) : τ.symm t = t - 4 := hτm.injective (by
    rw [hr, hτ1 _ (by linarith), sub_add_cancel])
  have h2 {t : ℝ} (ht : 1 ≤ t) : τ.symm t = t + 4 := hτm.injective (by
    rw [hr, hτ2 _ (by linarith), add_sub_cancel_right])
  have h3 (b : Bool) {t : ℝ} (ht : 1 ≤ ε (l b) * t) : τ.symm t = t + ε (l b) * 4 := by
    rw [hl] at ht ⊢
    cases b
    · rw [cond_false] at ht ⊢
      rw [h1 (by linarith)]
      ring
    · rw [cond_true] at ht ⊢
      rw [h2 (by linarith)]
      ring
  have h4 (t : ℝ) : ∃ b, ε (l b) * t = |t| := by
    rcases le_total 0 t with h | h
    · exact ⟨true, by rw [hl, cond_true, one_mul, abs_of_nonneg h]⟩
    · exact ⟨false, by rw [hl, cond_false, neg_one_mul, abs_of_nonpos h]⟩
  have h5 (k : κ) (t : ℝ) : ε k * (t - ε k) = ε k * t - 1 := by rw [mul_sub, hε]
  have h6 (k : κ) (t : ℝ) : ε k * (t + ε k * 4) = ε k * t + 4 := by
    rw [mul_add, ← mul_assoc, hε, one_mul]
  -- the part of the orbifold
  let j₀ : OpenPartialHomeomorph (ℝ × Y.Slice) M := (τ.symm.prod (.refl _)).trans j
  have hj₀ : j₀.source = univ ×ˢ O' := by
    ext p
    refine ⟨fun h => ⟨mem_univ _, (hjs.le h.2).2⟩, fun h => ⟨⟨?_, mem_univ _⟩, ?_⟩⟩
    exacts [hτt.ge (mem_univ p.1), hjs.ge ⟨mem_univ _, h.2⟩]
  have h7 (b : Bool) {t : ℝ} (ht : 1 ≤ ε (l b) * t) {y : Y.Slice} (hy : y ∈ O') :
      j₀ (t, y) = (W₀.endAt (l b)).map (t - ε (l b) + ε (l b) * 4, i b y) := by
    have h7 : 4 ≤ ε (l b) * (t - ε (l b) + ε (l b) * 4) := by
      rw [h6, h5]
      linarith
    refine Eq.trans ?_ ((hW₀ (l b) _ h7).trans (hij b _ y hy (by linarith))).symm
    show j (τ.symm t, y) = _
    rw [h3 b ht]
    congr 2
    ring
  let W' := W₀.late (R := 4) (by norm_num)
  have h8 {t : ℝ} (ht : 1 ≤ |t|) {y : Y.Slice} (hy : y ∈ O') : W'.time (j₀ (t, y)) = |t| - 1 := by
    obtain ⟨b, hb⟩ := h4 t
    have h8 : ε (l b) * (t - ε (l b) + ε (l b) * 4) = |t| + 3 := by
      rw [h6, h5, hb]
      ring
    have h9 := W₀.isEndSystem.apply_map (l b) (t - ε (l b) + ε (l b) * 4, i b y)
      (((W₀.endAt (l b)).mem_source_map _).2 (h8 ▸ by positivity))
    refine (congrArg (W₀.time · - 4) (h7 b (hb ▸ ht) hy)).trans ?_
    refine (congrArg (· - 4) (h9.trans h8)).trans ?_
    ring
  have h9 {t : ℝ} (ht : |t| ≤ 1) {y : Y.Slice} (hy : y ∈ O') : W'.time (j₀ (t, y)) ≤ 0 := by
    refine sub_nonpos.2 (not_lt.1 fun h => ?_)
    obtain ⟨k, p, hp, hpx⟩ := W₀.isEndSystem.exists_map_eq (h.trans' (by norm_num))
    have h10 : 4 < ε k * p.1 := h.trans_eq ((congrArg W₀.time hpx).symm.trans
      (W₀.isEndSystem.apply_map k p hp))
    have h11 : e k p = j (τ.symm t, y) := (hW₀ k p h10.le).symm.trans hpx
    have hpe : p ∈ (e k).source := (hs k p).2 (by linarith)
    rcases le_or_gt |τ.symm t| 1 with h12 | h12
    · exact hj0 _ y hy h12 k (h11 ▸ (e k).map_source hpe)
    · obtain ⟨b, hb⟩ := h4 (τ.symm t)
      have h13 : 0 < ε (l b) * (τ.symm t - ε (l b)) := by
        rw [h5, hb]
        linarith
      have h14 := hij b _ y hy h13
      rw [sub_add_cancel] at h14
      have hqe : (τ.symm t - ε (l b), i b y) ∈ (e (l b)).source := (hs _ _).2 h13
      obtain rfl : k = l b := by_contra fun hk => disjoint_left.1 (hd hk) ((e k).map_source hpe)
        (h11.trans h14.symm ▸ (e (l b)).map_source hqe)
      rw [(e (l b)).injOn hpe hqe (h11.trans h14.symm), h5, hb] at h10
      have h15 := hm.monotone (abs_le.1 ht).1
      have h16 := hm.monotone (abs_le.1 ht).2
      rw [h1 le_rfl] at h15
      rw [h2 le_rfl] at h16
      have h17 : |τ.symm t| ≤ 5 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  -- a smaller open set
  have hO' : IsOpen O' := by
    have h10 := j.open_source.preimage (Continuous.prodMk_right (0 : ℝ))
    rwa [hjs, mk_preimage_prod_right (mem_univ _)] at h10
  obtain ⟨O, hO, hCO, hOO'⟩ := normal_exists_closure_subset hCY hO' hCO'
  have hcl : IsClosed (j₀ '' univ ×ˢ closure O) :=
    W'.isClosed_image_univ_prod hj₀ isClosed_closure hOO' fun t ht y hy => h8 ht hy
  -- nothing changes on the ends
  have hD : IsOpen {x | 0 < W'.time x} :=
    isOpen_lt continuous_const W'.isEndSystem.contMDiff.continuous
  have hid : Y.bundle.toMetricBundle.cylinder.IsIdentification F₀.toMetricBundle
      (j₀.trans (.ofSet _ hD)) := .of_forall_exists fun x hx => by
    obtain ⟨b, hb⟩ := h4 x.1
    have hy : x.2 ∈ O' := (hj₀.le hx.1).2
    have ht : 1 < ε (l b) * x.1 := hb ▸ not_le.1 fun ht => (h9 ht hy).not_gt hx.2
    refine ⟨_, ((hi b).cylinder.trans ((N (l b)).bundle.toMetricBundle.isIdentification_translate
      (-ε (l b) + ε (l b) * 4))).trans (W₀.endAt (l b)).isIdentification,
      ⟨⟨⟨mem_univ _, his b hy⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · refine ((W₀.endAt (l b)).mem_source_map _).2 ?_
      show 0 < ε (l b) * (x.1 + (-ε (l b) + ε (l b) * 4))
      rw [← add_assoc, ← sub_eq_add_neg, h6, h5]
      linarith
    · filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        ht, (hO'.preimage continuous_snd).mem_nhds hy] with p hp hpO
      refine (h7 b (le_of_lt hp) hpO).trans ?_
      rw [sub_eq_add_neg, add_assoc]
      rfl
  have hγ (t : ℝ) : 0 < deriv τ.symm t := deriv_pos_of_strictMonoOn (hm.strictMonoOn _)
    hτ'.contDiffOn hτ.contDiffOn (hτt.ge (mem_univ t))
  have hja : Y.bundle.cylinder.AgreesAlong F₀.toMetricBundle j₀ := by
    have h10 := (((MetricBundle.AgreesAlong.refl Y.bundle.toMetricBundle).prod (τ := τ.symm)
      hτ'.contDiffOn hτ.contDiffOn fun t _ => hγ t).trans hj).trans hF₀
    rwa [OpenPartialHomeomorph.trans_refl] at h10
  obtain ⟨T₁, F₁, s, hso, D', hD', hF₁, hs₁, -, hDD', hid₁, hid₂⟩ :=
    exists_isIdentification_of_trans hja.isPositive hja.isCovered hcl
      (image_subset_iff.2 fun p hp => j₀.map_source (hj₀.ge ⟨mem_univ _, hOO' hp.2⟩)) hD hid
  have hOs {p : ℝ × Y.Slice} (hp : p ∈ univ ×ˢ O) : p ∈ j₀.source ∩ s := by
    have h10 : p ∈ j₀.source := hj₀.ge ⟨mem_univ _, hOO' (subset_closure hp.2)⟩
    have h11 := (hs₁ (mem_image_of_mem j₀ ⟨mem_univ _, subset_closure hp.2⟩)).2
    rw [mem_preimage, j₀.left_inv h10] at h11
    exact ⟨h10, h11⟩
  refine ⟨T₁, F₁, W'.change hD' hid₂ fun x hx => hDD' hx, O,
    j₀.restrOpen (univ ×ˢ O) (isOpen_univ.prod hO), τ.symm, 4, ?_, hO, hCO,
    subset_closure.trans hOO', inter_eq_right.2 fun p hp => (hOs hp).1, ?_, hτ', hγ, ?_,
    fun _ _ => rfl, fun b t y hy ht => ?_, fun t y hy ht => h9 ht (hOO' (subset_closure hy)),
    W'.isClosed_image_univ_prod (j := j₀) hj₀ hCY hCO' fun t ht y hy => h8 ht hy, by norm_num,
    fun k t y ht => hW₀ k _ (((le_add_iff_nonneg_left 4).2 ht.le).trans_eq (h6 k t).symm)⟩
  · have h10 := hF₀.trans (F' := F₀.toMetricBundle) (j := .refl M) ⟨hF₁.1.symm, hF₁.2⟩
    rwa [OpenPartialHomeomorph.trans_refl] at h10
  · exact (hid₁.restrOpen (isOpen_univ.prod hO)).of_eqOnSource ⟨ext fun p =>
      ⟨fun hp => ⟨hOs hp.2, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩, fun _ _ => rfl⟩
  · exact eq_univ_of_forall fun t => ⟨τ t, τ.left_inv (hτs.ge (mem_univ t))⟩
  · have h10 := h7 b (t := t + ε (l b)) (by
      rw [mul_add, hε]
      linarith) (hOO' (subset_closure hy))
    rw [add_sub_cancel_right] at h10
    exact h10.symm

end FurtherProofs.Orbifold.QuaternionBundle
