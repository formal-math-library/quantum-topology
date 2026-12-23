/-
Punctures of four-orbifolds which are cones near some points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IsometricPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.NewEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# Punctures exist

A four-orbifold with ends which is a cone near finitely many other points has further ends in the
place of these points.  This is so for all bundles over it at once: the new frames and ends only
depend on the frames, the old ends and the cones.

## Main definition

* `FurtherProofs.Orbifold.CutCones.IsTurned`: the frames with the new ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_near`: connections which are given
  near finitely many points.
* `FurtherProofs.Orbifold.CutCones.exists_puncture`: one bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_puncture`: all bundles with the same
  frames and the same cones.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MeasureTheory
open Set Manifold Filter Function TopologicalSpace Module
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- **Countable closed sets have no interior.** -/
theorem MetricFrame.dense_compl_of_countable {n : ℕ} (T : MetricFrame I M n) (hn : 2 ≤ n)
    {P : Set M} (hP : P.Countable) (hc : IsClosed P) : Dense Pᶜ := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact fun x => isEmptyElim x
  refine dense_of_isSlight (I := I) ?_
  rw [← preimage_compl, compl_compl]
  refine ⟨hc.preimage continuous_proj, fun x => ?_⟩
  rw [(((countable_preimage_proj I hP).mono inter_subset_right).image _).dimH_zero, zero_add,
    T.finrank_eq]
  exact_mod_cast hn

/-- **Connections which are given near finitely many points.** -/
theorem QuaternionBundle.exists_isConnection_near [T2Space M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι : Type*} [Finite ι] {q : ι → M}
    (hq : q.Injective) {A : ι → M → FormSpace} (hA : ∀ i, F.IsConnection (A i)) :
    ∃ B, F.IsConnection B ∧ ∀ i, B =ᶠ[𝓝 (q i)] A i := by
  classical
  have := Fintype.ofFinite ι
  choose φ hφ h0 h1 _ using fun i => exists_isSmoothFunction_zero_one_nhds I
    ((toFinite {l | l ≠ i}).image q).isClosed (isClosed_singleton (x := q i)) (by
      rw [disjoint_singleton_right]
      rintro ⟨l, hl, hli⟩
      exact hl (hq hli))
  have h2 (s : Finset ι) : F.IsConnection fun x => ∑ i ∈ s, φ i x • A i x := by
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
    | cons i s hi ih =>
      simp only [Finset.sum_cons]
      refine ⟨((hA i).1.smul (hφ i)).add ih.1, fun x l => ?_⟩
      rw [PiLp.add_apply, Quaternion.re_add, ih.2, add_zero, PiLp.smul_apply, Quaternion.re_smul,
        (hA i).2, smul_zero]
  refine ⟨_, h2 Finset.univ, fun i => ?_⟩
  have h3 (l : ι) (hl : l ≠ i) : ∀ᶠ x in 𝓝 (q i), φ l x = 0 :=
    eventually_nhdsSet_iff_forall.1 (h0 l) (q i) ⟨i, hl.symm, rfl⟩
  have h4 : ∀ᶠ x in 𝓝 (q i), ∀ l, l ≠ i → φ l x = 0 := eventually_all.2 fun l => by
    by_cases hl : l = i
    · exact .of_forall fun x h => absurd hl h
    · filter_upwards [h3 l hl] with x hx _ using hx
  filter_upwards [h4, eventually_nhdsSet_iff_forall.1 (h1 i) (q i) rfl] with x hx hx1
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [hx l hl, zero_smul])
    fun h => absurd (Finset.mem_univ i) h, hx1, one_smul]

/-- Matrices which are a multiple of an isometry and keep the orientation. -/
private theorem mul_inv_mem {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {l : ℝ} (hl : 0 < l)
    (hB : B * Bᵀ = l ^ 2 • 1) (hd : 0 < B.det) :
    B * (l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h1 : (l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = l⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have h2 : B * (l • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = l⁻¹ • B := by
    rw [h1, Matrix.mul_smul, mul_one]
  have h3 : l⁻¹ • B ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hB,
      smul_smul, smul_smul]
    rw [show l⁻¹ * l⁻¹ * l ^ 2 = 1 by field_simp, one_smul]
  rw [h2, Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨h3, ?_⟩
  have h4 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 h3)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
  refine (mul_self_eq_one_iff.1 h4).resolve_right fun h5 => ?_
  have h6 : 0 < (l⁻¹ • B).det := by
    rw [Matrix.det_smul]
    positivity
  linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {q : ι → M}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N₀ i).Slice) M} {r : ι → ℝ} {O : Opens M} {K : Set M}

namespace CutCones

variable (d : CutCones I q c r O K)

omit [I.Boundaryless] in
/-- The metric with the new ends. -/
def metric (T : MetricFrame I M 4) : (T.onPart O).Stretch :=
  (T.onPart O).conformal d.isSmoothFunction_factor d.factor_pos

/-- The frames `T'` are those of `T` with the metric with the new ends, turned on these such that
they are those of the cylinders. -/
def IsTurned (T : MetricFrame I M 4) (T' : MetricFrame I O 4) : Prop :=
  ∃ (S : O → Matrix (Fin 4) (Fin 4) ℝ) (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hm : ∀ i l, Measurable[borel O] fun x => S x i l),
    T' = ((T.onPart O).stretch (d.metric T)).regauge S hS hm ∧ (∀ y, d.time y ≤ 2 / 3 → S y = 1) ∧
      ∀ i, (N₀ i).frame.cylinder.IsIdentification T' ((d.map i).restrOpen {p | 2 / 3 < p.1}
        (isOpen_lt continuous_const continuous_fst))

variable {d} in
/-- **The frames with the new ends** only depend on the old frames and on the cones. -/
theorem IsTurned.isIdentification {T₁ T₂ : MetricFrame I M 4} {T₁' T₂' : MetricFrame I O 4}
    (h₁ : d.IsTurned T₁ T₁') (h₂ : d.IsTurned T₂ T₂') (hT : T₁.IsIdentification T₂ (.refl M))
    (F₁ : QuaternionBundle T₁) (F₂ : QuaternionBundle T₂) {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjs : j.source = univ) : T₁'.IsIdentification T₂' (.refl O) := by
  obtain ⟨S₁, hS₁, hm₁, rfl, h1, h1'⟩ := h₁
  obtain ⟨S₂, hS₂, hm₂, rfl, h2, h2'⟩ := h₂
  have h4 : (T₁.onPart O).IsIdentification (T₂.onPart O) (.refl O) := by
    have h5 := F₁.toMetricBundle.isIdentification_onPart (j := j) fun y _ => hj y
    have h6 := F₂.toMetricBundle.isIdentification_onPart (j := j) fun y _ => hj y
    refine ((h5.toIsIdentification.trans hT).trans h6.toIsIdentification.symm).of_eqOnSource
      ⟨ext fun y => ⟨fun _ => ⟨⟨hjs.ge (mem_univ y), trivial⟩, ?_⟩, fun _ => mem_univ _⟩,
        fun y _ => ?_⟩
    · exact j.map_source (hjs.ge (mem_univ y))
    · exact (j.left_inv (hjs.ge (mem_univ y))).symm
  have hO : IsOpen {y : O | 2 / 3 < d.time y} :=
    isOpen_lt continuous_const d.isSmoothFunction_time.continuous
  refine (h4.stretch (G := d.metric T₂) (G' := d.metric T₁) fun _ _ => rfl).regauge hS₁ hm₁ hS₂ hm₂
    (hO := hO) (.of_forall fun y hy => ?_) fun y hy => ⟨h1 y (not_lt.1 hy), h2 y (not_lt.1 hy)⟩
  have hy' : 2 / 3 < d.time y := hy
  obtain ⟨i, p, hp, rfl⟩ := d.exists_map_eq y (by linarith)
  rw [d.time_map i p hp] at hy'
  set e := (d.map i).restrOpen {p | 2 / 3 < p.1} (isOpen_lt continuous_const continuous_fst)
  have h5 : d.map i p ∈ e.target :=
    e.map_source ⟨(d.source_eq i).ge (show -1 < p.1 by linarith), hy'⟩
  exact ⟨e.symm.trans e, ⟨h5, e.map_target h5⟩, eventually_of_mem (e.open_target.mem_nhds h5)
    fun z hz => e.right_inv hz, (h1' i).symm.trans (h2' i)⟩

variable [J.Boundaryless] [T2Space M] [Finite ι]

/-- **An orbifold with cones has further ends** in the place of their vertices. -/
theorem exists_puncture {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (hF : ∀ i, F.IsConeAt (N₀ i) (q i) (c i) (r i)) (hqi : q.Injective)
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hq : ∀ i, q i ∈ K) {j : OpenPartialHomeomorph O M}
    (hj : ∀ y, j y = y) (hjs : j.source = univ) (hjt : j.target = O) (W : F.Ends N ε)
    (hK : ∀ x ∈ K, W.time x ≤ 0) :
    ∃ (T' : MetricFrame I O 4) (F' : QuaternionBundle T')
      (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)), d.IsTurned T T' ∧
        Nonempty (QuaternionBundle.Ends.Puncture W' W j q d.region) ∧
        (∀ i p, (W'.endAt (.inr i)).map p = d.map i (p.1 + 1, p.2)) ∧
        ∀ i (hs : IsOpen {p : ℝ × (N₀ i).Slice | 11 / 12 < p.1}),
          (N₀ i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
            ((d.map i).restrOpen _ hs) := by
  have hu (i : ι) : IsOpen {p : ℝ × (N₀ i).Slice | 2 / 3 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  choose U B b hb hpos hB A β hA hβ using fun i => d.exists_isBundleMap (hF i) hj hjs
  set G := d.metric T
  have hG (y : O) : G.toFun y = d.factor y • 1 := rfl
  let e (i : ι) := (d.map i).restrOpen _ (hu i)
  have hes (i : ι) {p : ℝ × (N₀ i).Slice} (hp : 2 / 3 < p.1) : p ∈ (e i).source :=
    ⟨(d.source_eq i).ge (show -1 < p.1 by linarith), hp⟩
  have het {y : O} (hy : ∃ i, y ∈ (e i).target) : 2 / 3 < d.time y := by
    obtain ⟨i, hi⟩ := hy
    obtain ⟨p, hp, rfl⟩ := (e i).image_source_eq_target.ge hi
    have hp' : 2 / 3 < p.1 := hp.2
    exact hp'.trans_eq (d.time_map i p (by linarith)).symm
  have het' {y : O} (hy : 2 / 3 < d.time y) : ∃ i, y ∈ (e i).target := by
    obtain ⟨i, p, hp, rfl⟩ := d.exists_map_eq y (by linarith)
    rw [d.time_map i p hp] at hy
    exact ⟨i, (e i).map_source (hes i hy)⟩
  have hχ : IsSmoothFunction I fun y : O => Real.smoothTransition (12 * d.time y - 10) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp d.isSmoothFunction_time
  have hsupp : tsupport (fun y : O => Real.smoothTransition (12 * d.time y - 10)) ⊆
      {y | 5 / 6 ≤ d.time y} :=
    closure_minimal (fun y hy => not_lt.1 fun (h : d.time y < 5 / 6) =>
      hy (Real.smoothTransition.zero_of_nonpos (by linarith)))
        (isClosed_le continuous_const d.isSmoothFunction_time.continuous)
  obtain ⟨S, hS, hm, F', R, a, hR, hoff, hreg, hT, hid⟩ :=
    QuaternionBundle.exists_isBundleMap_of_isometries (F := (F.onPart O).stretch G)
      (F' := fun i => (N₀ i).bundle.cylinder) (j := e) (U := U) (b := b)
      (fun i => ((hb i).trans_stretch G).restrOpen (hu i)) (fun i p hp => by
        have hp' : 2 / 3 < p.1 := hp.2
        have h1 : d.factor (d.map i p) = Real.exp (-(d.start + p.1)) := by
          rw [d.factor_eq_exp (by rw [d.time_map i p (by linarith)]; linarith),
            d.time_map i p (by linarith)]
        rw [hG]
        refine mul_inv_mem (d.factor_pos _) ?_ ((hb i).det_pos (hpos i) hp.1)
        rw [h1]
        exact hB i p (by linarith))
      (fun i l hil => (d.disjoint hil).mono (fun _ h => h.1) fun _ h => h.1) hχ
      fun y hy => mem_iUnion.2 (het' (lt_of_lt_of_le (by norm_num) (hsupp hy)))
  have hC := (d.isCompact_region hF).isClosed
  have hjF := F.toMetricBundle.isIdentification_onPart (j := j) fun y _ => hj y
  have hFF : F'.IsBundleMap F j R (fun y => S y * G.toFun y) a := by
    have h1 := (hR.trans ((F.onPart O).isBundleMap_stretch G)).trans_isIdentification (F'' := F) hjF
    simp only [OpenPartialHomeomorph.refl_trans, LinearIsometryEquiv.trans_refl, Pi.zero_apply,
      map_zero, add_zero] at h1
    exact h1
  have hoff' {y : O} (hy : (y : M) ∉ d.region) :
      R y = .refl ℝ ℍ[ℝ] ∧ S y * G.toFun y = 1 ∧ a y = 0 := by
    rw [d.mem_region_iff hO, not_le] at hy
    obtain ⟨h1, h2, h3⟩ := hoff y fun i hi => by linarith [het ⟨i, hi⟩]
    rw [h2, hG, d.factor_eq_one (by linarith), one_smul, one_mul]
    exact ⟨h1, rfl, h3⟩
  have hident : F'.toMetricBundle.IsIdentification F.toMetricBundle
      (j.trans (.ofSet _ hC.isOpen_compl)) :=
    (hFF.trans_isIdentification (F'' := F)
      (F.toMetricBundle.isIdentification_ofSet hC.isOpen_compl)).isIdentification fun y hy =>
        hoff' (hj y ▸ hy.2)
  have hs' (i : ι) : IsOpen {p : ℝ × (N₀ i).Slice | 11 / 12 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hN' (i : ι) : (N₀ i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
      ((d.map i).restrOpen _ (hs' i)) := by
    refine (hid i _ (hs' i) fun p hp => ?_).of_eqOnSource ⟨ext fun p => ?_, fun _ _ => rfl⟩
    · have hp' : 11 / 12 < p.1 := hp
      show Real.smoothTransition (12 * d.time (d.map i p) - 10) = 1
      rw [d.time_map i p (by linarith)]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · refine ⟨fun hp => ⟨⟨hp.1, ?_⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
      have hp' : 11 / 12 < p.1 := hp.2
      show 2 / 3 < p.1
      linarith
  have hs (i : ι) : IsOpen {p : ℝ × (N₀ i).Slice | 1 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hN (i : ι) : (N₀ i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
      ((d.map i).restrOpen _ (hs i)) := by
    refine ((hN' i).restrOpen (hs i)).of_eqOnSource ⟨ext fun p => ⟨fun hp => ⟨⟨hp.1, ?_⟩, hp.2⟩,
      fun hp => ⟨hp.1.1, hp.2⟩⟩, fun _ _ => rfl⟩
    have hp' : 1 < p.1 := hp.2
    show 11 / 12 < p.1
    linarith
  have hinr (i : ι) (p : ℝ × (N₀ i).Slice) : ((d.ends W hO hq hK hj hjs hjt hC hident hF hN).endAt
      (.inr i)).map p = d.map i (p.1 + 1, p.2) := rfl
  refine ⟨_, F', d.ends W hO hq hK hj hjs hjt hC hident hF hN, ⟨S, hS, hm, rfl, fun y hy =>
    (hoff y fun i hi => by linarith [het ⟨i, hi⟩]).2.1, fun i => (hT i).1⟩, ⟨{
    source_eq := hjs
    target_eq := ?_
    injective := hqi
    isPositive := ?_
    turn := R
    matrix := fun y => S y * G.toFun y
    shift := a
    isBundleMap := hFF
    isClosed := hC
    isCompact := d.isCompact_region hF
    mem_nhds := fun i => d.region_mem_nhds (hF i)
    time_nonpos := fun hx => hK _ (d.region_subset hq hx)
    isIdentification := hident
    eq_of_notMem := fun {y} hy => hoff' (hj y ▸ hy)
    apply_inl := ?_
    apply_inr_mem := ?_
    tendsto := ?_
    exists_rays := ?_
    factor := d.factor
    factor_pos := d.factor_pos
    matrix_mul_transpose := ?_
    exists_factor_eq := ?_
    exists_static := ?_ }⟩, hinr, fun i _ => hN' i⟩
  · ext x
    rw [hjt, SetLike.mem_coe, hO]
    simp [eq_comm]
  · refine MetricFrame.isPositive_of_det_pos fun y hy => ?_
    obtain ⟨f, V, C, w, he⟩ := hFF.exists_lift hy
    refine ⟨f, he.toIsLift, ?_⟩
    rw [he.derivMatrix_eq, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hS y)).2,
      one_mul]
    exact G.det_pos y
  · intro k p hp
    exact j.right_inv (hjt.ge (mem_of_time_pos W hO hq hK (hp.trans_eq
      (W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)).symm)))
  · intro i p hp
    rw [hj, hinr, d.mem_region_iff hO, d.time_map i _ (by show 0 ≤ p.1 + 1; linarith)]
    show 0 ≤ p.1 + 1
    linarith
  · intro i
    have h1 : Tendsto (fun p : ℝ × (N₀ i).Slice => (p.1 + 1, p.2))
        (comap Prod.fst atTop) (comap Prod.fst atTop) :=
      tendsto_comap_iff.2 (tendsto_atTop_add_const_right _ _ tendsto_comap)
    exact ((d.tendsto (hF i)).comp h1).congr fun p => (hj _).symm
  · intro i
    obtain ⟨P, hP, h1⟩ := (hF i).exists_rays
    refine ⟨P, r i * Real.exp (-(1 + (d.start + Real.log (r i)))),
      mul_pos (hF i).radius_pos (Real.exp_pos _), hP, fun θ hθ => (h1 θ hθ).imp fun y hy t ht => ?_⟩
    rw [hj]
    show _ = (d.map i (t + 1, y) : M)
    rw [d.apply_eq i _ (by show -1 < t + 1; linarith), mul_assoc, ← Real.exp_add, ← neg_add_rev,
      ← add_assoc]
    exact hy _ (by linarith [d.one_le i])
  · intro y
    rw [hG, Matrix.mul_smul, mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hS y)).1,
      smul_smul, sq]
  · intro i
    refine ⟨Real.exp (-(d.start + 1)), fun p hp => ?_⟩
    have h1 := d.time_map i (p.1 + 1, p.2) (by linarith)
    rw [hinr, d.factor_eq_exp (by rw [h1]; linarith), h1, ← Real.exp_add]
    congr 1
    ring
  · obtain ⟨A₀, hA₀, hAA⟩ := QuaternionBundle.exists_isConnection_near hqi hA
    obtain ⟨t, ht⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
      eventually_comap.1 ((d.tendsto (hF i)).eventually (hAA i)))
    refine ⟨A₀, max t 0, hA₀, fun i => ⟨β i, ?_⟩⟩
    rintro p _ hp rfl
    have hp0 : 0 < p.1 := (le_max_right _ _).trans_lt hp
    have hpt : t ≤ p.1 + 1 := ((le_max_left _ _).trans_lt hp).le.trans (by linarith)
    have h1 := ((hb i).trans_isIdentification (F'' := F) hjF).restrOpen (hs i)
    have h2 := (hFF.comp_isIdentification (F'' := (N₀ i).bundle.cylinder) (hN i)).of_eqOnSource
      (i := ((d.map i).trans j).restrOpen _ (hs i))
      ⟨ext fun x => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩,
        fun _ _ => rfl⟩
    have h3 := h1.formMap_add_eq h2 (fun x hx hr => ?_) (x := (p.1 + 1, p.2)) ?_
      (hA₀.1.isSmoothAt _)
    · refine Eq.trans h3.symm ?_
      have h4 : A₀ (j (d.map i (p.1 + 1, p.2))) = A i (d.map i (p.1 + 1, p.2)) := by
        rw [hj]
        exact ht (p.1 + 1) hpt i _ rfl
      refine Eq.trans ?_ (hβ i (p.1 + 1, p.2) (by show -1 < p.1 + 1; linarith))
      exact congrArg (fun v => formMap _ _ v + _) h4
    · have hx' : 1 < x.1 := hx.2
      exact (hreg i x (hes i (by linarith)) hr).symm
    · exact ⟨⟨(d.source_eq i).ge (show -1 < p.1 + 1 by linarith), hjs ▸ mem_univ _⟩,
        show 1 < p.1 + 1 by linarith⟩

end CutCones

variable [J.Boundaryless] [T2Space M] [Finite ι]

/-- The inclusion of the complement of finitely many points. -/
theorem MetricFrame.exists_inclusion (T : MetricFrame I M 4) (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) :
    ∃ j : OpenPartialHomeomorph O M, (∀ y, j y = y) ∧ j.source = univ ∧ j.target = O := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨(Homeomorph.empty : O ≃ₜ M).toOpenPartialHomeomorph, fun y => isEmptyElim (y : M), rfl,
      Subsingleton.elim _ _⟩
  · have h1 := (T.dense_compl_of_countable (by norm_num) (finite_range q).countable
      (finite_range q).isClosed).nonempty
    obtain ⟨x, hx⟩ := h1
    have : Nonempty O := ⟨x, (hO x).2 fun i hi => hx ⟨i, hi.symm⟩⟩
    exact ⟨O.openPartialHomeomorphSubtypeCoe this, fun _ => rfl, rfl,
      O.openPartialHomeomorphSubtypeCoe_target this⟩

/-- **Ends in the place of points.**  All bundles over the same frames, with the same cones near the
points `q i`, get ends in the place of these points over the same part `O` of the orbifold, with the
same frames. -/
theorem QuaternionBundle.Ends.exists_forall_puncture (T₀ : MetricFrame I M 4) (hq : q.Injective)
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hK : ∀ i, K ∈ 𝓝 (q i)) :
    ∃ (K' : Set M) (T₀' : MetricFrame I O 4) (j : OpenPartialHomeomorph O M) (s : ι → ℝ),
      K' ⊆ K ∧ (∀ y, j y = y) ∧ (∀ i, 0 ≤ s i) ∧
        ∀ {T : MetricFrame I M 4} {F : QuaternionBundle T} (W : F.Ends N ε),
          T.IsIdentification T₀ (.refl M) → (∀ i, F.IsConeAt (N₀ i) (q i) (c i) (r i)) →
            (∀ x ∈ K, W.time x ≤ 0) → ∃ (T' : MetricFrame I O 4) (F' : QuaternionBundle T')
              (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)),
                T'.IsIdentification T₀' (.refl O) ∧ Nonempty (Puncture W' W j q K') ∧
                  ∀ i p, 0 < p.1 → j ((W'.endAt (.inr i)).map p) = c i (p.1 + s i, p.2) := by
  obtain ⟨j, hj, hjs, hjt⟩ := T₀.exists_inclusion hO
  have hqK (i : ι) : q i ∈ K := mem_of_mem_nhds (hK i)
  by_cases h : ∃ (T : MetricFrame I M 4) (F : QuaternionBundle T) (W : F.Ends N ε),
    T.IsIdentification T₀ (.refl M) ∧ (∀ i, F.IsConeAt (N₀ i) (q i) (c i) (r i)) ∧
      ∀ x ∈ K, W.time x ≤ 0
  swap
  · exact ⟨∅, T₀.onPart O, j, 0, empty_subset K, hj, fun _ => le_rfl,
      fun {T F} W hT hF hW => (h ⟨T, F, W, hT, hF, hW⟩).elim⟩
  obtain ⟨T₁, F₁, W₁, hT₁, hF₁, hW₁⟩ := h
  obtain ⟨d⟩ := exists_cutCones hF₁ hq hO hK hj hjt
  obtain ⟨T₁', -, -, h1, -⟩ := d.exists_puncture hF₁ hq hO hqK hj hjs hjt W₁ hW₁
  refine ⟨d.region, T₁', j, fun i => 1 + (d.start + Real.log (r i)), d.region_subset hqK, hj,
    fun i => by linarith [d.one_le i], fun {T F} W hT hF hW => ?_⟩
  obtain ⟨T', F', W', h2, hp, h3, -⟩ := d.exists_puncture hF hq hO hqK hj hjs hjt W hW
  refine ⟨T', F', W', h2.isIdentification h1 (by simpa using hT.trans hT₁.symm) F F₁ hj hjs, hp,
    fun i p hp => ?_⟩
  rw [h3, hj, d.apply_eq i _ (by show -1 < p.1 + 1; linarith), add_assoc]

end FurtherProofs.Orbifold
