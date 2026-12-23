/-
Regular families of metrics and perturbations exist.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Components
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FixedParameters
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FormSpace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GenericForms

/-!
# Regular families exist

Small self-dual forms make the Seiberg-Witten equations on a four-manifold with ends regular.  For
families of equations they only have to act in a compact part of an open set of parameters, if the
family is regular near its boundary.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_isForm`: forms whose multiples
  make a family regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_isRegularTo`: the same relative
  to the boundary of a set of parameters.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_regular_path`: regular paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_near_isRegularTo`: regular families
  near a given one.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.exists_isRegularTo`: regular families
  which agree with a given one near the boundary.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isRegularOver`: a regular metric and
  perturbation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ X : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b)

namespace Family

variable (P) in
/-- The family with multiples of a self-dual form, with one more parameter. -/
private def withMultiples {η : M → PairSpace} (hη : S.IsForm η) : S.Family (Λ × ℝ) :=
  (P.comp contDiff_fst).addForm (b := fun z => z.2 * b z.1)
    (contDiff_snd.mul (hb.comp contDiff_fst)) hη

private theorem withMultiples_term {η : M → PairSpace} (hη : S.IsForm η) (l : Λ) (t : ℝ)
    (v : M → PairSpace) (x : M) :
    (P.withMultiples hb hη).term (l, t) v x = P.term l v x + (t * b l) • η x :=
  ((P.comp contDiff_fst).addForm_term _ hη (l, t) v x).trans
    (congrArg (· + _) (congrFun (congrFun (P.agreesAt_comp contDiff_fst (l, t)).2 v) x))

/-- The family for one value of the further parameter. -/
private theorem withMultiples_problem [AddCommGroup X] [Module ℝ X] {η : X →ₗ[ℝ] M → PairSpace}
    (hη : ∀ w, S.IsForm (η w)) (w : X) (t : ℝ) (c : Λ → (M → PairSpace) → Φ) :
    ((P.withMultiples hb (hη w)).comp (f := fun l => (l, t)) (by fun_prop)).problem c =
      (P.addForm hb (hη (t • w))).problem c := by
  have h : ((P.withMultiples hb (hη w)).comp (f := fun l => (l, t)) (by fun_prop)).term =
      (P.addForm hb (hη (t • w))).term := by
    funext l v x
    have h1 := congrFun (congrFun ((P.withMultiples hb (hη w)).agreesAt_comp
      (f := fun l => (l, t)) (by fun_prop) l).2 v) x
    rw [h1, withMultiples_term, addForm_term, map_smul, Pi.smul_apply, smul_smul, mul_comm]
  exact congrArg (fun q => (⟨P.metric, q, c⟩ : Problem S.theory Λ Φ)) h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [Finite κ]
  (hN : ∀ k, (N k).IsRegular)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x) {f : Λ → Φ}
  (hf : ContDiff ℝ ∞ f) (hf0 : ∀ l, f l = 0 → Surjective (fderiv ℝ f l)) {k : ℤ}
include hN hM hf hf0

section Necks

variable (hP : P.HasNecks W) {K : Set M} (hK : IsCompact K)
  (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
include hP hK hKP hKU

/-- Small multiples of a self-dual form make a family regular where their coefficient is
positive. -/
private theorem HasNecks.exists_isRegularTo_addForm (hb0 : ∀ l, 0 ≤ b l) :
    ∃ (η : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] M → PairSpace) (hη : ∀ w, S.IsForm (η w)) (w : _),
      tsupport (η w) ⊆ K ∧ ∀ (n : ℕ) (D : Set (Λ × (M → PairSpace))),
        (∀ z ∈ D, ∃ x, z.2 ∈ withLimits W.toEnd x) →
          (P.problem fun l _ => f l).IsRegularTo {z | z ∈ D ∧ b z.1 = 0} k →
            ((P.addForm hb (hη ((n + 1 : ℝ)⁻¹ • w))).problem fun l _ => f l).IsRegularTo D k := by
  obtain ⟨η, hη⟩ := S.exists_isFormFamily hK
  obtain ⟨G, hG, hGd, h1⟩ := hP.exists_isGδ hN hM hKP hKU hη hb hf
  have hn (n : ℕ) : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero n.cast_add_one_ne_zero
  obtain ⟨w, hw⟩ := (dense_iInter_of_Gδ (fun n : ℕ =>
    hG.preimage (continuous_const_smul (n + 1 : ℝ)⁻¹)) fun n =>
      hGd.preimage (isOpenMap_smul₀ (hn n))).nonempty
  exact ⟨η, hη.isForm, w, closure_minimal (support_subset_iff'.2 fun y => hη.eq_zero w) hK.isClosed,
    fun n D hD hr => isRegularTo_addForm hb _ hb0 hr fun z hz L hL _ _ =>
      h1 _ (mem_iInter.1 hw n) z hz.2.2 (hf0 _ hz.1.condition_eq_zero) hz.1 (hD z hz.2.1) L hL⟩

/-- **Small multiples of a self-dual form make a family with necks regular.** -/
theorem HasNecks.exists_isForm : ∃ (η : M → PairSpace) (hη : S.IsForm η), tsupport η ⊆ K ∧
    ∀ (n : ℕ) (x), ((P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).problem
      fun l _ => f l).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} k := by
  obtain ⟨η, hη, w, hw, h⟩ := hP.exists_isRegularTo_addForm (b := fun _ => 1) contDiff_const hN hM
    hf hf0 (k := k) hK hKP hKU fun _ => zero_le_one
  refine ⟨η w, hη w, hw, fun n x => ?_⟩
  have h1 : (P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const (hη w)).term =
      (P.addForm (b := fun _ => 1) contDiff_const (hη ((n + 1 : ℝ)⁻¹ • w))).term := by
    funext l v x
    rw [addForm_term, addForm_term, map_smul, Pi.smul_apply, one_smul]
  have h2 := h n {z | z.2 ∈ withLimits W.toEnd x} (fun z hz => ⟨x, hz⟩)
    fun z hz => absurd hz.2.2 one_ne_zero
  rwa [problem, ← h1] at h2

variable {U V : Set Λ} (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V)
  (hUV : frontier U ⊆ V)
  (hr : ∀ x, (P.problem fun l _ => f l).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ V} k)
include hU hUc hV hUV hr

/-- Small multiples of a self-dual form make a family regular for the parameters in `U`. -/
private theorem HasNecks.exists_isRegularTo_closure : ∃ (b : Λ → ℝ) (hb : ContDiff ℝ ∞ b)
    (η : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] M → PairSpace) (hη : ∀ w, S.IsForm (η w)) (w : _),
      (∀ l, b l ∈ Icc 0 1) ∧ (∃ D ⊆ U, IsCompact D ∧ ∀ l ∉ D, b l = 0) ∧ tsupport (η w) ⊆ K ∧
      ∀ (n : ℕ) (x), ((P.addForm hb (hη ((n + 1 : ℝ)⁻¹ • w))).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} k := by
  obtain ⟨D, hD, hVD, hDU⟩ := exists_compact_between (hUc.diff hV) hU fun l hl => by
    by_contra h
    exact hl.2 (hUV ⟨hl.1, fun h' => h (interior_subset h')⟩)
  obtain ⟨b, hbD, hb, hb0⟩ := (isOpen_interior (s := D)).exists_contDiff_support_eq (n := ⊤)
  have h0 (l : Λ) : b l ≠ 0 ↔ l ∈ interior D := by rw [← hbD, mem_support]
  obtain ⟨η, hη, w, hw, h⟩ := hP.exists_isRegularTo_addForm hb hN hM hf hf0 hK hKP hKU (k := k)
    fun l => (hb0 ⟨l, rfl⟩).1
  refine ⟨b, hb, η, hη, w, fun l => hb0 ⟨l, rfl⟩, ⟨D, hDU, hD, fun l hl =>
    not_not.1 fun h => hl (interior_subset ((h0 l).1 h))⟩, hw, fun n x =>
      h n _ (fun z hz => ⟨x, hz.1⟩) ((hr x).mono fun z hz => ⟨hz.1.1, ?_⟩)⟩
  by_contra hV
  exact (h0 _).2 (hVD ⟨hz.1.2, hV⟩) hz.2

/-- **Small self-dual forms make families with necks regular.**  A family which is regular near the
boundary of `U` becomes regular for all parameters in `U` if it is changed in a compact part of `U`
by multiples of a form with support in `K`.  They may be taken from any set `A` that contains the
small multiples of each such form. -/
theorem HasNecks.exists_isRegularTo {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A) :
    ∃ (b : Λ → ℝ) (hb : ContDiff ℝ ∞ b) (η : M → PairSpace) (hη : S.IsForm η),
      (∃ D ⊆ U, IsCompact D ∧ ∀ l ∉ D, b l = 0) ∧ tsupport η ⊆ K ∧ (∀ l, b l • η ∈ A) ∧
      ∀ x, ((P.addForm hb hη).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} k := by
  obtain ⟨b, hb, η, hη, w, hb0, hbU, hw, h⟩ :=
    hP.exists_isRegularTo_closure hN hM hf hf0 hK hKP hKU hU hUc hV hUV hr
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff_ball.1 (hA _ (hη w) hw)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have h1 : η ((n + 1 : ℝ)⁻¹ • w) = (n + 1 : ℝ)⁻¹ • η w := map_smul _ _ _
  refine ⟨b, hb, _, hη ((n + 1 : ℝ)⁻¹ • w), hbU,
    h1 ▸ (closure_mono (support_const_smul_subset _ _)).trans hw, fun l => ?_, h n⟩
  rw [h1, smul_smul]
  refine hδA _ (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hn))
  rw [norm_mul, Real.norm_of_nonneg (hb0 l).1, Real.norm_of_nonneg (by positivity), one_div]
  exact mul_le_of_le_one_left (by positivity) (hb0 l).2

end Necks

omit [FiniteDimensional ℝ Λ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] hb hf hf0 in
/-- **Two regular data of a family with necks are joined by a regular path.**  On the path the
family is changed by self-dual forms in `A` with support in `K`. -/
theorem HasNecks.exists_regular_path (hP : P.HasNecks W) {K : Set M} (hK : IsCompact K)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty) {Q Q' : S.Family Unit}
    {l l' : Λ} (h0 : P.AgreesAt l Q ()) (h1 : P.AgreesAt l' Q' ())
    (hr : ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    (hr' : ∀ x, (Q'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A) :
    ∃ (g : Unit × ℝ → Λ) (hg : ContDiff ℝ ∞ g) (b : Unit × ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
      (η : M → PairSpace) (hη : S.IsForm η), (∀ z, g z ∈ segment ℝ l l') ∧ tsupport η ⊆ K ∧
      (∀ z, b z • η ∈ A) ∧ (∀ᶠ m in 𝓝 ((), -1), ((P.comp hg).addForm hb hη).AgreesAt m Q ()) ∧
      (∀ᶠ m in 𝓝 ((), 1), ((P.comp hg).addForm hb hη).AgreesAt m Q' ()) ∧
      ∀ x, (((P.comp hg).addForm hb hη).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x} 1 := by
  let g (z : Unit × ℝ) : Λ := AffineMap.lineMap l l' (Real.smoothTransition (z.2 + 1 / 2))
  have hg : ContDiff ℝ ∞ g := ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul
    contDiff_const).add contDiff_const
  have hg0 (z : Unit × ℝ) (hz : z.2 ≤ -1 / 2) : g z = l := by
    simp only [g]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), AffineMap.lineMap_apply_zero]
  have hg1 (z : Unit × ℝ) (hz : 1 / 2 ≤ z.2) : g z = l' := by
    simp only [g]
    rw [Real.smoothTransition.one_of_one_le (by linarith), AffineMap.lineMap_apply_one]
  obtain ⟨_, ⟨b, hb, η, hη, hηK, hηA, rfl⟩, h2, h3, h4⟩ := Family.exists_regular_path
    (A := fun R => ∃ (b : Unit × ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (η : M → PairSpace) (hη : S.IsForm η),
      tsupport η ⊆ K ∧ (∀ z, b z • η ∈ A) ∧ R = (P.comp hg).addForm hb hη)
    (R₀ := P.comp hg) (fun hU hUc hV hUV hr => by
      obtain ⟨b, hb, η, hη, ⟨D, hDU, hD, hbD⟩, hηK, hηA, h⟩ :=
        (hP.comp hg).exists_isRegularTo hN hM (f := fun _ => ()) contDiff_const
          (fun _ _ _ => ⟨0, rfl⟩) hK hKP hKU hU hUc hV hUV hr hA
      exact ⟨_, ⟨b, hb, η, hη, hηK, hηA, rfl⟩, ⟨D, hDU, hD, fun z hz => ⟨rfl, funext₂
        fun v x => by rw [addForm_term, hbD z hz, zero_smul, add_zero]⟩⟩, h⟩)
    (fun z hz => (P.agreesAt_comp hg z).trans (hg0 z hz ▸ h0))
    (fun z hz => (P.agreesAt_comp hg z).trans (hg1 z hz ▸ h1)) hr hr'
  refine ⟨g, hg, b, hb, η, hη, fun z => ?_, hηK, hηA, h2, h3, h4⟩
  rw [segment_eq_image_lineMap]
  exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

variable (hP : P.IsOver W) {U V : Set Λ} (hU : IsOpen U) (hUc : IsCompact (closure U))
  (hV : IsOpen V) (hUV : frontier U ⊆ V)
  (hr : ∀ x, (P.problem fun l _ => f l).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ V} k)
include hP hU hUc hV hUV hr

/-- **Regular families near a given one.**  The family `R` joins `P` to families which are regular
for the parameters in `U`.  It only moves `P` in a compact part of `U`, by self-dual forms. -/
theorem IsOver.exists_near_isRegularTo : ∃ R : S.Family (Λ × ℝ), R.IsOver W ∧
    (∀ z, R.metric z = P.metric z.1) ∧ (∀ m, ∃ m', R.neckTerm m = P.neckTerm m') ∧
      (∀ x ∈ R.core, x ∈ P.core ∨ W.time x ≤ 1) ∧ (∀ l, R.AgreesAt (l, 0) P l) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, ∀ t, R.AgreesAt (l, t) P l) ∧ ∀ (n : ℕ) (x),
        ((R.comp (f := fun l => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop)).problem
          fun l _ => f l).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} k := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hKP, hKU⟩ := hP.exists_isCompact_disjoint hM
  obtain ⟨b, hb, η, hη, w, -, ⟨D, hDU, hD, hb0⟩, hw, h⟩ :=
    hP.hasNecks.exists_isRegularTo_closure hN hM hf hf0 hK hKP hKU hU hUc hV hUV hr
  have h1 (l : Λ) (t : ℝ) (h : t * b l = 0) : (P.withMultiples hb (hη w)).AgreesAt (l, t) P l :=
    ⟨rfl, funext fun v => funext fun x => by rw [withMultiples_term, h, zero_smul, add_zero]⟩
  have h2 := hP.comp (Λ' := Λ × ℝ) contDiff_fst
  refine ⟨P.withMultiples hb (hη w), ⟨h2.posDef, h2.exists_endTerm, h2.isInner, h2.disjoint⟩,
    fun _ => rfl, fun m => ⟨m, rfl⟩, fun x => Or.imp_right fun hx => ?_,
    fun l => h1 l 0 (zero_mul _), ⟨D, hDU, hD, fun l hl t => h1 l t (by rw [hb0 l hl, mul_zero])⟩,
    fun n x => ?_⟩
  · by_contra! h
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (zero_lt_one.trans h)
    obtain ⟨m, hm, -⟩ := hP.exists_endTerm k
    rw [W.isEndSystem.apply_map k p hp] at h
    exact disjoint_left.1 (hKP m) (hw hx) (hm ▸ ⟨p, ⟨subset_tsupport _
      (Real.smoothTransition.pos_of_pos (sub_pos.2 h)).ne', mem_univ _⟩, rfl⟩)
  · rw [withMultiples_problem]
    exact h n x

/-- **Regular families relative to the boundary.**  A family which is regular near the boundary of
`U` becomes regular for all parameters in `U` if it is changed in a compact part of `U`. -/
theorem IsOver.exists_isRegularTo : ∃ P' : S.Family Λ, P'.IsOver W ∧
    (∀ l, P'.metric l = P.metric l) ∧ (∀ m, ∃ m', P'.neckTerm m = P.neckTerm m') ∧
      (∀ x ∈ P'.core, x ∈ P.core ∨ W.time x ≤ 1) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, P'.AgreesAt l P l) ∧
      ∀ x, (P'.problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} k := by
  obtain ⟨R, hR, h1, h2, hc, -, ⟨K, hKU, hK, h3⟩, h⟩ :=
    hP.exists_near_isRegularTo hN hM hf hf0 hU hUc hV hUV hr
  exact ⟨R.comp (f := fun l => (l, ((0 : ℕ) + 1 : ℝ)⁻¹)) (by fun_prop), hR.comp _, fun l => h1 _,
    h2, hc, ⟨K, hKU, hK, fun l hl => (R.agreesAt_comp _ l).trans (h3 l hl _)⟩, h 0⟩

end Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite κ]

/-- **A regular metric and perturbation** on a four-manifold with ends, each component of which has
an end.  The metric is the given one, and besides those of the ends there is only one perturbation,
by a self-dual form which vanishes far out. -/
theorem Ends.exists_isRegularOver (W : S.Ends N ε) (hN : ∀ k, (N k).IsRegular)
    (hA : ∀ k, (N k).allowed = univ)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x) (k : ℤ) :
    ∃ P : S.Family Unit, P.metric () = 1 ∧ P.IsOver W ∧
      P.IsRegularOver W (fun _ _ => ()) univ k ∧ (∀ m, ∃ k, P.neckTerm m = W.endTerm k) ∧
        ∀ x ∈ P.core, W.time x ≤ 1 := by
  obtain ⟨P, hP, hP1, hPf, hPn⟩ := W.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  let P₀ : S.Family Unit :=
    { P with
      core := ∅
      isCompact_core := isCompact_empty
      metric_eq_one := fun l x _ => congrArg (fun G : T.Stretch => G.toFun x) (hP1 l)
      form_eq_zero := fun l x _ => congrFun (hPf l) x
      support_subset := fun _ => .inr fun _ _ => rfl }
  have hP₀ : P₀.IsOver W := ⟨hP.posDef, hP.exists_endTerm, hP.isInner, hP.disjoint⟩
  obtain ⟨R, hR, hR1, hRn, hRc, -, h⟩ := hP₀.exists_isRegularTo hN hM (f := fun _ => ())
    contDiff_const (fun _ _ _ => ⟨0, rfl⟩) isOpen_univ (toFinite _).isCompact isOpen_empty
      frontier_univ.le fun _ _ hz => hz.2.2.elim
  refine ⟨R, (hR1 ()).trans (hP1 ()), hR, ⟨hR.hasRegularEnds hN (Family.keepsAllowed_of_eq_univ hA)
    (fun t U hU hne => W.isEndSystem.exists_lt_of_exists hU (hM U hU hne) t)
      (S.theory.isCondition_of_contDiff contDiff_const), isOpen_univ, (toFinite _).isCompact, h,
        fun _ _ _ => by simp⟩, fun m => ?_, fun x hx => (hRc x hx).resolve_left id⟩
  obtain ⟨m', hm'⟩ := hRn m
  exact (hPn m').imp fun _ => hm'.trans

end FurtherProofs.MonopoleKnot.SpincBundle
