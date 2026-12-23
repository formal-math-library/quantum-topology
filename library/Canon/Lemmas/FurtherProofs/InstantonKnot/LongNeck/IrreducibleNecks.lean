/-
The slices of solutions of small dimension on long necks are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns

/-!
# Solutions on long necks have irreducible slices

On a long neck the equation is that of the slices, from some time on.  By unique continuation a
parallel section over one slice of a solution is continued over all slices.  So all of them are
irreducible if one of them is.  For solutions of small dimension on longer and longer necks one of
them is, since the solutions converge on compact parts of the halves.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.gaugeTransform_mem_irreducibleOn`: gauge
  transformations preserve irreducible slices on the ends.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.mem_sliceIrreducibles`: one irreducible slice is
  enough.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_mem_sliceIrreducibles`: solutions
  of small dimension on longer and longer necks.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **Gauge transformations preserve irreducible slices** on the ends. -/
theorem QuaternionBundle.Ends.gaugeTransform_mem_irreducibleOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t)
    {A : M → FormSpace} (hA : A ∈ W.irreducibleOn S) {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    F.gaugeTransform u A ∈ W.irreducibleOn S := fun k t ht => by
  have h1 (y : (N k).Slice) : (ε k * t, y) ∈ (W.endAt k).map.source := by
    refine ((W.endAt k).mem_source_map _).2 ?_
    show 0 < ε k * (ε k * t)
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact hS t ht
  rw [sliceForm_gaugeTransform (W.endAt k).isIdentification h1 hu.1]
  exact mem_irreducibles_gaugeTransform (hA k t ht)
    (mem_gaugeGroup_slice (W.endAt k).isIdentification h1 hu)

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **One irreducible slice** on each component of the neck is enough, if the equation there is that
of the slices. -/
theorem JoinsEnds.mem_sliceIrreducibles {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}
    (hX : X.JoinsEnds F W' W'') {P : Perturbation F} {P' : Perturbation F'}
    (hP : X.IsHalfTerm P P') {b : ℝ}
    (hP' : ∀ k, (W'.toEnd (.inl k)).IsSliceTermAfter P'.toFun b) {A : M → FormSpace}
    (hA : F.IsSolution P.toFun A) {a : ℝ} (hba : b < a) (ha : 4 < a) {t : η → ℝ}
    (ht : ∀ k, t k ∈ Icc a (2 * r + 6 - a)) (h : ∀ k, sliceForm
      ((W'.endAt (.inl k)).map.trans X.left) (t k) A ∈ (K k).bundle.irreducibles) :
    A ∈ X.sliceIrreducibles F W' a := by
  refine ⟨hA.isConnection, fun k t' ht' => ?_⟩
  have hj : (K k).bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle
      ((W'.endAt (.inl k)).map.trans X.left) :=
    (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  have hs {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 3)) (y : (K k).Slice) :
      (t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source := hX.source_eq k ▸ ⟨ht, mem_univ y⟩
  have hc {t : ℝ} (ht : t ∈ Ioo 0 (2 * r + 3)) := isConnection_slice hj (hs ht) hA.isConnection
  have hI {t : ℝ} (ht : t ∈ Icc a (2 * r + 6 - a)) : t ∈ Ioo (max b 0) (2 * r + 2) :=
    ⟨(max_lt hba (by linarith)).trans_le ht.1, by linarith [ht.2]⟩
  have hI' : Ioo (max b 0) (2 * r + 2) ⊆ Ioo 0 (2 * r + 3) := fun t ht =>
    ⟨(le_max_right b 0).trans_lt ht.1, ht.2.trans (by linarith)⟩
  refine ⟨hc (hI' (hI ht')), fun φ hφ hφ' h0 => ?_⟩
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_left hX.isIdentification_left hA.isConnection
    (sub_one_lt (2 * r))
  have h1 (t : ℝ) (ht : t ∈ Ioo (max b 0) (2 * r + 2)) (y : (K k).Slice) :
      s ((W'.endAt (.inl k)).map (t, y)) < 2 * r - 1 := by
    have h2 : s ((W'.endAt (.inl k)).map (t, y)) = PropertyP.lateTime (1 * t - 1) :=
      hX.isEndTime_left.apply_map k (t, y) (((W'.endAt (.inl k)).mem_source_map (t, y)).2
        ((hI' ht).1.trans_eq (one_mul t).symm))
    rw [h2, lateTime_lt_iff (by linarith [ht'.1.trans ht'.2])]
    linarith [ht.2]
  set q : ℝ → (K k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun t =>
    (K k).term.toFun (timeSlice (A ∘ (W'.endAt (.inl k)).map.trans X.left) t)
  have h2 (t : ℝ) (ht : t ∈ Ioo (max b 0) (2 * r + 2)) : ∃ C, ∀ᶠ t in 𝓝 t,
      (K k).bundle.HasSymmetries (timeSlice (A ∘ (W'.endAt (.inl k)).map.trans X.left) t) (q t) C :=
    ⟨_, eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun t ht =>
      (K k).term.hasSymmetries (hc (hI' ht))⟩
  have h3 (t : ℝ) (ht : t ∈ Ioo (max b 0) (2 * r + 2)) (y : (K k).Slice) (i : Fin 3) :
      P.toFun A (((W'.endAt (.inl k)).map.trans X.left) (t, y)) i.succ = q t y i := by
    have h4 := hP.toFun_eq_of_lt hA.isConnection hB (by linarith [ht'.1.trans ht'.2])
      (sub_le_self _ zero_le_one) (fun y hy => (hBA y hy.le).eq_of_nhds.symm) (h1 t ht y)
    have h5 := hP' k B hB t y (((le_max_left b 0).trans_lt ht.1).trans_eq (one_mul t).symm)
    have h6 : (W'.toEnd (.inl k)).slice B t =
        timeSlice (A ∘ (W'.endAt (.inl k)).map.trans X.left) t := funext fun y =>
      congrArg (tailForm 3 ℍ[ℝ]) (hBA _ (h1 t ht y).le).eq_of_nhds
    rw [h6] at h5
    exact congrArg (fun a : FormSpace => a i.succ) (h4.trans h5)
  have h4 := hA.exists_covForm_timeSlice (F := (K k).bundle) hj (hX.source_eq k) isOpen_Ioo
    ordConnected_Ioo hI' h2 h3 (hI ht') (hI (ht k)) ⟨hφ, .of_compactSpace φ, hφ'⟩ h0
  obtain ⟨ψ, hψ, hψφ, hψ0⟩ := h4
  have h5 := (h k).2 ψ hψ.isSmooth hψ.re_eq_zero hψ0
  exact funext fun y => norm_eq_zero.1 ((hψφ y).symm.trans (norm_eq_zero.2 (congrFun h5 y)))

namespace IsStretching

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} [I.Boundaryless] [I₁.Boundaryless]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R]
  [SigmaCompactSpace R] [T2Space R] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] [Finite η]
  [Finite κ] [Finite κ'] {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {l : Filter ι}
  [l.IsCountablyGenerated]

/-- **Solutions of small dimension on longer and longer necks** have irreducible slices on the
necks. -/
theorem eventually_mem_sliceIrreducibles
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {d : ℕ} (hd : d ≤ 7)
    (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ᶠ i in l, ∀ x A, ((), A) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem x d) → A ∈ (X i).sliceIrreducibles (F i) W' a := by
  obtain ⟨R₀, hR₀⟩ := hP'.exists_isNeighbourhood
  obtain ⟨b, hb⟩ := hP'.isCylindrical.isAdapted
  refine ⟨max b 4, fun a ha => ?_⟩
  obtain ⟨hba, ha4⟩ := max_lt_iff.1 ha
  set t₀ := max R₀ a + 1
  have ht₀ : a < t₀ := (le_max_right R₀ a).trans_lt (lt_add_one _)
  have : ∀ k, Finite (Sum.elim N N' k).CriticalClass :=
    Sum.rec (fun k => (hP'.isMorse (.inr k)).finite) fun k => (hP''.isMorse (.inr k)).finite
  filter_upwards [eventually_all.2 fun x : ∀ k, (Sum.elim N N' k).CriticalClass =>
    h.eventually_isNeighbourhood hL hR hE hE₁ hE₂ hE' (x := fun k => x (.inl k))
      (y := fun k => x (.inr k)) hd hP' hP'' (𝒟' := W'.irreducibleOn {t₀}) (𝒟'' := univ)
      (fun A hA u hu => W'.gaugeTransform_mem_irreducibleOn (fun t ht => by
        rw [mem_singleton_iff.1 ht]
        linarith) hA hu) (fun _ _ _ _ => mem_univ _) (fun A hA => hR₀ {t₀} isCompact_singleton
          (singleton_subset_iff.2 ((le_max_left R₀ a).trans_lt (lt_add_one _))) A hA)
        fun A _ => ⟨∅, isCompact_empty, 0, 1, one_pos, fun _ _ _ => mem_univ _⟩,
    h.tendsto.eventually_ge_atTop t₀] with i h1 h2 x A hA
  have h3 : x = Sum.rec (fun k => x (.inl k)) fun k => x (.inr k) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hs := Perturbation.isSolution_of_problem hA.1
  have hX := h.joinsEnds i
  have h4 := (h1 x A (h3 ▸ hA)).mem hs.isConnection
  refine hX.mem_sliceIrreducibles (h.isGluedProblem i).left.isHalfTerm (fun k => hb (.inl k)) hs
    hba ha4 (t := fun _ => t₀) (fun k => ⟨ht₀.le, by linarith⟩) fun k => ?_
  refine (congrArg (· ∈ (K k).bundle.irreducibles) (funext fun y => ?_)).mp (h4.1 (.inl k) t₀ rfl)
  refine (congrArg (tailForm 3 ℍ[ℝ]) ((X i).leftSection_apply A ?_)).trans (congrArg (fun t =>
    tailForm 3 ℍ[ℝ] (A ((X i).left ((W'.endAt (.inl k)).map (t, y))))) (one_mul t₀))
  refine hX.isEndTime_left.apply_inl_le (by linarith) k (p := (1 * t₀, y)) ?_ ?_
  · show 0 < 1 * (1 * t₀)
    linarith
  · show 1 * (1 * t₀) ≤ r i + 1 + 3
    linarith

end IsStretching

end LongNeck

end FurtherProofs.InstantonKnot
