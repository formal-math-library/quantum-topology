/-
Data with a long neck are near those without a term.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LengthenedJoined
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckCharge

/-!
# Data near those without a term

A metric and a perturbation on a four-orbifold are changed on a compact set, where a neck may have
any length.  On the neck solutions have nearly no negative charge, if the perturbation is small.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.nearData`: such data.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsHalfAt.term_neck`: the perturbation on a neck.
* `FurtherProofs.Orbifold.LongNeck.IsJoinedTimes.metric_eq`: the metric of joined data.
* `FurtherProofs.Orbifold.LongNeck.IsJoinedTimes.mem_nearData`: **data on long necks**.
-/

open Set MeasureTheory
open FurtherProofs.InstantonKnot (Slab timeSlice)
open FurtherProofs.PropertyP (FormSpace lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- The metrics and terms which are near the metric `G₀` without a term.  They are changed on the
set `K`, up to the distortion `b` and by terms up to the size `δ`, but for a part of `K ∩ L`.  This
may be a neck of any length, if solutions have nearly no negative charge on it. -/
def QuaternionBundle.nearData (F : QuaternionBundle T) (G₀ : T.Stretch) (K L : Set M) (b δ : ℝ) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | (∀ x ∉ K, z.1.toFun x = G₀.toFun x ∧ ∀ A, F.IsConnection A → z.2 A x = 0) ∧
    ∃ B ⊆ K ∩ L, MeasurableSet B ∧ (∀ x ∈ K \ B, z.1.distortion x ≤ b) ∧
      ∀ A, F.IsConnection A → (∀ x (i : Fin 3),
        (F.stretch z.1).selfDualCurvature (z.1.components A) i x + z.2 A x i.succ = 0) →
          -δ ≤ ∫ x in B, F.chargeDensity A x ∂T.volume ∧
            ∫ x in K \ B, ∑ i : Fin 3, ‖z.2 A x i.succ‖ ^ 2 ∂(T.stretch z.1).volume ≤ δ}

/-- Data which are near a metric are so for weaker bounds. -/
theorem QuaternionBundle.nearData_mono {F : QuaternionBundle T} {G₀ : T.Stretch} {K L L' : Set M}
    {b δ δ' : ℝ} (hL : L ⊆ L') (hδ : δ ≤ δ') : F.nearData G₀ K L b δ ⊆ F.nearData G₀ K L' b δ' :=
  fun _ ⟨h1, B, h2, h3, h4, h5⟩ => ⟨h1, B, h2.trans (inter_subset_inter_right K hL), h3, h4,
    fun A hA h => ⟨(neg_le_neg hδ).trans (h5 A hA h).1, (h5 A hA h).2.trans hδ⟩⟩

namespace LongNeck

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- The points up to the middle of the neck are those of the left half. -/
private theorem exists_left {L R : Type*} [TopologicalSpace L] [OrbifoldSpace I L]
    [TopologicalSpace R] [OrbifoldSpace I R] {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4}
    {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r} {y : M} (hy : X.time y ≤ 0) :
    ∃ x ∈ X.left.source, X.left x = y ∧ s x ≤ r := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm (hy.trans_lt X.pos)
  exact ⟨_, X.left.map_target h1, X.left.right_inv h1, by linarith⟩

variable [T2Space M] {F : QuaternionBundle T}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L] [BorelSpace L]
  [T2Space L] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ}
  {s' : R → ℝ} {r c : ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Neck

variable {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {P : Family F Λ} {l : Λ} {P' : Family F' Λ'} {l' : Λ'}

omit [T2Space M] [MeasurableSpace R] [BorelSpace R] [T2Space R] [J.Boundaryless] in
/-- **The perturbation on a neck** is that of the slices. -/
theorem IsHalfAt.term_neck (h : X.IsHalfAt c P l P' l') (hX : X.JoinsEnds F W' W'') (hc : 0 ≤ c)
    (hP' : P'.IsCylindricalAfter W' c) {A : M → FormSpace} (hA : F.IsConnection A) (k : η) {t : ℝ}
    (hct : c + 3 < t) (ht : t < 2 * r - c + 3) (y : (K k).Slice) :
    P.term l A (X.left ((W'.endAt (.inl k)).map (t, y))) =
      liftForm ((K k).term.toFun (timeSlice (A ∘ X.left ∘ (W'.endAt (.inl k)).map) t) y) := by
  have h1 (z : (K k).Slice) : s ((W'.endAt (.inl k)).map (t, z)) = t - 3 := by
    have h2 := hX.isEndTime_left.apply_map k (t, z) (((W'.endAt (.inl k)).mem_source_map _).2
      (show 0 < 1 * t by linarith))
    refine h2.trans ?_
    show PropertyP.lateTime (1 * t - 1) = _
    rw [lateTime_of_ge (by linarith)]
    ring
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX.isIdentification_left hA (c := t - 3)
    (by linarith)
  rw [h.term_eq hA hA' (by rw [h1]; linarith) fun z hz => hAA' z ?_]
  · refine (hP'.term_map (k := .inl k) hA' hc (show c < 1 * t by linarith) y).trans ?_
    refine congrArg (fun b => liftForm ((K k).term.toFun b y))
      (funext fun z => PiLp.ext fun i => ?_)
    exact congrArg (fun v : FormSpace => v i.succ) (hAA' _ (h1 z).le).symm
  · rw [h1] at hz
    exact (le_max_right _ _).trans (hz.trans (max_eq_right (by linarith))).le

omit [T2Space M] [MeasurableSpace R] [BorelSpace R] [T2Space R] in
/-- The terms on the left half. -/
private theorem IsHalfAt.exists_term_eq (h : X.IsHalfAt c P l P' l')
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (hc : c < r) {x : L}
    (hx : s x ≤ r) {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ A', F'.IsConnection A' ∧ P.term l A (X.left x) = P'.term l' A' x := by
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith [X.pos])
  exact ⟨A', hA', h.term_eq hA hA' (by linarith) fun z hz => hAA' z
    ((le_max_right _ _).trans (hz.trans_le (max_le hc.le hx)))⟩

end Neck

section Slab

variable {X : LongNeck T' s T'' s' T r} {κ κ' : Type*} {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun _ : Unit => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Unit => K) N') (Sum.elim (fun _ => -1) ε')}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace L] [BorelSpace L] [T2Space L] [MeasurableSpace R] [BorelSpace R] [T2Space R] in
/-- The part of the neck which becomes longer is a part of the cylinder. -/
private theorem JoinsEnds.exists_isIdentification (hX : X.JoinsEnds F W' W'') (S : Slab r) {a : ℝ}
    (ha : 0 ≤ a) {D : T.Stretch}
    (hD : ∀ y, X.time y + r ∈ Ioo S.lower S.upper → D.toFun y = (X.longer S a).toFun y) :
    ∃ j : OpenPartialHomeomorph (ℝ × K.Slice) M,
      K.bundle.toMetricBundle.cylinder.IsIdentification (F.stretch D).toMetricBundle j ∧
      j.source = Ioo (S.lower + 3) (S.upper + a + 3) ×ˢ univ ∧
      j.target = {y | X.time y + r ∈ Ioo S.lower S.upper} ∧
      ∀ p, j p = (hX.lengthened S ha).left ((W'.endAt (.inl ())).map p) := by
  let Y := hX.lengthened S ha
  let B : Set M := {y | X.time y + r ∈ Ioo S.lower S.upper}
  have hB : IsOpen B :=
    isOpen_Ioo.preimage (X.isNeckTime.contMDiff.continuous.add continuous_const)
  let i := (W'.endAt (.inl ())).map.trans Y.left
  have hi : K.bundle.toMetricBundle.cylinder.IsIdentification
      (F.stretch (X.longer S a)).toMetricBundle i :=
    (W'.endAt (.inl ())).isIdentification.trans (hX.isIdentification_lengthened_left S ha)
  have h1 (u : ℝ) : u ∈ Ioo S.lower S.upper ↔ S.flow a u ∈ Ioo S.lower (S.upper + a) := by
    have h2 {u v : ℝ} : S.flow a u < S.flow a v ↔ u < v := (S.left a).strictMono.lt_iff_lt
    rw [mem_Ioo, mem_Ioo, ← h2, ← h2 (u := u), S.flow_of_le le_rfl, S.flow_of_ge ha le_rfl]
  have h2 {x : L} (hx : x ∈ Y.left.source) :
      Y.left x ∈ B ↔ s x ∈ Ioo S.lower (S.upper + a) := by
    have h3 : S.flow a (X.time (Y.left x) + r) - (r + a / 2) = s x - (r + a / 2) :=
      Y.isNeckHalf_left.apply_eq x (Y.isNeckHalf_left.source_eq.subset hx)
    exact (h1 _).trans (by rw [sub_left_inj.1 h3])
  have h3 {t : ℝ} (ht : 0 < t) (y : K.Slice) :
      s ((W'.endAt (.inl ())).map (t, y)) = PropertyP.lateTime (1 * t - 1) :=
    hX.isEndTime_left.apply_map () (t, y) (((W'.endAt (.inl ())).mem_source_map _).2
      (show 0 < 1 * t by linarith))
  have hl := S.nonneg
  have hu := S.le
  refine ⟨i.trans (.ofSet B hB), hi.trans ((MetricBundle.isIdentification_ofSet _ hB).stretch hD),
    ?_, ?_, fun _ => rfl⟩
  · ext ⟨t, y⟩
    refine ⟨fun h => ⟨?_, mem_univ _⟩, fun h => ?_⟩
    · have ht : 0 < 1 * t := ((W'.endAt (.inl ())).mem_source_map _).1 h.1.1
      have h4 : s ((W'.endAt (.inl ())).map (t, y)) ∈ _ := (h2 h.1.2).1 h.2
      rw [h3 (by linarith)] at h4
      have h5 := lateTime_pos_iff.1 (hl.trans_lt h4.1)
      rw [lateTime_of_ge h5.le] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    · have ht : S.lower + 3 < t ∧ t < S.upper + a + 3 := h.1
      have h4 : s ((W'.endAt (.inl ())).map (t, y)) = t - 3 := by
        rw [h3 (by linarith), lateTime_of_ge (by linarith)]
        ring
      have h5 : (W'.endAt (.inl ())).map (t, y) ∈ Y.left.source := by
        rw [Y.isNeckHalf_left.source_eq]
        exact h4.trans_lt (by linarith)
      exact ⟨⟨((W'.endAt (.inl ())).mem_source_map _).2 (show 0 < 1 * t by linarith), h5⟩,
        (h2 h5).2 (h4 ▸ ⟨by linarith, by linarith⟩)⟩
  · refine subset_antisymm (fun y hy => hy.1) fun y hy => ⟨hy, ?_⟩
    have h4 := ((h1 _).1 hy).2
    have h5 : y ∈ Y.left.target := by
      rw [Y.isNeckHalf_left.target_eq]
      show S.flow a (X.time y + r) - (r + a / 2) < r + a / 2
      linarith
    have h6 := Y.left.map_target h5
    obtain ⟨⟨⟩, hk⟩ := mem_iUnion.1 (by_contra fun h => by
      linarith [hX.isEndTime_left.eq_neg_one _ h, ((h2 h6).1 (by rwa [Y.left.right_inv h5])).1])
    obtain ⟨p, hp, h7⟩ := (W'.endAt (.inl ())).map.image_source_eq_target.superset hk
    have h8 : i p = y := (congrArg Y.left h7).trans (Y.left.right_inv h5)
    have h9 : (W'.endAt (.inl ())).map p ∈ Y.left.source := h7 ▸ h6
    exact h8 ▸ i.map_source ⟨hp, h9⟩

end Slab

section Near

variable {G : T.Stretch} {X : LongNeck T' s T'' s' (T.stretch G) r} {Λ Λ' Λ'' : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ} {P' : Family F' Λ'}
  {P'' : Family F'' Λ''} {l' : Λ'} {l'' : Λ''} {K C : Set M} {hC : IsCompact C}
  {hGC : ∀ x ∉ C, G.toFun x = 1} {G₀ G₁ : T.Stretch} {b δ η ρ : ℝ}

omit [T2Space L] [T2Space R] in
/-- **The metric of joined data**, if the metrics on the halves are parts of one metric. -/
theorem IsJoinedTimes.metric_eq {D : (T.stretch G).Stretch}
    (h : X.IsJoinedTimes D (P.stretch hC hGC) l P' l' P'' l'')
    (h' : ∀ x ∈ X.left.source, (P'.metric l').toFun x = G₁.toFun (X.left x))
    (h'' : ∀ x ∈ X.right.source, (P''.metric l'').toFun x = G₁.toFun (X.right x)) (y : M) :
    (P.metric l).toFun y = D.toFun y * G₁.toFun y * G.toFun y := by
  obtain ⟨q, ⟨c, hc, hcr, h1, h2⟩, hm, -⟩ := h
  have h3 : (q.metric ()).toFun y = G₁.toFun y := by
    rcases le_total (X.time y) 0 with hy | hy
    · obtain ⟨x, hx, rfl, hxr⟩ := exists_left hy
      exact (h1.metric_eq (by linarith)).trans (h' x hx)
    · obtain ⟨x, hx, rfl, hxr⟩ := exists_left (X := X.swap) (neg_nonpos.2 hy)
      exact (h2.metric_eq (by linarith)).trans (h'' x hx)
  have h4 : (P.metric l).toFun y * (G.toFun y)⁻¹ = D.toFun y * (q.metric ()).toFun y :=
    congrArg (fun G' => G'.toFun y) hm
  rw [← h3, ← h4, Matrix.nonsing_inv_mul_cancel_right _ _ (G.det_pos y).ne'.isUnit]

variable {κ κ' : Type} {K₁ : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ}

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M] [T2Space L]
  [J.Boundaryless] in
/-- Terms which begin late on the ends vanish off `K` and where `G₁` is not the given metric. -/
private theorem term_eq_zero {a : ℝ}
    {W' : F'.Ends (Sum.elim (fun _ : Unit => K₁) N) (Sum.elim (fun _ => a) ε)}
    {j : OpenPartialHomeomorph L M} (hP' : P'.IsCylindricalAfter W' c) (hc : 0 ≤ c)
    (hN : ∀ k, (N k).term = 0) (hρ : 0 < ρ) {A : L → FormSpace} (hA : F'.IsConnection A) {x : L}
    (hx : x ∈ j.source) (h0 : W'.time x < ρ → P'.term l' A x = 0)
    (hG : ∀ x ∈ j.source, 0 < W'.time x → G₁.toFun (j x) = 1)
    (hK : ∀ x ∈ j.source, j x ∉ K → W'.time x < ρ ∨ c < W'.time x)
    (hK' : ∀ x ∈ j.source, x ∈ (W'.endAt (.inl ())).map.target → j x ∈ K)
    (h : j x ∉ K ∨ G₁.toFun (j x) ≠ 1) : P'.term l' A x = 0 := by
  by_contra h1
  have h2 : ρ ≤ W'.time x := not_lt.1 fun h2 => h1 (h0 h2)
  obtain h3 | h3 := h
  · have h4 := (hK x hx h3).resolve_left h2.not_gt
    obtain ⟨k | k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (hρ.trans_le h2)
    · exact h3 (hK' _ hx ((W'.endAt (.inl k)).map.map_source hp))
    · refine h1 ((hP'.term_map hA hc (h4.trans_eq (W'.time_map (.inr k)
        (((W'.endAt (.inr k)).mem_source_map p).1 hp))) p.2).trans ?_)
      show liftForm ((N k).term.toFun _ p.2) = 0
      rw [hN k]
      exact PiLp.ext (Fin.cases rfl fun _ => rfl)
  · exact h3 (hG x hx (hρ.trans_le h2))

variable [Finite κ] [Finite κ'] [ConnectedSpace K₁.Slice]
  {W' : F'.Ends (Sum.elim (fun _ : Unit => K₁) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Unit => K₁) N') (Sum.elim (fun _ => -1) ε')}
  {V : (F.stretch G).Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- **Data with a long neck** are near those without a term, if their terms are small. -/
theorem IsJoinedTimes.mem_nearData (hX : X.JoinsEnds (F.stretch G) W' W'')
    (hV : X.HasOuterEnds W' W'' V) (S : Slab r) (hN : ∀ k, (N k).term = 0)
    (hN' : ∀ k, (N' k).term = 0) (hc : 0 < c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) (hP' : P'.IsCylindricalAfter W' c)
    (hP'' : P''.IsCylindricalAfter W'' c)
    -- the metrics on the halves are parts of `G₁`, which is the given metric where `G` is not
    (hG₁ : ∀ x, G₁.toFun x = 1 ∨ G.toFun x = 1)
    (hG₁l : ∀ x ∈ X.left.source, 0 < W'.time x → G₁.toFun (X.left x) = 1)
    (hG₁r : ∀ x ∈ X.right.source, 0 < W''.time x → G₁.toFun (X.right x) = 1)
    (hP'G : ∀ x ∈ X.left.source, (P'.metric l').toFun x = G₁.toFun (X.left x))
    (hP''G : ∀ x ∈ X.right.source, (P''.metric l'').toFun x = G₁.toFun (X.right x))
    -- the terms are small, and they begin late on the ends
    (hρ : 0 < ρ) (hη' : ∀ A, F'.IsConnection A → ∀ x, ‖P'.term l' A x‖ ≤ η ∧
      (W'.time x < ρ → P'.term l' A x = 0))
    (hη'' : ∀ A, F''.IsConnection A → ∀ x, ‖P''.term l'' A x‖ ≤ η ∧
      (W''.time x < ρ → P''.term l'' A x = 0))
    (hK₁ : K₁.term.bound ≤ η) (hδ : 6 * η ≤ δ) (hδ' : η ^ 2 * (T.stretch G).volume.real K ≤ δ)
    -- the compact set contains the neck
    (hK : IsCompact K) (hKb : ∀ x ∈ K, G.distortion x ≤ b ∧ G₁.distortion x ≤ b)
    (hKG : ∀ x ∉ K, G₁.toFun x = G₀.toFun x ∧ G.toFun x = 1)
    (hKl : ∀ x ∈ X.left.source, X.left x ∉ K → W'.time x < ρ ∨ c < W'.time x)
    (hKr : ∀ x ∈ X.right.source, X.right x ∉ K → W''.time x < ρ ∨ c < W''.time x)
    (hKc : ∀ x ∈ X.left.source, x ∈ (W'.endAt (.inl ())).map.target → X.left x ∈ K)
    (hKd : ∀ x ∈ X.right.source, x ∈ (W''.endAt (.inl ())).map.target → X.right x ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (h : X.IsJoinedTimes (X.longer S t) (P.stretch hC hGC) l P' l' P'' l'')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ : (M → FormSpace) → M → FormSpace}
    (hτ : ∀ A, F.IsConnection A → τ A = u • P.term l A) :
    (P.metric l, τ) ∈ F.nearData G₀ K {x | |X.time x| < r} b δ := by
  have hm := h.metric_eq hP'G hP''G
  have hlen := h.isJoinedAt_lengthened (hX := hX) (hW := hV) ht hc hr hS hS' hP' hP''
  obtain ⟨q, hq, -, hqt⟩ := h
  obtain ⟨h1, h2⟩ := hq.isHalfAt hX hV hP' hP'' hc hr
  have hcr : c < r := by linarith
  -- the term
  have hter {A : M → FormSpace} (hA : F.IsConnection A) (y : M) : ‖τ A y‖ ≤ η ∧
      (y ∉ K ∨ G₁.toFun y ≠ 1 → τ A y = 0) := by
    have hA' := (F.isConnection_components G).2 hA
    have h3 : ‖q.term () (G.components A) y‖ ≤ η ∧
        (y ∉ K ∨ G₁.toFun y ≠ 1 → q.term () (G.components A) y = 0) := by
      rcases le_total (X.time y) 0 with hy | hy
      · obtain ⟨x, hx, rfl, hxr⟩ := exists_left hy
        obtain ⟨A₁, hA₁, h3⟩ := h1.exists_term_eq hX.isIdentification_left hcr hxr hA'
        rw [h3]
        exact ⟨(hη' A₁ hA₁ x).1,
          term_eq_zero hP' hc.le hN hρ hA₁ hx (hη' A₁ hA₁ x).2 hG₁l hKl hKc⟩
      · obtain ⟨x, hx, rfl, hxr⟩ := exists_left (X := X.swap) (neg_nonpos.2 hy)
        obtain ⟨A₁, hA₁, h3⟩ := h2.exists_term_eq hX.isIdentification_right hcr hxr hA'
        rw [h3]
        exact ⟨(hη'' A₁ hA₁ x).1,
          term_eq_zero hP'' hc.le hN' hρ hA₁ hx (hη'' A₁ hA₁ x).2 hG₁r hKr hKd⟩
    rw [hτ A hA, ← P.term_stretch hC hGC, hqt _ hA', Pi.smul_apply]
    refine ⟨?_, fun hy => by rw [h3.2 hy, smul_zero]⟩
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans h3.1
  -- the part of the neck which becomes longer
  have hslab {y : M} (hy : X.time y + r ∈ Ioo S.lower S.upper) :
      |X.time y| < r ∧ y ∈ K ∧ G₁.toFun y = 1 := by
    obtain ⟨h3, h4⟩ := X.apply_left_symm (y := y) (by linarith [hy.2, S.le])
    have h5 := X.left.map_target h3
    obtain ⟨⟨⟩, h6⟩ := mem_iUnion.1 (by_contra fun h => by
      linarith [hX.isEndTime_left.eq_neg_one _ h, hy.1])
    have h7 := hKc _ h5 h6
    have h8 := hG₁l _ h5 (W'.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl (), h6⟩))
    rw [X.left.right_inv h3] at h7 h8
    exact ⟨abs_lt.2 ⟨by linarith [hy.1, S.nonneg], by linarith [hy.2, S.le]⟩, h7, h8⟩
  have hlong {x : M} (hx : X.time x + r ∉ Ioo S.lower S.upper) :
      (P.metric l).toFun x = G₁.toFun x * G.toFun x := by
    rw [hm, X.longer_eq_one S ht hx, one_mul]
  have hB : MeasurableSet {x | X.time x + r ∈ Ioo S.lower S.upper} :=
    (isOpen_Ioo.preimage (X.isNeckTime.contMDiff.continuous.add continuous_const)).measurableSet
  refine ⟨fun x hx => ⟨?_, fun A hA => (hter hA x).2 (.inl hx)⟩, _,
    fun x hx => ⟨(hslab hx).2.1, (hslab hx).1⟩, hB, fun x hx => ?_, fun A hA hAE => ⟨?_, ?_⟩⟩
  · rw [hlong fun h => hx (hslab h).2.1, (hKG x hx).1, (hKG x hx).2, mul_one]
  · rw [MetricFrame.Stretch.distortion, hlong hx.2]
    obtain h3 | h3 := hG₁ x
    · rw [h3, one_mul]
      exact (hKb x hx.1).1
    · rw [h3, mul_one]
      exact (hKb x hx.1).2
  · -- the charge on the neck
    have hD (y : M) (hy : X.time y + r ∈ Ioo S.lower S.upper) :
        (G.relative (P.metric l)).toFun y = (X.longer S t).toFun y := by
      show (P.metric l).toFun y * (G.toFun y)⁻¹ = _
      rw [hm, (hslab hy).2.2, mul_one, Matrix.mul_nonsing_inv_cancel_right _ _
        (G.det_pos y).ne'.isUnit]
    obtain ⟨j, hj, hjs, hjt, hj'⟩ := hX.exists_isIdentification S ht hD
    have hj₁ := hj.trans (F.toMetricBundle.isIdentification_relative G (P.metric l))
    rw [j.trans_refl] at hj₁
    have h3 := QuaternionBundle.IsSolution.neg_le_setIntegral_chargeDensity (G := P.metric l)
      (A := A) (P := fun _ => τ A) ⟨(F.isConnection_components _).2 hA, fun i x => hAE x i⟩ hj₁ hjs
      ordConnected_Ioo hK (hjt.subset.trans fun x hx => (hslab hx).2.1) (u • K₁.term) ?_
    · rw [hjt] at h3
      refine le_trans ?_ h3
      have h4 : ((u • K₁.term).bound : ℝ) = (1 + |u|) * K₁.term.bound + |u| * K₁.term.bound := rfl
      have h5 := mul_le_of_le_one_left K₁.term.bound.coe_nonneg hu.2
      rw [h4, abs_of_nonneg hu.1]
      linarith
    rintro ⟨v, z⟩ hp i
    have hv : S.lower + 3 < v ∧ v < S.upper + t + 3 := (hjs.subset hp).1
    let A₁ := (X.longer S t).components (G.components A)
    have hA₁ : ((F.stretch G).stretch (X.longer S t)).IsConnection A₁ :=
      ((F.stretch G).isConnection_components _).2 ((F.isConnection_components G).2 hA)
    have h4 := (hlen.isHalfAt (hX.joinsEnds_lengthened S ht) (hX.hasOuterEnds_lengthened S ht hV)
      hP' hP'' hc (by linarith)).1.term_neck (hX.joinsEnds_lengthened S ht) hc.le hP' hA₁ ()
        (t := v) (by linarith) (by linarith) z
    have h5 (w : K₁.Slice) : (P.metric l).components A (j (v, w)) = A₁ (j (v, w)) := by
      have h6 := hD _ (hjt.subset (j.map_source (hjs.superset (mk_mem_prod hv (mem_univ w)))))
      rw [← G.relative_components]
      ext k : 1
      simp only [A₁, MetricFrame.Stretch.components_apply, h6]
    have h6 : timeSlice ((P.metric l).components A ∘ j) v =
        timeSlice (A₁ ∘ (hX.lengthened S ht).left ∘ (W'.endAt (.inl ())).map) v :=
      funext fun w => PiLp.ext fun k => congrArg (fun a : FormSpace => a k.succ)
        ((h5 w).trans (congrArg A₁ (hj' _)))
    show τ A (j (v, z)) i.succ =
      u • K₁.term.toFun (timeSlice ((P.metric l).components A ∘ j) v) z i
    rw [Family.term_stretch, P.term_stretch] at h4
    rw [hτ A hA, h6, hj']
    exact congrArg (fun a : FormSpace => u • a i.succ) h4
  · -- the terms off this part
    have hKB := hK.measurableSet.diff hB
    have h3 (D : T.Stretch) : Measurable fun x => ENNReal.ofReal (D.toFun x).det⁻¹ :=
      D.continuous_det.measurable.inv.ennreal_ofReal
    have h4 : ∫ x in K \ {x | X.time x + r ∈ Ioo S.lower S.upper},
        ∑ i : Fin 3, ‖τ A x i.succ‖ ^ 2 ∂(T.stretch (P.metric l)).volume =
          ∫ x in K \ {x | X.time x + r ∈ Ioo S.lower S.upper},
            ∑ i : Fin 3, ‖τ A x i.succ‖ ^ 2 ∂(T.stretch G).volume := by
      rw [MetricFrame.Stretch.volume_stretch, MetricFrame.Stretch.volume_stretch,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (h3 _)
          (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hKB,
        setIntegral_withDensity_eq_setIntegral_toReal_smul (h3 _)
          (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hKB]
      refine setIntegral_congr_fun hKB fun x hx => ?_
      by_cases h5 : G₁.toFun x = 1
      · simp only [hlong hx.2, h5, one_mul]
      · simp [(hter hA x).2 (.inr h5)]
    refine h4.trans_le ((Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
      ((measure_mono sdiff_subset).trans_lt hK.measure_lt_top) (C := η ^ 2) fun x _ => ?_).trans
        ((mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset hK.measure_lt_top.ne)
          (sq_nonneg η)).trans hδ')))
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hter hA x).1 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ] at h5
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h5

end Near

end LongNeck

end FurtherProofs.Orbifold
