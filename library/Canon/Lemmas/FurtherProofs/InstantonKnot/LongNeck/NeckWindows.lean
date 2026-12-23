/-
The forms of surfaces which cross a long neck, on windows of the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.WindowVelocity

/-!
# Windows of a long neck

Let a surface cross a long neck.  The form of its part in a window of the neck is bounded by the
distances of the tangent vectors from the multiples of the velocity near this window.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_enorm_surfaceForm_le`
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- The support of a surface which is cut off. -/
private theorem tsupport_surfaceBivector_subset {M : Type*} [TopologicalSpace M] (f : ℝ → ℝ)
    {g : M → ℝ} (hg : Continuous g) :
    tsupport (fun x => surfaceBivector (f (g x))) ⊆ {x | g x ∈ tsupport f} := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport f).preimage hg)
  refine subset_tsupport f fun h => hx ?_
  beta_reduce
  rw [h]
  ext i j
  simp

/-- The area form of the surfaces on a cylinder which is an end. -/
private theorem isBivector_cylinder [FiniteDimensional ℝ E₁] {κ : Type*} {N : κ → SliceDatum J}
    {ε : κ → ℝ} {κ₀ : L → ℝ} (hT' : T'.HasPlaneFactor κ₀) (W : F'.Ends N ε) (k : κ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : HasCompactSupport f) :
    IsBivector (N k).frame.cylinder fun p => surfaceBivector (f p.1) where
  isSmooth := by
    refine MetricBundle.isSmooth_iff.2 fun p => ?_
    have h1 : p ∈ (W.windowMap k (|p.1| + 1)).source :=
      QuaternionBundle.Ends.mem_source_windowMap (lt_add_one _)
    have h2 := ((W.isIdentification_windowMap k (|p.1| + 1)).toIsIdentification.trivial
      (V := ℝ)).forms.forms
    have h3 := hT'.isParallel_surfaceBivector.isSmooth (MetricBundle.isSmooth_trivial.2
      ((hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp_contMDiff
        W.isEndSystem.contMDiff) : (MetricBundle.trivial T' ℝ).IsSmooth
          fun x => f (ε k * (W.time x - (|p.1| + 1))))
    refine ((h2.isSmoothAt_comp_iff h1).2 (h3.isSmoothAt _)).congr_of_eventuallyEq ?_
    filter_upwards [(W.windowMap k (|p.1| + 1)).open_source.mem_nhds h1] with q hq
    have h4 : W.time (W.windowMap k (|p.1| + 1) q) = ε k * (q.1 + ε k * (|p.1| + 1)) :=
      W.isEndSystem.apply_map k _ hq.2
    have h5 : ε k * (W.time (W.windowMap k (|p.1| + 1) q) - (|p.1| + 1)) = q.1 := by
      rw [h4]
      linear_combination (q.1 + ε k * (|p.1| + 1)) * W.sign_mul_self k
    ext i j
    simp [h5]
  hasCompactSupport := .intro (hf'.isCompact.prod isCompact_univ) fun p hp => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩]
    ext i j
    simp
  swap x i j := by fin_cases i <;> fin_cases j <;> simp [planeForm]

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {k : η} {m : ℕ}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}

/-- The time near a window of the neck. -/
private theorem apply_time_eq (hX : X.JoinsEnds F W' W'') {f : ℝ → ℝ}
    (hf : tsupport f ⊆ Ioo (-m : ℝ) m) {t : ℝ} (ht : m + 3 ≤ t)
    {p : ℝ × (Sum.elim K N (.inl k)).Slice}
    (hp : p ∈ ((W'.windowMap (.inl k) t).trans X.left).source) :
    f (r + 3 + X.time ((W'.windowMap (.inl k) t).trans X.left p) - t) = f p.1 := by
  have hf0 {u : ℝ} (hu : u ≤ -m) : f u = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hf h).1.not_ge hu
  have h1 : s (W'.windowMap (.inl k) t p) = PropertyP.lateTime (1 * (p.1 + 1 * t) - 1) :=
    hX.isEndTime_left.apply_map k _ hp.1.2
  have h2 : X.time (X.left (W'.windowMap (.inl k) t p)) = s (W'.windowMap (.inl k) t p) - r :=
    X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.le hp.2)
  show f (r + 3 + X.time (X.left (W'.windowMap (.inl k) t p)) - t) = _
  rcases le_or_gt 3 (p.1 + t) with h | h
  · rw [h2, h1, PropertyP.lateTime_of_ge (by linarith)]
    exact congrArg f (by ring)
  · have h3 := PropertyP.lateTime_nonpos (t := 1 * (p.1 + 1 * t) - 1) (by linarith)
    rw [hf0 (by linarith), hf0 (by linarith)]

/-- The points near a window of the neck. -/
private theorem tsupport_subset [Subsingleton η] (hX : X.JoinsEnds F W' W'') {f : ℝ → ℝ}
    (hf : tsupport f ⊆ Ioo (-m : ℝ) m) {t : ℝ} (ht : m + 3 ≤ t) (ht' : t + m ≤ 2 * r + 3) :
    tsupport (fun x => surfaceBivector (f (r + 3 + X.time x - t))) ⊆
      (W'.windowMap (.inl k) t).trans X.left '' (Ioo (-m : ℝ) m ×ˢ univ) := by
  intro x hx
  obtain ⟨h2, h3⟩ : r + 3 + X.time x - t ∈ Ioo (-m : ℝ) m := hf (tsupport_surfaceBivector_subset f
    ((continuous_const.add X.isNeckTime.contMDiff.continuous).sub continuous_const) hx)
  have h4 : x ∈ X.left.target := X.isNeckHalf_left.target_eq.ge (show X.time x < r by linarith)
  have h5 := X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.le (X.left.map_target h4))
  rw [X.left.right_inv h4] at h5
  have h6 : X.left.symm x ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target := by
    by_contra h
    linarith [hX.isEndTime_left.eq_neg_one _ h]
  obtain ⟨k', h7⟩ := mem_iUnion.1 h6
  obtain rfl := Subsingleton.elim k' k
  obtain ⟨⟨u, y⟩, hp, hpx⟩ : ∃ p ∈ (W'.endAt (.inl k')).map.source,
      (W'.endAt (.inl k')).map p = X.left.symm x := ⟨_, (W'.endAt (.inl k')).map.map_target h7,
    (W'.endAt (.inl k')).map.right_inv h7⟩
  have h8 : s (X.left.symm x) = PropertyP.lateTime (1 * u - 1) :=
    hpx ▸ hX.isEndTime_left.apply_map k' _ hp
  have h9 : 2 ≤ 1 * u - 1 := by
    by_contra! h
    linarith [PropertyP.lateTime_nonpos h.le]
  rw [PropertyP.lateTime_of_ge h9] at h8
  refine ⟨(u - 1 * t, y), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
  · show -m < u - 1 * t
    linarith
  · show u - 1 * t < m
    linarith
  · refine Eq.trans (congrArg X.left (Eq.trans ?_ hpx)) (X.left.right_inv h4)
    exact congrArg (fun u => (W'.endAt (.inl k')).map (u, y)) (sub_add_cancel u (1 * t))

variable [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] {a b : ℝ}
  {θ' : W'.SliceFields a b} {θ'' : W''.SliceFields a b}

/-- **A part of a surface in a window of the neck** is one in the cylinder. -/
private theorem surfaceForm_eq_windowField [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] [Finite η]
    {θ : F.ConnectionField (X.sliceIrreducibles F W' a) univ} (hX : X.JoinsEnds F W' W'')
    (h : X.IsJointField θ' θ'' θ) (ha : 3 < a) (hb : 3 ≤ b) {t : ℝ} (ht : max a b + m ≤ t)
    (ht' : t + m + max a b ≤ 2 * r + 6)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    {β' : ℝ × (Sum.elim K N (.inl k)).Slice → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hβ : IsBivector T β) (hβ' : IsBivector (Sum.elim K N (.inl k)).frame.cylinder β')
    (hβJ : tsupport β ⊆ (W'.windowMap (.inl k) t).trans X.left '' (Ioo (-m : ℝ) m ×ˢ univ))
    (hβJ' : tsupport β' ⊆ Ioo (-m : ℝ) m ×ˢ univ)
    (hββ' : ∀ p ∈ ((W'.windowMap (.inl k) t).trans X.left).source,
      β' p = β ((W'.windowMap (.inl k) t).trans X.left p)) {A : M → FormSpace}
    (hA : A ∈ X.sliceIrreducibles F W' a) {C : ℝ × (Sum.elim K N (.inl k)).Slice → FormSpace}
    (hC : (Sum.elim K N (.inl k)).bundle.cylinder.IsConnection C) {v : Fin 2 → M → FormSpace}
    {c : Fin 2 → ℝ × (Sum.elim K N (.inl k)).Slice → FormSpace} (hv : ∀ i, F.IsConnection (v i))
    (hc : ∀ i, (Sum.elim K N (.inl k)).bundle.cylinder.IsConnection (c i))
    (hAC : ∀ p : ℝ × (Sum.elim K N (.inl k)).Slice, p.1 ∈ Ioo (-m : ℝ) m →
      C p = A ((W'.windowMap (.inl k) t).trans X.left p))
    (hvc : ∀ i, ∀ p : ℝ × (Sum.elim K N (.inl k)).Slice, p.1 ∈ Ioo (-m : ℝ) m →
      c i p = v i ((W'.windowMap (.inl k) t).trans X.left p)) :
    C ∈ (Sum.elim K N (.inl k)).bundle.cylinder.irreducibleSlices (Sum.elim K N (.inl k)).bundle
      (.refl _) (Ioo (-m : ℝ) m) ∧
    θ.surfaceForm β A v = ((Sum.elim K N (.inl k)).windowField m).surfaceForm β' C c := by
  have hj := (W'.isIdentification_windowMap (.inl k) t).trans hX.isIdentification_left
  have h1 : a ≤ max a b := le_max_left a b
  have h2 : b ≤ max a b := le_max_right a b
  have h3 {u : ℝ} (hu : u ∈ Ioo (-m : ℝ) m) (y : (K k).Slice) :
      (u + 1 * t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
    hX.source_eq k ▸ ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, mem_univ _⟩
  have hjs : Ioo (-m : ℝ) m ×ˢ univ ⊆ ((W'.windowMap (.inl k) t).trans X.left).source :=
    fun p hp => ⟨⟨mem_univ _, (h3 hp.1 p.2).1⟩, (h3 hp.1 p.2).2⟩
  have hC' : C ∈ (Sum.elim K N (.inl k)).bundle.cylinder.irreducibleSlices
      (Sum.elim K N (.inl k)).bundle (.refl _) (Ioo (-m : ℝ) m) := ⟨hC, fun u hu => by
    refine (congrArg (· ∈ (K k).bundle.irreducibles) (funext fun y => ?_)).mp
      (hA.2 k (u + 1 * t) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    exact congrArg (tailForm 3 ℍ[ℝ]) (hAC (u, y) hu).symm⟩
  refine ⟨hC', ConnectionField.surfaceForm_eq_sliceField hj isOpen_Ioo hjs isOpen_univ θ
    (fun u hu y => ?_) (subset_univ _) hβ hβ' hβJ hβJ' hββ' hA
      (hX.isNeighbourhood_sliceIrreducibles ha hA) hC' hv hc hAC hvc⟩
  have h4 := h.agrees_slice hX hb (k := k) (t := u + 1 * t) ⟨by linarith [hu.1],
    by linarith [hu.2]⟩ (h3 hu) y
  exact ⟨h4.form_eq, h4.curvature_eq, h4.support_eq⟩

end One

variable [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L]
  [FiniteDimensional ℝ E₂] [T2Space R] [SigmaCompactSpace R] {a b : ℝ} {θ' : W'.SliceFields a b}
  {θ'' : W''.SliceFields a b} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {S : ∀ i, Set (M i → FormSpace)}

/-- **Surfaces which cross a long neck.**  The form of the part in a window of the neck is bounded
by the distances of the tangent vectors from the multiples of the velocity near this window. -/
theorem exists_enorm_surfaceForm_le [Subsingleton η] (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hS : W'.HasLimitsBefore l (0 : Perturbation F') (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'}) (hE' : finrank ℝ E' = 3) {R₀ : ℝ}
    (hP : (W'.toEnd (.inl k)).IsSliceTermAfter (0 : Perturbation F').toFun R₀)
    (hT : ∀ i, ∃ κ₀, (T i).HasPlaneFactor κ₀) {κ₀ : L → ℝ} (hT' : T'.HasPlaneFactor κ₀)
    (ha : 3 < a) (hb : 3 ≤ b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : tsupport f ⊆ Ioo (-m : ℝ) m) :
    ∃ D : ℕ, ∀ᶠ i in l, ∀ θ : (F i).ConnectionField ((X i).sliceIrreducibles (F i) W' a) univ,
      (X i).IsJointField θ' θ'' θ → ∀ A ∈ S i, A ∈ (X i).sliceIrreducibles (F i) W' a →
        (∀ j x, (F i).selfDualCurvature A j x = 0) → ∀ t : ℝ, D ≤ t → t + D ≤ 2 * r i →
          ∀ v : Fin 2 → M i → FormSpace, (∀ j, (F i).IsConnection (v j)) →
            (∀ j x, (F i).deformation A (v j) x = 0) → ∀ g : Fin 2 → ℝ,
          ‖θ.surfaceForm (fun x => surfaceBivector (f (r i + 3 + (X i).time x - t))) A v‖ₑ ≤
            D * ∏ j, eLpNorm (fun x => v j x + g j • (F i).curvatureForm A x 0) 2
              ((T i).volume.restrict ((X i).left '' W'.piece (.inl k) (Icc (t - D) (t + D)))) := by
  have hfc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hf'.trans Ioo_subset_Icc_self)
  have hβ := isBivector_cylinder hT' W' (.inl k) hf hfc
  have hβJ : tsupport (fun p : ℝ × (Sum.elim K N (.inl k)).Slice => surfaceBivector (f p.1)) ⊆
      Ioo (-m : ℝ) m ×ˢ univ := fun p hp =>
    ⟨hf' (tsupport_surfaceBivector_subset f continuous_fst hp), mem_univ _⟩
  obtain ⟨D, hmD, hD⟩ := hS.exists_enorm_surfaceForm_le hE' hP hβ hβJ fun p i j => by
    fin_cases i <;> fin_cases j <;> simp [planeForm]
  refine ⟨D + ⌈max (max a b) R₀⌉₊ + 4, ?_⟩
  filter_upwards [hD] with i hD θ hθ A hA hAi hA0 t ht htr v hv hv0 g
  have hab := (le_max_left _ _).trans (Nat.le_ceil (max (max a b) R₀))
  have hR := (le_max_right _ _).trans (Nat.le_ceil (max (max a b) R₀))
  have hmD' : (m : ℝ) ≤ D := Nat.cast_le.2 hmD
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast at ht htr
  have h3 : 3 ≤ max a b := ha.le.trans (le_max_left a b)
  have hR' : max R₀ 0 + (D + 1) ≤ t := by
    rcases max_cases R₀ 0 with h | h <;> linarith
  obtain ⟨B, B', hB⟩ := exists_hasHalves (X := X i) (hX i).isIdentification_left
    (hX i).isIdentification_right hAi.1
  obtain ⟨C, hC, -, hBC⟩ := W'.exists_isWindow (k := .inl k) hB.isConnection_left
    (show (0 : ℝ) ≤ D + 1 by positivity) (show D + 1 < t by linarith)
  choose u hu huv using fun j => exists_isConnection_left (X := X i) (hX i).isIdentification_left
    (hv j) (sub_one_lt (2 * r i))
  choose c hc hcs huc using fun j => W'.exists_isWindow (k := .inl k) (hu j)
    (show (0 : ℝ) ≤ D + 1 by positivity) (show D + 1 < t by linarith)
  -- the points of the window in the left half
  have h1 {x : L} (hx : x ∈ W'.piece (.inl k) (Ioo (t - (D + 1)) (t + (D + 1)))) :
      s x ≤ 2 * r i - 1 := by
    obtain ⟨p, hp, rfl⟩ := (Ends.mem_piece_iff fun u hu =>
      show (0 : ℝ) < u by linarith [hu.1]).1 hx
    replace hp : 1 * p.1 ∈ Ioo (t - (D + 1)) (t + (D + 1)) := hp
    exact (hX i).isEndTime_left.apply_inl_le (by linarith) k (by linarith [hp.1])
      (by linarith [hp.2])
  have h2 {x : L} (hx : x ∈ W'.piece (.inl k) (Ioo (t - (D + 1)) (t + (D + 1)))) :
      x ∈ (X i).left.source := (X i).isNeckHalf_left.source_eq.ge ((h1 hx).trans_lt (by linarith))
  have h4 {p : ℝ × (Sum.elim K N (.inl k)).Slice} (hp : |p.1| < D + 1) :
      W'.windowMap (.inl k) t p ∈ W'.piece (.inl k) (Ioo (t - (D + 1)) (t + (D + 1))) :=
    Ends.windowMap_mem_piece hp (by linarith)
  have hDu (j : Fin 2) (x) (hx : x ∈ W'.piece (.inl k) (Ioo (t - (D + 1)) (t + (D + 1)))) :
      F'.deformation B (u j) x = 0 := by
    rw [← hv0 j ((X i).left x)]
    exact (deformation_comp (hX i).isIdentification_left (h2 hx) ((hv j).1.isDiffAt _)
      (hB.eventuallyEq_left x (h1 hx)).eq_of_nhds (huv j x (h1 hx))).symm
  have hBt : IsBivector (T i) fun x => surfaceBivector (f (r i + 3 + (X i).time x - t)) :=
    (hT i).choose_spec.isBivector (hf.comp_contMDiff
      ((contMDiff_const.add (X i).isNeckTime.contMDiff).sub contMDiff_const)) (.of_compactSpace _)
  have hAB {p : ℝ × (Sum.elim K N (.inl k)).Slice} (hp : |p.1| < D + 1) :
      C p = A ((W'.windowMap (.inl k) t).trans (X i).left p) :=
    (hBC p hp.le).trans (hB.eventuallyEq_left _ (h1 (h4 hp))).eq_of_nhds
  obtain ⟨hCi, heq⟩ := surfaceForm_eq_windowField (hX i) hθ ha hb (t := t) (by linarith)
    (by linarith) hBt hβ (tsupport_subset (hX i) hf' (by linarith) (by linarith)) hβJ
    (fun p hp => congrArg surfaceBivector (apply_time_eq (hX i) hf' (by linarith) hp).symm) hAi hC
    hv hc (fun p hp => hAB ((abs_lt.2 hp).trans_le (by linarith))) fun j p hp =>
      (huc j p ((abs_lt.2 hp).le.trans (by linarith))).trans
        (huv j _ (h1 (h4 ((abs_lt.2 hp).trans_le (by linarith))))).eq_of_nhds
  rw [heq]
  have hj := (W'.isIdentification_windowMap (.inl k) t).trans (hX i).isIdentification_left
  have hcurv {p : ℝ × (Sum.elim K N (.inl k)).Slice} (hp : |p.1| < D + 1) (j l : Fin 4) :
      (Sum.elim K N (.inl k)).bundle.cylinder.curvature C j l p =
        (F i).curvature A j l ((W'.windowMap (.inl k) t).trans (X i).left p) := by
    refine (curvature_congr (Filter.eventually_of_mem ((isOpen_lt (f := fun p :
      ℝ × (Sum.elim K N (.inl k)).Slice => |p.1|) (by fun_prop) continuous_const).mem_nhds hp)
        fun q hq => hAB hq) j l).trans (curvature_comp hj ?_ (hAi.1.1.isDiffAt _) j l)
    exact ⟨Ends.mem_source_windowMap (hp.trans (by linarith)), h2 (h4 hp)⟩
  refine (hD B ⟨A, hA, B', hB⟩ t (by linarith) (fun _ => by linarith) C hCi hBC (fun p hp j => ?_)
    c (fun j => ?_) (fun j p hp l => ?_) g).trans ?_
  · simp only [selfDualCurvature, hcurv (hp.trans_le (hmD'.trans (by linarith)))]
    exact hA0 j _
  · exact Ends.IsWindow.isTangentOn hP hR' hB.isConnection_left hC hBC (hu j) (hc j) (hcs j) (huc j)
      (fun x hx => by rw [hDu j x hx, Perturbation.zero_deriv, Pi.zero_apply, add_zero])
      (lt_add_one _)
  · have hp' : |p.1| < (D + 1 : ℝ) := hp.trans_le (hmD'.trans (by linarith))
    rw [← deformation_comp (W'.isIdentification_windowMap (.inl k) t)
      (Ends.mem_source_windowMap (hp'.trans (by linarith))) ((hu j).1.isDiffAt _) (hBC p hp'.le)
        ((huc j).eventuallyEq hp'), hDu j _ (h4 hp')]
    rfl
  · gcongr ?_ * ∏ j, ?_ with j
    · exact_mod_cast (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have h5 : W'.IsWindow (.inl k) t D ((fun x => v j x + g j • (F i).curvatureForm A x 0) ∘
        (X i).left) fun p => c j p + g j • (Sum.elim K N (.inl k)).bundle.cylinder.curvatureForm
          C p 0 := fun p hp => by
      have hp' : |p.1| < (D + 1 : ℝ) := hp.trans_lt (lt_add_one _)
      refine congrArg₂ (· + ·) ((huc j p hp'.le).trans (huv j _ (h1 (h4 hp'))).eq_of_nhds)
        (congrArg (g j • ·) (PiLp.ext fun l => hcurv hp' 0 l))
    have h6 : W'.piece (.inl k) (Icc (t - D) (t + D)) ⊆
        W'.piece (.inl k) (Ioo (t - (D + 1)) (t + (D + 1))) := fun x hx =>
      ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    rw [h5.eLpNorm_eq (by linarith), ← (hX i).isIdentification_left.toIsIdentification.eLpNorm_image
      (h6.trans fun x hx => h2 hx)]
    refine eLpNorm_mono_measure _ (Measure.restrict_mono (image_mono (inter_subset_inter_right _
      (preimage_mono (Icc_subset_Icc ?_ ?_)))) le_rfl)
    · push_cast
      linarith
    · push_cast
      linarith

end LongNeck

end FurtherProofs.InstantonKnot
