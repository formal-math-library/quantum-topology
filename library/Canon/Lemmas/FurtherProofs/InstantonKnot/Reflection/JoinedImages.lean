/-
Images of joined metrics and perturbations under a symmetry of one half.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages

/-!
# Images of joined data

On a manifold with a long neck a metric and a perturbation are joined from data on the halves.  A
symmetry moves points of the left half alone, far from the neck, and it is also a symmetry of the
manifold on the left.  Then the image of the joined data is joined from the image of the left half
and from the right half.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsJoinedAt.image`: **images of joined data**.
* `FurtherProofs.InstantonKnot.LongNeck.IsJoinedAt.exists_isTermOff`: joined data are off the sets
  where the left half is.
* `FurtherProofs.InstantonKnot.LongNeck.IsJoinedAt.exists_image`: data which are joined from the
  image of the left half coincide with the image of joined data.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {s : L → ℝ} {s' : R → ℝ} {r b : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {G : T.Stretch} {X : LongNeck T' s T'' s' (T.stretch G) r} {i : Equiv.Perm M} {i' : Equiv.Perm L}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M} {C' : Set L}

/-- The metrics on the left half which are carried back correspond. -/
private theorem relative_comap_left {G₁ : T.Stretch} {G₁' : T'.Stretch}
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C)
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U') C') (hC : IsClosed C) (hC' : IsClosed C')
    (hG₁ : ∀ y, (G₁.toFun y).PosDef) (hG₁' : ∀ x, (G₁'.toFun x).PosDef)
    (hG : ∀ x, s x < 0 → G.toFun (X.left x) = 1) (hs : ∀ x ∈ C', s x < 0)
    (hCC' : C ⊆ X.left '' C') (hi : ∀ x ∈ C', i (X.left x) = X.left (i' x)) (hb : 0 ≤ b)
    (hbr : b ≤ 2 * r)
    (h1 : ∀ x, s x < b → (G.relative G₁).toFun (X.left x) = G₁'.toFun x) {x : L} (hx : s x < b) :
    (G.relative (G₁.comap (h.contMDiff_apply 0) (h.det_derivMatrix_pos 0))).toFun (X.left x) =
      (G₁'.comap (h'.contMDiff_apply 0) (h'.det_derivMatrix_pos 0)).toFun x := by
  have hX := X.isNeckHalf_left
  have hsrc {z : L} (hz : s z < b) : z ∈ X.left.source :=
    hX.source_eq.superset (hz.trans_le hbr)
  have hs' {z : L} (hz : z ∈ C') : s z < b := (hs z hz).trans_le hb
  have hn {z : L} (hz : s z < b) (hz' : z ∉ C') : X.left z ∉ C := fun h2 => by
    obtain ⟨w, hw, hwz⟩ := hCC' h2
    exact hz' (X.left.injOn (hsrc (hs' hw)) (hsrc hz) hwz ▸ hw)
  have hrel (G₂ : T.Stretch) (y) : (G.relative G₂).toFun y = G₂.toFun y * (G.toFun y)⁻¹ := rfl
  by_cases hxC : x ∈ C'
  · have hi' : i' x ∈ C' := by_contra fun h0 => h0 <| by
      rwa [i'.injective (h'.apply_eq 0 h0 : i' (i' x) = i' x)]
    have hV : IsOpen {z | s z < 0} :=
      isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const
    have hj : T'.IsIdentification T (X.left.restrOpen {z | s z < 0} hV) := by
      refine ⟨hX.contMDiffOn.mono inter_subset_left, hX.contMDiffOn_symm.mono fun y hy => hy.1,
        fun a z hz => (hX.mfderiv_frame a z hz.1).trans ?_⟩
      show ∑ l, G.toFun (X.left z) a l • T.frame l (X.left z) = T.frame a (X.left z)
      rw [hG z hz.2]
      simp [Matrix.one_apply]
    have h2 : i ∘ X.left =ᶠ[𝓝 x] X.left ∘ i' := by
      filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous
        (continuous_const (y := b))).mem_nhds hx] with z hz
      by_cases hz' : z ∈ C'
      · exact hi z hz'
      · show i (X.left z) = X.left (i' z)
        rw [show i' z = z from h'.apply_eq 0 hz']
        exact h.apply_eq 0 (hn hz hz')
    have h3 := hj.derivMatrix_eq (r := i') (r' := i) ⟨hsrc hx, hs x hxC⟩ ⟨hsrc (hs' hi'), hs _ hi'⟩
      ((h'.contMDiff_apply 0).mdifferentiableAt (by simp))
      ((h.contMDiff_apply 0).mdifferentiableAt (by simp)) h2
    have h4 : G₁.comapMatrix T i (X.left x) = G₁'.comapMatrix T' i' x := by
      have h5 := h1 _ (hs' hi')
      rw [hrel, hG _ (hs _ hi'), inv_one, mul_one] at h5
      exact congrArg₂ (fun A B => A * B⁻¹) ((congrArg G₁.toFun (hi x hxC)).trans h5) h3
    rw [hrel, hG x (hs x hxC), inv_one, mul_one]
    show CFC.sqrt ((G₁.comapMatrix T i (X.left x))ᵀ * G₁.comapMatrix T i (X.left x)) = _
    rw [h4]
    rfl
  · have h2 : i =ᶠ[𝓝 (X.left x)] id := by
      filter_upwards [hC.isOpen_compl.mem_nhds (hn hx hxC)] with y hy using h.apply_eq 0 hy
    have h3 : i' =ᶠ[𝓝 x] id := by
      filter_upwards [hC'.isOpen_compl.mem_nhds hxC] with y hy using h'.apply_eq 0 hy
    rw [hrel, MetricFrame.Stretch.comap_eq h2 G₁ _ _ (hG₁ _), ← hrel, h1 x hx,
      MetricFrame.Stretch.comap_eq h3 G₁' _ _ (hG₁' _)]

omit [FiniteDimensional ℝ E] in
/-- A connection is equal to another one at late times. -/
private theorem exists_isConnection_of_eq (X : LongNeck T' s T'' s' (T.stretch G) r)
    {A B : L → FormSpace} (hA : F'.IsConnection A) (hB : F'.IsConnection B)
    (hAB : ∀ x, 0 < s x → s x ≤ r → A x = B x) :
    ∃ D, F'.IsConnection D ∧ (∀ x, s x ≤ r → D x = B x) ∧ ∀ x, 0 < s x ∨ A x = B x → D x = A x := by
  have h1 (x : L) (hx : s x ≤ r) : (if s x ≤ 0 then B x else A x) = B x := by
    split_ifs with h
    · rfl
    · exact hAB x (not_le.1 h) hx
  have hs := X.isNeckTime_left.contMDiff.continuous
  refine ⟨fun x => if s x ≤ 0 then B x else A x, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_,
    fun x i => ?_⟩, h1, fun x hx => ?_⟩
  · rcases lt_or_ge (s x) r with hx | hx
    · exact (hB.1.isSmoothAt x).congr_of_eventuallyEq <|
        (hs.continuousAt.eventually_lt_const hx).mono fun y hy => h1 y hy.le
    · exact (hA.1.isSmoothAt x).congr_of_eventuallyEq <|
        (hs.continuousAt.eventually_const_lt (X.pos.trans_le hx)).mono fun y hy => if_neg hy.not_ge
  · dsimp only
    split_ifs
    exacts [hB.2 x i, hA.2 x i]
  · dsimp only
    split_ifs with h
    exacts [(hx.resolve_left h.not_gt).symm, rfl]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] {K : Set M} {hK : IsCompact K} {hGK : ∀ y ∉ K, G.toFun y = 1}
  {Λ Λ₁ Λ' Λ₁' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁']
  [NormedSpace ℝ Λ₁'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ}
  {P₁ : Family F Λ₁} {l₁ : Λ₁} {P' : Family F' Λ'} {l' : Λ'} {P₁' : Family F' Λ₁'} {l₁' : Λ₁'}
  {c : ℝ}

/-- Families with the same terms have the same terms in other frames. -/
private theorem term_stretch_eq (h : P₁.term l₁ = P.term l) (A : M → FormSpace) :
    (P₁.stretch hK hGK).term l₁ A = (P.stretch hK hGK).term l A := by
  rw [← G.components_components_inv A, P₁.term_stretch, P.term_stretch, h]

/-- The image on the left half. -/
private theorem IsHalfAt.image (hX : X.IsHalfAt c (P.stretch hK hGK) l P' l')
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C)
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U') C') (hC : IsClosed C) (hC' : IsClosed C')
    (hP : ∀ y, ((P.metric l).toFun y).PosDef) (hP' : ∀ x, ((P'.metric l').toFun x).PosDef)
    (hG : ∀ x, s x < 0 → G.toFun (X.left x) = 1) (hs : ∀ x ∈ C', s x < 0)
    (hCC' : C ⊆ X.left '' C') (hi : ∀ x ∈ C', i (X.left x) = X.left (i' x)) (hc : 0 ≤ c)
    (hcr : c < r) (h1 : (P₁.metric l₁, P₁.term l₁) = h.image (P.metric l, P.term l))
    (h1' : (P₁'.metric l₁', P₁'.term l₁') = h'.image (P'.metric l', P'.term l')) :
    X.IsHalfAt c (P₁.stretch hK hGK) l₁ P₁' l₁' := by
  refine ⟨fun {x} hx => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩
  · show (G.relative (P₁.metric l₁)).toFun (X.left x) = (P₁'.metric l₁').toFun x
    rw [show P₁.metric l₁ = _ from congrArg Prod.fst h1,
      show P₁'.metric l₁' = _ from congrArg Prod.fst h1']
    exact relative_comap_left h h' hC hC' hP hP' hG hs hCC' hi (by linarith [X.pos]) (by linarith)
      (fun x hx => hX.metric_eq hx) hx
  · rw [term_stretch_eq (congrArg Prod.snd h1), show P₁'.term l₁' = _ from congrArg Prod.snd h1']
    exact hX.term_eq hA hA' hx hAA'

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] {F'' : QuaternionBundle T''} {P'' : Family F'' Λ''} {l'' : Λ''}

/-- **The image of a joined datum** under a symmetry of the left half, far from the neck. -/
theorem IsJoinedAt.image (hX : X.IsJoinedAt (P.stretch hK hGK) l P' l' P'' l'')
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C)
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U') C') (hC : IsClosed C) (hC' : IsClosed C')
    (hP : ∀ y, ((P.metric l).toFun y).PosDef) (hP' : ∀ x, ((P'.metric l').toFun x).PosDef)
    (hG : ∀ x, s x < 0 → G.toFun (X.left x) = 1) (hs : ∀ x ∈ C', s x < 0)
    (hCC' : C ⊆ X.left '' C') (hi : ∀ x ∈ C', i (X.left x) = X.left (i' x))
    (h1 : (P₁.metric l₁, P₁.term l₁) = h.image (P.metric l, P.term l))
    (h1' : (P₁'.metric l₁', P₁'.term l₁') = h'.image (P'.metric l', P'.term l')) :
    X.IsJoinedAt (P₁.stretch hK hGK) l₁ P₁' l₁' P'' l'' := by
  obtain ⟨c, hc, hcr, hl, hr⟩ := hX
  refine ⟨c, hc, hcr, hl.image h h' hC hC' hP hP' hG hs hCC' hi hc hcr h1 h1', fun {x} hx => ?_,
    fun {A A' x} hA hA' hx hAA' => ?_⟩
  · have h2 : X.right x ∉ C := fun h2 => by
      obtain ⟨z, hz, hzx⟩ := hCC' h2
      have h3 := X.isNeckHalf_left.apply_eq z (show s z < 2 * r by linarith [hs z hz])
      have h4 := X.isNeckHalf_right.apply_eq x (show s' x < 2 * r by linarith)
      rw [hzx] at h3
      linarith [hs z hz]
    have h3 : i =ᶠ[𝓝 (X.right x)] id := by
      filter_upwards [hC.isOpen_compl.mem_nhds h2] with y hy using h.apply_eq 0 hy
    show (P₁.metric l₁).toFun (X.right x) * (G.toFun (X.right x))⁻¹ = (P''.metric l'').toFun x
    have h4 : P₁.metric l₁ = (P.metric l).comap (h.contMDiff_apply 0) (h.det_derivMatrix_pos 0) :=
      congrArg Prod.fst h1
    rw [h4]
    exact (congrArg (· * _) (MetricFrame.Stretch.comap_eq h3 (P.metric l) _ _ (hP _))).trans
      (hr.metric_eq hx)
  · rw [term_stretch_eq (congrArg Prod.snd h1)]
    exact hr.term_eq hA hA' hx hAA'

/-- **Joined data are off a set** on the left half if the data on this half are, at connections. -/
theorem IsJoinedAt.exists_isTermOff [T2Space L] [SigmaCompactSpace L] [T2Space R]
    [SigmaCompactSpace R] (h : X.IsJoinedAt (P.stretch hK hGK) l P' l' P'' l'')
    (hX : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.right)
    (hs : ∀ x ∈ C', s x < 0) (h' : F'.IsTermOff C' (P'.term l')) :
    ∃ τ, F.IsTermOff (X.left '' C') τ ∧ ∀ A, F.IsConnection A → P.term l A = τ A := by
  obtain ⟨c, hc, hcr, hl, hr⟩ := h
  have hr0 := X.pos
  have h1 {A A'} (hA : (F.stretch G).IsConnection A) (hA' : F'.IsConnection A')
      (hAA' : ∀ x, s x ≤ r → A (X.left x) = A' x) {x} (hx : s x ≤ r) :
      (P.stretch hK hGK).term l A (X.left x) = P'.term l' A' x :=
    hl.term_eq hA hA' (by linarith) fun y hy =>
      hAA' y ((le_max_right _ _).trans (hy.trans_le (max_le hcr.le hx)))
  classical
  refine ⟨fun A => if F.IsConnection A then P.term l A else 0, ⟨fun A y hy => ?_,
    fun {A B} hA hB hAB => ?_⟩, fun A hA => (if_pos hA).symm⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    split_ifs with hA
    · have hA := (F.isConnection_components G).2 hA
      obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith)
      rw [← P.term_stretch hK hGK, h1 hA hA' hAA' (by linarith [hs x hx]), h'.eq_zero _ hx]
    · rfl
  · rw [if_pos hA, if_pos hB, ← P.term_stretch hK hGK, ← P.term_stretch hK hGK]
    have hA := (F.isConnection_components G).2 hA
    have hB := (F.isConnection_components G).2 hB
    have hAB {y} (hy : y ∉ X.left '' C') : G.components A y = G.components B y := by
      simp only [MetricFrame.Stretch.components, hAB y hy]
    have hn {x} (hx : s x < 2 * r) (hxC : x ∉ C') : X.left x ∉ X.left '' C' := by
      rintro ⟨z, hz, hzx⟩
      have h2 {w} (hw : s w < 2 * r) : w ∈ X.left.source := X.isNeckHalf_left.source_eq.ge hw
      exact hxC (X.left.injOn (h2 (by linarith [hs z hz])) (h2 hx) hzx ▸ hz)
    funext y
    rcases le_total (X.time y) 0 with hy | hy
    · obtain ⟨h2, h3⟩ := X.apply_left_symm (y := y) (hy.trans_lt X.pos)
      obtain ⟨A', hA', hAA'⟩ := exists_isConnection hX hA (c := r) (by linarith)
      obtain ⟨B', hB', hBB'⟩ := exists_isConnection hX hB (c := r) (by linarith)
      have h4 (x) (hx : s x ≤ r) (hxC : x ∉ C') : A' x = B' x :=
        (hAA' x hx).symm.trans ((hAB (hn (by linarith) hxC)).trans (hBB' x hx))
      obtain ⟨D, hD, h5, h6⟩ := X.exists_isConnection_of_eq hA' hB' fun x hx hxr =>
        h4 x hxr fun h => by linarith [hs x h]
      rw [← X.left.right_inv h2, h1 hA hA' hAA' (by linarith),
        h1 hB hD (fun x hx => (hBB' x hx).trans (h5 x hx).symm) (by linarith)]
      refine congrFun (h'.congr hA' hD fun x hx => (h6 x ?_).symm) _
      exact (lt_or_ge 0 (s x)).imp_right fun h => h4 x (by linarith) hx
    · obtain ⟨h2, h3⟩ := X.swap.apply_left_symm (y := y) ((neg_nonpos.2 hy).trans_lt X.pos)
      obtain ⟨A', hA', hAA'⟩ := exists_isConnection (X := X.swap) hX' hA (c := r) (by linarith)
      have h3 : s' (X.right.symm y) ≤ r :=
        h3.trans_le (by linarith [neg_nonpos.2 hy, X.swap_time y])
      have h4 (z : R) (hz : max c (s' z) = max c (s' (X.right.symm y))) : s' z ≤ r :=
        (le_max_right _ _).trans (hz.trans_le (max_le hcr.le h3))
      have h5 (z : R) (hz : s' z ≤ r) : X.right z ∉ X.left '' C' := by
        rintro ⟨x, hx, hxz⟩
        have h6 := X.isNeckHalf_left.apply_eq x (show s x < 2 * r by linarith [hs x hx])
        have h7 := X.isNeckHalf_right.apply_eq z (show s' z < 2 * r by linarith)
        rw [hxz] at h6
        linarith [hs x hx]
      rw [← X.right.right_inv h2]
      exact (hr.term_eq hA hA' (by linarith) fun z hz => hAA' z (h4 z hz)).trans
        (hr.term_eq hB hA' (by linarith) fun z hz =>
          (hAB (h5 z (h4 z hz))).symm.trans (hAA' z (h4 z hz))).symm

/-- Data which agree at connections agree in other frames. -/
private theorem coincidesAt_stretch (h : P.CoincidesAt l P₁ l₁) :
    (P.stretch hK hGK).CoincidesAt l (P₁.stretch hK hGK) l₁ := by
  refine ⟨congrArg G.relative h.1, fun A hA => ?_⟩
  rw [← G.components_components_inv A] at hA ⊢
  rw [P.term_stretch, P₁.term_stretch, h.2 _ ((F.isConnection_components G).1 hA)]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Families which agree at connections with regular ones are regular. -/
theorem _root_.FurtherProofs.InstantonKnot.Family.IsRegularIn.congr {k : ℤ} {P₁ : Family F Λ}
    (hP : P.IsRegularIn W Q 𝒟 k) (h : ∀ l, P.CoincidesAt l P₁ l) (h₁ : P₁.IsOver W Q)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟) :
    P₁.IsRegularIn W Q 𝒟 k :=
  ⟨⟨h₁, fun l => (h l).1 ▸ h𝒟 (hP.mem l) fun A hA => ((h l).2 A hA).symm⟩,
    fun x => (Family.coincides fun l => (h l).symm).isRegularTo_iff.2 (hP.isRegularTo x)⟩

/-- **The image of a joined datum**, at connections.  Data `d` and `e` are joined, `d` from `p` and
`q`, and `e` from the image of `p` and `q`.  Then they coincide with data `g` off the support of the
symmetry and with the image of `g`. -/
theorem IsJoinedAt.exists_image [I.Boundaryless] [T2Space L] [SigmaCompactSpace L] [T2Space R]
    [SigmaCompactSpace R] {d e : Family F Unit} {p p₁ : Family F' Unit} {q : Family F'' Unit}
    {k : ℤ} (hd' : X.IsJoinedAt (d.stretch hK hGK) () p () q ())
    (he : X.IsJoinedAt (e.stretch hK hGK) () p₁ () q ()) (hd : d.IsRegularIn W Q 𝒟 k)
    (hX : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle X.right)
    (h : F.IsSymmetry (fun _ : ℝ => i) (fun _ => U) C)
    (h' : F'.IsSymmetry (fun _ : ℝ => i') (fun _ => U') C') (hC : IsCompact C) (hC' : IsClosed C')
    (hCC' : C ⊆ X.left '' C') (hi : ∀ x ∈ C', i (X.left x) = X.left (i' x)) {S : Set M} {S' : Set L}
    (hC'S' : C' ⊆ S') (hs : ∀ x ∈ S', s x < 0) (hG : ∀ x, s x < 0 → G.toFun (X.left x) = 1)
    (hCS : C ⊆ interior S) (hS : IsClosed S) (hSS' : S ⊆ interior (X.left '' S'))
    (hQ : Disjoint Q.support (X.left '' S'))
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (h𝒟' : ∀ z ∈ 𝒟, F.IsTermOff S z.2 → h.image z ∈ 𝒟') (hp : F'.IsTermOff S' (p.term ()))
    (hp' : ∀ x, ((p.metric ()).toFun x).PosDef)
    (hp₁ : (p₁.metric (), p₁.term ()) = h'.image (p.metric (), p.term ())) :
    ∃ g g' : Family F Unit, g.IsRegularIn W Q {z ∈ 𝒟 | F.IsTermOff S z.2} k ∧
      g'.IsRegularIn W Q 𝒟' k ∧ (g'.metric (), g'.term ()) = h.image (g.metric (), g.term ()) ∧
        d.CoincidesAt () g () ∧ e.CoincidesAt () g' () := by
  have h1 := hd'.exists_isTermOff hX hX' hs hp
  obtain ⟨g, hg, hgS, h2⟩ := hd.toIsOver.exists_isOff (fun _ => h1) hQ hS hSS'
  obtain ⟨τ, hτ, h1⟩ := h1
  have hdg : d.CoincidesAt () g () := ⟨(h2 ()).1.symm, fun A hA =>
    ((h2 ()).2 A fun x hx => (congrFun (h1 A hA) x).trans (hτ.eq_zero A hx)).symm⟩
  have hgr : g.IsRegularIn W Q 𝒟 k := hd.congr (fun _ => hdg) hg h𝒟
  have hgS : F.IsTermOff S (g.term ()) := ⟨fun A x hx => hgS.term_eq_zero hx () A,
    fun hA hB hAB => hgS.term_eq hA hB hAB ()⟩
  have hgr' : g.IsRegularIn W Q {z ∈ 𝒟 | F.IsTermOff S z.2} k :=
    ⟨⟨hg, fun _ => ⟨hgr.mem (), hgS⟩⟩, hgr.isRegularTo⟩
  obtain ⟨g', hg', h3⟩ := hgr'.exists_image hC hCS (hQ.mono_right (hSS'.trans interior_subset)) h
    fun z hz => ⟨hz.2, h𝒟' z hz.1 hz.2⟩
  refine ⟨g, g', hgr', hg', h3 (), hdg, ?_⟩
  have h4 : X.IsJoinedAt (g.stretch hK hGK) () p () q () := by
    obtain ⟨c, hc, hcr, hl, hr⟩ := hd'
    have h4 := coincidesAt_stretch (hK := hK) (hGK := hGK) hdg
    exact ⟨c, hc, hcr, hl.congr_whole h4, hr.congr_whole h4⟩
  exact .of_stretch (he.coincidesAt hX hX' (h4.image h h' hC.isClosed hC' (hgr.posDef _) hp' hG
    (fun x hx => hs x (hC'S' hx)) hCC' hi (h3 ()) hp₁))

end FurtherProofs.InstantonKnot.LongNeck
