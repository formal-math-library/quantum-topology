/-
Connections on unions along long necks which are close to given connections on both halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Join
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignPatterns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SlabSign

/-!
# Connections which are close to given ones on both halves

A sequence of connections on unions along longer and longer necks converges on both halves, modulo
gauge transformations.  On the neck both limits are transforms of the same connection, whose only
symmetries are signs, so the gauge transformations of the halves agree there up to a sign on each
component.  If a connection on the union is near transforms of both limits which fit together with
this sign, then the sequence is close to it on the whole union.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_signFunction`: the signs on the neck.
* `FurtherProofs.PropertyP.IsSmallOn.image`: small forms and identifications.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isClose_of_halves`: the distance on the union.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Identification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : M') → TangentSpace I x}
  {j : OpenPartialHomeomorph M' M}

/-- Connections are continuous forms. -/
theorem IsConnection.continuous_toForm {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) : Continuous (toForm A) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hA i).1.continuous)

/-- The time of the preimages under the identification. -/
theorem IsNeckHalf.time_symm {G : Type*} [Group G] [MulAction G M] [MulAction G M'] {s : M' → ℝ}
    {σ : M → ℝ} {T : ℝ} (h : IsNeckHalf G e' e j s σ T) {y : M} (hy : σ y < T) :
    s (j.symm y) = σ y + T ∧ j (j.symm y) = y := by
  have h1 : y ∈ j.target := by rwa [h.target_eq]
  have h2 : s (j.symm y) < 2 * T := by simpa [h.source_eq] using j.map_target h1
  have h3 := h.apply_eq _ h2
  rw [j.right_inv h1] at h3
  exact ⟨by linarith, j.right_inv h1⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [IsManifold I ∞ M'] [MeasurableSpace M'] [BorelSpace M']

/-- Small forms are carried along identifications. -/
theorem IsSmallOn.image (hj : IsFrameIdentification e' e j) {S : Set M'} {F : M' → FormSpace}
    {ε : ℝ≥0∞} (h : IsSmallOn e' S F ε) (hS : IsOpen S) (hSj : S ⊆ j.source)
    (hF : ContinuousOn F S) {F' : M → FormSpace} (hF' : ∀ x ∈ S, F' (j x) = F x) :
    IsSmallOn e (j '' S) F' ε := by
  refine ⟨?_, fun p hp => ?_⟩
  · obtain ⟨C, hC⟩ := h.exists_norm_le
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hF' x hx]
    exact hC x hx
  · have h1 : MeasurableSet (j '' S) := hj.measurableSet_image hS.measurableSet hSj
    have h2 : j '' S ⊆ j.symm.source := by
      rintro _ ⟨x, hx, rfl⟩
      exact j.map_source (hSj hx)
    have h3 : Measurable (S.indicator fun x => ‖F x‖ₑ) := by
      refine measurable_of_restrict_of_restrict_compl hS.measurableSet ?_ ?_
      · have h4 : S.domRestrict (S.indicator fun x => ‖F x‖ₑ) = fun x => ‖S.domRestrict F x‖ₑ :=
          funext fun x => indicator_of_mem x.2 _
        rw [h4]
        exact hF.domRestrict.enorm.measurable
      · have h4 : Sᶜ.domRestrict (S.indicator fun x => ‖F x‖ₑ) = 0 :=
          funext fun x => indicator_of_notMem x.2 _
        rw [h4]
        exact measurable_zero
    refine le_trans (le_of_eq ?_) ((eLpNorm_indicator_comp_le hj.symm h2 h3 p).trans
      ((le_of_eq ?_).trans (h.eLpNorm_le p hp)))
    · rw [eLpNorm_indicator_eq_eLpNorm_restrict h1, ← eLpNorm_enorm F']
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem h1] with y hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Function.comp_apply, j.left_inv (hSj hx), indicator_of_mem hx, hF' x hx]
    · rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet, eLpNorm_enorm]

end Identification

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- Transforms by the inverse. -/
theorem norm_gaugeTransform_mul_inv_sub {g w : N → ℍ[ℝ]} (hg : g ∈ gaugeGroup J pairTwist)
    (hw : w ∈ gaugeGroup J pairTwist) (a x : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (y : N) :
    ‖gaugeTransform f (g * fun y => (w y)⁻¹) a i y - x i y‖ =
      ‖gaugeTransform f g a i y - gaugeTransform f w x i y‖ := by
  have hw' := inv_mem_gaugeGroup hw
  have h2 := gaugeTransform_mul (e := f) (hw.1.mdifferentiable (by simp))
    (hw'.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hw) x
  have h3 : (w * fun y => (w y)⁻¹) = 1 :=
    funext fun y => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hw y)
  rw [h3, gaugeTransform_one] at h2
  rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hw'.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg), congrFun₂ h2 i y]
  simp only [gaugeTransform, inv_inv, add_sub_add_right_eq_sub, ← mul_sub, ← sub_mul]
  rw [norm_mul, norm_mul, norm_inv, hw.2.1]
  simp

/-- Connections on a half which converge modulo gauge transformations are near the limit on late
slabs. -/
theorem TwistedHalf.eventually_exists_gauge (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {ν : Type*} {l : Filter ν} {T : ν → ℝ} (hT : Tendsto T l atTop)
    {B : Fin 4 → L.toPiece → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}
    (hB : HasFormLimit L.neckTime A L.neck B β)
    {A₁ : ν → Fin 4 → L.toPiece → ℍ[ℝ]}
    (hclose : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose L.toPiece.frame K (gaugeTransform L.toPiece.frame g (A₁ n)) B ε)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : ∀ᶠ n in l, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose L.toPiece.frame univ (gaugeTransform L.toPiece.frame g (A₁ n)) B ρ ∧
      ∀ t y, |t - T n| < 1 → ∀ i, ‖gaugeTransform L.toPiece.frame g (A₁ n) i (L.neck (t, y)) -
        ∑ l : Fin 3, A y l.succ i • β l y‖ ≤ 2 * ρ := by
  obtain ⟨K, hK, hn⟩ := hclose ρ (ENNReal.coe_pos.2 hρ)
  obtain ⟨t₁, ht₁⟩ := (hK.image L.isNeckTimeFunction.contMDiff.continuous).bddAbove
  obtain ⟨t₂, ht₂⟩ := hB ρ hρ
  filter_upwards [hn, hT.eventually_gt_atTop (max (max t₁ t₂) 0 + 1)] with n ⟨g, hg, hgB⟩ hTn
  refine ⟨g, hg, hgB.mono (subset_univ K) le_rfl, fun t y hty i => ?_⟩
  have h1 : max (max t₁ t₂) 0 < t := by linarith [(abs_lt.1 hty).1]
  have h2 : 0 < t := (le_max_right _ _).trans_lt h1
  have h3 : L.neckTime (L.neck (t, y)) = t := L.isProductEnd.height (t, y) h2
  have h4 : L.neck (t, y) ∉ K := fun h5 => by
    have h6 := ht₁ (mem_image_of_mem _ h5)
    rw [h3] at h6
    linarith [le_max_left (max t₁ t₂) 0, le_max_left t₁ t₂]
  have h5 : ‖gaugeTransform L.toPiece.frame g (A₁ n) i (L.neck (t, y)) -
      B i (L.neck (t, y))‖ ≤ ρ := by
    have h6 := hgB.enorm_le _ h4
    rw [← ofReal_norm, ENNReal.ofReal_le_coe] at h6
    exact (PiLp.norm_apply_le (toForm (gaugeTransform L.toPiece.frame g (A₁ n) - B) _) i).trans h6
  have h6 := ht₂ (L.neck (t, y)) (by
    rw [h3]
    linarith [le_max_left (max t₁ t₂) 0, le_max_right t₁ t₂]) i
  rw [L.neck.left_inv (L.isProductEnd.mem_source (p := (t, y)) h2)] at h6
  rw [two_mul]
  exact norm_sub_le_norm_sub_add_norm_sub _ (B i (L.neck (t, y))) _ |>.trans (add_le_add h5 h6)

/-- The distances on a half give distances on the union. -/
theorem TwistedHalf.isSmallOn_union (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X} {σ : X → ℝ}
    {T : ℝ} (h : IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame X.frame i L.neckTime σ T) (hT : 4 ≤ T)
    {A₁ B₁ : Fin 4 → L.toPiece → ℍ[ℝ]} (hA₁ : IsConnection (𝓡 4) pairTwist A₁)
    (hB₁ : IsConnection (𝓡 4) pairTwist B₁) {D : Fin 4 → X → ℍ[ℝ]}
    (hD : IsConnection (𝓡 4) pairTwist D) {g u : L.toPiece → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup (𝓡 4) pairTwist) (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) {δ δ' : ℝ≥0∞}
    (hgB : IsClose L.toPiece.frame univ (gaugeTransform L.toPiece.frame g A₁) B₁ δ)
    (hDB : IsSmallOn L.toPiece.frame {y | L.neckTime y < 5 / 4 * T} (fun y =>
      toForm (fun j y => D j (i y)) y - toForm (gaugeTransform L.toPiece.frame u B₁) y) δ') :
    IsSmallOn X.frame {y | σ y < 1} (fun y =>
      toForm (gaugeTransform L.toPiece.frame (g * u) A₁) (i.symm y) - toForm D y) (δ + δ') := by
  set S : Set L.toPiece := {x | L.neckTime x < T + 1} with hS
  have hSo : IsOpen S := isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const
  have hSi : S ⊆ i.source := fun x hx => by
    have h1 : L.neckTime x < T + 1 := hx
    rw [h.source_eq]
    show L.neckTime x < 2 * T
    linarith
  have hSσ : i '' S = {y | σ y < 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : L.neckTime x < T + 1 := hx
      show σ (i x) < 1
      rw [h.apply_eq x (by linarith)]
      linarith
    · intro hy
      have h1 : σ y < 1 := hy
      obtain ⟨h2, h3⟩ := h.time_symm (y := y) (by linarith)
      exact ⟨i.symm y, show L.neckTime (i.symm y) < T + 1 by linarith, h3⟩
  have hmul : gaugeTransform L.toPiece.frame (g * u) A₁ =
      gaugeTransform L.toPiece.frame u (gaugeTransform L.toPiece.frame g A₁) :=
    gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hg) A₁
  have hA₁' := (hA₁.gaugeTransform L.toPiece.isTwist L.toPiece.isLocalFrameOn hg).gaugeTransform
    L.toPiece.isTwist L.toPiece.isLocalFrameOn hu
  have hB₁' := hB₁.gaugeTransform L.toPiece.isTwist L.toPiece.isLocalFrameOn hu
  have hclose := hgB.gaugeTransform hu.2.1
  have hDi : ContinuousOn (toForm fun j y => D j (i y)) S :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j =>
      (hD j).1.continuous.comp_continuousOn (i.continuousOn.mono hSi))
  have hAc : Continuous (toForm (gaugeTransform L.toPiece.frame (g * u) A₁)) := by
    rw [hmul]
    exact hA₁'.continuous_toForm
  have hST : S ⊆ {y | L.neckTime y < 5 / 4 * T} := fun x hx => by
    have h1 : L.neckTime x < T + 1 := hx
    show L.neckTime x < 5 / 4 * T
    linarith
  rw [← hSσ]
  refine IsSmallOn.image h.identification (F := fun x =>
    toForm (gaugeTransform L.toPiece.frame (g * u) A₁) x - toForm (fun j y => D j (i y)) x) ?_ hSo
    hSi (hAc.continuousOn.sub hDi) fun x hx => ?_
  · have h1 : ∀ x, toForm (gaugeTransform L.toPiece.frame (g * u) A₁) x -
        toForm (fun j y => D j (i y)) x =
        toForm (gaugeTransform L.toPiece.frame u (gaugeTransform L.toPiece.frame g A₁) -
          gaugeTransform L.toPiece.frame u B₁) x - (toForm (fun j y => D j (i y)) x -
            toForm (gaugeTransform L.toPiece.frame u B₁) x) := fun x => by
      rw [hmul, toForm_sub, Pi.sub_apply]
      abel
    refine ⟨?_, fun p hp => ?_⟩
    · obtain ⟨C, hC⟩ := hclose.exists_norm_le
      obtain ⟨C', hC'⟩ := hDB.exists_norm_le
      exact ⟨C + C', fun x hx => (congrArg norm (h1 x)).trans_le
        (norm_sub_le_of_le (hC x) (hC' x (hST hx)))⟩
    · rw [funext h1]
      have h2 := hDi.sub hB₁'.continuous_toForm.continuousOn
      refine (eLpNorm_sub_le (hA₁'.continuous_toForm_sub hB₁').aestronglyMeasurable
        (h2.aestronglyMeasurable hSo.measurableSet) ?_).trans (add_le_add
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hclose.eLpNorm_le p hp))
          ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hST)).trans (hDB.eLpNorm_le p hp)))
      rcases hp with rfl | rfl <;> norm_num
  · rw [i.left_inv (hSi hx)]
    rfl

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]

/-- The volume of a slab of the neck. -/
theorem TwistedHalf.frameVolume_slab_le (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (hf : IsLocalFrameOn J E' ∞ f univ) {X : TwistedSpace}
    {i : OpenPartialHomeomorph L.toPiece X} {σ : X → ℝ} {T : ℝ}
    (h : IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame X.frame i L.neckTime σ T) (hT : 4 ≤ T) :
    frameVolume X.frame {y | |σ y| < 1} ≤ 2 * frameVolume f univ := by
  have hm : Measurable L.neckTime := L.isNeckTimeFunction.contMDiff.continuous.measurable
  have h1 : {y | |σ y| < 1} ⊆ i '' {x | L.neckTime x ∈ Icc (T - 1) (T - 1 + 1)} ∪
      i '' {x | L.neckTime x ∈ Icc T (T + 1)} := fun y hy => by
    obtain ⟨h2, h3⟩ : -1 < σ y ∧ σ y < 1 := abs_lt.1 hy
    obtain ⟨h4, h5⟩ := h.time_symm (y := y) (by linarith)
    rcases le_total (σ y) 0 with h6 | h6
    · exact Or.inl ⟨i.symm y, ⟨by linarith, by linarith⟩, h5⟩
    · exact Or.inr ⟨i.symm y, ⟨by linarith, by linarith⟩, h5⟩
  have h2 : ∀ r, 0 < r → r + 1 < 2 * T →
      frameVolume X.frame (i '' {x | L.neckTime x ∈ Icc r (r + 1)}) ≤ frameVolume f univ :=
    fun r hr hr' => by
      refine (h.identification.frameVolume_image (s := {x | L.neckTime x ∈ Icc r (r + 1)})
        (hm measurableSet_Icc) fun x hx => ?_).trans_le
          (L.isProductEnd.frameVolume_shell_le hf L.toPiece.isLocalFrameOn hm hr)
      rw [h.source_eq]
      exact hx.2.trans_lt hr'
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (h2 _ (by linarith) (by linarith)) (h2 _ (by linarith) (by linarith))

variable [T2Space N] {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}

/-- **Signs on the neck.**  Let gauge transformations of both halves carry one connection near to
forms on a slab which do not depend on the time and are transforms of the same connection.  Then
they agree up to a sign. -/
theorem TwistedHalf.exists_signFunction (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist f pairTwist) {x : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J pairTwist x)
    (h0 : ∀ φ : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ y, (φ y).re = 0) →
      IsTwisted pairTwist φ → (∀ i y, covDeriv f x φ i y = 0) → φ = 0)
    {w₁ w₂ : N → ℍ[ℝ]} (hw₁ : w₁ ∈ gaugeGroup J pairTwist) (hw₂ : w₂ ∈ gaugeGroup J pairTwist) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ε : ℝ, 1 < T → C * ε < 1 → ∀ (A₁ : Fin 4 → L.toPiece → ℍ[ℝ])
      (A₂ : Fin 4 → R.toPiece → ℍ[ℝ]), ∀ g₁ ∈ gaugeGroup (𝓡 4) pairTwist,
      ∀ g₂ ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ t y, |t - T| < 1 → ∀ i, A₁ i (L.neck (t, y)) = A₂ i (R.neck (2 * T - t, y))) →
      (∀ t y, |t - T| < 1 → ∀ i, ‖gaugeTransform L.toPiece.frame g₁ A₁ i (L.neck (t, y)) -
        ∑ l : Fin 3, A y l.succ i • gaugeTransform f w₁ x l y‖ ≤ ε) →
      (∀ t y, |t - T| < 1 → ∀ i, ‖gaugeTransform R.toPiece.frame g₂ A₂ i (R.neck (t, y)) -
        ∑ l : Fin 3, (-A y) l.succ i • (-gaugeTransform f w₂ x) l y‖ ≤ ε) →
      ∃ γ ∈ signFunctions N, ∀ t y, |t - T| < 1 → ‖g₁ (L.neck (t, y)) * (w₁ y)⁻¹ -
        ((γ y : ℤ) : ℝ) • (g₂ (R.neck (2 * T - t, y)) * (w₂ y)⁻¹)‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sub_le_or hf ht hx h0
  have hf' := isLocalFrameOn_neg_fun hf
  refine ⟨C * 4, by positivity, fun T ε hT hε A₁ A₂ g₁ hg₁ g₂ hg₂ hA h₁ h₂ => ?_⟩
  have hpos : ∀ t, |t - T| < 1 → 0 < t ∧ 0 < 2 * T - t ∧ |2 * T - t - T| < 1 := fun t ht => by
    obtain ⟨h3, h4⟩ := abs_lt.1 ht
    exact ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  set S := {t : ℝ | |t - T| < 1} with hS
  set a : ℝ × N → ℍ[ℝ] := fun p => g₁ (L.neck p) * (w₁ p.2)⁻¹ with ha
  set b : ℝ × N → ℍ[ℝ] := fun p => g₂ (R.neck (2 * T - p.1, p.2)) * (w₂ p.2)⁻¹ with hb
  have hu : ∀ t ∈ S, (fun y => a (t, y)) ∈ gaugeGroup J pairTwist := fun t ht' =>
    mul_mem (L.isProductEnd.slice_mem_gaugeGroup hg₁ (hpos t ht').1) (inv_mem_gaugeGroup hw₁)
  have hv : ∀ t ∈ S, (fun y => b (t, y)) ∈ gaugeGroup J pairTwist := fun t ht' =>
    mul_mem (R.isProductEnd.slice_mem_gaugeGroup hg₂ (hpos t ht').2.1) (inv_mem_gaugeGroup hw₂)
  have key : ∀ t ∈ S, ∀ y, ‖a (t, y) - b (t, y)‖ ≤ C * 4 * ε ∨
      ‖a (t, y) + b (t, y)‖ ≤ C * 4 * ε := by
    intro t ht' y
    obtain ⟨h3, h4, h5⟩ := hpos t ht'
    rw [mul_assoc]
    refine hC (fun i y => productForm A L.neck A₁ i.succ (t, y)) _ (hu t ht') _ (hv t ht') (4 * ε)
      (fun i y => ?_) (fun i y => ?_) y
    · exact (norm_gaugeTransform_mul_inv_sub (L.isProductEnd.slice_mem_gaugeGroup hg₁ h3) hw₁ _ _
        i y).trans_le (L.isProductEnd.norm_gaugeTransform_slice_sub_le hf hg₁.1 h3 (h₁ t y ht') i)
    · refine (norm_gaugeTransform_mul_inv_sub (R.isProductEnd.slice_mem_gaugeGroup hg₂ h4) hw₂ _ _
        i y).trans_le ?_
      have h6 := R.isProductEnd.norm_gaugeTransform_slice_sub_le hf' hg₂.1 h4 (h₂ _ y h5) i
      have h7 : (fun (i : Fin 3) y => productForm (fun y => -A y) R.neck A₂ i.succ (2 * T - t, y)) =
          -fun i y => productForm A L.neck A₁ i.succ (t, y) := by
        funext i y
        simp only [productForm, Pi.neg_apply, hA t y ht', Matrix.neg_apply, neg_smul,
          Finset.sum_neg_distrib]
      rw [h7, gaugeTransform_neg_frame, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply,
        neg_sub_neg, norm_sub_rev] at h6
      exact h6
  have hS' : IsPreconnected S := by
    have h3 : S = Metric.ball T 1 := by
      ext t
      simp [hS, Real.dist_eq]
    rw [h3, Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  have hTS : T ∈ S := by simp [hS]
  have hac : ContinuousOn a (S ×ˢ univ) := (hg₁.1.continuous.comp_continuousOn
    (L.neck.continuousOn.mono fun p hp => L.isProductEnd.mem_source (hpos p.1 hp.1).1)).mul
      ((inv_mem_gaugeGroup hw₁).1.continuous.comp continuous_snd).continuousOn
  have hbc : ContinuousOn b (S ×ˢ univ) := (hg₂.1.continuous.comp_continuousOn
    (R.neck.continuousOn.comp (f := fun p : ℝ × N => (2 * T - p.1, p.2)) (by fun_prop) fun p hp =>
      R.isProductEnd.mem_source (p := (2 * T - p.1, p.2)) (hpos p.1 hp.1).2.1)).mul
      ((inv_mem_gaugeGroup hw₂).1.continuous.comp continuous_snd).continuousOn
  obtain ⟨γ, hγ, hγ1, hγS⟩ := exists_sign_of_isPreconnected hS' ⟨T, hTS⟩ hac hbc
    (fun p => by rw [ha, norm_mul, norm_inv, hg₁.2.1, hw₁.2.1, inv_one, one_mul])
    (fun p => by rw [hb, norm_mul, norm_inv, hg₂.2.1, hw₂.2.1, inv_one, one_mul]) hε key
  refine ⟨γ, ⟨hγ, fun g y => ?_⟩, fun t y ht' => hγS t ht' y⟩
  have h3 : ‖a (T, g • y) - b (T, g • y)‖ = ‖a (T, y) - b (T, y)‖ := by
    have h4 : a (T, g • y) * pairTwist g = pairTwist g * a (T, y) := (hu T hTS).2.2 g y
    have h5 : b (T, g • y) * pairTwist g = pairTwist g * b (T, y) := (hv T hTS).2.2 g y
    have h6 : ∀ z : ℍ[ℝ], ‖z * pairTwist g‖ = ‖z‖ ∧ ‖pairTwist g * z‖ = ‖z‖ := fun z => by
      simp [ht.norm_eq_one g]
    rw [← (h6 _).1, sub_mul, h4, h5, ← mul_sub, (h6 _).2]
  have h4 : γ (g • y) = 1 ↔ γ y = 1 := by rw [hγ1 T hTS, hγ1 T hTS, h3]
  rcases Int.units_eq_one_or (γ y) with h5 | h5
  · rw [h5, h4.2 h5]
  · rw [h5]
    refine (Int.units_eq_one_or _).resolve_left fun h6 => ?_
    rw [h4.1 h6] at h5
    exact absurd h5 (by decide)

variable [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece]

/-- **Connections on longer and longer unions which converge on both halves** modulo gauge
transformations are close on the whole union to every connection which is near transforms of both
limits, if these fit together on the neck up to a certain sign. -/
theorem TwistedHalf.exists_isClose_of_halves (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist f pairTwist) {ν : Type*} {l : Ultrafilter ν} {X : ν → TwistedSpace}
    {i : ∀ n, OpenPartialHomeomorph L.toPiece (X n)}
    {k : ∀ n, OpenPartialHomeomorph R.toPiece (X n)} {σ : ∀ n, X n → ℝ} {T : ν → ℝ}
    (hT : Tendsto T l atTop)
    (h : ∀ n, IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame (X n).frame (i n) (k n)
      L.neckTime R.neckTime (σ n) (T n))
    (hik : ∀ n t y, 0 < t → t < 2 * T n → i n (L.neck (t, y)) = k n (R.neck (2 * T n - t, y)))
    {x : Fin 3 → N → ℍ[ℝ]} (hx : IsConnection J pairTwist x)
    (h0 : ∀ φ : N → ℍ[ℝ], ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ y, (φ y).re = 0) →
      IsTwisted pairTwist φ → (∀ i y, covDeriv f x φ i y = 0) → φ = 0)
    {w₁ w₂ : N → ℍ[ℝ]} (hw₁ : w₁ ∈ gaugeGroup J pairTwist) (hw₂ : w₂ ∈ gaugeGroup J pairTwist)
    {B₁ : Fin 4 → L.toPiece → ℍ[ℝ]} {B₂ : Fin 4 → R.toPiece → ℍ[ℝ]}
    (hB₁ : IsConnection (𝓡 4) pairTwist B₁) (hB₂ : IsConnection (𝓡 4) pairTwist B₂)
    (hlim₁ : HasFormLimit L.neckTime A L.neck B₁ (gaugeTransform f w₁ x))
    (hlim₂ : HasFormLimit R.neckTime (fun y => -A y) R.neck B₂ (-gaugeTransform f w₂ x))
    {B : ∀ n, Fin 4 → X n → ℍ[ℝ]} (hB : ∀ n, IsConnection (𝓡 4) pairTwist (B n))
    {A₁ : ν → Fin 4 → L.toPiece → ℍ[ℝ]} {A₂ : ν → Fin 4 → R.toPiece → ℍ[ℝ]}
    (hA₁ : ∀ n, IsConnection (𝓡 4) pairTwist (A₁ n))
    (hA₂ : ∀ n, IsConnection (𝓡 4) pairTwist (A₂ n))
    (hAB₁ : ∀ᶠ n in l, ∀ y, L.neckTime y ≤ 5 / 4 * T n → ∀ j, A₁ n j y = B n j (i n y))
    (hAB₂ : ∀ᶠ n in l, ∀ y, R.neckTime y ≤ 5 / 4 * T n → ∀ j, A₂ n j y = B n j (k n y))
    (hclose₁ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose L.toPiece.frame K (gaugeTransform L.toPiece.frame g (A₁ n)) B₁ ε)
    (hclose₂ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose R.toPiece.frame K (gaugeTransform R.toPiece.frame g (A₂ n)) B₂ ε) :
    ∃ γ ∈ signFunctions N, ∀ u ∈ gaugeGroup (𝓡 4) pairTwist, ∀ v ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ t t' y, 1 ≤ t → 1 ≤ t' →
        w₁ y * u (L.neck (t, y)) = ((γ y : ℤ) : ℝ) • (w₂ y * v (R.neck (t', y)))) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ᶠ n in l, ∀ D : Fin 4 → X n → ℍ[ℝ],
        IsConnection (𝓡 4) pairTwist D →
        IsSmallOn L.toPiece.frame {y | L.neckTime y < 5 / 4 * T n} (fun y =>
          toForm (fun j y => D j (i n y)) y - toForm (gaugeTransform L.toPiece.frame u B₁) y) η →
        IsSmallOn R.toPiece.frame {y | R.neckTime y < 5 / 4 * T n} (fun y =>
          toForm (fun j y => D j (k n y)) y - toForm (gaugeTransform R.toPiece.frame v B₂) y) η →
        ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
          IsClose (X n).frame univ (gaugeTransform (X n).frame g (B n)) D ε := by
  obtain ⟨C, hC0, hC⟩ := TwistedHalf.exists_signFunction (L := L) (R := R) hf ht hx h0 hw₁ hw₂
  have := L.locallyConnectedSpace
  have hfin : (signFunctions N : Set (N → ℤˣ)).Finite := finite_signFunctions N
  let P : ℝ≥0 → (N → ℤˣ) → ν → Prop := fun δ γ n => ∃ g₁ ∈ gaugeGroup (𝓡 4) pairTwist,
    ∃ g₂ ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose L.toPiece.frame univ (gaugeTransform L.toPiece.frame g₁ (A₁ n)) B₁ δ ∧
      IsClose R.toPiece.frame univ (gaugeTransform R.toPiece.frame g₂ (A₂ n)) B₂ δ ∧
      ∀ t y, |t - T n| < 1 → ‖g₁ (L.neck (t, y)) * (w₁ y)⁻¹ -
        ((γ y : ℤ) : ℝ) • (g₂ (R.neck (2 * T n - t, y)) * (w₂ y)⁻¹)‖ ≤ δ
  have hPmono : ∀ {δ δ' γ n}, δ ≤ δ' → P δ γ n → P δ' γ n := by
    rintro δ δ' γ n hδ ⟨g₁, hg₁, g₂, hg₂, h1, h2, h3⟩
    have h4 : (δ : ℝ≥0∞) ≤ δ' := ENNReal.coe_le_coe.2 hδ
    exact ⟨g₁, hg₁, g₂, hg₂, h1.mono subset_rfl h4, h2.mono subset_rfl h4,
      fun t y hty => (h3 t y hty).trans hδ⟩
  -- for each error there are signs
  have hP : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ n in l, ∃ γ ∈ (signFunctions N : Set (N → ℤˣ)), P δ γ n := by
    intro δ hδ
    obtain ⟨ρ, ⟨hρδ, hρC⟩, hρ⟩ : ∃ ρ : ℝ≥0,
        (ρ ≤ δ ∧ C * (2 * ρ) ≤ min (δ : ℝ) (1 / 2)) ∧ 0 < ρ := by
      have h1 : Continuous fun ρ : ℝ≥0 => C * (2 * (ρ : ℝ)) := by fun_prop
      have h2 : (0 : ℝ) < min (δ : ℝ) (1 / 2) := lt_min hδ (by norm_num)
      exact ((((eventually_le_nhds hδ).and ((h1.tendsto' 0 0 (by simp)).eventually_le_const h2)
        ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)))).exists
    filter_upwards [L.eventually_exists_gauge hT hlim₁ hclose₁ hρ,
      R.eventually_exists_gauge hT hlim₂ hclose₂ hρ, hAB₁, hAB₂, hT.eventually_ge_atTop 4] with n
      ⟨g₁, hg₁, hgB₁, hn₁⟩ ⟨g₂, hg₂, hgB₂, hn₂⟩ h1 h2 hTn
    have h3 : ∀ t y, |t - T n| < 1 → ∀ j,
        A₁ n j (L.neck (t, y)) = A₂ n j (R.neck (2 * T n - t, y)) :=
      fun t y hty j => by
        obtain ⟨h3, h4⟩ := abs_lt.1 hty
        have h5 : L.neckTime (L.neck (t, y)) = t := L.isProductEnd.height (t, y) (by linarith)
        have h6 : R.neckTime (R.neck (2 * T n - t, y)) = 2 * T n - t :=
          R.isProductEnd.height (2 * T n - t, y) (by linarith)
        rw [h1 _ (by linarith), h2 _ (by linarith), hik n t y (by linarith) (by linarith)]
    obtain ⟨γ, hγ, hγn⟩ := hC (T n) (2 * ρ) (by linarith)
      ((hρC.trans (min_le_right _ _)).trans_lt (by norm_num)) (A₁ n) (A₂ n) g₁ hg₁ g₂ hg₂ h3 hn₁ hn₂
    have h4 : (ρ : ℝ≥0∞) ≤ δ := ENNReal.coe_le_coe.2 hρδ
    exact ⟨γ, hγ, g₁, hg₁, g₂, hg₂, hgB₁.mono subset_rfl h4, hgB₂.mono subset_rfl h4,
      fun t y hty => (hγn t y hty).trans (hρC.trans (min_le_left _ _))⟩
  -- one sign occurs for all errors
  obtain ⟨γ, hγ, hγP⟩ : ∃ γ ∈ (signFunctions N : Set (N → ℤˣ)), ∀ δ : ℝ≥0, 0 < δ →
      ∀ᶠ n in l, P δ γ n := by
    by_contra! h1
    have h2 : ∀ γ ∈ (signFunctions N : Set (N → ℤˣ)), ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, ¬∀ᶠ n in l, P δ γ n :=
      fun γ hγ => by
        obtain ⟨δ, hδ, h3⟩ := h1 γ hγ
        filter_upwards [(eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with δ' hδ' h4
        obtain ⟨n, hn, hn'⟩ := (h3.and h4).exists
        exact hn (hPmono hδ' hn')
    obtain ⟨δ, h3, hδ⟩ := (((eventually_all_finite hfin).2 h2).and self_mem_nhdsWithin).exists
    have h4 : (⋃ γ ∈ (signFunctions N : Set (N → ℤˣ)), {n | P δ γ n}) ∈ l := by
      filter_upwards [hP δ hδ] with n ⟨γ, hγ, hn⟩ using mem_biUnion hγ hn
    obtain ⟨γ, hγ, h5⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 h4
    exact h3 γ hγ h5
  refine ⟨γ, hγ, fun u hu v hv huv ε hε => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, 2 * frameVolume f univ ≤ V := by
    have h1 : 2 * frameVolume f univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top isCompact_univ.measure_lt_top.ne
    exact ⟨(2 * frameVolume f univ).toNNReal, (ENNReal.coe_toNNReal h1).ge⟩
  obtain ⟨δ, ⟨hδ2, hδε⟩, hδ⟩ : ∃ δ : ℝ≥0, (δ ≤ 1 / 2 ∧
      8 * ((δ : ℝ≥0∞) + δ) + 32 * (δ * (1 + V)) ≤ ε) ∧ 0 < δ := by
    have h1 : Continuous fun δ : ℝ≥0 => (((16 + 32 * (1 + V)) * δ : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (continuous_const.mul continuous_id)
    obtain ⟨δ, h2, hδ⟩ := ((((eventually_le_nhds (b := (1 / 2 : ℝ≥0)) (by norm_num)).and
      ((h1.tendsto' 0 0 (by simp)).eventually_le_const hε)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ≥0)))).exists
    refine ⟨δ, ⟨h2.1, (le_of_eq ?_).trans h2.2⟩, hδ⟩
    push_cast
    ring
  refine ⟨δ, ENNReal.coe_pos.2 hδ, ?_⟩
  filter_upwards [hγP δ hδ, hAB₁, hAB₂, hT.eventually_ge_atTop 4] with n
    ⟨g₁, hg₁, g₂, hg₂, hgB₁, hgB₂, hgn⟩ h1 h2 hTn D hD hD₁ hD₂
  have hsL : ∀ y, σ n y < T n → L.neckTime ((i n).symm y) = σ n y + T n ∧
      i n ((i n).symm y) = y := fun y hy => (h n).left.time_symm hy
  have hsR : ∀ y, -σ n y < T n → R.neckTime ((k n).symm y) = -σ n y + T n ∧
      k n ((k n).symm y) = y := fun y hy => (h n).right.time_symm hy
  have hA₁' : ∀ y, σ n y < 0 + 1 → ∀ j, A₁ n j ((i n).symm y) = B n j y := fun y hy j => by
    obtain ⟨h3, h4⟩ := hsL y (by linarith)
    rw [h1 _ (by linarith), h4]
  have hA₂' : ∀ y, 0 - 1 < σ n y → ∀ j, A₂ n j ((k n).symm y) = B n j y := fun y hy j => by
    obtain ⟨h3, h4⟩ := hsR y (by linarith)
    rw [h2 _ (by linarith), h4]
  have huv' : ∀ y, |σ n y - 0| < 1 →
      ‖(g₁ * u) ((i n).symm y) - (g₂ * v) ((k n).symm y)‖ ≤ δ := fun y hy => by
    rw [sub_zero] at hy
    obtain ⟨h3, h4⟩ := abs_lt.1 hy
    obtain ⟨h5, h6⟩ := hsL y (by linarith)
    obtain ⟨z, hz⟩ := L.isProductEnd.isNeckEnd.exists_eq ((i n).symm y) (by linarith)
    rw [h5] at hz
    have h7 := hik n (σ n y + T n) z (by linarith) (by linarith)
    rw [hz, h6] at h7
    have h8 : R.neck (2 * T n - (σ n y + T n), z) ∈ (k n).source := by
      rw [(h n).right.source_eq]
      exact (R.isProductEnd.height (2 * T n - (σ n y + T n), z)
        (show 0 < 2 * T n - (σ n y + T n) by linarith)).trans_lt (by linarith)
    have h9 : (k n).symm y = R.neck (2 * T n - (σ n y + T n), z) :=
      (congrArg (k n).symm h7).trans ((k n).left_inv h8)
    have h10 := hgn (σ n y + T n) z (by rwa [add_sub_cancel_right])
    have h11 := huv (σ n y + T n) (2 * T n - (σ n y + T n)) z (by linarith) (by linarith)
    rw [h9, ← hz, Pi.mul_apply, Pi.mul_apply]
    refine (le_of_eq ?_).trans h10
    have h12 : ‖w₁ z * u (L.neck (σ n y + T n, z))‖ = 1 := by
      rw [norm_mul, hw₁.2.1, hu.2.1, one_mul]
    have h13 : ((γ z : ℤ) : ℝ) * ((γ z : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (γ z) with h13 | h13 <;> simp [h13]
    rw [← mul_one (‖g₁ (L.neck (σ n y + T n, z)) * (w₁ z)⁻¹ - _‖), ← h12, ← norm_mul, sub_mul]
    congr 2
    · rw [mul_assoc, inv_mul_cancel_left₀ (ne_zero_of_mem_gaugeGroup hw₁ z)]
    · rw [h11, smul_mul_smul_comm, h13, one_smul, mul_assoc,
        inv_mul_cancel_left₀ (ne_zero_of_mem_gaugeGroup hw₂ z)]
  have hcL := ((hA₁ n).gaugeTransform L.toPiece.isTwist L.toPiece.isLocalFrameOn
    (mul_mem hg₁ hu)).continuous_toForm
  have hcR := ((hA₂ n).gaugeTransform R.toPiece.isTwist R.toPiece.isLocalFrameOn
    (mul_mem hg₂ hv)).continuous_toForm
  have hs₁ := L.isSmallOn_union (h n).left hTn (hA₁ n) hB₁ hD hg₁ hu hgB₁ hD₁
  have hs₂ := R.isSmallOn_union (h n).right hTn (hA₂ n) hB₂ hD hg₂ hv hgB₂ hD₂
  have hV' := (L.frameVolume_slab_le hf (h n).left hTn).trans hV
  obtain ⟨g, hg, hgD⟩ := (h n).exists_isClose_of_halves (X n).isTwist (c := 0)
    (by rw [abs_zero]; linarith) (fun j => (hB n j).2.1) hD (mul_mem hg₁ hu) (mul_mem hg₂ hv) hA₁'
    hA₂' hδ2 huv' hcL hcR
    (by simpa only [zero_add] using hs₁)
    (by simpa only [zero_sub, neg_lt (a := (1 : ℝ))] using hs₂)
    (by simpa only [sub_zero] using hV')
  exact ⟨g, hg, hgD.mono subset_rfl hδε⟩

end FurtherProofs.PropertyP
