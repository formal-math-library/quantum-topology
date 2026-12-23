/-
The charge of solutions on growing parts of a half and the conditions which hold at them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionSequence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# The charge on a half of a long neck

Solutions on larger and larger parts of a half of a long neck, which are near one critical point
`x k` on late slices, converge off finitely many points.  The charge before the late slice is at
least the charge of the limit, of the bubbles and of the pieces which move away along the ends.  If
the slice term is steep, then twice this charge and the level `m k` give at least the index of the
limit.  So if the solutions on the half are in general position and as many conditions hold at the
given ones as the index allows, then nothing is lost: there are no bubbles, and no energy moves
away.

## Main definitions

* `FurtherProofs.PropertyP.IsQuietHalf`: a manifold with a product end, quiet there and on the
  other ends.
* `FurtherProofs.PropertyP.chargeBefore he s A b`: the charge before the time `b`.
* `FurtherProofs.PropertyP.IsHalfLimit`: the limit off finitely many points, and the charge.
* `FurtherProofs.PropertyP.IsGenericHalf`: its solutions with conditions are in general position.

## Main results

* `FurtherProofs.PropertyP.IsQuietHalf.exists_limit`: the limit off finitely many points.
* `FurtherProofs.PropertyP.IsQuietHalf.two_mul_card_le`: the number of the conditions, and what
  holds if it is as large as possible.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Integrals before a time of the neck**: the part before the time `c` of all ends, the other
ends and the neck. -/
theorem IsTimeUnion.setIntegral_eq_add {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {τ₁ s τ : M → ℝ} (h : IsTimeUnion τ₁ s τ) (hs : Measurable s) (hτ₁ : Measurable τ₁)
    {F : M → ℝ} {b c : ℝ} (hc : 1 < c) (hcb : c ≤ b)
    (hF : IntegrableOn F {x | s x ≤ b} μ) (h0 : μ (s ⁻¹' {c}) = 0) :
    ∫ x in {x | s x ≤ b}, F x ∂μ = ∫ x in {x | τ x < c}, F x ∂μ + ∫ x in {x | c ≤ τ₁ x}, F x ∂μ +
      ∫ x in s ⁻¹' Ioc c b, F x ∂μ := by
  have hc0 : 0 < c := one_pos.trans hc
  have h1 : ∀ x, c ≤ τ₁ x → τ x = τ₁ x ∧ s x ≤ 0 := fun x hx =>
    ⟨h.left x (hc0.trans_le hx), h.disjoint x (hc0.trans_le hx)⟩
  have h2 : ∀ x, s x ∈ Icc c b → τ x = s x := fun x hx => h.right x (hc0.trans_le hx.1)
  have hU : {x | s x ≤ b} = ({x | τ x < c} ∪ {x | c ≤ τ₁ x}) ∪ s ⁻¹' Icc c b := by
    ext x
    constructor
    · intro hx
      rcases lt_or_ge (τ x) c with h3 | h3
      · exact .inl (.inl h3)
      rcases h.pos_or_pos x (hc.trans_le h3) with h4 | h4
      · exact .inl (.inr (h3.trans_eq (h.left x h4)))
      · exact .inr ⟨h3.trans_eq (h.right x h4), hx⟩
    · rintro ((hx | hx) | hx)
      · show s x ≤ b
        by_contra! h3
        have h4 := h.right x (hc0.trans (hcb.trans_lt h3))
        linarith [show τ x < c from hx]
      · exact (h1 x hx).2.trans (hc0.le.trans hcb)
      · exact hx.2
  have h3 : s ⁻¹' Icc c b =ᵐ[μ] s ⁻¹' Ioc c b := by
    filter_upwards [compl_mem_ae_iff.2 h0] with x hx
    exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 fun h' => hx h'.symm, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
  have hd1 : Disjoint {x | τ x < c} {x | c ≤ τ₁ x} := disjoint_left.2 fun x hx hx' => by
    have h4 := (h1 x hx').1
    linarith [show τ x < c from hx, show c ≤ τ₁ x from hx']
  have hd2 : Disjoint ({x | τ x < c} ∪ {x | c ≤ τ₁ x}) (s ⁻¹' Icc c b) := by
    rw [disjoint_union_left]
    constructor
    · exact disjoint_left.2 fun x hx hx' => by
        have h4 := h2 x hx'
        linarith [show τ x < c from hx, hx'.1]
    · exact disjoint_left.2 fun x hx hx' => by linarith [(h1 x hx).2, hx'.1]
  rw [hU] at hF ⊢
  rw [setIntegral_union hd2 (hs measurableSet_Icc) (hF.mono_set subset_union_left)
    (hF.mono_set subset_union_right), setIntegral_union hd1 (measurableSet_le measurable_const hτ₁)
    (hF.mono_set (subset_union_left.trans subset_union_left))
    (hF.mono_set (subset_union_right.trans subset_union_left)), setIntegral_congr_set h3]

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {κ : Type*}

/-- A manifold with a product end on which the perturbation is a slice term with the quiet system
`x`, and with other quiet ends, where the perturbation vanishes far out.  The time on the product
end is `s`, on the others `τ₁`, and on all of them `τ`. -/
structure IsQuietHalf (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (τ₁ s τ : M → ℝ) (S : SliceTerm hf q) (x : κ → Fin 3 → N → ℍ[ℝ])
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) : Prop where
  isTwist : IsTwist e q
  isTwist_slice : IsTwist f q
  isProductEnd : IsProductEnd G f e s R j
  isNeckTimeFunction : IsNeckTimeFunction G e s
  isTimeUnion : IsTimeUnion τ₁ s τ
  isExhaustion : IsExhaustion e τ
  time_smul (g : G) (y : M) : τ (g • y) = τ y
  continuous_left : Continuous τ₁
  left_smul (g : G) (y : M) : τ₁ (g • y) = τ₁ y
  isEndTerm : P.IsEndTerm S s R j fun _ => 1
  isQuietSystem : S.IsQuietSystem x
  exists_hasQuietEnds : ∃ 𝓑₁ 𝓑, IsQuietPart he P τ₁ 𝓑₁ ∧ IsQuietPart he P s 𝓑 ∧
    HasQuietEnds he P τ (image2 (joinForm τ₁ s) 𝓑₁ 𝓑)
  exists_toFun_eq_zero : ∃ r : ℝ, ∀ A, IsConnection I q A → ∀ i y, r < τ₁ y → P.toFun A i y = 0
  exists_isSlowCutoff : ∃ χ : ℕ → M → ℝ, IsSlowCutoff e G χ
  exists_structureFunction_le : ∃ N₀ : ℝ, ∀ y i j k, |structureFunction he i j k y| ≤ N₀
  exists_isSobolevPiece : ∃ C, IsSobolevPiece I e univ C
  hasOuterExtension (y : M) : HasOuterExtension I q y

variable (he) in
/-- The charge of the connection `A` before the time `b` of the function `s`. -/
def chargeBefore (s : M → ℝ) (A : Fin 4 → M → ℍ[ℝ]) (b : ℝ) : ℝ :=
  (2 * Real.pi ^ 2)⁻¹ * ∫ y in {y | s y ≤ b}, chargeDensity he A y ∂frameVolume e

variable {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {S : SliceTerm hf q}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {A A' : Fin 4 → M → ℍ[ℝ]}

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] in
/-- Slices of connections which agree near the slice. -/
theorem IsNearSlice.congr (he : IsLocalFrameOn I E₄ ∞ e univ) (h : IsProductEnd G f e s R j)
    (hs : Continuous s) {X : Fin 3 → N → ℍ[ℝ]} {t ε : ℝ} (ht : 0 < t) (hA : IsConnection I q A)
    (hA' : IsConnection I q A') (hAA' : ∀ y, s y ≤ t + 1 → ∀ i, A' i y = A i y)
    (hX : IsNearSlice q hf (productForm R j A') X t ε) :
    IsNearSlice q hf (productForm R j A) X t ε := by
  have hj : ∀ y, s (j (t, y)) = t := fun y => h.height (t, y) ht
  have h1 : ∀ i y, productForm R j A' i (t, y) = productForm R j A i (t, y) := fun i y =>
    Finset.sum_congr rfl fun k _ => by rw [hAA' _ (by rw [hj]; linarith)]
  refine ⟨?_, fun y => ?_⟩
  · simpa only [h1] using hX.exists_gauge
  · have h2 : ∀ i, A' i =ᶠ[𝓝 (j (t, y))] A i := fun i => by
      filter_upwards [(isOpen_lt hs continuous_const).mem_nhds (show s (j (t, y)) < t + 1 by
        rw [hj]; linarith)] with z hz using hAA' z (le_of_lt hz) i
    have h3 := hX.energyDensity_le y
    rw [h.energyDensity_productForm hf he ht fun i => (hA' i).1.mdifferentiable (by simp) _] at h3
    rw [h.energyDensity_productForm hf he ht fun i => (hA i).1.mdifferentiable (by simp) _]
    simpa only [energyDensity, curvature_congr he h2] using h3

/-- Slices of a product end have volume zero. -/
theorem IsProductEnd.frameVolume_preimage_singleton [CompactSpace N] [BoundarylessManifold J N]
    (h : IsProductEnd G f e s R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E₄ ∞ e univ) (hs : Measurable s) {t : ℝ} (ht : 0 < t) :
    frameVolume e (s ⁻¹' {t}) = 0 := by
  have h1 := h.setLIntegral_eq hf he (measurableSet_singleton t) (singleton_subset_iff.2 ht) hs
    (measurable_const (a := (1 : ℝ≥0∞)))
  rw [setLIntegral_one] at h1
  rw [h1, Measure.restrict_eq_zero.2 (measure_singleton t), lintegral_zero_measure]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold J N]
  [CompactSpace N] [Fintype G]

/-- Off the finite set `Z` the connections `A n` converge to the solution `B`, which tends to `x k`
on the product end.  If `v` is the charge there between the times `c` and `b n`, where `A n` is near
`x k₁`, then `k = k₁` and there is little energy, or `2 v` and the change of the level `m` are at
least one. -/
structure IsHalfLimit (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (τ₁ s : M → ℝ) (hf : IsLocalFrameOn J E' ∞ f univ) (x : κ → Fin 3 → N → ℍ[ℝ])
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) (m : κ → ℝ)
    {ν : Type*} (l : Filter ν) (b : ν → ℝ) (A : ν → Fin 4 → M → ℍ[ℝ]) (k₁ : κ) (Z : Set M)
    (B : Fin 4 → M → ℍ[ℝ]) (k : κ) : Prop where
  finite : Z.Finite
  smul_mem (g : G) (y : M) : y ∈ Z → g • y ∈ Z
  isSolution : IsSolution he P B
  exists_norm_le : ∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K
  isAsymptotic : IsAsymptotic q hf R j B (x k)
  convergesOn : ConvergesOn e q l A B Zᶜ
  exists_lintegral_le (y : M) : y ∉ Z → ∀ δ > 0, ∃ V ∈ 𝓝 y, ∀ᶠ n in l,
    ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ
  exists_charge_add_le (δ : ℝ) : 0 < δ → ∃ c₁ > 0, ∀ c ≥ c₁, ∀ᶠ n in l, ∃ v : ℝ,
    charge he B + Z.ncard + v ≤ chargeBefore he s (A n) (b n) + δ ∧
    ∫⁻ y in {y | c ≤ τ₁ y}, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 *
        (chargeBefore he s (A n) (b n) + δ - (charge he B + Z.ncard + v))) ∧
    ((k = k₁ ∧ |v| ≤ δ ∧ ∫⁻ y in s ⁻¹' Ioc c (b n), ENNReal.ofReal (energyDensity he (A n) y)
      ∂frameVolume e ≤ ENNReal.ofReal δ) ∨ 1 - δ ≤ 2 * v + m k₁ - m k)

/-- **Connections on a half** which solve the equation far out converge off finitely many points, if
they become approximate solutions by changes which move away. -/
theorem IsQuietHalf.exists_isHalfLimit (hH : IsQuietHalf he P τ₁ s τ S x R j) {m : κ → ℝ}
    (hS : S.IsSteep x m) {ν : Type*} {l : Ultrafilter ν} {r b : ν → ℝ}
    {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (happ : ∀ ε, 0 ≤ ε → ∃ A' : ν → Fin 4 → M → ℍ[ℝ], IsApproximateSolution he P τ ε l A' ∧
      ∀ t : ℝ, ∀ᶠ n in l, ∀ x, s x ≤ t → ∀ i, A' n i x = A n i x)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | s x < r n}, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e ≤ C)
    {t₀ : ℝ} (h0 : ∀ᶠ n in l, ∀ x, t₀ < τ x → s x < r n → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    (hb : Tendsto b l atTop) (hbr : ∀ᶠ n in l, b n < r n) {k₁ : κ}
    (hk₁ : ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k₁) (b n) ε) :
    ∃ Z B k, IsHalfLimit he P τ₁ s hf x R j m l b A k₁ Z B k := by
  have ht := hH.isTwist
  have h := hH.isProductEnd
  have hs := hH.isNeckTimeFunction
  have hτs := hH.isTimeUnion
  have hsc := hs.contMDiff.continuous
  have hτ := hH.isExhaustion
  obtain ⟨𝓑₁, 𝓑, -, -, hQ'⟩ := hH.exists_hasQuietEnds
  obtain ⟨χ, hχ⟩ := hH.exists_isSlowCutoff
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  obtain ⟨r₀, hr₀⟩ := hH.exists_toFun_eq_zero
  obtain ⟨ε₁, hε₁, Hbub⟩ := hQ'.exists_isBubbleLimit ht hχ hτ hH.time_smul hN₀ hC₁
    hH.hasOuterExtension
  obtain ⟨ε₂, hε₂, Hch⟩ := exists_charge_add_ncard_le (q := q) he
  set ε₀ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  obtain ⟨A', happ, hAA'⟩ := happ ε₀ hε₀.le
  obtain ⟨Z, B, hB⟩ := Hbub ε₀ ⟨hε₀, min_le_left _ _⟩ happ
  obtain ⟨k, hk⟩ := hH.isQuietSystem.exists_isNearSlice (he := he) h ht hH.isTwist_slice
    hsc.measurable hH.isEndTerm hB.isSolution.isConnection hB.isSolution.integrable (c := 0)
    fun y _ i => hB.isSolution.selfDualCurvature_add i y
  have hen : ∀ t : ℝ, ∀ᶠ n in l, ∀ y, s y < t →
      energyDensity he (A' n) y = energyDensity he (A n) y ∧
        chargeDensity he (A' n) y = chargeDensity he (A n) y := fun t => by
    filter_upwards [hAA' t] with n hn y hy
    have h1 : ∀ i, A' n i =ᶠ[𝓝 y] A n i := fun i => by
      filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hy] with z hz
        using hn z (le_of_lt hz) i
    simp only [energyDensity, chargeDensity, curvature_congr he h1, and_self]
  refine ⟨Z, B, k, hB.finite, fun g y => hB.smul_mem hε₀ happ.isConnection ht g, hB.isSolution,
    hB.exists_norm_le, hk, fun L hL hLc ε hε => ?_, fun y hy δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨t, ht'⟩ := (hLc.image hsc).bddAbove
    filter_upwards [hAA' t, hB.convergesOn hε₀ happ ht hχ hτ hN₀ hC₁ L hL hLc ε hε]
      with n hn ⟨u, hu, huB⟩
    refine ⟨u, hu, fun y hy => ⟨(huB y hy).1, (huB y hy).2.1, fun i => ?_⟩⟩
    have h1 := (huB y hy).2.2 i
    rwa [gaugeTransform, hn y (ht' (mem_image_of_mem s hy)) i] at h1
  · obtain ⟨V, hV, hVn⟩ := hB.exists_lintegral_le y hy δ hδ
    refine ⟨V ∩ {z | s z < s y + 1}, inter_mem hV ((isOpen_lt hsc continuous_const).mem_nhds
      (lt_add_one (s y))), ?_⟩
    filter_upwards [hVn, hen (s y + 1)] with n hn hn'
    refine le_trans (setLIntegral_mono ((happ.isConnection n).continuous_energyDensity
      (he := he)).measurable.ennreal_ofReal fun z hz => ?_)
      ((lintegral_mono_set inter_subset_left).trans hn)
    rw [(hn' z hz.2).1]
  -- the charge before late times and on the neck
  have hπ : 0 < 2 * Real.pi ^ 2 := by positivity
  set δ₁ := min δ (2 * Real.pi ^ 2 * δ) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by positivity)
  obtain ⟨ε, hε, Hst⟩ := hS.exists_forall (he := he) h hsc ht hH.isTwist_slice hH.isEndTerm hδ₁0
  obtain ⟨c₂, hc₂, Hnear⟩ := hB.exists_isNearSlice hε₀ happ ht hχ hτ hN₀ hC₁ h hτs.right hk hε
  obtain ⟨c₃, hc₃⟩ := Hch ε₀ ⟨hε₀, min_le_right _ _⟩ ht hτ happ hB
    (fun y _ => hH.hasOuterExtension y) (2 * Real.pi ^ 2 * δ) (by positivity)
  refine ⟨max (max 2 c₂) (max c₃ (max r₀ t₀ + 1)), by positivity, fun c hc => ?_⟩
  obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := (max_le_iff.1 hc).imp max_le_iff.1 max_le_iff.1
  obtain ⟨C, hC⟩ := hE
  filter_upwards [hAA' (c + 1), hen c, Hnear c hc2, hc₃ c hc3, hk₁ ε hε, hb.eventually_ge_atTop c,
    hbr, h0, hC] with n hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
  have hAn := hA n
  have h0 : 0 < c := by linarith
  have hct : t₀ < c := by linarith [le_max_right r₀ t₀]
  have h1 := Hst (A n) c (b n) k k₁ hAn h0 hn6 (fun z hz => hn8 z
    ((hct.trans_le hz.1).trans_eq (hτs.right z (h0.trans_le hz.1)).symm) (hz.2.trans_lt hn7))
    (hn3.congr he h hsc h0 hAn (happ.isConnection n) hn1) hn5
  have hi : IntegrableOn (energyDensity he (A n)) {y | s y ≤ b n} (frameVolume e) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hAn.continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (ne_top_of_le_ne_top ENNReal.coe_ne_top
        ((lintegral_mono_set fun y (hy : s y ≤ b n) => hy.trans_lt hn7).trans hn9))
  have hi' : IntegrableOn (chargeDensity he (A n)) {y | s y ≤ b n} (frameVolume e) :=
    hi.mono' (hAn.continuous_chargeDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ fun y => abs_chargeDensity_le he (A n) y)
  have h2 := hτs.setIntegral_eq_add (μ := frameVolume e) hsc.measurable
    hH.continuous_left.measurable (by linarith) hn6 hi'
    (h.frameVolume_preimage_singleton hf he hsc.measurable h0)
  have h3 : ∫ y in {y | τ y < c}, chargeDensity he (A' n) y ∂frameVolume e =
      ∫ y in {y | τ y < c}, chargeDensity he (A n) y ∂frameVolume e :=
    setIntegral_congr_fun (measurableSet_lt hτ.contMDiff.continuous.measurable measurable_const)
      fun y (hy : τ y < c) => (hn2 y (by
        rcases lt_or_ge 0 (s y) with h4 | h4
        · exact (hτs.right y h4).symm.trans_lt hy
        · exact h4.trans_lt h0)).2
  have hsub : {y | c ≤ τ₁ y} ⊆ {y | s y ≤ b n} := fun y hy =>
    (hτs.disjoint y (h0.trans_le hy)).trans (h0.le.trans hn6)
  have hm : MeasurableSet {y | c ≤ τ₁ y} :=
    measurableSet_le measurable_const hH.continuous_left.measurable
  have h4 : ∀ y, c ≤ τ₁ y →
      energyDensity he (A n) y = 2 * chargeDensity he (A n) y := fun y hy => by
    have h5 : ∀ i, selfDualCurvature he (A n) i y = 0 := fun i => by
      have h6 := hn8 y ((hct.trans_le hy).trans_eq (hτs.left y (h0.trans_le hy)).symm)
        ((hsub hy).trans_lt hn7) i
      rwa [hr₀ _ hAn i y (by linarith [le_max_left r₀ t₀]), add_zero] at h6
    simp [energyDensity_eq, h5]
  have h5 : ∫⁻ y in {y | c ≤ τ₁ y}, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e =
      ENNReal.ofReal (2 * ∫ y in {y | c ≤ τ₁ y}, chargeDensity he (A n) y ∂frameVolume e) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hsub)
      (ae_of_all _ (energyDensity_nonneg he _)), setIntegral_congr_fun hm h4, integral_const_mul]
  have h6 : 0 ≤ ∫ y in {y | c ≤ τ₁ y}, chargeDensity he (A n) y ∂frameVolume e :=
    setIntegral_nonneg hm fun y hy => by linarith [h4 y hy, energyDensity_nonneg he (A n) y]
  have h7 : 2 * Real.pi ^ 2 * chargeBefore he s (A n) (b n) =
      ∫ y in {y | s y ≤ b n}, chargeDensity he (A n) y ∂frameVolume e := by
    rw [chargeBefore, ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
  set v := (2 * Real.pi ^ 2)⁻¹ * ∫ y in s ⁻¹' Ioc c (b n), chargeDensity he (A n) y ∂frameVolume e
    with hv
  have h8 : 2 * Real.pi ^ 2 * v =
      ∫ y in s ⁻¹' Ioc c (b n), chargeDensity he (A n) y ∂frameVolume e := by
    rw [hv, ← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
  rw [h3] at hn4
  rw [h2, ← h8] at h7
  refine ⟨v, le_of_mul_le_mul_left (by linarith) hπ, ?_, h1.imp (fun h1 => ⟨h1.1, ?_, h1.2.trans
    (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩) fun h1 => ?_⟩
  · rw [h5]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have h9 := abs_setIntegral_chargeDensity_le hδ₁0.le h1.2
    rw [← h8, abs_mul, abs_of_pos hπ] at h9
    exact le_of_mul_le_mul_left (h9.trans (min_le_right _ _)) hπ
  · linarith [min_le_left δ (2 * Real.pi ^ 2 * δ)]

/-- **Solutions on growing parts of a half** converge off finitely many points. -/
theorem IsQuietHalf.exists_limit (hH : IsQuietHalf he P τ₁ s τ S x R j) {m : κ → ℝ}
    (hS : S.IsSteep x m) {ν : Type*} {l : Ultrafilter ν} {r b : ν → ℝ}
    {A : ν → Fin 4 → M → ℍ[ℝ]} (hA : IsGrowingSolution he P s l r A) (hb : Tendsto b l atTop)
    (hbr : ∀ᶠ n in l, b n < r n) {k₁ : κ}
    (hk₁ : ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k₁) (b n) ε) :
    ∃ Z B k, IsHalfLimit he P τ₁ s hf x R j m l b A k₁ Z B k := by
  obtain ⟨_, _, -, hQ, -⟩ := hH.exists_hasQuietEnds
  exact hH.exists_isHalfLimit hS hA.isConnection (fun ε hε => hA.exists_isApproximateSolution hQ
    hH.isProductEnd hH.isNeckTimeFunction hH.isTwist hH.isEndTerm.isLocalOver hH.isTimeUnion.right
      hε) hA.exists_energy_le (t₀ := 0) (hA.selfDualCurvature_add.mono fun n hn x _ => hn x) hb hbr
        hk₁

section Conditions

variable {ι κ' Φ : Type*} [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ}

omit [Fintype G] in
/-- **Conditions pass to the limit** if the connections converge on the region of the paths. -/
theorem Insertions.IsAdmissible.value_eq_zero (hC : C.IsAdmissible P)
    (he : IsLocalFrameOn I E₄ ∞ e univ) {ν : Type*} {l : Filter ν} [l.NeBot]
    {A : ν → Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O)
    (hO : IsOpen O) (hq : ∀ g, ‖q g‖ = 1) (hA : ∀ n, IsConnection I q (A n))
    (hB : IsConnection I q B) {y : ν → ι → M} {y' : ι → M} {i : ι}
    (hy : Tendsto (fun n => y n i) l (𝓝 (y' i))) (hy' : y' i ∈ C.region i) (hCO : C.region i ⊆ O)
    (h0 : ∀ n, C.value q (A n) (y n) i = 0) : C.value q B y' i = 0 := by
  refine Prod.ext ?_ ?_
  · refine h.transportSum_eq_zero he hO hq hA hB hy (w := fun _ => C.weight i) (fun k => ?_)
      (fun k hk => ?_) (tendsto_const_nhds.congr fun n => (congrArg Prod.fst (h0 n)).symm)
    · exact (((hC.isTransportWeight i).contMDiff k).continuous.tendsto _).comp hy
    · have h1 : y' i ∈ tsupport (C.weight i k) := subset_tsupport _ hk
      exact ⟨(hC.isTransportWeight i).tsupport_subset k h1, fun s hs =>
        hCO (hC.point_mem i k hy' h1 s hs)⟩
  · exact tendsto_nhds_unique (((hC.contMDiff_place i).continuous.tendsto _).comp hy)
      (tendsto_const_nhds.congr fun n => (congrArg Prod.snd (h0 n)).symm)

variable [Fintype ι]

/-- The solutions on a half at which conditions hold are in general position: the index, which is
twice the charge and the level `m k` of the limit on the end, less `c`, is at least twice the number
of the conditions. -/
structure IsGenericHalf (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (hf : IsLocalFrameOn J E' ∞ f univ) (x : κ → Fin 3 → N → ℍ[ℝ])
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M)
    (C : Insertions e G ι κ' Φ) (m : κ → ℝ) (c : ℝ) : Prop where
  isAdmissible : C.IsAdmissible P
  isCompact (i : ι) : IsCompact {y | y ∈ C.domain i ∧ C.place i y = 0}
  ncard_lt (y : M) : {i | ∃ g : G, g • y ∈ C.region i}.ncard < Nat.card G
  two_mul_card_le {k : κ} {B : Fin 4 → M → ℍ[ℝ]} {K : Finset ι} {y : ι → M} : IsSolution he P B →
    (∃ r : ℝ, ∀ i y, ‖B i y‖ ≤ r) → IsAsymptotic q hf R j B (x k) →
      (∀ i ∈ K, y i ∈ C.domain i ∧ C.value q B y i = 0) →
        2 * (K.card : ℝ) ≤ 2 * charge he B + m k - c

/-- **The number of the conditions** at solutions on growing parts of a half is at most half the
index of the part before a late slice; if it is as large as possible, then nothing is lost. -/
theorem IsQuietHalf.two_mul_card_le (hH : IsQuietHalf he P τ₁ s τ S x R j) {m : κ → ℝ}
    (hS : S.IsSteep x m) {c : ℝ} (hC : IsGenericHalf he P hf x R j C m c) {ν : Type*}
    {l : Ultrafilter ν} {r b : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]}
    (hA : IsGrowingSolution he P s l r A) (hb : Tendsto b l atTop) (hbr : ∀ᶠ n in l, b n < r n)
    {k₁ : κ} (hk₁ : ∀ ε > 0, ∀ᶠ n in l, IsNearSlice q hf (productForm R j (A n)) (x k₁) (b n) ε)
    {y : ν → ι → M} (hy : ∀ n i, y n i ∈ C.domain i) (h0 : ∀ n, C.value q (A n) (y n) = 0) :
    (∀ δ > 0, ∀ᶠ n in l,
      2 * (Fintype.card ι : ℝ) - δ ≤ 2 * chargeBefore he s (A n) (b n) + m k₁ - c) ∧
    ((∀ δ > 0, ∀ᶠ n in l,
      2 * chargeBefore he s (A n) (b n) + m k₁ - c ≤ 2 * (Fintype.card ι : ℝ) + δ) →
      (∀ z, ∀ δ > 0, ∃ V ∈ 𝓝 z, ∀ᶠ n in l,
        ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ) ∧
      (∀ δ > 0, ∃ t : ℝ, ∀ᶠ n in l, ∫⁻ y in {y | t < τ y ∧ s y < b n},
        ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ) ∧
      ∃ (B : Fin 4 → M → ℍ[ℝ]) (y' : ι → M), IsSolution he P B ∧ (∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K) ∧
        IsAsymptotic q hf R j B (x k₁) ∧ ConvergesOn e q l A B univ ∧
        (∀ i, Tendsto (fun n => y n i) l (𝓝 (y' i)) ∧ y' i ∈ C.domain i) ∧ C.value q B y' = 0 ∧
        2 * charge he B + m k₁ - c = 2 * (Fintype.card ι : ℝ)) := by
  classical
  obtain ⟨Z, B, k, hZ, hZG, hB, hBK, hBk, hconv, hE, hlim⟩ := hH.exists_limit hS hA hb hbr hk₁
  have ht := hH.isTwist
  -- the points converge
  have hy1 : ∀ i, ∃ z, (z ∈ C.domain i ∧ C.place i z = 0) ∧ Tendsto (fun n => y n i) l (𝓝 z) :=
    fun i => by
      obtain ⟨z, hz, hz'⟩ := (hC.isCompact i).ultrafilter_le_nhds (l.map fun n => y n i) (by
        refine le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨hy n i, ?_⟩))
        exact congrArg Prod.snd (congrFun (h0 n) i))
      exact ⟨z, hz, hz'⟩
  choose y' hy' hlimy using hy1
  -- the conditions which are not lost
  set K : Finset ι := {i | Disjoint (C.region i) Z} with hK
  have hval : ∀ i ∈ K, C.value q B y' i = 0 := fun i hi => by
    refine hC.isAdmissible.value_eq_zero he hconv hZ.isClosed.isOpen_compl ht.norm_eq_one
      hA.isConnection hB.isConnection (hlimy i) (hC.isAdmissible.domain_subset i (hy' i).1)
      (subset_compl_iff_disjoint_right.2 (Finset.mem_filter.1 hi).2) fun n => congrFun (h0 n) i
  have hgen := hC.two_mul_card_le hB hBK hBk (K := K) fun i hi => ⟨(hy' i).1, hval i hi⟩
  set a : ℝ := (Fintype.card ι : ℝ) with ha
  have hempty : Z = ∅ → K = Finset.univ := fun h => by simp [hK, h]
  have hcard : Z.Nonempty → a + 1 ≤ K.card + Z.ncard := fun h => by
    have h1 := ht.card_lt_ncard hZ h hZG hC.ncard_lt (J := Kᶜ) fun i hi => by
      simpa [hK, not_disjoint_iff, and_comm] using hi
    have h2 := Finset.card_compl_add_card K
    rw [ha]
    exact_mod_cast (by omega : Fintype.card ι + 1 ≤ K.card + Z.ncard)
  have hcard' : a ≤ K.card + Z.ncard := by
    rcases Z.eq_empty_or_nonempty with h | h
    · simp [hempty h, ha]
    · linarith [hcard h]
  refine ⟨fun δ hδ => ?_, fun hup => ?_⟩
  · obtain ⟨c₁, -, hc₁⟩ := hlim (δ / 4) (by positivity)
    filter_upwards [hc₁ c₁ le_rfl] with n ⟨v, hv, _, hv'⟩
    rcases hv' with ⟨rfl, hv1, -⟩ | hv1
    · linarith [(abs_le.1 hv1).1]
    · linarith
  -- nothing is lost
  have key : ∀ δ ∈ Ioc 0 (1 / 8 : ℝ), ∃ c₁ > 0, ∀ c' ≥ c₁, ∀ᶠ n in l, ∃ v : ℝ, Z = ∅ ∧ k = k₁ ∧
      |v| ≤ δ ∧ charge he B + v ≤ chargeBefore he s (A n) (b n) + δ ∧
      2 * chargeBefore he s (A n) (b n) + m k₁ - c ≤ 2 * a + δ ∧
      ∫⁻ y in {y | c' ≤ τ₁ y}, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 *
          (chargeBefore he s (A n) (b n) + δ - (charge he B + v))) ∧
      ∫⁻ y in s ⁻¹' Ioc c' (b n), ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal δ := fun δ hδ => by
    obtain ⟨c₁, hc₁, H⟩ := hlim δ hδ.1
    refine ⟨c₁, hc₁, fun c' hc' => ?_⟩
    filter_upwards [H c' hc', hup δ hδ.1] with n ⟨v, hv, hv1, hv2⟩ hn
    rcases hv2 with ⟨h1, hv2, hv3⟩ | hv2
    · have h2 : Z = ∅ := by
        by_contra h
        have h3 := hcard (nonempty_iff_ne_empty.2 h)
        subst h1
        linarith [(abs_le.1 hv2).1, hδ.2]
      simp only [h2, ncard_empty, Nat.cast_zero, add_zero] at hv hv1
      exact ⟨v, h2, h1, hv2, hv, hn, hv1, hv3⟩
    · linarith [hδ.2]
  obtain ⟨c₁, -, H⟩ := key (1 / 8) ⟨by norm_num, le_rfl⟩
  obtain ⟨n, v, rfl, rfl, -⟩ := (H c₁ le_rfl).exists
  rw [hempty rfl] at hgen hval
  rw [Finset.card_univ] at hgen
  refine ⟨fun z => hE z (notMem_empty z), fun δ hδ => ?_, B, y', hB, hBK, hBk, by simpa using hconv,
    fun i => ⟨hlimy i, (hy' i).1⟩, funext fun i => hval i (Finset.mem_univ i), le_antisymm ?_ hgen⟩
  · set δ' := min (1 / 8) (δ / (10 * Real.pi ^ 2 + 1)) with hδ'
    have h0 : 0 < δ' := lt_min (by norm_num) (by positivity)
    have h1 : (10 * Real.pi ^ 2 + 1) * δ' ≤ δ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    obtain ⟨c₂, hc₂, H⟩ := key δ' ⟨h0, min_le_left _ _⟩
    refine ⟨max 1 c₂, ?_⟩
    filter_upwards [H (max 1 c₂) (le_max_right _ _)] with n ⟨v, _, _, hv, hv1, hv2, hv3, hv4⟩
    refine (lintegral_mono_set (t := {y | max 1 c₂ ≤ τ₁ y} ∪ s ⁻¹' Ioc (max 1 c₂) (b n))
      fun y hy => ?_).trans ((lintegral_union_le _ _ _).trans ((add_le_add hv3 hv4).trans ?_))
    · rcases hH.isTimeUnion.pos_or_pos y ((le_max_left _ _).trans_lt hy.1) with h2 | h2
      · exact .inl (hy.1.le.trans_eq (hH.isTimeUnion.left y h2))
      · exact .inr ⟨hy.1.trans_eq (hH.isTimeUnion.right y h2), hy.2.le⟩
    · have h2 : chargeBefore he s (A n) (b n) + δ' - (charge he B + v) ≤ 5 / 2 * δ' := by
        linarith [(abs_le.1 hv).1]
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) h0.le]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h1)
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Real.pi ^ 2)]
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨c₂, hc₂, H⟩ := key (min (1 / 8) (δ / 5)) ⟨by positivity, min_le_left _ _⟩
    obtain ⟨n, v, -, -, hv, hv1, hv2, -⟩ := (H c₂ le_rfl).exists
    linarith [(abs_le.1 hv).1, min_le_right (1 / 8) (δ / 5)]

end Conditions

end FurtherProofs.PropertyP
