/-
The upper family of a curve of fractional slope on a tube frame.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalExterior

/-!
# The family of a fractional slope

The translates of the cores other than the meridian with a curve of band strands in place of the
longitude are a curve family once the slots are near enough to the longitude, because the bands'
closed middle three quarters miss the parallels near it.  The family does not disconnect the surface, as
the torus without the loop is connected, it crosses the lower circles transversally, and it meets
the cores in the zeros of the translates and, on the meridian, in the middle levels of the
strands.

## Main definitions

* `KnotFloer.SurgeryFormula.fractionalFamily`: the family.
* `KnotFloer.SurgeryFormula.IsFamilyGap`: how near the slots must be.

## Main results

* `KnotFloer.SurgeryFormula.exists_isFamilyGap`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.isCurveFamily`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.isPreconnected_family`, and `isPreconnected_graphs`
  for any small heights.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.crosses_lower_family`, `crosses_family_core`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.family_core_cases`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- Slots spread by less than `η` are within `η` of their turns. -/
theorem slotLevel_near {q : ℕ} (hq : 0 < q) {ε η : ℝ} (hε : 0 < ε) (hεη : ε * q ≤ η) (s₀ : ℝ)
    (j : ℤ) : ∃ k : ℤ, |s₀ + slotLevel q ε j - k * (2 * π) - s₀| < η := by
  obtain ⟨h1, h2⟩ := slotLevel_mem hq hε j
  refine ⟨j / q, ?_⟩
  rw [abs_lt]
  constructor <;> nlinarith [mul_pos hε (show (0 : ℝ) < q by exact_mod_cast hq)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- Parallels near enough to one that misses a closed set miss it. -/
theorem exists_parallel_avoid (T : Knot.Tube K) {Z : Set Y} (hZ : IsClosed Z) {θ₀ : ℝ}
    (h₀ : ∀ a : ℝ, torusPoint T a θ₀ ∉ Z) :
    ∃ η > 0, ∀ a c : ℝ, |c - θ₀| < η → torusPoint T a c ∉ Z := by
  have hopen : IsOpen ((fun p : ℝ × ℝ => torusPoint T p.1 p.2) ⁻¹' Zᶜ) :=
    hZ.isOpen_compl.preimage continuous_torusPoint
  obtain ⟨u, v, -, hv, hu, hsv, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := θ₀)) hopen
    (fun p hp => by
      have h2 : p.2 = θ₀ := mem_singleton_iff.1 hp.2
      simp only [mem_preimage, mem_compl_iff, h2]
      exact h₀ p.1)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv θ₀ (hsv rfl)
  refine ⟨η, hη, fun a c hc => ?_⟩
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 a
  have := huv (show (toIcoMod Real.two_pi_pos 0 a, c) ∈ u ×ˢ v from
    ⟨hu ⟨hmod.1, by linarith [hmod.2]⟩, hball (by rwa [mem_ball, Real.dist_eq])⟩)
  have e : torusPoint T (toIcoMod Real.two_pi_pos 0 a) c = torusPoint T a c :=
    torusPoint_eq_iff.2 ⟨⟨-toIcoDiv Real.two_pi_pos 0 a, by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring⟩, 0, by simp⟩
  simpa only [mem_preimage, mem_compl_iff, e] using this

variable {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

/-- *A family gap*: a parallel gap inside which the parallels also miss the closed middle three
quarters of the bands other than the meridian's. -/
structure IsFamilyGap (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y)
    (F : WindingFrame S (t + 1)) (σ : ℝ × ℝ → ℝ) (η : ℝ) : Prop
    extends IsSlotGap T φ F σ η where
  band : ∀ j, j ≠ F.μ → ∀ (p : ℝ × ℝ) (a c : ℝ), |p.2| ≤ 3 / 4 → |c - F.s₀| < η →
    ι (F.band j p) ≠ torusPoint T a c
  exists_band : ∃ η' P, η ≤ η' ∧ IsParallelGap T φ ι F σ η' P

/-- The translates with the curve `γ` in place of the longitude. -/
def fractionalFamily (F : WindingFrame S (t + 1)) (γ : Circle → S) : Fin (t + 1) → Circle → S :=
  update F.longFamily F.μ γ

omit [RiemannSurface S] in
/-- The member at the meridian. -/
theorem fractionalFamily_self (γ : Circle → S) : fractionalFamily F γ F.μ = γ :=
  update_self ..

omit [RiemannSurface S] in
/-- The other members are the translates. -/
theorem fractionalFamily_exp (γ : Circle → S) {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) :
    fractionalFamily F γ j (Circle.exp s) = F.band j (s, translateHeight s) := by
  rw [fractionalFamily, update_of_ne hj, WindingFrame.longFamily, update_of_ne hj]
  exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s

section Existence

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

/-- **A tube frame has a family gap.** -/
theorem exists_isFamilyGap (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ) :
    ∃ η, IsFamilyGap T φ (level C ∘ Φ) F σ η := by
  have hιc : Continuous (level C ∘ Φ) :=
    (contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨η', P, hgap⟩ := exists_isParallelGap h hφ W
  set Z : Set Y := (level C ∘ Φ) '' ⋃ j ∈ ({F.μ}ᶜ : Set (Fin (t + 1))),
    F.band j '' (Icc 0 (2 * π) ×ˢ Icc (-(3 / 4)) (3 / 4))
  have hZ : IsClosed Z := ((toFinite _).isCompact_biUnion fun j _ =>
    (isCompact_Icc.prod isCompact_Icc).image (F.isBand j).contMDiff.continuous).image hιc |>.isClosed
  have hZmem : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → (level C ∘ Φ) (F.band j p) ∈ Z := by
    intro j hj p hp
    obtain ⟨y, hy, e⟩ := Periodic.exists_mem_Ico₀ (f := fun s => F.band j (s, p.2))
      (fun s => (F.isBand j).periodic s p.2) Real.two_pi_pos p.1
    exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨j, hj, (y, p.2),
      ⟨Ico_subset_Icc_self hy, abs_le.1 hp⟩, e.symm⟩)
  obtain ⟨η, hη, hav⟩ := exists_parallel_avoid T hZ (θ₀ := F.s₀) fun a hm => by
    obtain ⟨x, hx, hxe⟩ := hm
    obtain ⟨j, hj, p, hp, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨u, hu⟩ : torusPoint T a F.s₀ ∈ range fun u => (level C ∘ Φ) (F.long u) := by
      rw [W.level_long]
      exact ⟨a, rfl⟩
    exact F.long_notMem_band j p u hj ((abs_le.2 hp.2).trans_lt (by norm_num))
      (hι (hu.trans hxe.symm))
  have hle : min η η' ≤ η' := min_le_right _ _
  refine ⟨min η η', ⟨⟨lt_min hη hgap.toIsSlotGap.pos,
    fun a c hc => hgap.parallel a c (hc.trans_le hle),
    fun c s θ w i k hc => hgap.transition c s θ w i k (hc.trans_le hle),
    fun i x hx k => hle.trans (hgap.level i x hx k)⟩,
    fun j hj p a c hp hc e => hav a c (hc.trans_le (min_le_left _ _)) (e ▸ hZmem j hj p hp),
    η', P, hle, hgap⟩⟩

end Existence

namespace IsFractionalCurve

variable {ι : S → Y} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ) (hL : IsBandStrands q N ε b L)
  (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) (hgap : IsFamilyGap T φ ι F σ η)
  (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)

include hγ hL W hι

omit [RiemannSurface S] in
/-- A point of the curve lies over the band or on a parallel at a slot. -/
theorem apply_cases (u : Circle) :
    (∃ s θ : ℝ, |θ| ≤ 7 / 8 ∧ γ u = F.band F.μ (s, θ)) ∨
      ∃ (j : ℤ) (a : ℝ), ι (γ u) = torusPoint T a (b + slotLevel q ε j) := by
  have hA := hL.isAngleStrands W hι
  have hS := hA.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  by_cases hout : ∀ n : ℤ, δ₀ * (7 / 8) ≤ |(q : ℝ) * y - a₀ - n * (2 * π)|
  · obtain ⟨j, hj⟩ := hA.stackedLevel_outside W.pos hout
    refine Or.inr ⟨j, (q : ℝ) * y, ?_⟩
    rw [hγ.apply_eq, hS.torusLoop_exp, hj, angleStrands,
      heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
      hL.left j (-1) (by norm_num)]
    congr 1
    ring
  · push Not at hout
    obtain ⟨n, hn⟩ := hout
    set θ := -((q : ℝ) * y - a₀ - n * (2 * π)) / δ₀ with hθd
    have hθ : |θ| ≤ 7 / 8 := by
      rw [hθd, abs_div, abs_neg, abs_of_pos W.pos, div_le_iff₀ W.pos]
      linarith
    have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
    have hxθ : (q : ℝ) * y = a₀ + n * (2 * π) - δ₀ * θ := by
      rw [hθd, mul_div_cancel₀ _ W.pos.ne']
      ring
    have hc : Continuous fun z => σ (z, θ) := W.contDiff_angle.continuous.comp (by fun_prop)
    obtain ⟨z, hz⟩ : ∃ z, σ (z, θ) = angleStrands σ L (N * n) θ := by
      set w := angleStrands σ L (N * n) θ
      obtain ⟨k, hk⟩ := exists_int_gt (|w - σ (0, θ)| / (2 * π))
      have hk' := (div_lt_iff₀ Real.two_pi_pos).1 hk
      have hk0 : (0 : ℝ) ≤ k := (div_nonneg (abs_nonneg _) Real.two_pi_pos.le).trans hk.le
      have e1 := angle_add_int_mul W 0 θ k
      have e2 := angle_add_int_mul W 0 θ (-k)
      rw [zero_add] at e1 e2
      push_cast at e2
      obtain ⟨h1, h2⟩ := abs_lt.1 hk'
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc
        (show -(k : ℝ) * (2 * π) ≤ k * (2 * π) by nlinarith [Real.two_pi_pos]) hc.continuousOn
        (show w ∈ Icc _ _ from ⟨by rw [e2]; linarith, by rw [e1]; linarith⟩)
      exact ⟨z, hz⟩
    refine Or.inl ⟨z, θ, hθ, hι ?_⟩
    rw [hγ.apply_eq, hS.torusLoop_exp, W.level_band _ hθ1, hxθ,
      IsAngleStrands.stackedLevel_band W.pos W.le_one n hθ1.le]
    exact torusPoint_eq_iff.2 ⟨⟨n, by ring⟩, 0, by simp [hz]⟩

include hgap hb

omit [RiemannSurface S] in
/-- The curve misses the middle three quarters of the other bands. -/
theorem band_ne {j : Fin (t + 1)} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 3 / 4) (u : Circle) :
    F.band j p ≠ γ u := by
  intro e
  rcases hγ.apply_cases hL W hι u with ⟨s, θ, hθ, hu⟩ | ⟨i, a, hu⟩
  · exact hj (F.band_disjoint j F.μ p (s, θ) (hp.trans_lt (by norm_num))
      (hθ.trans_lt (by norm_num)) (e.trans hu))
  · obtain ⟨k, hk⟩ := hb i
    refine hgap.band j hj p a _ hp hk ((congrArg ι e).trans (hu.trans ?_))
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩

omit hL W hι hgap hb in
/-- The family is smoothly embedded. -/
theorem isSmoothEmbedding_family (j : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fractionalFamily F γ j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fractionalFamily_self]
    exact hγ.isSmoothEmbedding
  · rw [fractionalFamily, update_of_ne hj, WindingFrame.longFamily, update_of_ne hj]
    exact (F.isBand j).isSmoothEmbedding_graph translateHeight_spec.1 translateHeight_spec.2.1
      fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num)

/-- **The family is a curve family.** -/
theorem isCurveFamily : CurveFamily.IsCurveFamily (fractionalFamily F γ) := by
  have hsm := fun s => (translateHeight_spec.2.2 s).trans (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have hmix : ∀ j, j ≠ F.μ →
      Disjoint (range (fractionalFamily F γ j)) (range (fractionalFamily F γ F.μ)) := by
    intro j hj
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp γ hj, fractionalFamily_self] at hv
    exact hγ.band_ne hL W hι hgap hb hj (hsm s) v hv.symm
  refine TorusChart.isCurveFamily hγ.isSmoothEmbedding_family fun i j hij => ?_
  rcases eq_or_ne i F.μ with rfl | hi
  · exact (hmix j (Ne.symm hij)).symm
  rcases eq_or_ne j F.μ with rfl | hj
  · exact hmix i hij
  refine disjoint_left.2 fun x hx hy => ?_
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [fractionalFamily_exp γ hi, fractionalFamily_exp γ hj] at hv
  exact hij (F.band_disjoint j i _ _ ((hsm r).trans_lt (by norm_num))
    ((hsm s).trans_lt (by norm_num)) hv).symm

/-- **The lower circles are transverse to the family** when the strands are steep at their
crossings. -/
theorem crosses_lower_family
    (hd : ∀ j θ i, |θ| < 3 / 4 → L j θ ∈ F.level F.μ i → deriv (L j) θ ≠ 0) :
    CurveFamily.Crosses F.lower (fractionalFamily F γ) := by
  intro i j v u he
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fractionalFamily_self] at he ⊢
    obtain ⟨η', P, hle, hP⟩ := hgap.exists_band
    exact hγ.crosses_lower hL W hι hP
      (fun j => (hb j).imp fun k hk => hk.trans_le hle) hd he
  · rw [fractionalFamily, update_of_ne hj, WindingFrame.longFamily, update_of_ne hj] at he ⊢
    exact F.im_lower_graph_ne_zero j translateHeight_spec.1 translateHeight_spec.2.1
      (fun r => (translateHeight_spec.2.2 r).trans_lt (by norm_num)) he

omit [RiemannSurface S] in
/-- **The common points with the cores**: the zeros of the translates and the middle levels of
the strands. -/
theorem family_core_cases {i j : Fin (t + 1)} {u v : Circle}
    (he : fractionalFamily F γ i u = F.core j v) :
    i = j ∧ ∃ s r : ℝ, v = Circle.exp r ∧
      ((i ≠ F.μ ∧ u = Circle.exp s ∧ translateHeight s = 0 ∧ ∃ k : ℤ, s - r = k * (2 * π)) ∨
        i = F.μ ∧ γ u = F.band F.μ (r, 0) ∧ ∃ l : ℤ, r = L l 0) := by
  obtain ⟨r, hr, hc⟩ := F.exists_core_eq j v
  rw [hc] at he
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [fractionalFamily_self] at he
    obtain rfl : j = F.μ := by
      by_contra hj
      exact hγ.band_ne hL W hι hgap hb hj (p := (r, 0)) (by norm_num) u he.symm
    exact ⟨rfl, 0, r, hr, Or.inr ⟨rfl, he,
      (hγ.band_mem_middle_iff hL W hι (s := r) (θ := 0) (by norm_num)).1 ⟨u, he⟩⟩⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp γ hi] at he
    obtain rfl := F.band_disjoint i j _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) (by simp) he
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (_, translateHeight s) (r, 0)
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) (by simp) he
    exact ⟨rfl, s, r, hr, Or.inl ⟨hi, rfl, h2, k, hk⟩⟩

/-- The family is transverse to the cores. -/
theorem crosses_family_core : CurveFamily.Crosses (fractionalFamily F γ) F.core := by
  intro i j u v he
  obtain ⟨rfl, s, r, rfl, h⟩ := hγ.family_core_cases hL W hι hgap hb he
  have hcore : velocity (F.core i) (Circle.exp r) = bandDeriv (F.band i) (r, 0) (1, 0) := by
    have := F.velocity_graph i (h := 0) contDiff_const (fun _ => rfl)
      (fun _ => abs_zero.trans_lt one_pos) r
    simpa [WindingFrame.core] using this
  rcases h with ⟨hi, rfl, hs, k, hk⟩ | ⟨rfl, hu, -⟩
  · have hsin : Real.sin s = 0 := by
      rw [translateHeight, div_eq_zero_iff] at hs
      exact hs.resolve_right (by norm_num)
    have hd : deriv translateHeight s ≠ 0 := by
      rw [show deriv translateHeight s = Real.cos s / 4 from
        ((Real.hasDerivAt_sin s).div_const 4).deriv]
      refine div_ne_zero (fun hc => ?_) (by norm_num)
      have := Real.sin_sq_add_cos_sq s
      rw [hsin, hc] at this
      norm_num at this
    have hv : velocity (fractionalFamily F γ i) (Circle.exp s) =
        bandDeriv (F.band i) (r, 0) (1, deriv translateHeight s) := by
      rw [fractionalFamily, update_of_ne hi, WindingFrame.longFamily, update_of_ne hi,
        F.velocity_graph i translateHeight_spec.1 translateHeight_spec.2.1
          (fun q => (translateHeight_spec.2.2 q).trans_lt (by norm_num)), hs,
        show s = r + k * (2 * π) by linarith]
      exact congrArg (fun D : ℝ × ℝ →L[ℝ] ℂ => D _) ((F.isBand i).bandDeriv_periodic_int k r 0)
    rw [hv, hcore]
    exact (F.isBand i).im_conj_mul_ne_zero (by simp) (by simpa using hd)
  · obtain ⟨n, rfl, k, hk⟩ := hγ.exists_window_of_eq hL W hι (s := r) (θ := 0) (by norm_num) hu
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
    rw [fractionalFamily_self, hγ.velocity_exp_band hL W hι n (by norm_num), hcore, hk,
      (F.isBand F.μ).bandDeriv_periodic_int k (L (N * n) 0) 0]
    exact (F.isBand _).im_conj_mul_ne_zero (by simp) (by simp [hq, W.pos.ne'])

end IsFractionalCurve

section Preconnected

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

omit [RiemannSurface S] in
/-- **Graphs of height at most a quarter over the cores with the curve in place of the meridian do
not disconnect the surface.** -/
theorem IsFractionalCurve.isPreconnected_graphs (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (hL : IsBandStrands q N ε b L) (hγ : IsFractionalCurve T (level C ∘ Φ) a₀ δ₀ σ q N L γ)
    (hgap : IsFamilyGap T φ (level C ∘ Φ) F σ η)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    (hfeet : Disjoint ((level C ∘ Φ) '' range γ) (⋃ i, φ i '' closedFeet)) {g : ℝ → ℝ}
    (hper : Periodic g (2 * π)) (hg : ∀ s, |g s| ≤ 1 / 4) :
    IsPreconnected (circleSet (update (fun j => graphCircle (F.band j) g) F.μ γ))ᶜ := by
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hιe : Topology.IsEmbedding (level C ∘ Φ) := (((contMDiff_level
    h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding hι).isEmbedding
  have hS := (hL.isAngleStrands W hι).isSlopeLevel (a₀ := a₀) W.pos W.le_one
  set Γ : Set Y := (level C ∘ Φ) '' range γ
  have hΓ : Γ = range (torusLoop T q (stackedLevel N a₀ δ₀ (angleStrands σ L))) := by
    show (level C ∘ Φ) '' range γ = _
    rw [← range_comp]
    exact congrArg range (funext hγ.apply_eq)
  set e : Fin t → Fin (t + 1) := Fin.castSucc with hed
  have he : ∀ i, e i ≠ F.μ := fun i => W.index_eq ▸ Fin.castSucc_ne_last i
  set fam := update (fun j => graphCircle (F.band j) g) F.μ γ with hfam
  have hexp : ∀ j, j ≠ F.μ → ∀ s, fam j (Circle.exp s) = F.band j (s, g s) := fun j hj s => by
    rw [hfam, update_of_ne hj]
    exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph hper) s
  have hset : circleSet fam = (⋃ i, range fun s => F.band (e i) (s, g s)) ∪ range γ := by
    refine Subset.antisymm (iUnion_subset fun j => ?_) (union_subset (iUnion_subset fun i => ?_) ?_)
    · rcases eq_or_ne j F.μ with rfl | hj
      · rw [hfam, update_self]
        exact subset_union_right
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (W.index_eq ▸ hj)
        rintro _ ⟨u, rfl⟩
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        exact Or.inl (mem_iUnion.2 ⟨i, s, (hexp _ hj s).symm⟩)
    · rintro _ ⟨s, rfl⟩
      exact mem_iUnion.2 ⟨e i, Circle.exp s, hexp _ (he i) s⟩
    · exact (subset_iUnion (fun j => range (fam j)) F.μ).trans' (by
        rw [hfam, update_self])
  have hΓT : Γ ⊆ T.boundaryTorus 0 := by
    rw [hΓ]
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    rw [hS.torusLoop_exp]
    exact torusPoint_mem_boundaryTorus _ _
  have hcores : IsPreconnected ((⋃ i, range fun s => F.band (e i) (s, 0)) ∪ range γ)ᶜ := by
    refine hιe.isInducing.isPreconnected_image.1 ?_
    rw [image_compl_eq_range_sdiff_image hι, image_union, image_iUnion,
      show range (level C ∘ Φ) = range (level C) from Φ.surjective.range_comp _, h.range_level]
    have hcore : ∀ i, (level C ∘ Φ) '' (range fun s => F.band (e i) (s, 0)) =
        range fun u => φ i (sidePoint 0 u) := fun i => by
      rw [show (range fun s => F.band (e i) (s, 0)) = range (graphCircle (F.band (e i)) 0) from
        (range_graphCircle ((F.isBand (e i)).periodic_graph (h := 0) fun _ => rfl)).symm,
        W.level_core]
      simp [hed, upperCircle]
    simp only [hcore]
    exact (isConnected_surface_diff hφ (by
        rw [hΓ]
        exact (isCompact_range hS.continuous_torusLoop).isClosed) hΓT hfeet
      (hΓ ▸ hS.isConnected_boundaryTorus_diff) (c := fun _ => 0) fun _ => by simp).isPreconnected
  set H : Fin t → ℝ × ℝ → S := fun i p => F.band (e i) (p.1, 1 / 2 * p.2) with hH
  have hHb : ∀ i, IsBand (H i) := fun i =>
    isBand_scale (F.isBand (e i)) (by norm_num) (by norm_num)
  have hHd : ∀ i k (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → H i p = H k r → i = k :=
    fun i k p r hp hr he' => Fin.castSucc_injective _ (F.band_disjoint (e i) (e k) _ _
      (abs_mul_lt (by norm_num) (by norm_num) hp) (abs_mul_lt (by norm_num) (by norm_num) hr) he')
  have hHγ : ∀ i (p : ℝ × ℝ), |p.2| < 1 → H i p ∉ range γ := by
    rintro i p hp ⟨u, hu⟩
    refine hγ.band_ne hL W hι hgap hb (he i) (p := (p.1, 1 / 2 * p.2)) ?_ u hu.symm
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith
  rw [hset]
  have hgraph : ∀ i, (range fun s => F.band (e i) (s, g s)) =
      range fun s => H i (s, 2 * g s) := fun i =>
    congrArg range (funext fun s => by simp [hH])
  simp only [hgraph]
  refine isPreconnected_diff_graphs hHb hHd hHγ (a := 3 / 4) (by norm_num)
    (fun _ s => by rw [hper s]) (fun _ s => ?_)
    (isPreconnected_diff_strips hHb hHd hHγ (by norm_num) (by norm_num) ?_)
  · rw [abs_mul, abs_two]
    linarith [hg s]
  · simpa [hH] using hcores

omit [RiemannSurface S] in
/-- **The family does not disconnect the surface.** -/
theorem IsFractionalCurve.isPreconnected_family (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (hL : IsBandStrands q N ε b L) (hγ : IsFractionalCurve T (level C ∘ Φ) a₀ δ₀ σ q N L γ)
    (hgap : IsFamilyGap T φ (level C ∘ Φ) F σ η)
    (hb : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    (hfeet : Disjoint ((level C ∘ Φ) '' range γ) (⋃ i, φ i '' closedFeet)) :
    IsPreconnected (circleSet (fractionalFamily F γ))ᶜ := by
  rw [fractionalFamily, WindingFrame.longFamily, update_idem]
  exact hγ.isPreconnected_graphs h hφ W hL hgap hb hfeet translateHeight_spec.2.1
    translateHeight_spec.2.2

end Preconnected

end KnotFloer.SurgeryFormula

end
