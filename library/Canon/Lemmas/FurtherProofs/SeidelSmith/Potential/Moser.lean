/-
Moser's theorem for Kähler potentials on a family of complex submanifolds.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Lines
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FibreField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.OneForm
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Family

/-!
# Moser's theorem for potentials

A function with positive Levi form on a complex submanifold is a potential of a symplectic form with
a primitive.  Potentials on the members of a family that are flat far out, up to a constant factor,
give forms that differ from the flat ones by diffeomorphisms of the members and differentials.

## Main results

* `SeidelSmith.exists_moser`
-/

open EmbeddedKahler Function Set Topology SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E P : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The primitives of the Kähler forms of a smooth family of potentials are smooth one-forms. -/
theorem exists_potentialForm {Φ : P → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ)) :
    ∃ η : P × E → E →L[ℝ] ℝ, ContDiff ℝ ∞ η ∧ (∀ p y v, η (p, y) v = potentialForm (Φ p) y v) ∧
      ∀ p y v, fderiv ℝ η (p, y) (0, v) (Complex.I • v) -
        fderiv ℝ η (p, y) (0, Complex.I • v) v = levi (Φ p) y v := by
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  let T : E →L[ℝ] P × E := (ContinuousLinearMap.inr ℝ P E).comp J
  have hT : ∀ v, T v = (0, Complex.I • v) := fun v => rfl
  have hd : ContDiff ℝ ∞ (fderiv ℝ (uncurry Φ)) := hΦ.fderiv_right (by simp)
  have hη : ContDiff ℝ ∞ fun q => -(fderiv ℝ (uncurry Φ) q).comp T :=
    (hd.clm_comp contDiff_const).neg
  have h1 : ∀ p y v, fderiv ℝ (Φ p) y v = fderiv ℝ (uncurry Φ) (p, y) (0, v) := fun p y v =>
    fderiv_section (F := uncurry Φ) (hΦ.differentiable (by simp) _) v
  refine ⟨_, hη, fun p y v => by simp [potentialForm, h1, hT], fun p y v => ?_⟩
  have h2 : ∀ v w, fderiv ℝ (fun q => -(fderiv ℝ (uncurry Φ) q).comp T) (p, y) (0, v) w =
      -fderiv ℝ (fderiv ℝ (Φ p)) y v (Complex.I • w) := fun v w => by
    have h3 : ContDiff ℝ ∞ (Φ p) := hΦ.comp (contDiff_prodMk_right p)
    have h4 := (((ContinuousLinearMap.compL ℝ E E ℝ).flip J).hasFDerivAt.comp y
      ((h3.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt).neg
    rw [← fderiv_section (hη.differentiable (by simp) _)]
    have h5 : (fun z => -(fderiv ℝ (uncurry Φ) (p, z)).comp T) =
        -((ContinuousLinearMap.compL ℝ E E ℝ).flip J ∘ fderiv ℝ (Φ p)) := by
      ext z x
      simp [h1, T]
    rw [h5, h4.fderiv]
    rfl
  rw [h2, h2, smul_smul, Complex.I_mul_I, levi]
  simp

/-- The one-form of the flat potential. -/
theorem potentialForm_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (N : ℝ)
    (y w : E) : potentialForm (fun z => N * ‖z‖ ^ 2 / 4) y w = N * liouvilleForm y w := by
  let := InnerProductSpace.complexToReal (G := E)
  have h1 : HasFDerivAt (fun z : E => N * ‖z‖ ^ 2 / 4) ((4 : ℝ)⁻¹ • N • 2 • innerSL ℝ y) y := by
    simpa only [div_eq_inv_mul] using
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul N).const_mul (4 : ℝ)⁻¹
  rw [potentialForm, h1.fderiv, liouvilleForm, symplecticForm]
  simp [real_inner_eq_re_inner ℂ, inner_smul_right]
  ring

variable [FiniteDimensional ℂ E] {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- A potential that is flat on a member has there the flat form. -/
theorem potentialForm_of_flat {G : B × E → W} {O : Set B} (h : IsTameFamily G O) {b : B}
    (hb : b ∈ O) {Φ : E → ℝ} {y : E} (hΦ : DifferentiableAt ℝ Φ y) {N : ℝ}
    (hy : y ∈ level G b) (hf : ∀ᶠ z in 𝓝[level G b] y, Φ z = N * ‖z‖ ^ 2 / 4) {w : E}
    (hw : slope G (b, y) w = 0) : potentialForm Φ y w = N * liouvilleForm y w := by
  let := InnerProductSpace.complexToReal (G := E)
  have h1 : HasFDerivAt (fun z : E => N * ‖z‖ ^ 2 / 4) ((4 : ℝ)⁻¹ • N • 2 • innerSL ℝ y) y := by
    simpa only [div_eq_inv_mul] using
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul N).const_mul (4 : ℝ)⁻¹
  rw [potentialForm, (h.isRegularFibre hb).fderiv_apply_congr hΦ h1.differentiableAt hf hy
    (v := Complex.I • w) (by
      have h2 := map_smul (slope G (b, y)) Complex.I w
      rwa [hw, smul_zero] at h2), h1.fderiv, liouvilleForm, symplecticForm]
  simp [real_inner_eq_re_inner ℂ, inner_smul_right]
  ring

variable [FiniteDimensional ℝ P]

/-- **Moser's field.**  The difference of the flat form and the form of a potential is, on the
members, the product with a smooth field of compact support for the forms between them. -/
theorem exists_moserField {G : B × E → W} {O : Set B} (h : IsTameFamily G O) {b : P → B}
    (hb : ContDiff ℝ ∞ b) {S : Set P} (hS : IsCompact S) (hbS : MapsTo b S O) {N : ℝ}
    {Φ : P → E → ℝ} (hΦ : IsPotentialFamily G b S N Φ) {η : P × E → E →L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) (hηΦ : ∀ p y v, η (p, y) v = potentialForm (Φ p) y v)
    (hηl : ∀ p y v, fderiv ℝ η (p, y) (0, v) (Complex.I • v) -
        fderiv ℝ η (p, y) (0, Complex.I • v) v = levi (Φ p) y v) :
    ∃ (X : P × ℝ × E → E) (C : Set E), ContDiff ℝ ∞ X ∧ IsCompact C ∧
      (∀ p t, ∀ y ∉ C, X (p, t, y) = 0) ∧ (∀ p t y, slope G (b p, y) (X (p, t, y)) = 0) ∧
      ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b p),
        (∀ w, slope G (b p, y) w = 0 →
          (1 - t) * N * (⟪X (p, t, y), w⟫_ℂ).im + t * (fderiv ℝ η (p, y) (0, X (p, t, y)) w -
            fderiv ℝ η (p, y) (0, w) (X (p, t, y))) = N * liouvilleForm y w - η (p, y) w) ∧
        ((∀ w, slope G (b p, y) w = 0 → η (p, y) w = N * liouvilleForm y w) → X (p, t, y) = 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hp : ContDiff ℝ ∞ fun q : P × ℝ × E => (q.1, q.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ fun q : P × ℝ × E => slope G (b q.1, q.2.2) :=
    (contDiff_slope h.contDiff h.differentiable).comp
      ((hb.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  have ht : ContDiff ℝ ∞ fun q : P × ℝ × E => q.2.1 := contDiff_fst.comp contDiff_snd
  -- the two-forms and the one-forms
  obtain ⟨Ω, hΩ, hΩv⟩ : ∃ Ω : P × ℝ × E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ Ω ∧ ∀ p t y v w,
      Ω (p, t, y) v w = (1 - t) * N * (⟪v, w⟫_ℂ).im +
        t * (fderiv ℝ η (p, y) (0, v) w - fderiv ℝ η (p, y) (0, w) v) := by
    let D : P × ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun q =>
      (fderiv ℝ η (q.1, q.2.2)).comp (ContinuousLinearMap.inr ℝ P E)
    have hD : ContDiff ℝ ∞ D :=
      ((hη.fderiv_right (m := ∞) (by simp)).comp hp).clm_comp contDiff_const
    refine ⟨fun q => ((1 - q.2.1) * N) • imInner E + q.2.1 • (D q - (D q).flip), ?_,
      fun p t y v w => rfl⟩
    refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
    have h1 : ∀ v w, ContDiff ℝ ∞ fun q => D q v w := fun v w =>
      (hD.clm_apply contDiff_const).clm_apply contDiff_const
    exact (((contDiff_const.sub ht).mul contDiff_const).mul contDiff_const).add
      (ht.mul ((h1 v w).sub (h1 w v)))
  obtain ⟨ℓ, hℓ, hℓw⟩ : ∃ ℓ : P × ℝ × E → E →L[ℝ] ℝ, ContDiff ℝ ∞ ℓ ∧ ∀ p t y w,
      ℓ (p, t, y) w = N * liouvilleForm y w - η (p, y) w := by
    refine ⟨fun q => (N / 2) • imInner E q.2.2 - η (q.1, q.2.2), ?_, fun p t y w => ?_⟩
    · exact (((imInner E).contDiff.comp (contDiff_snd.comp contDiff_snd)).const_smul (N / 2)).sub
        (hη.comp hp)
    · simp [liouvilleForm, symplecticForm]
      ring
  have hpos : ∀ q ∈ {q : P × ℝ × E | q.1 ∈ S ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ level G (b q.1)},
      ∀ v, slope G (b q.1, q.2.2) v = 0 → v ≠ 0 → 0 < Ω q v (Complex.I • v) := by
    rintro ⟨p, t, y⟩ ⟨hpS, ht, hy⟩ v hv hv0
    have h1 : 0 < N * ‖v‖ ^ 2 := mul_pos hΦ.pos (by positivity)
    have h2 : (⟪v, Complex.I • v⟫_ℂ).im = ‖v‖ ^ 2 := by
      simp [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hΩv, h2, hηl, mul_assoc]
    exact convex_Ioi (𝕜 := ℝ) (0 : ℝ) h1 (hΦ.levi_pos p hpS y hy v hv hv0) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel _ _)
  obtain ⟨U, X, hU, hKU, hX, hXA⟩ := exists_fibreField hA hΩ hℓ
    (fun q hq => h.surjective _ (hbS hq.1) _ hq.2.2) hpos
  -- the field vanishes where the potential is flat
  have hX0 : ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b p),
      (∀ w, slope G (b p, y) w = 0 → η (p, y) w = N * liouvilleForm y w) → X (p, t, y) = 0 :=
    fun p hpS t ht y hy hf => by
      have hq := hXA (p, t, y) (hKU ⟨hpS, ht, hy⟩)
      have h1 : slope G (b p, y) (Complex.I • X (p, t, y)) = 0 := by
        rw [map_smul, hq.1, smul_zero]
      by_contra h0
      have h2 := hpos (p, t, y) ⟨hpS, ht, hy⟩ _ hq.1 h0
      rw [hq.2 _ h1, hℓw, hf _ h1, sub_self] at h2
      exact h2.false
  -- it is cut off outside a compact set
  obtain ⟨R, hR⟩ := hΦ.flat
  have hK : IsCompact ((S ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) R) ∩
      {q : P × ℝ × E | G (b q.1, q.2.2) = 0}) := by
    have := FiniteDimensional.proper ℝ E
    refine (hS.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).inter_right ?_
    exact isClosed_eq (h.contDiff.continuous.comp ((hb.continuous.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))) continuous_const
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ := exists_cutoff hU hK fun q hq =>
    hKU ⟨hq.1.1, hq.1.2.1, hq.2⟩
  refine ⟨fun q => χ q • X q, (fun q => q.2.2) '' tsupport χ,
    contDiff_smul_of_tsupport_subset hU hχ hχU hX,
    hχc.isCompact.image (continuous_snd.comp continuous_snd), fun p t y hy => ?_, fun p t y => ?_,
    fun p hpS t ht y hy => ⟨fun w hw => ?_, fun hf => ?_⟩⟩
  · change χ (p, t, y) • X (p, t, y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨(p, t, y), h1, rfl⟩, zero_smul]
  · change slope G (b p, y) (χ (p, t, y) • X (p, t, y)) = 0
    by_cases hq : (p, t, y) ∈ U
    · rw [← Complex.coe_smul, map_smul, (hXA _ hq).1, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h1 => hq (hχU h1), zero_smul, map_zero]
  · have hq := hXA (p, t, y) (hKU ⟨hpS, ht, hy⟩)
    rcases le_or_gt ‖y‖ R with hyR | hyR
    · have h1 := hq.2 w hw
      rw [hΩv, hℓw] at h1
      simp only [hχ1.self_of_nhdsSet (p, t, y) ⟨⟨hpS, ht, by simpa using hyR⟩, hy⟩, one_smul]
      exact h1
    · -- far out the potential is flat
      have h1 : ∀ w, slope G (b p, y) w = 0 → η (p, y) w = N * liouvilleForm y w := fun w hw => by
        rw [hηΦ]
        refine potentialForm_of_flat h (hbS hpS)
          ((hΦ.contDiff.comp (contDiff_prodMk_right p)).differentiable (by simp) y) hy ?_ hw
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hyR)] with z hz hzR
        exact hR p hpS z hz (le_of_lt hzR)
      simp only [hX0 p hpS t ht y hy h1, h1 w hw, smul_zero, inner_zero_left, Complex.zero_im,
        mul_zero, Prod.mk_zero_zero, map_zero, zero_apply, sub_self, add_zero]
  · change χ (p, t, y) • X (p, t, y) = 0
    rw [hX0 p hpS t ht y hy hf, smul_zero]

/-- **Moser's theorem for potentials.**  Potentials that are flat far out come with diffeomorphisms
of the members that depend smoothly on the parameter, have compact support and carry the flat form
to that of the potential, up to differentials.  On a member where the potential is flat nothing
moves. -/
theorem exists_moser {G : B × E → W} {O : Set B} (h : IsTameFamily G O) {b : P → B}
    (hb : ContDiff ℝ ∞ b) {S : Set P} (hS : IsCompact S) (hbS : MapsTo b S O) {N : ℝ}
    {Φ : P → E → ℝ} (hΦ : IsPotentialFamily G b S N Φ) :
    ∃ (g g' : P → E → E) (κ : P → E → ℝ) (R : ℝ), ContDiff ℝ ∞ (uncurry g) ∧
      ContDiff ℝ ∞ (uncurry g') ∧ ContDiff ℝ ∞ (uncurry κ) ∧
      (∀ p y, g' p (g p y) = y ∧ g p (g' p y) = y) ∧ (∀ p y, R ≤ ‖y‖ → g p y = y) ∧
      (∀ p ∈ S, ∀ y ∈ level G (b p), g p y ∈ level G (b p) ∧ g' p y ∈ level G (b p)) ∧
      (∀ p ∈ S, ∀ y ∈ level G (b p), ∀ v, slope G (b p, y) v = 0 →
        potentialForm (Φ p) (g p y) (fderiv ℝ (g p) y v) =
          N * liouvilleForm y v + fderiv ℝ (κ p) y v) ∧
      ∀ p ∈ S, (∀ y ∈ level G (b p), Φ p y = N * ‖y‖ ^ 2 / 4) →
        ∀ y ∈ level G (b p), g p y = y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨η, hη, hηΦ, hηl⟩ := exists_potentialForm hΦ.contDiff
  obtain ⟨X, C, hX, hC, h0, hXA, hXe⟩ := exists_moserField h hb hS hbS hΦ hη hηΦ hηl
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘt⟩ := exists_familyEvolution hX hC h0
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  -- points where the field vanishes do not move
  have hfix : ∀ p y, (∀ t ∈ Icc (0 : ℝ) 1, X (p, t, y) = 0) → Θ p 0 1 y = y := fun p y hy =>
    eqOn_of_isSolution isOpen_univ (X := fun q => X (p, q)) (f := fun s => Θ p 0 s y)
      (g := fun _ => y) (hX.comp (contDiff_prodMk_right p)).contDiffOn
      (fun s _ => ⟨mem_univ _, (hΘd p 0 s y).hasDerivWithinAt⟩)
      (fun s hs => ⟨mem_univ _, by
        rw [hy s hs]
        exact hasDerivWithinAt_const s _ y⟩) (hΘ0 p 0 y) (right_mem_Icc.2 zero_le_one)
  -- the members are kept
  have hlev : ∀ p s t y, G (b p, Θ p s t y) = G (b p, y) := fun p s t y => by
    have h1 : ∀ r, HasDerivAt (fun r => G (b p, Θ p s r y)) 0 r := fun r =>
      ((h.differentiable (b p) _).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt r
        (hΘd p s r y)).congr_deriv (hXA p r _)
    have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv)
      t s
    rwa [hΘ0] at h2
  have hgs : ∀ s t, ContDiff ℝ ∞ (uncurry fun p => Θ p s t) := fun s t => hΘ.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))
  -- the form along the moving points
  let u : (P × E) × ℝ → E := fun z => Θ z.1.1 0 z.2 z.1.2
  have hu : ContDiff ℝ ∞ u := hΘ.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_const.prodMk (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))))
  let H : (P × E) × ℝ → E →L[ℝ] ℝ := fun z =>
    ((1 - z.2) * (N / 2)) • imInner E (u z) + z.2 • η (z.1.1, u z)
  have hH : ContDiff ℝ ∞ H := (((contDiff_const.sub contDiff_snd).mul contDiff_const).smul
    ((imInner E).contDiff.comp hu)).add
      (contDiff_snd.smul (hη.comp ((contDiff_fst.comp contDiff_fst).prodMk hu)))
  have hI : ContDiff ℝ ∞ fun q : P × E => ∫ t in (0 : ℝ)..1, H (q, t) (fderiv ℝ u (q, t) (0, 1)) :=
    contDiff_iff_contDiffAt.2 fun q => FurtherTheory.Faithful.contDiffAt_integral
      (f := fun z => H z (fderiv ℝ u z (0, 1))) fun t _ => (hH.clm_apply
        ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).contDiffAt
  refine ⟨fun p => Θ p 0 1, fun p => Θ p 1 0,
    fun p y => ∫ t in (0 : ℝ)..1, H ((p, y), t) (fderiv ℝ u ((p, y), t) (0, 1)), R + 1, hgs 0 1,
    hgs 1 0, hI,
    fun p y => ⟨(hΘt p 0 1 0 y).trans (hΘ0 p 0 y), (hΘt p 1 0 1 y).trans (hΘ0 p 1 y)⟩,
    fun p y hy => hfix p y fun t _ => h0 p t y fun hyC => ?_,
    fun p _ y hy => ⟨(hlev p 0 1 y).trans hy, (hlev p 1 0 y).trans hy⟩, fun p hp y hy v hv => ?_,
    fun p hp hc y hy => hfix p y fun t ht => (hXe p hp t ht y hy).2 fun w hw => ?_⟩
  · have h1 := hR hyC
    rw [mem_closedBall_zero_iff] at h1
    linarith
  · have hud := hu.differentiable (by simp)
    have hgd : ∀ t, Differentiable ℝ (Θ p 0 t) := fun t =>
      ((hgs 0 t).comp (contDiff_prodMk_right p)).differentiable (by simp)
    have huv : ∀ t, fderiv ℝ u ((p, y), t) ((0, v), 0) = fderiv ℝ (Θ p 0 t) y v := fun t => by
      rw [FurtherTheory.Faithful.fderiv_left (hud _)]
      exact (fderiv_section (F := fun q => u (q, t))
        (DifferentiableAt.comp (g := u) (p, y) (hud _) (by fun_prop)) v).symm
    have h1 := oneForm_sub_eq_fderiv_integral (p := (p, y)) (w := (0, v))
      (fun _ _ => hH.contDiffAt) (fun _ _ => hu.contDiffAt) fun t ht => by
      have hpath : HasDerivAt (fun r : ℝ => ((p, y), r)) ((0 : P × E), (1 : ℝ)) t :=
        (hasDerivAt_const t (p, y)).prodMk (hasDerivAt_id t)
      have hut : fderiv ℝ u ((p, y), t) (0, 1) = X (p, t, Θ p 0 t y) :=
        ((hud _).hasFDerivAt.comp_hasDerivAt t hpath).unique (hΘd p 0 t y)
      have hz : Θ p 0 t y ∈ level G (b p) := (hlev p 0 t y).trans hy
      have hw : slope G (b p, Θ p 0 t y) (fderiv ℝ (Θ p 0 t) y v) = 0 :=
        (h.isRegularFibre (hbS hp)).fderiv_map_eq_zero (h.isRegularFibre (hbS hp)) (hgd t y)
          (eventually_nhdsWithin_of_forall fun z hz => (hlev p 0 t z).trans hz) hy hv
      have h2 := (((hasFDerivAt_snd (p := ((p, y), t))).const_sub (1 : ℝ)).mul_const (N / 2)).smul
        ((imInner E).hasFDerivAt.comp ((p, y), t) (hud _).hasFDerivAt) |>.add
        ((hasFDerivAt_snd (p := ((p, y), t))).smul ((hη.differentiable (by simp) _).hasFDerivAt.comp
          ((p, y), t) (hasFDerivAt_fst.fst.prodMk (hud _).hasFDerivAt)))
      have h3 : HasFDerivAt H _ ((p, y), t) := h2
      have h4 := (hXe p hp t ht _ hz).1 _ hw
      rw [h3.fderiv, hut, huv]
      simp only [liouvilleForm, symplecticForm] at h4
      simp only [smul_neg, comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hut,
        ContinuousLinearMap.smulRight_apply, neg_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_one, neg_smul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        Prod.fst_zero, one_smul, imInner_apply, huv, mul_zero, neg_zero, zero_smul, add_zero, u]
      rw [im_inner_symm (X (p, t, Θ p 0 t y))]
      linear_combination h4
    rw [huv, huv, ← fderiv_section (hI.differentiable (by simp) _)] at h1
    rw [← h1, ← hηΦ]
    have h2 : Θ p 0 0 = id := funext (hΘ0 p 0)
    simp only [liouvilleForm, symplecticForm, sub_self, zero_mul, zero_smul, one_smul, zero_add,
      sub_zero, one_mul, h2, id_eq, add_zero, fderiv_id, ContinuousLinearMap.id_apply, smul_apply,
      imInner_apply, smul_eq_mul, H, u]
    ring
  · rw [hηΦ]
    exact potentialForm_of_flat h (hbS hp)
      ((hΦ.contDiff.comp (contDiff_prodMk_right p)).differentiable (by simp) y) hy
      (eventually_nhdsWithin_of_forall hc) hw

end SeidelSmith
