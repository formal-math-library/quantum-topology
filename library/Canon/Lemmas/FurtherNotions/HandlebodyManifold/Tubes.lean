/-
Tubes round the bands of a framed link.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.KirbySlide.Annular
import Canon.Lemmas.FurtherNotions.KirbySlide.ThickChart
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Tubes round a framed link

The bands of a framed link in an oriented three-manifold lie in disjoint tubes `S¹ × ℂ`, each
along the segment `[-1, 1]` of the real line.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_tubes`: the tubes round a family of bands.
-/

open Set Function Filter Metric Topology TopologicalSpace Module Skein FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A smooth map of a vector space to a manifold of the same dimension is a local diffeomorphism
where its differential is injective. -/
theorem isLocalDiffeomorphAt_of_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (hd : finrank ℝ F = finrank ℝ E) {f : F → M} {U : Set F}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, F) I ∞ f U) {x : F} (hx : x ∈ U)
    (hi : Injective (mfderiv 𝓘(ℝ, F) I f x)) : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (mem_of_superset (hU.mem_nhds hx) fun _ hy => hf.contMDiffAt (hU.mem_nhds hy))
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, F) I f x).toLinearMap) hd).1 hi⟩

/-- The ring in the plane that carries a band: its radii are `1` to `3`. -/
def bandRing : Set ℂ := {w | ‖w‖ ∈ Icc (1 : ℝ) 3}

/-- The ring that carries a band is compact. -/
theorem isCompact_bandRing : IsCompact bandRing :=
  isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
    ((isBounded_iff_forall_norm_le).2 ⟨3, fun _ hw => hw.2⟩)

/-- The coordinates of a tube in the product of the plane and the line: the radius is `2` plus a
function of the real part, the height a function of the imaginary part. -/
def tubeCoord (σ ψ : ℝ → ℝ) (q : Circle × ℂ) : ℂ × ℝ :=
  (((2 + σ q.2.re : ℝ) : ℂ) * q.1, ψ q.2.im)

section TubeCoord

variable {σ ψ : ℝ → ℝ}

/-- The radius of a point of a tube. -/
theorem norm_tubeCoord (h2 : ∀ x, -2 < σ x) (q : Circle × ℂ) :
    ‖(tubeCoord σ ψ q).1‖ = 2 + σ q.2.re := by
  show ‖((2 + σ q.2.re : ℝ) : ℂ) * q.1‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith [h2 q.2.re]

/-- The coordinates of a tube are injective for injective functions. -/
theorem injective_tubeCoord (hσ : Injective σ) (hψ : Injective ψ) (h2 : ∀ x, -2 < σ x) :
    Injective (tubeCoord σ ψ) := fun p q h => by
  have h1 : p.2.re = q.2.re := hσ (by
    have := congrArg (fun x : ℂ × ℝ => ‖x.1‖) h
    simp only [norm_tubeCoord h2] at this
    linarith)
  have h3 : p.2.im = q.2.im := hψ (congrArg Prod.snd h)
  refine Prod.ext (Circle.ext ?_) (Complex.ext h1 h3)
  have h4 : ((2 + σ p.2.re : ℝ) : ℂ) * p.1 = ((2 + σ q.2.re : ℝ) : ℂ) * q.1 := congrArg Prod.fst h
  rw [h1] at h4
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [h2 q.2.re])) h4

/-- For small functions the tube lies near the ring. -/
theorem tubeCoord_mem_thickening {ε : ℝ} (hσ : ∀ x, |σ x| < 1 + ε) (hψ : ∀ x, |ψ x| < ε)
    (q : Circle × ℂ) : tubeCoord σ ψ q ∈ thickening ε (bandRing ×ˢ ({0} : Set ℝ)) := by
  set s := σ q.2.re with hs
  obtain ⟨h1, h2⟩ := abs_lt.1 (hσ q.2.re)
  have hε : 0 < ε := (abs_nonneg _).trans_lt (hψ 0)
  obtain ⟨c, hc1, hc2, hc⟩ : ∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧ |s - c| < ε := by
    rcases lt_or_ge s (-1) with h | h
    · exact ⟨-1, le_rfl, by norm_num, by rw [abs_lt]; constructor <;> linarith⟩
    rcases lt_or_ge 1 s with h' | h'
    · exact ⟨1, by norm_num, le_rfl, by rw [abs_lt]; constructor <;> linarith⟩
    exact ⟨s, h, h', by simpa⟩
  refine mem_thickening_iff.2 ⟨(((2 + c : ℝ) : ℂ) * q.1, 0), ⟨?_, rfl⟩, ?_⟩
  · show ‖((2 + c : ℝ) : ℂ) * q.1‖ ∈ Icc (1 : ℝ) 3
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  · refine max_lt ?_ ?_
    · show dist (((2 + s : ℝ) : ℂ) * q.1) (((2 + c : ℝ) : ℂ) * q.1) < ε
      rw [dist_eq_norm, ← sub_mul, norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, add_sub_add_left_eq_sub]
      exact hc
    · show dist (ψ q.2.im) 0 < ε
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hψ _

/-- For increasing smooth functions the coordinates of a tube are a local diffeomorphism. -/
theorem isLocalDiffeomorph_tubeCoord (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ x, 0 < deriv σ x)
    (hψ : ContDiff ℝ ∞ ψ) (hψd : ∀ x, 0 < deriv ψ x) (h2 : ∀ x, -2 < σ x) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) ∞ (tubeCoord σ ψ) := by
  let q : ℝ × ℂ → ℂ × ℝ := fun p =>
    (((2 + σ p.2.re : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), ψ p.2.im)
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hq : ContDiff ℝ ∞ q :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (hσ.comp hre))).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).prodMk (hψ.comp him)
  have hinj : ∀ p, Injective (fderiv ℝ q p) := fun p => by
    have h1 := ((hσ.differentiable (by simp) p.2.re).hasDerivAt.comp_hasFDerivAt p
      (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd)).const_add 2
    have h3 := (hψ.differentiable (by simp) p.2.im).hasDerivAt.comp_hasFDerivAt p
      (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)
    have h4 := ((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
      (F := ℂ))).mul_const Complex.I).cexp
    have h5 := ((Complex.ofRealCLM.hasFDerivAt.comp p h1).mul h4).prodMk h3
    rw [show fderiv ℝ q p = _ from h5.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
    have e1 : ((2 + σ p.2.re : ℝ) : ℂ) * (Complex.exp (p.1 * Complex.I) * ((v.1 : ℂ) * Complex.I)) +
        Complex.exp (p.1 * Complex.I) * ((deriv σ p.2.re * v.2.re : ℝ) : ℂ) = 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hv1
    have e2 : deriv ψ p.2.im * v.2.im = 0 := hv2
    have e3 : (((deriv σ p.2.re * v.2.re : ℝ) : ℂ) + ((2 + σ p.2.re) * v.1 : ℝ) * Complex.I) = 0 :=
      mul_left_cancel₀ (Complex.exp_ne_zero (p.1 * Complex.I)) (by
        rw [mul_zero, ← e1]
        push_cast
        ring)
    have e4 := congrArg Complex.re e3
    have e5 := congrArg Complex.im e3
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.zero_re, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_add, Complex.zero_im] at e4 e5
    exact Prod.ext ((mul_eq_zero.1 e5).resolve_left (by linarith [h2 p.2.re])) (Complex.ext
      ((mul_eq_zero.1 e4).resolve_left (hσd _).ne') ((mul_eq_zero.1 e2).resolve_left (hψd _).ne'))
  rintro ⟨u, z⟩
  have hj : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (id : ℂ → ℂ)) ((u : ℂ).arg, z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _
  have h := Manifold.isLocalDiffeomorphAt_of_comp_right (ψ := tubeCoord σ ψ) hj
    (isLocalDiffeomorphAt_of_injective (f := q)
      (by simp [finrank_prod, Complex.finrank_real_complex]) isOpen_univ hq.contMDiff.contMDiffOn
      (mem_univ _) (by
        rw [mfderiv_eq_fderiv]
        exact hinj _))
  rwa [Prod.map_apply, Circle.exp_arg] at h

end TubeCoord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]

/-- A band extends to a map of the product of a plane annulus with the line that is an immersion
along the band. -/
theorem exists_thickBand (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n) :
    ∃ (P : ℂ × ℝ → M) (V : Opens ℂ), bandRing ⊆ V ∧
      (∀ z, P (z, 0) = annular (b i) (fun r => r - 2) z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) I ∞ P ((V : Set ℂ) ×ˢ univ) ∧
      ∀ z ∈ bandRing, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) I P (z, 0)) := by
  set p : ℂ → M := annular (b i) (fun r => r - 2) with hp
  have hτ : ContDiff ℝ ∞ fun r : ℝ => r - 2 := contDiff_id.sub contDiff_const
  have h0 : ∀ w ∈ bandRing, w ≠ 0 := by
    rintro _ hw rfl
    have := hw.1
    rw [norm_zero] at this
    linarith
  have h1 : ∀ r ∈ Icc (1 : ℝ) 3, |r - 2| ≤ 1 := fun r hr =>
    abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hps : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p {0}ᶜ := contMDiffOn_annular (hb.1 i) (hb.2.1 i) hτ
  have hpi : InjOn p bandRing := injOn_annular hb i h1 fun r _ r' _ h => sub_left_injective h
  have hpd : ∀ w ∈ bandRing, Injective (mfderiv 𝓘(ℝ, ℂ) I p w) := fun w hw =>
    injective_mfderiv_annular (hb.1 i) (hb.2.1 i) hτ (h0 w hw) (by simp) (hb.2.2.1 i _ _ (h1 _ hw))
  have hat : ∀ w ∈ bandRing, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p w := fun w hw =>
    hps.contMDiffAt (isOpen_compl_singleton.mem_nhds (h0 w hw))
  obtain ⟨T, hT, hKT, hTi⟩ := hpi.exists_isOpen_superset isCompact_bandRing
    (fun w hw => (hat w hw).continuousAt) fun w hw =>
      Manifold.exists_mem_nhds_injOn_of_injective_mfderiv ((hat w hw).of_le (by simp)) (hpd w hw)
  let V : Opens ℂ := ⟨_, (isOpen_setOf_injective_mfderiv isOpen_compl_singleton hps).inter hT⟩
  have hV : bandRing ⊆ V := fun w hw => ⟨⟨h0 w hw, hpd w hw⟩, hKT hw⟩
  have h : IsPiece p V (∅ : FramedLink I M) :=
    { contMDiffOn := hps.mono fun w hw => hw.1.1
      injective_mfderiv := fun w hw => hw.1.2
      injOn := hTi.mono fun w hw => hw.2
      disjoint := by
        rw [FramedLink.coe_empty]
        exact empty_disjoint _ }
  obtain ⟨P, hP0, hPs, hPd⟩ := exists_thickMap o hE h isCompact_bandRing hV
  exact ⟨P, V, hV, hP0, hPs, hPd⟩

/-- **Tubes round bands.**  The bands of a family in an oriented three-manifold lie in disjoint
tubes. -/
theorem exists_tubes (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ∃ τ : Fin n → Circle × ℂ → M,
      (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (τ i)) ∧
      (∀ i j p q, τ i p = τ j q → i = j ∧ p = q) ∧
      ∀ i, ∀ s t : ℝ, |t| ≤ 1 → τ i (Circle.exp (2 * Real.pi * s), (t : ℂ)) = b i (s, t) := by
  choose P V hV hP0 hPs hPd using exists_thickBand o hE hb
  let K : Set (ℂ × ℝ) := bandRing ×ˢ {0}
  have hK : IsCompact K := isCompact_bandRing.prod isCompact_singleton
  have hO : ∀ i, IsOpen ((V i : Set ℂ) ×ˢ (univ : Set ℝ)) := fun i => (V i).isOpen.prod isOpen_univ
  have hKO : ∀ i, K ⊆ (V i : Set ℂ) ×ˢ univ := fun i x hx => ⟨hV i hx.1, mem_univ _⟩
  have hK0 : ∀ x ∈ K, x = (x.1, 0) := fun x hx => Prod.ext rfl hx.2
  have hat : ∀ i, ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) I ∞ (P i) x := fun i x hx =>
    (hPs i).contMDiffAt ((hO i).mem_nhds (hKO i hx))
  have hd : ∀ i, ∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) I (P i) x) := fun i x hx => by
    rw [hK0 x hx]
    exact hPd i _ hx.1
  let F : Fin n × (ℂ × ℝ) → M := fun x => P x.1 x.2
  have hF : InjOn F (univ ×ˢ K) := by
    rintro ⟨i, x⟩ ⟨-, hx⟩ ⟨j, y⟩ ⟨-, hy⟩ h
    have hr : ∀ r ∈ Icc (1 : ℝ) 3, |r - 2| ≤ 1 := fun r hr =>
      abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    replace h : annular (b i) (fun r => r - 2) x.1 = annular (b j) (fun r => r - 2) y.1 := by
      rw [← hP0, ← hP0, ← hK0 x hx, ← hK0 y hy]
      exact h
    obtain ⟨rfl, -⟩ := hb.2.2.2.1 i j _ _ _ _ (hr _ hx.1) (hr _ hy.1) h
    rw [hK0 x hx, hK0 y hy, injOn_annular hb i hr (fun r _ r' _ h => sub_left_injective h) hx.1
      hy.1 h]
  have hnhds : ∀ (i : Fin n) (x : ℂ × ℝ), 𝓝 (i, x) = map (Prod.mk i) (𝓝 x) := fun i x => by
    rw [nhds_prod_eq, nhds_discrete, pure_prod]
  obtain ⟨T, hT, hKT, hTi⟩ := hF.exists_isOpen_superset (isCompact_univ.prod hK) (by
    rintro ⟨i, x⟩ ⟨-, hx⟩
    rw [ContinuousAt, hnhds, tendsto_map'_iff]
    exact (hat i x hx).continuousAt) (by
    rintro ⟨i, x⟩ ⟨-, hx⟩
    obtain ⟨u, hu, hui⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hat i x hx).of_le (by simp)) (hd i x hx)
    refine ⟨Prod.mk i '' u, by rw [hnhds]; exact image_mem_map hu, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    rw [hui hy hz h])
  have hN : ∀ i, ∃ ε > 0, ε ≤ 1 ∧ thickening ε K ⊆ {x | (i, x) ∈ T} ∩
      {x | x ∈ (V i : Set ℂ) ×ˢ (univ : Set ℝ) ∧ Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) I (P i) x)} :=
    fun i => by
    obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open
      ((hT.preimage (Continuous.prodMk_right i)).inter
        (isOpen_setOf_injective_mfderiv (hO i) (hPs i)))
      fun x hx => ⟨hKT ⟨mem_univ _, hx⟩, hKO i hx, hd i x hx⟩
    exact ⟨min ε 1, lt_min hε one_pos, min_le_right _ _,
      (thickening_mono (min_le_left _ _) _).trans h⟩
  choose ε hε hε1 hεN using hN
  choose f hfs hfd hfm hf using fun i => FieldTheoryResults.RTDefect.exists_squeeze (l := -1) (r := 1)
    (by norm_num) (half_pos (hε i))
  let σ : Fin n → ℝ → ℝ := fun i y => 2 * f i y - 1
  let ψ : Fin n → ℝ → ℝ := fun i y => ε i / 2 * σ i y
  have hσ : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => (contDiff_const.mul (hfs i)).sub contDiff_const
  have hσd : ∀ i y, 0 < deriv (σ i) y := fun i y => by
    have h := (((hfs i).differentiable (by simp) y).hasDerivAt.const_mul 2).sub_const 1
    rw [show deriv (σ i) y = _ from h.deriv]
    exact mul_pos two_pos (hfd i y)
  have hσ1 : ∀ i y, |σ i y| < 1 + ε i := fun i y => by
    obtain ⟨h1, h2⟩ := hfm i y
    exact abs_lt.2 ⟨by simp only [σ]; linarith, by simp only [σ]; linarith⟩
  have hσ2 : ∀ i y, -2 < σ i y := fun i y => by linarith [(abs_lt.1 (hσ1 i y)).1, hε1 i]
  have hσe : ∀ i, ∀ y : ℝ, |y| ≤ 1 → σ i y = y := fun i y hy => by
    show 2 * f i y - 1 = y
    rw [hf i y (abs_le.1 hy)]
    ring
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => contDiff_const.mul (hσ i)
  have hψd : ∀ i y, 0 < deriv (ψ i) y := fun i y => by
    have h := ((hσ i).differentiable (by simp) y).hasDerivAt.const_mul (ε i / 2)
    rw [show deriv (ψ i) y = _ from h.deriv]
    exact mul_pos (half_pos (hε i)) (hσd i y)
  have hψ1 : ∀ i y, |ψ i y| < ε i := fun i y => by
    rw [abs_mul, abs_of_pos (half_pos (hε i))]
    nlinarith [hσ1 i y, hε1 i, hε i]
  have hmem : ∀ i q, tubeCoord (σ i) (ψ i) q ∈ thickening (ε i) K := fun i q =>
    tubeCoord_mem_thickening (hσ1 i) (hψ1 i) q
  have hinj : ∀ i, Injective (tubeCoord (σ i) (ψ i)) := fun i =>
    injective_tubeCoord (strictMono_of_deriv_pos (hσd i)).injective
      (strictMono_of_deriv_pos (hψd i)).injective (hσ2 i)
  refine ⟨fun i => P i ∘ tubeCoord (σ i) (ψ i), fun i q => ?_, fun i j p q h => ?_,
    fun i s t ht => ?_⟩
  · exact IsLocalDiffeomorphAt.comp I M
      (isLocalDiffeomorph_tubeCoord (hσ i) (hσd i) (hψ i) (hψd i) (hσ2 i) q)
      (isLocalDiffeomorphAt_of_injective (by simp [finrank_prod, Complex.finrank_real_complex, hE])
        (hO i) (hPs i) (hεN i (hmem i q)).2.1 (hεN i (hmem i q)).2.2)
  · have h1 := hTi (hεN i (hmem i p)).1 (hεN j (hmem j q)).1 h
    obtain rfl : i = j := congrArg Prod.fst h1
    exact ⟨rfl, hinj i (congrArg Prod.snd h1)⟩
  · have h2 : (0 : ℝ) < 2 + t := by linarith [(abs_le.1 ht).1]
    show P i (((2 + σ i (t : ℂ).re : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s),
      ε i / 2 * σ i (t : ℂ).im) = _
    rw [Complex.ofReal_re, Complex.ofReal_im, hσe i t ht, hσe i 0 (by simp), mul_zero, hP0]
    show b i (Complex.arg _ / (2 * Real.pi), ‖_‖ - 2) = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h2.le,
      add_sub_cancel_left, Complex.arg_real_mul _ h2,
      apply_eq_of_circleExp_eq (hb.2.1 i) (Circle.exp_arg _),
      mul_div_cancel_left₀ _ (by positivity)]

end FurtherNotions.RelativeHandlebody

end
