/-
The framed cores of the two solid tori of a lens space in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Operations
import Canon.Lemmas.Links2.Proofs.Skein.LensSpaceOrientation
import Canon.Lemmas.Links2.Proofs.Skein.ParallelCopies
import Canon.Lemmas.Skein.CableInvariance
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.TwoCores
import Canon.Other.Proofs.Skein.LensSpace
import Canon.Published2.LensCores

/-!
# The framed cores of a lens space

In the library `Canon` the framed links of the cores of a lens space are curves with a vector field
along them: `Canon.LensSpace.leftFramedCores` consists of parallels of the core of the first solid
torus, and `Canon.LensSpace.twoCores` of the cores of both solid tori.  In the published library
they are unions of bands, `Published2.LensCores.firstCores` and `Published2.LensCores.twoCores`.
The diffeomorphism between the lens spaces of the two parts of the library carries the former to the latter, up
to isotopy of framed links.

## Main definitions

* `Published2.Links.LensCores.sweep`: a band of any width around the core of the solid torus.

## Main results

* `Published2.Links.LensCores.linkClass_map_leftFramedCores`: the parallels of one core.
* `Published2.Links.LensCores.linkClass_map_twoCores`: the cores of both solid tori.
-/

open Set Function Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LensCores

open Published2.LensCores _root_.Skein _root_.Skein.Lens

/-- The band of half-width `r` around the core of the solid torus that makes the angle `u` with the
last axis over the point `1` of the circle and turns `n` times. -/
def sweep (n : ℤ) (r u : ℝ) (p : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (2 * π * p.1), -(r * p.2 * sin (2 * π * n * p.1 + u))),
    r * p.2 * cos (2 * π * n * p.1 + u))

theorem isBandFamily_sweep (n : ℤ) {r : ℝ} (hr : 0 < r) (u : ℝ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => sweep n r u := by
  have h := Homfly.FramedAnnulus.isLatticeCover_solidCover.isBandFamily
    (isBandFamilyMod_direction (ρ := fun p => r * p.2) (by fun_prop) (fun _ _ => rfl)
      (fun s t => by
        have d : HasDerivAt (fun x : ℝ => r * x) r t := by simpa using (hasDerivAt_id t).const_mul r
        change 0 < deriv (fun x : ℝ => r * x) t
        rwa [d.deriv]) n u)
  simp only [solidCover_radialBand] at h
  exact h

theorem sweep_turning (n : ℤ) : sweep n (1 / 2) 0 = turning n := by
  funext p
  simp only [sweep, turning, add_zero]
  ring_nf

theorem sweep_mul (n : ℤ) (r u : ℝ) (p : ℝ × ℝ) : sweep n 1 u (p.1, r * p.2) = sweep n r u p := by
  simp only [sweep, one_mul]

/-- A band of half-width less than `1` is at distance less than `1` from the core. -/
theorem sq_add_sq_sweep_lt (n : ℤ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u s : ℝ) {t : ℝ}
    (ht : |t| ≤ 1) :
    (sweep n r u (s, t)).1.2 ^ 2 + (sweep n r u (s, t)).2 ^ 2 < 1 := by
  have h := sin_sq_add_cos_sq (2 * π * n * s + u)
  have h' : (sweep n r u (s, t)).1.2 ^ 2 + (sweep n r u (s, t)).2 ^ 2 = (r * t) ^ 2 := by
    simp only [sweep]
    linear_combination (r * t) ^ 2 * h
  rw [h', sq_lt_one_iff_abs_lt_one, abs_mul, abs_of_pos hr.1]
  exact mul_lt_one_of_nonneg_of_lt_one_left hr.1.le hr.2 ht

/-- The bands depend smoothly on the width and the angle. -/
theorem contMDiff_sweep (n : ℤ) {r u : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => sweep n (r p.1) (u p.1) p.2 := by
  unfold sweep
  exact ((contMDiff_circleExp.comp (ContDiff.contMDiff (by fun_prop))).prodMk
    (ContDiff.contMDiff (by fun_prop))).prodMk (ContDiff.contMDiff (by fun_prop))

/-- The ribbon of the core in the coordinates of the solid torus. -/
theorem solidTorusDiffeomorph_coreRibbon (n : ℤ) (j : ℕ) (p : ℝ × ℝ) :
    GluingEpimorphism.solidTorusDiffeomorph (Canon.SolidTorus.coreRibbon n j p) =
      sweep n 1 (-(π / 2)) (p.1, j + p.2) := by
  have h : Circle.exp (2 * π * p.1) ^ n = Circle.exp (2 * π * n * p.1) := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    ring_nf
  rw [GluingEpimorphism.solidTorusDiffeomorph_apply]
  simp only [Canon.SolidTorus.coreRibbon, sweep, h, one_mul, ← sub_eq_add_neg, sin_sub_pi_div_two,
    cos_sub_pi_div_two, mul_neg, neg_neg, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The bands of two solid tori which do not turn, as one family. -/
theorem sweep_cores {α : Type*} (i₁ i₂ : (Circle × ℝ) × ℝ → α) (r u : ℝ) :
    (fun (c : Fin 2) p => (![i₂, i₁] : Fin 2 → (Circle × ℝ) × ℝ → α) c (sweep 0 r u p)) =
      Fin.append (fun (_ : Fin 1) p => i₂ (sweep 0 r u p))
        fun (_ : Fin 1) p => i₁ (sweep 0 r u p) := by
  funext c
  fin_cases c <;> rfl

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

/-- Bands whose parts of half-width `δ` form a family of bands. -/
theorem isSmoothBand_of_isBandFamily {e : Fin N → ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (he : IsBandFamily I fun c p => e c (p.1, δ * p.2)) :
    (∀ c, Canon.IsSmoothBand I (e c) δ) ∧
      (∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c') ∧
      ∀ c t s, |s| ≤ δ → I.IsInteriorPoint (e c (t, s)) := by
  have key : ∀ c, (fun p => e c ((widthAffine 0 δ⁻¹ p).1, δ * (widthAffine 0 δ⁻¹ p).2)) = e c :=
    fun c => funext fun p => by
      simp only [widthAffine, zero_add, mul_inv_cancel_left₀ hδ.ne']
  obtain ⟨h1, h2, h3, h4, h5⟩ := bandConditions_comp_widthAffine (W := {t : ℝ | |t| ≤ 1})
    (W' := {t : ℝ | |t| ≤ δ}) he id (fun _ => 0) (fun _ => δ⁻¹) (fun _ => inv_ne_zero hδ.ne')
    (fun _ t ht => by
      show |0 + δ⁻¹ * t| ≤ 1
      rw [zero_add, abs_mul, abs_of_pos (inv_pos.2 hδ)]
      exact inv_mul_le_one_of_le₀ ht hδ.le) fun _ _ h _ _ _ _ _ => h
  have hp : ∀ c p, e c ((widthAffine 0 δ⁻¹ p).1, δ * (widthAffine 0 δ⁻¹ p).2) = e c p :=
    fun c => congrFun (key c)
  refine ⟨fun c => ⟨hδ, ?_, fun s t => ?_, fun t t' s s' hs hs' h => ?_, fun t s hs => ?_⟩,
    fun c c' t t' s s' hs hs' h => ?_, fun c t s hs => ?_⟩
  · simpa only [id, key] using h1 c
  · simpa only [id, hp] using h2 c t s
  · exact (h4 c c t s t' s' hs hs' (by simpa only [id, hp] using h)).2
  · have := h3 c t s hs
    rwa [id, key] at this
  · exact (h4 c c' t s t' s' hs hs' (by simpa only [id, hp] using h)).1
  · simpa only [id, hp] using h5 c t s hs

variable [IsManifold I ∞ M] [T2Space M] {j : Fin N → (Circle × ℝ) × ℝ → M} {n : Fin N → ℤ} {ρ : ℝ}

/-- Bands of different widths and angles around the cores of embedded solid tori have isotopic
cables. -/
theorem isotopicB_cable_sweep
    (hj : ∀ c, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ (j c))
    (h : ∀ r ∈ Ioo 0 ρ, ∀ u, IsBandFamily I fun c p => j c (sweep (n c) r u p)) {r r' : ℝ}
    (hr : r ∈ Ioo 0 ρ) (hr' : r' ∈ Ioo 0 ρ) (u u' : ℝ) (k : Fin N → ℕ) :
    (cable I (fun c p => j c (sweep (n c) r u p)) k).IsotopicB
      (cable I (fun c p => j c (sweep (n c) r' u' p)) k) := by
  refine (FramedLink.bandIsotopic_of_cableBands_family
    (B := fun v c p => j c (sweep (n c) ((1 - v) * r + v * r') ((1 - v) * u + v * u') p))
    (fun c => (hj c).comp (contMDiff_sweep (n c) (r := fun v => (1 - v) * r + v * r')
      (u := fun v => (1 - v) * u + v * u') (by fun_prop) (by fun_prop)))
    (fun v hv => h _ (convex_Ioo 0 ρ hr hr' (sub_nonneg.2 hv.2) hv.1 (by ring)) _)
    k _ _ ?_ ?_).isotopic
  · simpa using coe_cable_eq_bandSet_cableBands (h r hr u) k
  · simpa using coe_cable_eq_bandSet_cableBands (h r' hr' u') k

omit [T2Space M] in
/-- In a gluing of two solid tori, bands around the two cores of half-width less than `1` are
disjoint. -/
theorem isBandFamily_sweep_cores {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M}
    {a b p q : ℤ} (h : FurtherNotions.IsTorusGluing o i₁ i₂ a b p q) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (u : ℝ) : IsBandFamily I
      fun (c : Fin 2) p => (![i₂, i₁] : Fin 2 → (Circle × ℝ) × ℝ → M) c (sweep 0 r u p) := by
  rw [sweep_cores]
  refine ((isBandFamily_sweep 0 hr.1 u).comp_of_preserves h.contMDiff₂ h.injective₂
    h.preserves₂).append ((isBandFamily_sweep 0 hr.1 u).comp_of_preserves h.contMDiff₁ h.injective₁
    h.preserves₁) (disjoint_left.2 ?_)
  rintro _ ⟨_, s, t, ht, rfl⟩ ⟨_, s', t', ht', h'⟩
  exact ne_of_near_core h (sq_add_sq_sweep_lt 0 hr u s' ht') (sq_add_sq_sweep_lt 0 hr u s ht) h'

variable [FiniteDimensional ℝ E]

/-- A framed link of longitudes of bands around the cores of embedded solid tori becomes a cable of
the cores. -/
theorem linkClass_eq_cable_sweep
    (hj : ∀ c, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ (j c))
    (h : ∀ r ∈ Ioo 0 ρ, ∀ u, IsBandFamily I fun c p => j c (sweep (n c) r u p)) {δ r : ℝ}
    (hδ : δ ∈ Ioo 0 ρ) (hr : r ∈ Ioo 0 ρ) (u u' : ℝ) (k : Fin N → ℕ) (L : Canon.FramedLink I M)
    (f : Fin L.numComponents ≃ (c : Fin N) × Fin (k c)) (x : Fin L.numComponents → ℝ)
    (hx : ∀ i i', (f i).1 = (f i').1 → x i = x i' → i = i') (hlt : ∀ i, |x i| < δ)
    (hL : ∀ i t, L.band i t =
      Canon.bandLongitude I (fun p => j (f i).1 (sweep (n (f i).1) 1 u p)) (x i) t) :
    OtherBridge.linkClass L = Quotient.mk (FramedLink.isotopySetoid I M)
      (cable I (fun c p => j c (sweep (n c) r u' p)) k) := by
  obtain ⟨h1, h2, h3⟩ := isSmoothBand_of_isBandFamily (e := fun c p => j c (sweep (n c) 1 u p)) hδ.1
    (by simpa only [sweep_mul] using h δ hδ u)
  refine (Links.Skein.linkClass_eq_cable hδ.1 h1 h2 h3 k L f x hx hlt hL).trans (Quotient.sound ?_)
  simp only [sweep_mul]
  exact isotopicB_cable_sweep hj h hδ hr u u' k

end Embedding

variable (G : Canon.LensGluing)

open LensSpaceOrientation FurtherNotions

/-- The longitudes of the ribbon around the core of a solid torus, carried to the lens space. -/
theorem tangentMap_coreRibbon {f : Circle × ℂ → Canon.LensSpace G}
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f)
    {j : (Circle × ℝ) × ℝ → GluedLensSpace (det_reflected G)}
    (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ j)
    (hfj : ∀ x, diffeomorph G (f x) = j (GluingEpimorphism.solidTorusDiffeomorph x)) (n : ℤ)
    (i : ℕ) (t : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (diffeomorph G)
      (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f
        (tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.SolidTorus.coreRibbon n i)
          ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩)) =
      Canon.bandLongitude _ (fun p => j (sweep n 1 (-(π / 2)) p)) i t := by
  have hc := Canon.SolidTorus.contMDiff_coreRibbon n i
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p => j (sweep n 1 (-(π / 2)) p) := hj.comp ((isBandFamily_sweep n one_pos _).1 0)
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, i + p.2)) (t, 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_add _)).hasMFDerivAt
  rw [← tangentMap_comp_at _ (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    ← tangentMap_comp_at _ ((diffeomorph G).contMDiff.mdifferentiableAt (by simp))
      ((hf.comp hc).mdifferentiableAt (by simp)),
    show diffeomorph G ∘ f ∘ Canon.SolidTorus.coreRibbon n i =
      (fun p => j (sweep n 1 (-(π / 2)) p)) ∘ fun p => (p.1, i + p.2) from
        funext fun p => (hfj _).trans (congrArg j (solidTorusDiffeomorph_coreRibbon n i p)),
    tangentMap_comp_at _ (hb.mdifferentiableAt (by simp)) hs.mdifferentiableAt]
  simp only [tangentMap, hs.mfderiv]
  exact congrArg (fun c => Canon.bandLongitude _ (fun p => j (sweep n 1 (-(π / 2)) p)) c t)
    (add_zero (i : ℝ))

/-- **The framed cores of a lens space.**  The diffeomorphism between the lens spaces of the two
parts of the library carries the `k` parallels of the core of the first solid torus with framing `n`, given as
curves with a vector field, to a framed link whose thickening is isotopic to the published one. -/
theorem linkClass_map_leftFramedCores (n : ℤ) (k : ℕ) :
    OtherBridge.linkClass ((Canon.LensSpace.leftFramedCores G n k).map (diffeomorph G).contMDiff
      (diffeomorph G).injective fun x => ((diffeomorph G).mfderivToContinuousLinearEquiv
        (by simp) x).injective) =
      Quotient.mk (FramedLink.isotopySetoid _ _) (firstCores (det_reflected G) n k) := by
  have h := GluedLensSpace.isTorusGluing (det_reflected G)
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine (linkClass_eq_cable_sweep (ρ := k + 2) (j := fun _ : Fin 1 => GluedLensSpace.first _)
    (n := fun _ => n) (δ := k + 1) (r := 1 / 2) (fun _ => h.contMDiff₁)
    (fun r hr u => (isBandFamily_sweep n hr.1 u).comp_of_preserves h.contMDiff₁ h.injective₁
      h.preserves₁) ⟨hk, by linarith⟩ ⟨by norm_num, by linarith⟩ (-(π / 2)) 0 (fun _ => k) _
    (Equiv.uniqueSigma fun _ : Fin 1 => Fin k).symm (fun i => ((i : ℕ) : ℝ))
    (fun i i' _ hi => Fin.ext (by exact_mod_cast hi)) (fun i => ?_)
    fun i t => tangentMap_coreRibbon G Canon.LensSpace.contMDiff_left h.contMDiff₁
      (diffeomorph_left G) n i t).trans ?_
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast i.2.trans (Nat.lt_succ_self k)
  · rw [sweep_turning]
    rfl

/-- The band of the core is the derivative of its ribbon. -/
theorem coreLink_band (t : ℝ) (i : Fin (Canon.SolidTorus.coreLink 0).numComponents) :
    (Canon.SolidTorus.coreLink 0).band i t = tangentMap 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Canon.SolidTorus.coreRibbon 0 0) ⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ := by
  let f : (ℝ × ℝ) →L[ℝ] ℝ × ℂ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hf : Canon.SolidTorus.coreRibbon 0 0 = Canon.SolidTorus.cover ∘ f := funext fun p => by
    simp [Canon.SolidTorus.coreRibbon, Canon.SolidTorus.cover, f]
  rw [hf, tangentMap_comp_at _ (Canon.SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
    f.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Canon.SolidTorus.cover)
    (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show Canon.SolidTorus.windingCurve 1 0 0 t = f (t, 0)
    simp [f, Canon.SolidTorus.windingCurve]
  · show Canon.SolidTorus.windingFraming 0 0 1 t =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) f (t, 0) ((0 : ℝ), (1 : ℝ))
    rw [mfderiv_eq_fderiv, f.fderiv]
    refine Prod.ext ?_ ?_
    · show (0 : ℝ) = 2 * π * 0
      rw [mul_zero]
    · show (1 : ℂ) * Canon.SolidTorus.turn 0 t = (1 : ℝ)
      simp [Canon.SolidTorus.turn]

/-- **The two cores of a lens space.**  The diffeomorphism between the lens spaces of the two
parts of the library carries the cores of the two solid tori, given as curves with a vector field along the
discs, to a framed link whose thickening is isotopic to the published one. -/
theorem linkClass_map_twoCores :
    OtherBridge.linkClass ((Canon.LensSpace.twoCores G).map (diffeomorph G).contMDiff
      (diffeomorph G).injective fun x => ((diffeomorph G).mfderivToContinuousLinearEquiv
        (by simp) x).injective) =
      Quotient.mk (FramedLink.isotopySetoid _ _) (twoCores (det_reflected G)) := by
  have h := GluedLensSpace.isTorusGluing (det_reflected G)
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine (linkClass_eq_cable_sweep (j := ![GluedLensSpace.second _, GluedLensSpace.first _])
    (n := fun _ => 0) (fun c => ?_) (fun r hr u => isBandFamily_sweep_cores h hr u) hr hr (-(π / 2))
    0 (fun _ => 1) _ (Equiv.sigmaUnique (Fin 2) fun _ => Fin 1).symm (fun _ => (0 : ℕ))
    (fun i i' hi _ => hi) (fun i => by simp) fun (i : Fin 2) t => ?_).trans
      (congrArg _ (cable_one (isBandFamily_sweep_cores h hr 0) _ ?_))
  · fin_cases c
    exacts [h.contMDiff₂, h.contMDiff₁]
  · fin_cases i
    · exact (congrArg (fun v => tangentMap _ _ (diffeomorph G) (tangentMap _ _ _ v))
        (coreLink_band t (0 : Fin 1))).trans (tangentMap_coreRibbon G
          Canon.LensSpace.contMDiff_right h.contMDiff₂ (diffeomorph_right G) 0 0 t)
    · exact (congrArg (fun v => tangentMap _ _ (diffeomorph G) (tangentMap _ _ _ v))
        (coreLink_band t (0 : Fin 1))).trans (tangentMap_coreRibbon G
          Canon.LensSpace.contMDiff_left h.contMDiff₁ (diffeomorph_left G) 0 0 t)
  · rw [sweep_cores, bandSet_append, union_comm, ← bandSet_append, sweep_turning]
    exact (isBandFamily_cores h).2.symm

end Published2.Links.LensCores
