/-
The small triangle at a crossing in a tunnel of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleShearedRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleWindowRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.PolarLocalDiffeomorph

/-!
# The small triangle in a tunnel

Over the core of a tunnel the wave of the first family and the translate of the second differ by
a sine about the corner angle, so they part there with positive slope and nowhere else within a
half turn.  With the radius of a lower circle they bound a triangle in the middle half of the
band, over less than a half turn.

## Main definitions

* `KnotFloer.SurgeryFormula.cornerAngle`: the angle of the corners in the tunnels.

## Main results

* `KnotFloer.SurgeryFormula.exists_tunnel_region`: the triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold FurtherProofs.RationalSurgery.Manifold Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The angle at which the translate rises through the wave of phase `φ`. -/
def cornerAngle (φ : ℝ) : ℝ :=
  Real.arctan (Real.sin φ / (2 - Real.cos φ))

/-- The translate less the wave is a positive multiple of the sine about the corner angle. -/
theorem exists_translateHeight_sub_shiftHeight (φ : ℝ) :
    ∃ A > 0, ∀ s, translateHeight s - shiftHeight φ s = A * Real.sin (s - cornerAngle φ) := by
  have h2 : 0 < 2 - Real.cos φ := by linarith [Real.cos_le_one φ]
  have hc := Real.cos_arctan_pos (Real.sin φ / (2 - Real.cos φ))
  refine ⟨(2 - Real.cos φ) / (8 * Real.cos (cornerAngle φ)), div_pos h2 (by
    rw [cornerAngle]; linarith), fun s => ?_⟩
  have ht : Real.sin (cornerAngle φ) * (2 - Real.cos φ) =
      Real.cos (cornerAngle φ) * Real.sin φ := by
    rw [cornerAngle, ← Real.tan_mul_cos hc.ne', Real.tan_arctan]
    field_simp
  rw [translateHeight, shiftHeight, Real.sin_add, Real.sin_sub, div_mul_eq_mul_div,
    eq_div_iff (by rw [cornerAngle]; linarith)]
  linear_combination Real.cos s * ht

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {t : ℕ} {F : WindingFrame S (t + 1)}

omit [PreconnectedSpace S] in
/-- A radius of a lower circle is a strand of slope zero in coordinates sheared by a height. -/
theorem exists_isStrand_radius (j i : Fin (t + 1)) {f : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hx : x ∈ F.level j i) (hf : r + |f x| < 1) {e : ℝ} (he : 0 < e)
    (hfb : ∀ s, |f s| + r ≤ 1) :
    ∃ η ≤ e, IsStrand (fun p => F.band j (p.1, p.2 + f p.1)) F.lower i x η r 0 fun _ => x := by
  have hrad := F.isRadial j
  have hlow : IsCurveFamily F.lower := F.isCurveFamily_lower
  have hmem : ∀ {u : ℝ}, |u| < 1 → F.band j (x, u) ∈ range (F.lower i) := fun hu =>
    (hrad.mem_iff i (x, _) hu).2 hx
  obtain ⟨η, hη, hiso⟩ : ∃ η > 0, ∀ s, |s - x| < η → ∀ k, s ∈ F.level j k → s = x := by
    have hev : ∀ᶠ s in 𝓝 x, ∀ k, s ∈ F.level j k → s = x := eventually_all.2 fun k => by
      rcases eq_or_ne k i with rfl | hk
      · exact hrad.discrete k x hx
      · have hout : F.band j (x, 0) ∉ range (F.lower k) := fun h =>
          disjoint_left.1 (F.lower_disjoint hk) h (hmem (by simp))
        filter_upwards [((F.isBand j).contMDiff.continuous.comp (by fun_prop :
          Continuous fun s : ℝ => (s, (0 : ℝ)))).continuousAt.preimage_mem_nhds
          ((isCompact_range (hlow.continuous k)).isClosed.isOpen_compl.mem_nhds hout)] with s hs h
        exact absurd ((hrad.mem_iff k (s, 0) (by simp)).2 h) hs
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨η, hη, fun s hs => h (by rwa [Real.dist_eq])⟩
  refine ⟨min η e, min_le_right _ _,
    { width_pos := lt_min hη he
      height_pos := hr
      zero := rfl
      near := fun _ _ => by simpa using lt_min hη he
      differentiableAt := fun t _ => differentiableAt_const x
      deriv_le := fun t _ => by simp
      deriv_continuousOn := by simp [continuousOn_const]
      mem := fun t ht => hmem (by
        obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |f x|)
        exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      only := fun p hp hp' hp'' => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hp''
        obtain ⟨h1, h2⟩ := abs_lt.1 hp'
        obtain ⟨h3, h4⟩ := abs_le.1 (le_refl |f p.1|)
        exact hiso p.1 (hp.trans_le (min_le_left _ _)) k
          ((hrad.mem_iff k (p.1, p.2 + f p.1) (abs_lt.2
            ⟨by linarith [hfb p.1], by linarith [hfb p.1]⟩)).1 hk)
      velocity := fun t ht u hu => ?_ }⟩
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |f x|)
  have habs : |t + f x| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨q, hq0, hqc, hqn, hqv⟩ :=
    exists_bandPath (F.isBand j) (F.lower_isSmoothEmbedding i) (p := (x, t + f x)) habs hu
  have hqd : HasDerivAt q (deriv q ψ) ψ := (hqc.differentiableAt (by simp)).hasDerivAt
  have hfst : ∀ᶠ z in 𝓝 ψ, (q z).1 = x := by
    have hfst' : ∀ᶠ z in 𝓝 ψ, |(q z).1 - x| < η :=
      ((continuous_fst.continuousAt.comp hqd.continuousAt).sub continuousAt_const).abs
        |>.eventually_lt_const (by simpa [hq0] using hη)
    have hsnd : ∀ᶠ z in 𝓝 ψ, |(q z).2| < 1 :=
      (continuous_snd.continuousAt.comp hqd.continuousAt).abs.eventually_lt_const
        (by simpa [hq0] using habs)
    filter_upwards [hqn, hfst', hsnd] with z hz hz1 hz2
    exact hiso _ hz1 i ((hrad.mem_iff i (q z) hz2).1 (hz ▸ mem_range_self _))
  have hd1 : (deriv q ψ).1 = 0 :=
    ((hasFDerivAt_fst (p := q ψ)).comp_hasDerivAt ψ hqd).unique
      ((hasDerivAt_const ψ x).congr_of_eventuallyEq hfst)
  have hμ : (deriv q ψ).2 ≠ 0 := fun h0 => by
    have := hlow.velocity_ne_zero i (Circle.exp ψ)
    rw [hqv.self_of_nhds, show deriv q ψ = 0 from Prod.ext hd1 h0, map_zero] at this
    exact this rfl
  refine ⟨fun z => (x, (q (ψ + z)).2 - f x), (deriv q ψ).2, hμ, ?_, by simp [hq0], ?_⟩
  · have h : HasDerivAt (fun z => (q (ψ + z)).2) (deriv q ψ).2 0 := by
      have hs : HasDerivAt (fun z => q (ψ + z)) (deriv q ψ) 0 :=
        HasDerivAt.comp_const_add ψ 0 (by rwa [add_zero])
      exact (hasFDerivAt_snd (p := q (ψ + 0))).comp_hasDerivAt
        (f := fun z => q (ψ + z)) 0 hs
    refine ((hasDerivAt_const (0 : ℝ) x).prodMk (h.sub_const (f x))).congr_deriv ?_
    simp
  · filter_upwards [((continuous_const_add ψ).tendsto' 0 ψ (add_zero ψ)).eventually
      (hqn.and hfst)] with z ⟨hz, hzx⟩
    rw [← Circle.exp_add, hz, comp_apply]
    simp [← hzx]

/-- **The small triangle in a tunnel** at a crossing of the wave with a lower circle: it lies over
less than a half turn of the middle half of the band. -/
theorem exists_tunnel_region {φ : ℝ} (hφ : IsShiftPhase F φ) (γ δ : Circle → S) {j i : Fin (t + 1)}
    (hj : j ≠ F.μ) {u : Circle} (hu : shiftedFamily F φ γ j u ∈ range (F.lower i)) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φc : OpenPartialHomeomorph S ℂ) (L R : ℝ),
      HS.IsTranslateRegion (circleSet F.lower) (F.lower i) (shiftedFamily F φ γ j)
        (fractionalFamily F δ j) K E Φ Ψ φc ∧
      R - L < π ∧ K ⊆ F.band j '' (Icc L R ×ˢ Ioo (-(1 / 2)) (1 / 2)) ∧
      Ψ (-Complex.I) = shiftedFamily F φ γ j u ∧
      Ψ (-1) = shiftedFamily F φ γ j (Circle.exp (cornerAngle φ)) ∧
      Ψ Complex.I = fractionalFamily F δ j u := by
  set β := cornerAngle φ
  obtain ⟨A, hA, hdiff⟩ := exists_translateHeight_sub_shiftHeight φ
  obtain ⟨hf, hfp, hfb⟩ := shiftHeight_spec φ
  obtain ⟨hg, hgp, hgb⟩ := translateHeight_spec
  -- the representative of the crossing next to the corner
  obtain ⟨x, hxI, rfl⟩ : ∃ x ∈ Ico (β - π) (β - π + 2 * π), Circle.exp x = u := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    refine ⟨toIcoMod Real.two_pi_pos (β - π) s, toIcoMod_mem_Ico _ _ _, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (β - π) s, by push_cast; ring⟩
  rw [shiftedFamily_exp φ γ hj] at hu
  have hx : x ∈ F.level j i :=
    ((F.isRadial j).mem_iff i (_, _) ((hfb x).trans_lt (by norm_num))).1 hu
  have hoff : ∀ s, Real.sin (s - β) = 0 → s ≠ x := fun s hs e => by
    refine hφ.meet_off j i x hj ?_ hx
    have := hdiff x
    rw [← e, hs, mul_zero, e] at this
    linarith
  have hxβ : x ≠ β := fun e => hoff β (by simp) e.symm
  have hxl : β - π < x := hxI.1.lt_of_ne (hoff _ (by simp [Real.sin_neg]))
  have hxr : x < β + π := by linarith [hxI.2]
  have hdist : 0 < |x - β| ∧ |x - β| < π :=
    ⟨abs_pos.2 (sub_ne_zero.2 hxβ), abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨η, hη, hσ⟩ := exists_isStrand_radius j i (f := shiftHeight φ) (x := x) (r := 1 / 2)
    (by norm_num) hx (by linarith [hfb x]) (e := min |x - β| (π - |x - β|) / 2)
    (half_pos (lt_min hdist.1 (by linarith))) fun s => by linarith [hfb s]
  have hη0 := hσ.width_pos
  have hη1 : η < |x - β| ∧ η < π - |x - β| :=
    ⟨by linarith [min_le_left |x - β| (π - |x - β|), hdist.1],
      by linarith [min_le_right |x - β| (π - |x - β|), hdist.2]⟩
  set L := min (x - η) β
  set R := max (x + η) β
  have hLR : β - π < L ∧ R < β + π ∧ R - L < π := by
    rcases le_or_gt x β with h | h
    · rw [abs_of_nonpos (by linarith)] at hη1
      refine ⟨lt_min (by linarith) (by linarith [Real.pi_pos]),
        max_lt (by linarith) (by linarith [Real.pi_pos]), ?_⟩
      have : R ≤ β := max_le (by linarith) le_rfl
      have : x - η ≤ L := le_min le_rfl (by linarith)
      linarith
    · rw [abs_of_pos (by linarith)] at hη1
      refine ⟨lt_min (by linarith) (by linarith [Real.pi_pos]),
        max_lt (by linarith) (by linarith [Real.pi_pos]), ?_⟩
      have : β ≤ L := le_min (by linarith) le_rfl
      have : R ≤ x + η := max_le le_rfl (by linarith)
      linarith
  set h : ℝ → ℝ := fun s => translateHeight s - shiftHeight φ s with hh
  have hhs : ∀ s, h s = A * Real.sin (s - β) := hdiff
  have hhb : ∀ s, |h s| ≤ 3 / 8 := fun s =>
    (abs_sub _ _).trans (by linarith [hfb s, hgb s])
  set G : ℝ × ℝ → S := fun p => F.band j (p.1, p.2 + shiftHeight φ p.1) with hGdef
  set H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + shiftHeight φ p.1)
  have hH1 : ∀ {p : ℝ × ℝ}, |p.2| < 3 / 4 → |(H p).2| < 1 := fun {p} hp => by
    have := abs_add_le p.2 (shiftHeight φ p.1)
    linarith [hfb p.1]
  have hfd : ∀ s, HasDerivAt (shiftHeight φ) (deriv (shiftHeight φ) s) s :=
    fun s => (hf.differentiable (by simp) s).hasDerivAt
  have hHd : ∀ p : ℝ × ℝ, HasFDerivAt H ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        deriv (shiftHeight φ) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add ((hfd p.1).comp_hasFDerivAt p hasFDerivAt_fst))
  have hHloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ H p := fun p => by
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun y =>
      (contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))).contDiffAt) (hHd p) ?_
    refine ⟨fun v w e => ?_,
      fun v => ⟨(v.1, v.2 - deriv (shiftHeight φ) p.1 * v.1), ?_⟩⟩
    · simp [Prod.ext_iff] at e
      obtain ⟨e1, e2⟩ := e
      exact Prod.ext e1 (by rw [e1] at e2; linarith)
    · simp
  have hinj : ∀ {p p' : ℝ × ℝ}, |p.2| < 3 / 4 → |p'.2| < 3 / 4 → G p = G p' → p.2 = p'.2 := by
    intro p p' hp hp' e
    obtain ⟨e2, k, hk⟩ := (F.isBand j).injective (H p) (H p') (hH1 hp) (hH1 hp') e
    simp only [H] at e2 hk
    rw [show p.1 = p'.1 + k * (2 * π) by linarith, hfp.int_mul k] at e2
    linarith
  have hγ : ∀ s, shiftedFamily F φ γ j (Circle.exp s) = G (s, 0) := fun s => by
    rw [shiftedFamily_exp φ γ hj]
    simp [hGdef]
  have hδ : ∀ s, fractionalFamily F δ j (Circle.exp s) = G (s, h s) := fun s => by
    rw [fractionalFamily_exp δ hj]
    simp [hGdef, hh]
  obtain ⟨K, E, Φ, Ψ, φc, hR, hK, hm, hI, h1⟩ := exists_windowRegion (G := G) (lo := β - π)
    (hi := β + π) (L := L) (R := R) (ρ := 3 / 4)
    (fun p hp => (hHloc p).comp _ _ ((F.isBand j).isLocalDiffeomorphAt _ (hH1 (abs_lt.2 hp.2))))
    (fun p hp p' hp' e => by
      have e' := (F.isBand j).eq_of_abs_lt (hH1 (abs_lt.2 hp.2)) (hH1 (abs_lt.2 hp'.2))
        (p := H p) (q := H p') e (abs_lt.2
          ⟨by simp only [H]; linarith [hp.1.1, hp'.1.2], by
            simp only [H]; linarith [hp.1.2, hp'.1.1]⟩)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      exact Prod.ext e1 (by rw [e1] at e2; linarith))
    (fun p hp => by
      have hb := (F.isBand j).contMDiff.mdifferentiableAt (x := H p) (by simp)
      have hd := (hHd p).hasMFDerivAt
      show 0 < HS.bandArea (F.band j ∘ H) ((F.band j ∘ H) p) p
      rw [bandArea_self (hb.comp p hd.mdifferentiableAt)]
      have e : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band j ∘ H) p = (bandDeriv (F.band j) (H p)).comp _ :=
        (hb.hasMFDerivAt.comp p hd).mfderiv
      rw [e]
      show 0 < signedArea (bandDeriv (F.band j) (H p) _) (bandDeriv (F.band j) (H p) _)
      rw [FloerAnalysis.Isotopy.signedArea_map]
      refine mul_pos ?_ (F.band_pos j (H p) (hH1 (abs_lt.2 hp.2)))
      show (0 : ℝ) < 1 * (1 + deriv (shiftHeight φ) p.1 * 0) -
        (0 + deriv (shiftHeight φ) p.1 * 1) * 0
      norm_num)
    hLR.1 hLR.2.1 F.isCurveFamily_lower hσ (by norm_num)
    (fun s hs => ⟨(min_le_left _ _).trans hs.1, hs.2.trans (le_max_left _ _)⟩)
    (θ := β) ⟨min_le_right _ _, le_max_right _ _⟩ hη1.1 (h := h)
    ((hg.sub hf).of_le (by simp)) (by simp [hhs])
    (by
      rw [show h = fun s => A * Real.sin (s - β) from funext hhs,
        (((Real.hasDerivAt_sin (β - β)).comp_sub_const β β).const_mul A).deriv]
      simpa using hA)
    (fun s hs hne => by
      rw [hhs, mul_left_comm]
      refine mul_pos hA ?_
      rcases lt_or_gt_of_ne hne with h | h
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (Real.sin_neg_of_neg_of_neg_pi_lt
          (sub_neg.2 h) (by linarith [hs.1, hLR.1]))
      · exact mul_pos (sub_pos.2 h) (Real.sin_pos_of_pos_of_lt_pi
          (sub_pos.2 h) (by linarith [hs.2, hLR.2.1])))
    (fun s _ => (hhb s).trans_lt (by norm_num)) (fun s _ => by simp)
    (β := shiftedFamily F φ γ j) (γ := fractionalFamily F δ j)
    (fun s _ => HS.runsAlong_of_graph (w := fun _ => (0 : ℝ)) (Eventually.of_forall hγ)
      (hasDerivAt_const s 0))
    (fun s _ => HS.runsAlong_of_graph (Eventually.of_forall hδ)
      ((((hg.sub hf).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero
        s).hasDerivAt))
    (fun p hp hpγ => by
      obtain ⟨v, hv⟩ := hpγ
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      rw [hγ] at hv
      exact (hinj (p := (s, 0)) (by norm_num) ((abs_lt.2 hp.2).trans (by norm_num)) hv).symm)
    (fun p hp hpδ => by
      obtain ⟨v, hv⟩ := hpδ
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      rw [hδ] at hv
      have hp2 : |p.2| < 3 / 4 := (abs_lt.2 hp.2).trans (by norm_num)
      have hs2 : |((s, h s) : ℝ × ℝ).2| < 3 / 4 := (hhb s).trans_lt (by norm_num)
      have e := hinj hs2 hp2 hv
      obtain ⟨-, k, hk⟩ := (F.isBand j).injective (H (s, h s)) (H p) (hH1 hs2) (hH1 hp2) hv
      simp only [H] at hk
      simp only at e
      rw [← e, show s = p.1 + k * (2 * π) by linarith, hh]
      simp only
      rw [hgp.int_mul k, hfp.int_mul k])
    (p₁ := (x, h x)) (by simpa using hη0) ((hhb x).trans_lt (by norm_num))
    ((F.isRadial j).mem_iff i _ (hH1 ((hhb x).trans_lt (by norm_num))) |>.2 hx)
    ⟨_, hδ x⟩
  refine ⟨K, E, Φ, Ψ, φc, L, R, hR, hLR.2.2, fun p hp => ?_, hm.trans (hγ x).symm,
    h1.trans (hγ β).symm, hI.trans (hδ x).symm⟩
  obtain ⟨y, ⟨hy1, hy2, -⟩, rfl⟩ := hK hp
  refine ⟨H y, ⟨hy1, abs_lt.1 ?_⟩, rfl⟩
  have hh' : |h y.1| < 3 / 8 := by
    obtain ⟨hφ0, hφ1⟩ := hφ.mem
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ1⟩
    have e : 8 * h y.1 =
        (2 - Real.cos φ) * Real.sin y.1 - Real.sin φ * Real.cos y.1 := by
      simp only [hh, translateHeight, shiftHeight, Real.sin_add]
      ring
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    have e' : h y.1 = ((2 - Real.cos φ) * Real.sin y.1 - Real.sin φ * Real.cos y.1) / 8 := by
      linarith
    rw [e']
    nlinarith [sq_nonneg ((2 - Real.cos φ) * Real.cos y.1 + Real.sin φ * Real.sin y.1),
      Real.sin_sq_add_cos_sq y.1, Real.sin_sq_add_cos_sq φ]
  have := abs_add_le y.2 (shiftHeight φ y.1)
  simp only [H]
  linarith [hfb y.1]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
