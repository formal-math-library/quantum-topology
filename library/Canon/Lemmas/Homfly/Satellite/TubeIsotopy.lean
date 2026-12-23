/-
Isotopic framed links have isotopic satellites.
-/
import Canon.Lemmas.Homfly.Satellite.TubeUnique
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Satellites of isotopic framed links

Along a smooth family of framed links the linear charts of `Homfly.tubeChart` depend smoothly on
the time, so after one squeeze they form a path of embeddings, whose two ends are tubular families
of the first and of the last link.

## Main results

* `Homfly.IsTubularFamily.mk_push_eq_of_isotopicB`,
  `Homfly.IsTubularFamily.pushMap_eq_of_isotopicB`:
  satellites with isotopic companions are isotopic.
-/

noncomputable section

namespace Homfly

open Set Function Filter Annulus
open Braid.ClosedBraid (cyl)
open scoped ContDiff Topology

/-- A smooth periodic function of a time and of the angle is smooth off the origin. -/
theorem contDiffAt_periodic_arg_param {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ u, Periodic (fun t => g (u, t)) (2 * Real.pi)) {q : ℝ × ℂ} (hw : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun r : ℝ × ℂ => g (r.1, Complex.arg r.2)) q := by
  have hm : q.2 * (starRingEnd ℂ) q.2 ∈ Complex.slitPlane := by
    rw [Complex.mul_conj]
    exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hw)
  have hc : ContDiff ℝ ∞ fun r : ℝ × ℂ => r.2 * (starRingEnd ℂ) q.2 :=
    contDiff_snd.mul contDiff_const
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℂ =>
      g (r.1, Complex.arg (r.2 * (starRingEnd ℂ) q.2) + Complex.arg q.2)) q :=
    hg.contDiffAt.comp q (contDiffAt_fst.prodMk
      (((Braid.ClosedBraid.contDiffAt_arg_of_mem_slitPlane hm).comp q hc.contDiffAt).add
        contDiffAt_const))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(Complex.isOpen_slitPlane.preimage hc.continuous).mem_nhds hm] with r hr
  have hr0 : r.2 ≠ 0 := fun h => by simp [h] at hr
  have e : (Complex.arg (r.2 * (starRingEnd ℂ) q.2) + Complex.arg q.2 : Real.Angle) =
      (Complex.arg r.2 : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hr0 (by simpa using hw), Complex.arg_conj_coe_angle]
    abel
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  rw [eq_add_of_sub_eq hk, show 2 * Real.pi * k + Complex.arg r.2 =
    Complex.arg r.2 + k * (2 * Real.pi) by ring]
  exact ((hp r.1).int_mul k (Complex.arg r.2)).symm

/-- The linear charts of a smooth family of framed curves depend smoothly on the time and the
point. -/
theorem contDiffAt_tubeChart_param {γ f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 q.2) (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2)
    (hγp : ∀ u, Periodic (γ u) (2 * Real.pi)) (hfp : ∀ u, Periodic (f u) (2 * Real.pi))
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : 0 < axisDist q.2) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × EuclideanSpace ℝ (Fin 3) => tubeChart (γ r.1) (f r.1) r.2) q := by
  have hd : ContDiff ℝ ∞ fun r : ℝ × ℝ => deriv (γ r.1) r.2 := by
    have e : (fun r : ℝ × ℝ => deriv (γ r.1) r.2) =
        fun r => fderiv ℝ (fun q : ℝ × ℝ => γ q.1 q.2) r (0, 1) := by
      funext r
      exact (((hγ.differentiable (by simp)) r).hasFDerivAt.comp_hasDerivAt r.2
        ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id' r.2))).deriv
    rw [e]
    exact ((contDiff_infty_iff_fderiv.1 hγ).2).clm_apply contDiff_const
  have hN : ContDiff ℝ ∞ fun r : ℝ × ℝ => tubeNormal (γ r.1) (f r.1) r.2 := by
    refine (contDiff_piLp 2).2 fun i => ?_
    have h : ∀ j, ContDiff ℝ ∞ (fun r : ℝ × ℝ => deriv (γ r.1) r.2 j) ∧
        ContDiff ℝ ∞ fun r : ℝ × ℝ => f r.1 r.2 j := fun j =>
      ⟨(contDiff_piLp 2).1 hd j, (contDiff_piLp 2).1 hf j⟩
    fin_cases i <;> simp [tubeNormal, cross_apply]
    exacts [((h 1).1.mul (h 2).2).sub ((h 2).1.mul (h 1).2),
      ((h 2).1.mul (h 0).2).sub ((h 0).1.mul (h 2).2),
      ((h 0).1.mul (h 1).2).sub ((h 1).1.mul (h 0).2)]
  have hs : ContDiff ℝ ∞ shadow := by
    rw [show shadow = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
      funext q; apply Complex.ext <;> simp [shadow]]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 0)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 1)).mul contDiff_const)
  have hw : (q.1, shadow q.2).2 ≠ 0 := by
    show shadow q.2 ≠ 0
    rw [← norm_pos_iff, norm_shadow, sq, sq]
    exact hq
  have hpol : ∀ {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ g →
      (∀ u, Periodic (fun t => g (u, t)) (2 * Real.pi)) →
      ContDiffAt ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 3) =>
        g (r.1, Complex.arg (shadow r.2))) q := fun {g} hg hp =>
    (contDiffAt_periodic_arg_param hg hp hw).comp (f := fun r : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (r.1, shadow r.2)) q (contDiffAt_fst.prodMk (hs.comp contDiff_snd).contDiffAt)
  have hρ : ContDiffAt ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 3) => axisDist r.2) q :=
    ContDiffAt.sqrt (by fun_prop) (by rw [← axisDist_mul_self]; positivity)
  exact ((hpol hγ hγp).add ((hρ.sub contDiffAt_const).smul
    (hpol hN fun u => periodic_tubeNormal (hγp u) (hfp u)))).add
      (ContDiffAt.smul (((contDiff_piLp 2).1 contDiff_snd 2).contDiffAt) (hpol hf hfp))

namespace IsTubularFamily

variable {k : ℕ} {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
  {E E' : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

section

variable {G : ℝ → Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {F : Set ℂ}
  (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun i p.2)
  (hGf : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing i p.2)
  (hF : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, (G u).toFun i θ ∈ thickening F)
include hG hGf hF

/-- Along a smooth family of framed links there is, after one squeeze, a path of embeddings whose
maps at each time are a tubular family of the link of that time. -/
theorem exists_isEmbeddingPath_of_family :
    ∃ H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsEmbeddingPath region F H ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsTubularFamily (G u) fun i => H i u := by
  let P : Fin k → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i q => tubeChart ((G q.1).toFun i) ((G q.1).framing i) q.2
  let C : Set (EuclideanSpace ℝ (Fin 3)) := range fun θ => cyl (3 / 2, 0) θ
  have haxis : ∀ θ, 0 < axisDist (cyl (3 / 2, 0) θ) := fun θ => by
    rw [axisDist_cyl (by norm_num)]; norm_num
  have hPs : ∀ i q, 0 < axisDist q.2 → ContDiffAt ℝ ∞ (P i) q := fun i q hq =>
    contDiffAt_tubeChart_param (γ := fun u => (G u).toFun i) (f := fun u => (G u).framing i)
      (hG i) (hGf i) (fun u => (G u).periodic' i) (fun u => (G u).periodic_framing' i) hq
  have hd : ∀ u i t, deriv ((G u).toFun i) t ≠ 0 := fun u i t h => (G u).mfderiv_ne_zero' i t (by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl))
  have hcore : ∀ i u θ, P i (u, cyl (3 / 2, 0) θ) = (G u).toFun i θ ∧
      fderiv ℝ (fun x => P i (u, x)) (cyl (3 / 2, 0) θ) vertical = (G u).framing i θ ∧
      0 < (fderiv ℝ (fun x => P i (u, x)) (cyl (3 / 2, 0) θ)).det := fun i u θ =>
    ⟨by simp [P, tubeChart_cyl ((G u).periodic' i) ((G u).periodic_framing' i)],
      fderiv_tubeChart_core (contMDiff_iff_contDiff.1 ((G u).contMDiff' i))
        ((G u).contDiff_framing' i) ((G u).periodic' i) ((G u).periodic_framing' i) θ (hd u i θ)
        ((G u).not_tangent' i θ)⟩
  obtain ⟨V, hV, hKV, hinj⟩ := exists_injOn_paramMaps (C := C) (P := P) isCompact_core
    (fun i q hq => by obtain ⟨θ, hθ⟩ := hq; exact hPs i q (hθ ▸ haxis θ))
    (fun i u _ p hp => by obtain ⟨θ, rfl⟩ := hp; exact (hcore i u θ).2.2.ne')
    (fun u _ i j p hp q hq e => by
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      simp only [(hcore _ _ _).1] at e
      obtain ⟨rfl, m, hm⟩ := (G u).injective' i j a b e
      dsimp only
      rw [show a = b + m * (2 * Real.pi) by linarith, Braid.ClosedBraid.cyl_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩)
  let T : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 < axisDist p ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
    (i, u, p) ∈ V ∧ 0 < (fderiv ℝ (fun x => P i (u, x)) p).det ∧ P i (u, p) ∈ thickening F}
  have hT : C ⊆ interior T := by
    rintro _ ⟨θ, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 0 < axisDist p} :=
      isOpen_lt continuous_const (show Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
        Real.sqrt (p 0 * p 0 + p 1 * p 1) by fun_prop)
    have h : ∀ᶠ p in 𝓝 (cyl (3 / 2, 0) θ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
        (i, u, p) ∈ V ∧ 0 < (fderiv ℝ (fun x => P i (u, x)) p).det ∧
          P i (u, p) ∈ thickening F := by
      refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually ?_
      intro u hu
      rw [nhds_swap (cyl (3 / 2, 0) θ) u, eventually_map]
      have hdc : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (fderiv ℝ (fun x => P i (q.1, x)) q.2).det) (u, cyl (3 / 2, 0) θ) := by
        have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (fderiv ℝ (P i) q).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (u, cyl (3 / 2, 0) θ) :=
          (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
            (ℝ × EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).flip
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).continuous.continuousAt).comp
            ((hPs i (u, _) (haxis θ)).fderiv_right (m := 0) (by simp)).continuousAt
        refine (ContinuousLinearMap.continuous_det.continuousAt.comp h1).congr ?_
        filter_upwards [(isOpen_univ.prod hopen).mem_nhds
          (show (u, cyl (3 / 2, 0) θ) ∈ univ ×ˢ {p : EuclideanSpace ℝ (Fin 3) | 0 < axisDist p}
            from ⟨mem_univ u, haxis θ⟩)] with q hq
        have hx := HasFDerivAt.comp (g := P i) (f := Prod.mk q.1) q.2
          ((hPs i q hq.2).differentiableAt (by simp)).hasFDerivAt
          (hasFDerivAt_prodMk_right q.1 q.2)
        rw [comp_apply, show (fun x => P i (q.1, x)) = P i ∘ Prod.mk q.1 from rfl, hx.fderiv]
      filter_upwards [(hV.preimage (Continuous.prodMk_right i)).mem_nhds
          (hKV ⟨mem_univ i, hu, mem_range_self θ⟩),
        hdc.eventually (lt_mem_nhds (hcore i u θ).2.2),
        (hPs i (u, _) (haxis θ)).continuousAt.eventually_mem
          ((isOpen_thickening F).mem_nhds ((hcore i u θ).1.symm ▸ hF i u hu θ))] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hopen.mem_nhds (haxis θ), h] with p h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hδT⟩ := isCompact_core.exists_thickening_subset_open isOpen_interior hT
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3 * ε ≤ δ :=
    ⟨min 1 (δ / 3), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right (1 : ℝ) (δ / 3); linarith⟩
  have hσ := isEmbeddingFamily_coreSqueeze hε hε1
  have hσT : ∀ p ∈ thickening region, coreSqueeze ε p ∈ T := fun p hp =>
    interior_subset (hδT (Metric.thickening_mono hεδ _ (coreSqueeze_mem_thickening hε hp)))
  have htube : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTubularFamily (G u) fun i => (fun x => P i (u, x)) ∘ coreSqueeze ε := fun u hu =>
    isTubularFamily_comp_coreSqueeze (W := fun _ => T) hε hε1 (fun _ => hσT)
      (fun i p hp => ⟨(hPs i (u, p) hp.1).comp p (contDiffAt_const.prodMk contDiffAt_id),
        (hp.2 i u hu).2.1⟩)
      (fun i j p hp q hq e => by
        have h := hinj (hp.2 i u hu).1 (hq.2 j u hu).1 (Prod.ext rfl e)
        exact ⟨congrArg Prod.fst h, congrArg (fun r => r.2.2) h⟩)
      fun i θ => ⟨(hcore i u θ).1, (hcore i u θ).2.1⟩
  exact ⟨fun i u => (fun x => P i (u, x)) ∘ coreSqueeze ε,
    ⟨fun i q hq => ((hPs i (q.1, coreSqueeze ε q.2) (hσT q.2 hq.2).1).comp q
      (contDiffAt_fst.prodMk ((hσ.contDiffAt 0 hq.2).comp q contDiffAt_snd))).contDiffWithinAt,
      fun u hu => ⟨(htube u hu).1.contDiffOn, (htube u hu).1.preservesAt, (htube u hu).1.eq_imp,
        fun i p hp => ((hσT p hp).2 i u hu).2.2⟩⟩, htube⟩

/-- Satellites along the first and the last link of a smooth family of framed links in a thickened
surface are isotopic there. -/
theorem mk_push_eq_of_family (hE : IsTubularFamily (G 0) E) (hE' : IsTubularFamily (G 1) E')
    (hEF : IsEmbeddingFamily (fun _ => region) F E)
    (hEF' : IsEmbeddingFamily (fun _ => region) F E') (D : Fin k → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hEF.push D) =
      Quot.mk _ (hEF'.push D) := by
  obtain ⟨H, hH, hT⟩ := exists_isEmbeddingPath_of_family hG hGf hF
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := hH.isEmbeddingFamily 0 m0
  have h1 := hH.isEmbeddingFamily 1 m1
  calc Quot.mk _ (hEF.push D) = Quot.mk _ (h0.push D) :=
        hE.mk_push_eq_of_isEmbeddingFamily (hT 0 m0) hEF h0 D
    _ = Quot.mk _ (h1.push D) := hH.mk_eq D _ _ (h0.points_pushUnion fun i => (D i).2)
        (h1.points_pushUnion fun i => (D i).2)
    _ = Quot.mk _ (hEF'.push D) := (hT 1 m1).mk_push_eq_of_isEmbeddingFamily hE' h1 hEF' D

end

/-- **Isotopy invariance.**  Satellites along tubular families of isotopic framed links are
isotopic. -/
theorem mk_push_eq_of_isotopicB (hE : IsTubularFamily L E) (hE' : IsTubularFamily L' E')
    (h : L.IsotopicB L') (D : Fin k → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (hE.1.push D) =
      Quot.mk _ (hE'.1.push D) := by
  obtain ⟨G, hG, hGf, rfl, rfl⟩ := h
  exact mk_push_eq_of_family hG hGf (fun _ _ _ _ => by simp [thickening]) hE hE' hE.1 hE'.1 D

/-- The maps of skeins along tubular families of isotopic framed links are equal. -/
theorem pushMap_eq_of_isotopicB (hE : IsTubularFamily L E) (hE' : IsTubularFamily L' E')
    (h : L.IsotopicB L') {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.pushMap hE.1 x v z = ClosedSkein.pushMap hE'.1 x v z := by
  have hc : hE.1.pushClass = hE'.1.pushClass :=
    funext fun q => hE.mk_push_eq_of_isotopicB hE' h _
  have hf : hE.1.pushFinsupp x v z = hE'.1.pushFinsupp x v z := by
    simp only [IsEmbeddingFamily.pushFinsupp, hc]
  exact MultilinearMap.ext fun P => by
    change hE.1.pushFinsupp x v z _ = hE'.1.pushFinsupp x v z _
    rw [hf]

end IsTubularFamily

end Homfly
