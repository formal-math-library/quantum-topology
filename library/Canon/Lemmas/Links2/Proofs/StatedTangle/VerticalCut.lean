/-
Framed curves and bands which cross a curve of the surface vertically.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Lemmas.Skein.NarrowTransverse
import Canon.Lemmas.Skein.Wall.ThinWidth
import Canon.Lemmas.Skein.Wall.WallBoxes

/-!
# Framed curves and bands across a cut

A surface is cut along a curve, and a tangle is cut with it when it crosses the curve
transversally, with vertical framing and at different heights.  For framed curves these are
conditions on the points over the curve, for bands they are conditions on some parametrisation.
Both agree: when the framing of a stated tangle points upwards over a closed set in the interior of
the surface, the bands along its curves can be chosen vertically transverse to the set if and only
if the curves cross it transversally at different heights.

## Main definitions and results

* `Published2.Links.StatedTangle.CrossesAtHeights C α`: the curves of the stated tangle `α` cross
  the set `C` transversally and at different heights.
* `Published2.Links.StatedTangle.exists_isVerticallyTransverse_iff`: the comparison.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {C : Set F}

/-- **Curves on a band cross transversally where the band does.**  A band which crosses `C × ℝ`
vertically and transversally is crossed by `C` transversally to every curve on the band whose
velocity is not vertical. -/
theorem isTransverseAtB_comp {b : ℝ × ℝ → F × ℝ} {D : Set (ℝ × ℝ)} {κ : ℝ → ℝ × ℝ} {t : ℝ}
    {w : ℝ × ℝ} (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel b D (κ t))
    (hp : (κ t).2 ∈ Icc (-1 : ℝ) 1) (hD₁ : ∀ᶠ x in 𝓝 (κ t).1, (x, (κ t).2) ∈ D)
    (hD₂ : ∀ s ∈ Icc (-1 : ℝ) 1, ((κ t).1, s) ∈ D) (hκ : HasDerivAt κ w t)
    (hκD : ∀ᶠ u in 𝓝 t, κ u ∈ D)
    (hv : (curveVelocity thickeningModel (fun u => b (κ u)) t : Vec3).1 ≠ 0)
    (h : IsVerticalCrossing (𝓡∂ 2) C b (κ t)) :
    IsTransverseAtB (𝓡∂ 2) C (fun u => (b (κ u)).1) t := by
  obtain ⟨hvert, -, U, hU, φ, hφ, hCU, d, hd, hder⟩ := h
  set L : ℝ × ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel b D (κ t)
  have hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel b D (κ t) L := hb.hasMFDerivWithinAt
  have hφ' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (b (κ t)).1 :=
    (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
  set M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (b (κ t)).1
  have hM : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ) φ (b (κ t)).1 M := hφ'.hasMFDerivAt
  set N : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp L
  have hN : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (b q).1) D (κ t) N :=
    (hasMFDerivAt_fst (b (κ t))).comp_hasMFDerivWithinAt (κ t) hL
  -- across the band the point of the surface does not move
  have h01 : N (0, 1) = 0 := by
    have h1 : HasFDerivWithinAt (fun s : ℝ => ((κ t).1, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
        (Icc (-1) 1) (κ t).2 := (hasFDerivAt_prodMk_right _ _).hasFDerivWithinAt
    have h2 := hN.comp (κ t).2 h1.hasMFDerivWithinAt hD₂
    have h3 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun _ : ℝ => (b (κ t)).1) (Icc (-1) 1) (κ t).2
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := hasMFDerivWithinAt_const _ _ _
    have h4 := (uniqueDiffOn_Icc (by norm_num) _ hp).uniqueMDiffWithinAt.eq
      (h2.congr_mono (fun s hs => (hvert s hs).symm) rfl subset_rfl) h3
    exact DFunLike.congr_fun h4 1
  -- along the curve
  have hφN : HasFDerivWithinAt (fun q => φ (b q).1) (M.comp N) D (κ t) :=
    (hM.comp_hasMFDerivWithinAt (κ t) hN).hasFDerivWithinAt
  have h10 : d = M (N (1, 0)) :=
    hder.unique (hφN.comp_hasDerivAt (κ t).1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) hD₁)
  have hw : N w = w.1 • N (1, 0) := by
    conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul, h01, smul_zero, add_zero]
  have hw0 : w.1 ≠ 0 := fun h0 => hv (by
    have h1 : HasMFDerivAt 𝓘(ℝ) thickeningModel (fun u => b (κ u)) t
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) :=
      (hL.comp t hκ.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
        (subset_refl (κ ⁻¹' D))).hasMFDerivAt hκD
    have h2 : (curveVelocity thickeningModel (fun u => b (κ u)) t : Vec3) = L w :=
      (DFunLike.congr_fun h1.mfderiv 1).trans (congrArg L (one_smul ℝ w))
    rw [h2]
    exact hw.trans (by rw [h0, zero_smul]))
  refine ⟨U, hU, φ, hφ, hCU, w.1 * d, mul_ne_zero hw0 hd, ?_⟩
  have h1 := hφN.comp_hasDerivAt t hκ hκD
  rw [ContinuousLinearMap.comp_apply, hw, map_smul, ← h10] at h1
  exact h1

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of the stated tangle `α` cross the set `C` of the surface transversally, and
different points of `α` over `C` have different heights. -/
structure CrossesAtHeights (C : Set F) (α : Canon.Skein.StatedTangle F) : Prop where
  loop : ∀ i t, (α.loop i t).proj.1 ∈ C →
    IsTransverseAtB (𝓡∂ 2) C (fun u => (α.loop i u).proj.1) t
  arc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∈ C →
    IsTransverseAtB (𝓡∂ 2) C (fun u => (α.arc j u).proj.1) t
  heights : ∀ p ∈ α.image, ∀ q ∈ α.image, p.1 ∈ C → q.1 ∈ C → p.2 = q.2 → p = q

variable {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- **The curves cross where the bands do**, when the framing points upwards there. -/
theorem IsBandsOf.crossesAtHeights [T2Space F] (h : IsBandsOf α T)
    (hC : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x)
    (hup : ∀ p ∈ α.support, p.proj.1 ∈ C → ∃ k > (0 : ℝ), p.vector = (0, k))
    (hT : T.IsVerticallyTransverse C) : CrossesAtHeights C α := by
  obtain ⟨c, a, hp, hTe, hl, ha⟩ := h
  obtain ⟨n, m, c', a', σ, hp', hTe', hc', ha', hh⟩ := hT
  obtain ⟨π, ρ, Φ, Ψ, -, -, hΦ, hΨ, hcΦ, haΨ⟩ := hp.exists_reparam hp'
    ((congrArg Prod.fst hTe).symm.trans (congrArg Prod.fst hTe'))
  have hvel : ∀ {v : Vec3} {p : FramedPoint F}, LinearIndependent ℝ ![v, p.vector] →
      (∃ k > (0 : ℝ), p.vector = (0, k)) → v.1 ≠ 0 := by
    rintro v p hi ⟨k, hk, e⟩ h0
    refine hk.ne' (LinearIndependent.pair_iff.1 hi k (-v.2) ?_).1
    rw [e]
    exact Prod.ext (by simp [h0]) (by simp [mul_comm])
  refine ⟨fun i t hi => ?_, fun j t ht hj => ?_, fun p hpα q hqα => ?_⟩
  · have e : (fun u => (α.loop i u).proj) = fun u => c' (π i) (Φ i (u, 0)) := funext fun u =>
      (hl i u).1.trans (hcΦ i u 0 (by simp)).symm
    have hi' : (c' (π i) (Φ i (t, 0))).1 ∈ C := congrFun e t ▸ hi
    have hv : (curveVelocity thickeningModel (fun u => c' (π i) (Φ i (u, 0))) t : Vec3).1 ≠ 0 :=
      hvel (e ▸ α.isTangleBand.loops.independent i t)
        (hup _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)) hi)
    have h2 : (Φ i (t, 0)).2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((hΦ i).abs_snd_le t 0 (by simp))
    have hκ : HasDerivAt (fun u => Φ i (u, 0)) (deriv (fun u => Φ i (u, 0)) t) t :=
      (((hΦ i).contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) t).hasDerivAt
    have h3 := isTransverseAtB_comp (D := univ) (κ := fun u => Φ i (u, 0))
      ((hp'.1.1.1 (π i)).mdifferentiable (by simp) _).mdifferentiableWithinAt h2 (by simp)
      (by simp) hκ (by simp) hv (hc' (π i) _ h2 hi')
    exact congrArg (fun γ : ℝ → F × ℝ => fun u => (γ u).1) e ▸ h3
  · have hj0 : ∀ b, endTime b ≠ t := by
      rintro b rfl
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (α.isTangleBand.end_boundary j b) (hC _ hj)
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne (hj0 false), ht.2.lt_of_ne' (hj0 true)⟩
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
    have hrect : ∀ u ∈ Icc (0 : ℝ) 1, (u, (0 : ℝ)) ∈ bandRect := fun u hu => ⟨hu, by simp⟩
    have e : (fun u => (α.arc j u).proj) =ᶠ[𝓝 t] fun u => a' (ρ j) (Ψ j (u, 0)) := by
      filter_upwards [hI] with u hu
      exact (ha j u hu).1.trans (haΨ j _ (hrect u hu)).symm
    have et : (α.arc j t).proj = a' (ρ j) (Ψ j (t, 0)) := e.self_of_nhds
    have hj' : (a' (ρ j) (Ψ j (t, 0))).1 ∈ C := et ▸ hj
    have hv : (curveVelocity thickeningModel (fun u => a' (ρ j) (Ψ j (u, 0))) t : Vec3).1 ≠ 0 := by
      refine hvel ?_ (hup _ (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)) hj)
      have h1 : (curveVelocity thickeningModel (fun u => a' (ρ j) (Ψ j (u, 0))) t : Vec3) =
          arcVelocity (fun u => (α.arc j u).proj) t := by
        rw [arcVelocity, mfderivWithin_of_mem_nhds hI, e.mfderiv_eq]
        rfl
      rw [h1]
      exact α.isTangleBand.independent j t ht
    have hm := (hΨ j).mapsTo (hrect t ht)
    have hΨt : (Ψ j (t, 0)).1 ∈ Ioo (0 : ℝ) 1 := by
      have h1 := (not_congr ((hΨ j).end_iff _ (hrect t ht))).2 (by simp [ht'.1.ne', ht'.2.ne])
      exact ⟨hm.1.1.lt_of_ne' fun h => h1 (.inl h), hm.1.2.lt_of_ne fun h => h1 (.inr h)⟩
    have hκ : HasDerivAt (fun u => Ψ j (u, 0)) (deriv (fun u => Ψ j (u, 0)) t) t :=
      (((hΨ j).contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn hrect).contDiffAt
        hI |>.differentiableAt (by simp)).hasDerivAt
    refine (isTransverseAtB_comp (D := bandRect) (κ := fun u => Ψ j (u, 0))
      ((hp'.1.2.1 (ρ j)).mdifferentiableOn (by simp) _ hm) hm.2 ?_
      (fun s hs => ⟨hm.1, hs⟩) hκ ?_ hv (ha' (ρ j) _ hm hj')).congr_of_eventuallyEq
        (e.fun_comp Prod.fst)
    · filter_upwards [Icc_mem_nhds hΨt.1 hΨt.2] with x hx
      exact ⟨hx, hm.2⟩
    · filter_upwards [hI] with u hu
      exact (hΨ j).mapsTo (hrect u hu)
  · have hmem : ∀ p ∈ α.image, p ∈ T.1.1 := by
      rw [hTe]
      rintro _ ⟨f, hf | hf, rfl⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hf
        exact .inl ⟨i, t, 0, by simp, (hl i t).1.symm⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hf
        exact .inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by simp⟩, (ha j t ht).1.symm⟩)
    exact hh p (hmem p hpα) q (hmem q hqα)

/-- **Bands can be chosen vertically transverse** to a closed set in the interior of the surface
when the framing points upwards over it and the curves cross it transversally at different
heights. -/
theorem CrossesAtHeights.exists_isBandsOf [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : CrossesAtHeights C α) (hCc : IsClosed C) (hC : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x)
    (hup : ∀ p ∈ α.support, p.proj.1 ∈ C → ∃ k > (0 : ℝ), p.vector = (0, k)) :
    ∃ T, IsBandsOf α T ∧ T.IsVerticallyTransverse C := by
  have hα := α.isTangleBand
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨c, a, hG, hc0, ha0, hcw, haw, hcv, hav⟩ := exists_isTangleGermFamily_vertical o
    (Φ := fun i p => α.loop i p.2) (Ψ := fun j p => α.arc j p.2)
    (fun i => (hα.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (hα.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ => (isTallTangle_of_isTangleBand hα).isMarkedCurves) (fun _ => hα.heights_ne)
    (hCc.preimage continuous_fst) (fun i _ t => hup _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
    fun j _ t ht => hup _ (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩))
  obtain ⟨w, hw, hp⟩ := hG.exists_pos_forall_isTangleParam_thinBand
  have hp₀ := hp 0 hz w hw le_rfl
  obtain ⟨⟨⟨hcs, hcper, -, hcinj, -⟩, has, -, hainj, habd, hdisj⟩, -⟩ := id hp₀
  have hcore : ∀ i t, thinBand w (c 0) i (t, 0) = (α.loop i t).proj := fun i t => by
    rw [thinBand_apply, mul_zero]
    exact hc0 0 i t
  have hcore' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, thinBand w (a 0) j (t, 0) = (α.arc j t).proj :=
    fun j t ht => by
      rw [thinBand_apply, mul_zero]
      exact ha0 0 j t ht
  have hthin : ∀ {k₀ : ℕ} {b : Fin k₀ → ℝ × ℝ → F × ℝ} {i : Fin k₀} {t : ℝ} {z : F × ℝ},
      (∃ k > (0 : ℝ), ∀ s, b i (t, s) = (z.1, z.2 + s * k)) →
      ∃ k > (0 : ℝ), ∀ s, thinBand w b i (t, s) = (z.1, z.2 + s * k) := by
    rintro k₀ b i t z ⟨k, hk, hb⟩
    exact ⟨w * k, mul_pos hw hk, fun s => by rw [thinBand_apply, hb]; ring_nf⟩
  have key : ∀ {b : ℝ × ℝ → F × ℝ} {γ : ℝ → F × ℝ} {t : ℝ}, (fun u => b (u, 0)) =ᶠ[𝓝 t] γ →
      (∃ k > (0 : ℝ), ∀ s, b (t, s) = ((γ t).1, (γ t).2 + s * k)) →
      IsTransverseAtB (𝓡∂ 2) C (fun u => (γ u).1) t → IsVerticalCrossing (𝓡∂ 2) C b (t, 0) := by
    rintro b γ t hb ⟨k, hk, hbk⟩ htr
    refine ⟨fun s _ => by simp only [hbk], fun s _ s' _ hss => ?_,
      htr.congr_of_eventuallyEq (hb.fun_comp Prod.fst)⟩
    simp only [hbk]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hss hk) _
  have hcl : ∀ i t, (α.loop i t).proj.1 ∈ C →
      IsVerticalCrossing (𝓡∂ 2) C (thinBand w (c 0) i) (t, 0) := fun i t hi =>
    key (.of_forall fun u => hcore i u) (hthin (hcv 0 hz i t hi)) (h.loop i t hi)
  have hIoo : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∈ C → t ∈ Ioo (0 : ℝ) 1 :=
    fun j t ht hj => by
      have hj0 : ∀ b, endTime b ≠ t := by
        rintro b rfl
        exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 (hα.end_boundary j b) (hC _ hj)
      exact ⟨ht.1.lt_of_ne (hj0 false), ht.2.lt_of_ne' (hj0 true)⟩
  have hal : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∈ C →
      IsVerticalCrossing (𝓡∂ 2) C (thinBand w (a 0) j) (t, 0) := fun j t ht hj => by
    refine key ?_ (hthin (hav 0 hz j t ht hj)) (h.arc j t ht hj)
    filter_upwards [Icc_mem_nhds (hIoo j t ht hj).1 (hIoo j t ht hj).2] with u hu
    exact hcore' j u hu
  set b : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → F × ℝ :=
    Sum.elim (thinBand w (c 0)) (thinBand w (a 0)) with hb
  have hmem : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, b l (t, 0) ∈ α.image := by
    rintro (i | j) t ht
    · exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), (hcore i t).symm⟩
    · exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), (hcore' j t ht).symm⟩
  have h0mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num⟩
  have hperk : ∀ i (k : ℤ) x s, thinBand w (c 0) i (x + k, s) = thinBand w (c 0) i (x, s) :=
    fun i k x s => by
      have := (show Function.Periodic (fun x => thinBand w (c 0) i (x, s)) 1 from
        fun y => hcper i y s).int_mul k x
      simpa using this
  obtain ⟨r, hr, hrA, hrB⟩ := exists_width_of_core (I := 𝓡∂ 2) (b := b) hCc
    (fun l => by
      cases l with
      | inl i => exact (hcs i).continuous.continuousOn
      | inr j => exact (has j).continuousOn)
    (fun l t ht htc => by
      cases l with
      | inl i => exact .inr (hcs i)
      | inr j =>
        have hI := hIoo j t ht (hcore' j t ht ▸ htc)
        exact .inl (prod_mem_nhds (Icc_mem_nhds hI.1 hI.2)
          (Icc_mem_nhds (by norm_num) (by norm_num))))
    (fun l => by
      cases l with
      | inl i => exact (hcs i).contMDiffOn
      | inr j => exact has j)
    (fun l t ht htc => by
      cases l with
      | inl i => exact hcl i t (hcore i t ▸ htc)
      | inr j => exact hal j t ht (hcore' j t ht ▸ htc))
    (fun l l' t ht t' ht' htc htc' hh s hs => by
      have he := h.heights _ (hmem l t ht) _ (hmem l' t' ht') htc htc' hh
      rcases l with i | j <;> rcases l' with i' | j'
      · obtain ⟨rfl, -, k, rfl⟩ := hcinj i i' t 0 t' 0 (by norm_num) (by norm_num) he
        exact (hperk i k t s).symm
      · exact absurd he (fun he => disjoint_left.1 hdisj ⟨i, t, 0, by norm_num, he⟩
          (mem_iUnion.2 ⟨j', _, h0mem ht', rfl⟩))
      · exact absurd he (fun he => disjoint_left.1 hdisj ⟨i', t', 0, by norm_num, rfl⟩
          (mem_iUnion.2 ⟨j, _, h0mem ht, he⟩))
      · obtain ⟨rfl, he'⟩ := hainj j j' _ (h0mem ht) _ (h0mem ht') he
        obtain rfl : t = t' := (Prod.ext_iff.1 he').1
        rfl)
  have hw' : 0 < r * w := mul_pos hr.1 hw
  have hle : r * w ≤ w := mul_le_of_le_one_left hw.le hr.2
  have hrw : r * w / w = r := mul_div_cancel_right₀ r hw.ne'
  have hthin' : ∀ {k₀ : ℕ} (b : Fin k₀ → ℝ × ℝ → F × ℝ) (i : Fin k₀) (q : ℝ × ℝ),
      thinBand (r * w) b i q = thinBand w b i (q.1, r * q.2) := fun b i q => by
    rw [thinBand_apply, thinBand_apply, ← mul_assoc, mul_comm w r]
  have hpt : ∀ p ∈ bandSystemSet (thinBand (r * w) (c 0)) (thinBand (r * w) (a 0)),
      ∃ l, ∃ q ∈ bandRect, p = b l (q.1, r * q.2) := by
    rintro p (⟨i, t, s, hs, rfl⟩ | hp₁)
    · refine ⟨.inl i, (Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        abs_le.1 hs⟩, (hthin' _ _ _).trans ?_⟩
      show thinBand w (c 0) i (t, r * s) = thinBand w (c 0) i (Int.fract t, r * s)
      rw [← hperk i ⌊t⌋ (Int.fract t), Int.fract_add_floor]
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp₁
      exact ⟨.inr j, q, hq, hthin' _ _ _⟩
  refine ⟨_, isBandsOf_thinBand (hG.isTangleGerm hz)
    (fun i t => ⟨(hc0 0 i t).symm, fun x y e => ?_⟩)
    (fun j t ht => ⟨(ha0 0 j t ht).symm, fun x y e => ?_⟩) hw' (hp 0 hz _ hw' hle),
    _, _, _, _, _, hp 0 hz _ hw' hle, rfl, fun i p hp2 hpC => ?_, fun j p hp2 hpC => ?_,
    fun p hpT q hqT hpC hqC hpq => ?_⟩
  · obtain ⟨z, h, h'⟩ := hcw 0 hz i t
    exact pos_of_vol o h h' e
  · obtain ⟨z, h, h'⟩ := haw 0 hz j t ht
    exact pos_of_vol o h h' e
  · refine isVerticalCrossing_thinBand_of_le hw' hle ?_
    rw [hrw]
    refine IsVerticalCrossing.of_periodic (k := -⌊p.1⌋) (hperk i _) ?_
    have e : p.1 + ((-⌊p.1⌋ : ℤ) : ℝ) = Int.fract p.1 := by
      rw [Int.cast_neg, ← sub_eq_add_neg]
      exact Int.self_sub_floor p.1
    rw [e]
    refine hrA (.inl i) (Int.fract p.1, p.2)
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp2⟩ ?_
    show (thinBand w (c 0) i (Int.fract p.1, r * p.2)).1 ∈ C
    rw [← hperk i ⌊p.1⌋ (Int.fract p.1), Int.fract_add_floor, ← hthin' (c 0) i p]
    exact hpC
  · refine isVerticalCrossing_thinBand_of_le hw' hle ?_
    rw [hrw]
    exact hrA (.inr j) p hp2
      ((congrArg (fun z : F × ℝ => z.1 ∈ C) (hthin' (a 0) j p)).mp hpC)
  · obtain ⟨l, x, hx, rfl⟩ := hpt p hpT
    obtain ⟨l', x', hx', rfl⟩ := hpt q hqT
    exact hrB l l' x hx x' hx' hpC hqC hpq

/-- **Framed curves and bands across a cut.**  When the framing of a stated tangle points upwards
over a closed set in the interior of the surface, there are bands along its curves which are
vertically transverse to the set if and only if the curves cross it transversally and at different
heights. -/
theorem exists_isVerticallyTransverse_iff [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hCc : IsClosed C) (hC : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x)
    (hup : ∀ p ∈ α.support, p.proj.1 ∈ C → ∃ k > (0 : ℝ), p.vector = (0, k)) :
    (∃ T, IsBandsOf α T ∧ T.IsVerticallyTransverse C) ↔ CrossesAtHeights C α :=
  ⟨fun ⟨_, h, hT⟩ => h.crossesAtHeights hC hup hT, fun h => h.exists_isBandsOf o hCc hC hup⟩

end Published2.Links.StatedTangle
