/-
Functions on the interior which are standard near the ends extend to the bordism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.EndFunctions
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Blend
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Extending to the bordism

A function on the interior which is the height shifted by constants near the two ends becomes,
after the logistic function, a function on the bordism which near each end is the reference
function followed by a Möbius map of the unit interval: so it separates the ends.  It has the
critical points of the function, non-degenerate at the same points and of the same indices.

## Main definitions

* `BordismB.mobius C`: the shift by `C` in the coordinate of the interval;
* `BordismB.interiorExtend ι f₀ k`: the extension.

## Main results

* `BordismB.IsInteriorModel.isEndFunction_extend`, `contMDiff_extend_family`: it separates the
  ends and depends smoothly on the function;
* `BordismB.IsInteriorModel.morseIndexB_comp`: indices are read in the interior.
-/

noncomputable section

open Set Filter Function Topology Canon HandleCalculus
open scoped Manifold ContDiff

namespace BordismB

/-- The shift by `C` in the coordinate of the interval. -/
def mobius (C s : ℝ) : ℝ := s / (s + (1 - s) * Real.exp (-C))

/-- The denominator of the shift is positive on the interval. -/
theorem mobius_den_pos {C s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < s + (1 - s) * Real.exp (-C) := by
  rcases hs.1.eq_or_lt with rfl | h
  · simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.2 hs.2) (Real.exp_pos _).le)

/-- The shift is smooth in both arguments on the interval. -/
theorem contDiffAt_mobius {C s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => mobius q.1 q.2) (C, s) :=
  contDiffAt_snd.div (contDiffAt_snd.add ((contDiffAt_const.sub contDiffAt_snd).mul
    (contDiffAt_fst.neg.exp))) (mobius_den_pos hs).ne'

/-- The shift increases on the interval. -/
theorem deriv_mobius_pos {C s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < deriv (mobius C) s := by
  have hden := (hasDerivAt_id' s).fun_add
    (((hasDerivAt_id' s).const_sub 1).mul_const (Real.exp (-C)))
  have hp := mobius_den_pos (C := C) hs
  have h := (hasDerivAt_id' s).fun_div hden hp.ne'
  rw [show mobius C = fun s => s / (s + (1 - s) * Real.exp (-C)) from rfl, h.deriv]
  refine div_pos ?_ (pow_pos hp 2)
  have := Real.exp_pos (-C)
  nlinarith [hs.1, hs.2]

/-- The shift fixes zero. -/
theorem mobius_zero (C : ℝ) : mobius C 0 = 0 := by simp [mobius]

/-- The shift fixes one. -/
theorem mobius_one (C : ℝ) : mobius C 1 = 1 := by simp [mobius]

/-- The shift is a translation in the coordinate of the interval. -/
theorem sigmoid_endCoord_add {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    Real.sigmoid (endCoord s + C) = mobius C s := by
  have h1 := sub_pos.2 hs.2
  rw [Real.sigmoid_def, mobius, show -(endCoord s + C) = Real.log (1 - s) - Real.log s + -C by
    rw [endCoord]; ring, Real.exp_add, Real.exp_sub, Real.exp_log h1, Real.exp_log hs.1]
  field_simp [hs.1.ne']

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U]

/-- The extension of the logistic function of `k` by the reference function. -/
def interiorExtend (ι : U → W.carrier) (f₀ : W.carrier → ℝ) (k : U → ℝ) : W.carrier → ℝ :=
  Function.extend ι (fun u => Real.sigmoid (k u)) f₀

namespace IsInteriorModel

variable [Nonempty M.carrier] [Nonempty N.carrier] {ι : U → W.carrier} {E : Ends (m + 1) U}
  {f₀ : W.carrier → ℝ} (hM : IsInteriorModel W ι E f₀)
include hM

/-- A point of the interior comes from the model. -/
theorem exists_eq {x : W.carrier} (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) : ∃ u, ι u = x :=
  hM.range_eq.symm.subset hx

/-- The model goes to interior points. -/
theorem isInteriorPoint_apply (u : U) : (𝓡∂ (m + 1)).IsInteriorPoint (ι u) :=
  hM.range_eq.subset ⟨u, rfl⟩

/-- The extension on the interior. -/
theorem extend_apply (k : U → ℝ) (u : U) :
    interiorExtend ι f₀ k (ι u) = Real.sigmoid (k u) :=
  hM.isOpenEmbedding.injective.extend_apply _ _ u

/-- The extension on the interior, as a composite. -/
theorem extend_comp (k : U → ℝ) : interiorExtend ι f₀ k ∘ ι = Real.sigmoid ∘ k :=
  funext (hM.extend_apply k)

/-- The extension at boundary points. -/
theorem extend_apply_boundary (k : U → ℝ) {x : W.carrier}
    (hx : ¬(𝓡∂ (m + 1)).IsInteriorPoint x) : interiorExtend ι f₀ k x = f₀ x :=
  Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hx (hu ▸ hM.isInteriorPoint_apply u)

/-- Near the boundary the extension of a standard function is the shifted reference function. -/
theorem exists_nhds_extend_eq [T2Space U] (b : ℝ) : ∃ O : Set W.carrier, IsOpen O ∧
    (∀ x, ¬(𝓡∂ (m + 1)).IsInteriorPoint x → x ∈ O) ∧
    ∀ (k : U → ℝ) (C : ℝ), E.IsStd b C k → ∀ x ∈ O,
      (f₀ x < 1 / 2 → interiorExtend ι f₀ k x = mobius (-C) (f₀ x)) ∧
      (1 / 2 < f₀ x → interiorExtend ι f₀ k x = mobius C (f₀ x)) := by
  obtain ⟨K, hK, hKp⟩ := mem_cocompact.1
    (hM.eventually_height.and (E.tendsto_abs.eventually_gt_atTop |b|))
  refine ⟨(ι '' K)ᶜ, (hK.image hM.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl,
    fun x hx ⟨u, _, hu⟩ => hx (hu ▸ hM.isInteriorPoint_apply u), fun k C hk x hx => ?_⟩
  by_cases hi : (𝓡∂ (m + 1)).IsInteriorPoint x
  swap
  · rw [hM.extend_apply_boundary k hi]
    have hb : x ∈ range W.inEnd ∪ range W.outEnd := W.boundary_eq_union_ends ▸
      (show x ∈ (𝓡∂ (m + 1)).boundary W.carrier from
        ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_left hi)
    rcases hb with h | h
    · rw [(hM.isEndFunction.eq_zero_iff x).2 h, mobius_zero, mobius_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [(hM.isEndFunction.eq_one_iff x).2 h, mobius_one, mobius_one]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨u, rfl⟩ := hM.exists_eq hi
  obtain ⟨he, hb⟩ : E.height u = endCoord (f₀ (ι u)) ∧ |b| < |E.height u| :=
    hKp fun h => hx ⟨u, h, rfl⟩
  have hs := hM.isEndFunction.mem_Ioo_apply hM u
  have hsig : Real.sigmoid (E.height u) = f₀ (ι u) := by rw [he, sigmoid_endCoord hs]
  rw [hM.extend_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hneg : E.height u < 0 := by
      by_contra! hn
      have := Real.sigmoid_strictMono.monotone hn
      rw [hsig, Real.sigmoid_zero] at this
      linarith
    rw [abs_of_neg hneg] at hb
    rw [hk.bot u (by linarith [le_abs_self b]), he, sub_eq_add_neg, sigmoid_endCoord_add hs]
  · have hpos : 0 < E.height u := by
      by_contra! hn
      have := Real.sigmoid_strictMono.monotone hn
      rw [hsig, Real.sigmoid_zero] at this
      linarith
    rw [abs_of_pos hpos] at hb
    rw [hk.top u (by linarith [le_abs_self b]), he, sigmoid_endCoord_add hs]

/-- At a boundary point the reference function is not one half. -/
theorem ne_half {x : W.carrier} (hx : ¬(𝓡∂ (m + 1)).IsInteriorPoint x) : f₀ x ≠ 1 / 2 :=
  fun h => hx (hM.isEndFunction.isInteriorPoint_of_mem_Ioo (by rw [h]; norm_num))

/-- Extensions of standard families are smooth families. -/
theorem contMDiff_extend_family [T2Space U] {K : ℝ → U → ℝ} {C : ℝ → ℝ} {b : ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry K)) (hC : ContDiff ℝ ∞ C)
    (hstd : ∀ t, E.IsStd b (C t) (K t)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞
      (uncurry fun t => interiorExtend ι f₀ (K t)) := by
  rintro ⟨t, x⟩
  by_cases hi : (𝓡∂ (m + 1)).IsInteriorPoint x
  · obtain ⟨u, rfl⟩ := hM.exists_eq hi
    have hl := hM.isLocalDiffeomorph u
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) ∞
        (fun q : ℝ × W.carrier => (q.1, hl.localInverse q.2)) (t, ι u) :=
      contMDiffAt_fst.prodMk (hl.localInverse_contMDiffAt.comp (t, ι u) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × W.carrier => Real.sigmoid (K q.1 (hl.localInverse q.2))) (t, ι u) :=
      (contDiff_sigmoid.of_le le_top).contMDiff.contMDiffAt.comp (t, ι u)
        ((hK _).comp (t, ι u) h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hl.localInverse_eventuallyEq_right)] with q hq
    show interiorExtend ι f₀ (K q.1) q.2 = _
    have hq' : ι (hl.localInverse q.2) = q.2 := hq
    conv_lhs => rw [← hq']
    exact hM.extend_apply _ _
  · obtain ⟨O, hO, hbO, heq⟩ := hM.exists_nhds_extend_eq b
    have hf := hM.isEndFunction
    have hfc := hf.contMDiff.continuous
    obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ y in 𝓝 x, ∀ s,
        interiorExtend ι f₀ (K s) y = mobius (σ * C s) (f₀ y) := by
      rcases lt_or_gt_of_ne (hM.ne_half hi) with h | h
      · refine ⟨-1, .inr rfl, ?_⟩
        filter_upwards [hO.mem_nhds (hbO x hi), (hfc.tendsto x).eventually (eventually_lt_nhds h)]
          with y hy hy' s
        rw [neg_one_mul]
        exact (heq _ _ (hstd s) y hy).1 hy'
      · refine ⟨1, .inl rfl, ?_⟩
        filter_upwards [hO.mem_nhds (hbO x hi), (hfc.tendsto x).eventually (eventually_gt_nhds h)]
          with y hy hy' s
        rw [one_mul]
        exact (heq _ _ (hstd s) y hy).2 hy'
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × W.carrier => (σ * C q.1, f₀ q.2)) (t, x) :=
      (((contDiff_const.mul hC).contMDiff.comp contMDiff_fst).prodMk_space
        (hf.contMDiff.comp contMDiff_snd)).contMDiffAt
    refine ((contDiffAt_mobius (hf.mem_Icc x)).contMDiffAt.comp (t, x) h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hσx] with q hq
    exact hq q.1

/-- The extension of a standard function separates the ends. -/
theorem isEndFunction_extend [T2Space U] {k : U → ℝ} {C b : ℝ}
    (hk : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ k) (hstd : E.IsStd b C k) :
    IsEndFunction W (interiorExtend ι f₀ k) := by
  have hf := hM.isEndFunction
  have hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (interiorExtend ι f₀ k) :=
    (hM.contMDiff_extend_family (K := fun _ => k) (C := fun _ => C) (hk.comp contMDiff_snd)
      contDiff_const fun _ => hstd).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  refine ⟨hs, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hi : (𝓡∂ (m + 1)).IsInteriorPoint x
    · obtain ⟨u, rfl⟩ := hM.exists_eq hi
      rw [hM.extend_apply]
      exact ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
    · rw [hM.extend_apply_boundary k hi]
      exact hf.mem_Icc x
  · by_cases hi : (𝓡∂ (m + 1)).IsInteriorPoint x
    · obtain ⟨u, rfl⟩ := hM.exists_eq hi
      rw [hM.extend_apply, ← hf.eq_zero_iff]
      exact iff_of_false (Real.sigmoid_pos _).ne' (hf.mem_Ioo hi).1.ne'
    · rw [hM.extend_apply_boundary k hi]
      exact hf.eq_zero_iff x
  · by_cases hi : (𝓡∂ (m + 1)).IsInteriorPoint x
    · obtain ⟨u, rfl⟩ := hM.exists_eq hi
      rw [hM.extend_apply, ← hf.eq_one_iff]
      exact iff_of_false (Real.sigmoid_lt_one _).ne (hf.mem_Ioo hi).2.ne
    · rw [hM.extend_apply_boundary k hi]
      exact hf.eq_one_iff x
  · by_contra hi
    obtain ⟨O, hO, hbO, heq⟩ := hM.exists_nhds_extend_eq b
    obtain ⟨c, hev⟩ : ∃ c : ℝ, interiorExtend ι f₀ k =ᶠ[𝓝 x] mobius c ∘ f₀ := by
      rcases lt_or_gt_of_ne (hM.ne_half hi) with h | h
      · refine ⟨-C, ?_⟩
        filter_upwards [hO.mem_nhds (hbO x hi),
          (hf.contMDiff.continuous.tendsto x).eventually (eventually_lt_nhds h)] with y hy hy'
        exact (heq k C hstd y hy).1 hy'
      · refine ⟨C, ?_⟩
        filter_upwards [hO.mem_nhds (hbO x hi),
          (hf.contMDiff.continuous.tendsto x).eventually (eventually_gt_nhds h)] with y hy hy'
        exact (heq k C hstd y hy).2 hy'
    have hd : DifferentiableAt ℝ (mobius c) (f₀ x) :=
      differentiableAt_of_deriv_ne_zero (deriv_mobius_pos (hf.mem_Icc x)).ne'
    have hcx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (mobius c ∘ f₀) x :=
      ⟨hx.1.congr_of_eventuallyEq hev.symm, hev.symm.mfderiv_eq.trans hx.2⟩
    exact hi (hf.isInteriorPoint x ((Manifold.isCriticalPoint_postcomp_iff
      ((hf.contMDiff x).mdifferentiableAt (by simp)) hd
      (deriv_mobius_pos (hf.mem_Icc x)).ne').1 hcx))

variable {g : W.carrier → ℝ}

/-- Critical points are read in the interior. -/
theorem isCriticalPoint_comp_iff (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (u : U) :
    Manifold.IsCriticalPoint (𝓡 (m + 1)) (g ∘ ι) u ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g (ι u) :=
  Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hM.isLocalDiffeomorph u)
    ((hg _).mdifferentiableAt (by simp))

/-- Non-degeneracy is read in the interior. -/
theorem isNondegenerate_comp_iff (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (u : U) :
    Manifold.IsNondegenerateCriticalPointB (𝓡 (m + 1)) (g ∘ ι) u ↔
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ (m + 1)) g (ι u) :=
  Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hM.isLocalDiffeomorph u)
    (.of_forall fun y => hg y) BoundarylessManifold.isInteriorPoint (hM.isInteriorPoint_apply u)

/-- Indices are read in the interior. -/
theorem morseIndexB_comp (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) {u : U}
    (hu : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g (ι u)) :
    Manifold.morseIndexB (𝓡 (m + 1)) (g ∘ ι) u = Manifold.morseIndexB (𝓡∂ (m + 1)) g (ι u) :=
  Manifold.morseIndex_comp_of_isLocalDiffeomorphAt (hM.isLocalDiffeomorph u) (hg _) hu
    BoundarylessManifold.isInteriorPoint (hM.isInteriorPoint_apply u)

end IsInteriorModel

end BordismB

end
