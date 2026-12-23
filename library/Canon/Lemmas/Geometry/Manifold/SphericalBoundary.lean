/-
The volume form of the three-sphere integrates to zero over boundaries.
-/
import Canon.Lemmas.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.Geometry.Manifold.SphericalPeriods
import Mathlib.Topology.Order.IntermediateValue

/-!
# The volume form of the sphere on boundaries

For a map to the unit sphere of `ℝ⁴` the integral of the pull-back of `ι_y det` over the boundary
of a simplex of dimension four is a multiple of `2π²`. Shrinking the simplex to a vertex changes
it continuously to zero, so it is zero.

## Main results

* `Manifold.chainIntegral_sphereForm_chainBoundary`: the integral over a boundary is zero.
-/

open MeasureTheory Set Filter RadialCone
open scoped Manifold ContDiff Topology Real

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {ι : M → (Fin 4 → ℝ)}

/-- The homothety of ratio `t` centred at the vertex `e₀`. -/
def vertexHomothety (t : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  t • x + (1 - t) • Pi.single 0 1

/-- The homothety maps the standard simplex to itself for a ratio in the unit interval. -/
theorem vertexHomothety_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Fin 5 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 5)) : vertexHomothety t x ∈ stdSimplex ℝ (Fin 5) :=
  (convex_stdSimplex ℝ _) hx (single_mem_stdSimplex ℝ 0) ht.1 (by linarith [ht.2]) (by ring)

/-- A simplex of dimension four shrunk towards its first vertex. -/
def SmoothSimplex.shrink (σ : SmoothSimplex I M 4) (t : Icc (0 : ℝ) 1) : SmoothSimplex I M 4 :=
  ⟨fun x => σ.1 ⟨vertexHomothety t x.1, vertexHomothety_mem t.2 x.2⟩, by
    obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
    have hγ : ContDiff ℝ ∞ (vertexHomothety (t : ℝ)) :=
      ((contDiff_id (𝕜 := ℝ)).const_smul (t : ℝ)).add contDiff_const
    exact ⟨vertexHomothety t ⁻¹' U, g ∘ vertexHomothety t, hU.preimage hγ.continuous,
      fun x hx => hsub (vertexHomothety_mem t.2 hx),
      hg.comp hγ.contMDiff.contMDiffOn fun _ hx => hx,
      fun x => hσ ⟨vertexHomothety t x.1, vertexHomothety_mem t.2 x.2⟩⟩⟩

/-- The coordinates of a face of the standard simplex of dimension four. -/
def faceCoordinates (i : Fin 5) (a : Fin 3 → ℝ) : Fin 5 → ℝ :=
  FunOnFinite.linearMap ℝ ℝ i.succAbove (Fin.cons (1 - ∑ j, a j) a : Fin 4 → ℝ)

/-- The coordinates of a face are smooth. -/
theorem contDiff_faceCoordinates (i : Fin 5) : ContDiff ℝ ∞ (faceCoordinates i) :=
  (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ i.succAbove)).contDiff.comp
    (AffineSimplex.contDiff_cons 3)

/-- The coordinates of a face lie in the standard simplex. -/
theorem faceCoordinates_mem (i : Fin 5) {a : Fin 3 → ℝ}
    (ha : a ∈ {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) :
    faceCoordinates i a ∈ stdSimplex ℝ (Fin 5) :=
  (stdSimplex.map i.succAbove (affineSimplex.toStdSimplex ⟨a, ha⟩)).2

/-- The integral over a compact set of a continuous function of a parameter in the unit interval
and a point of the set is continuous in the parameter. -/
theorem continuousOn_setIntegral_param {S : Set (Fin 3 → ℝ)} (hS : IsCompact S)
    {h : ℝ → (Fin 3 → ℝ) → ℝ}
    (hc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => h q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ S)) :
    ContinuousOn (fun t => ∫ a in S, h t a) (Icc (0 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  refine continuousOn_of_dominated (bound := fun _ => C) (fun t ht => ?_) (fun t ht => ?_)
    (integrable_const C) ?_
  · exact (hc.comp' (continuous_const.prodMk continuous_id).continuousOn
      fun a ha => ⟨ht, ha⟩).aestronglyMeasurable hS.isClosed.measurableSet
  · filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with a ha
    exact hC (t, a) ⟨ht, ha⟩
  · filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with a ha
    exact hc.comp' (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, ha⟩

/-- The integral of `ι_y det` over a face of the shrinking simplex depends continuously on the
ratio, and is zero at ratio zero. -/
theorem SmoothSimplex.continuous_integral_shrink (hι : ContMDiff I 𝓘(ℝ, (Fin 4 → ℝ)) ∞ ι)
    (σ : SmoothSimplex I M 4) (i : Fin 5) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc (0 : ℝ) 1) ∧ F 0 = 0 ∧ ∀ t : Icc (0 : ℝ) 1,
      ((σ.shrink t).comap i.succAbove).integral I
        (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm sphereForm)) = F t := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  let u : (Fin 5 → ℝ) → (Fin 4 → ℝ) := ι ∘ g
  have hu : ContDiffOn ℝ ∞ u U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hg)
  let S : Set (Fin 3 → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
  let L := faceCoordinates i
  let h : ℝ → (Fin 3 → ℝ) → ℝ := fun t a =>
    detForm (Matrix.vecCons (u (vertexHomothety t (L a))) fun j =>
      fderiv ℝ u (vertexHomothety t (L a)) (t • fderiv ℝ L a (Pi.single j 1)))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ S, vertexHomothety t (L a) ∈ U :=
    fun t ht a ha => hsub (vertexHomothety_mem ht (faceCoordinates_mem i ha))
  have hc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => h q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ S) := by
    have hp : Continuous fun q : ℝ × (Fin 3 → ℝ) => vertexHomothety q.1 (L q.2) :=
      ((continuous_fst.smul ((contDiff_faceCoordinates i).continuous.comp continuous_snd)).add
        ((continuous_const.sub continuous_fst).smul continuous_const))
    have hmaps : MapsTo (fun q : ℝ × (Fin 3 → ℝ) => vertexHomothety q.1 (L q.2))
        (Icc (0 : ℝ) 1 ×ˢ S) U := fun q hq => hmem q.1 hq.1 q.2 hq.2
    refine detForm.cont.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
    induction j using Fin.cases with
    | zero => exact hu.continuousOn.comp hp.continuousOn hmaps
    | succ j =>
      exact ((hu.continuousOn_fderiv_of_isOpen hU (by simp)).comp hp.continuousOn hmaps).clm_apply
        ((continuous_fst.smul (((contDiff_faceCoordinates i).continuous_fderiv (by simp)).comp
          continuous_snd |>.clm_apply continuous_const)).continuousOn)
  refine ⟨fun t => ∫ a in S, h t a, ?_, ?_, fun t => ?_⟩
  · exact continuousOn_setIntegral_param (AffineSimplex.isCompact 3) hc
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
    have h0 : (fun j => fderiv ℝ u (vertexHomothety 0 (L a))
        ((0 : ℝ) • fderiv ℝ L a (Pi.single j 1))) = (0 : Fin 3 → (Fin 4 → ℝ)) :=
      funext fun j => by rw [zero_smul, map_zero]; rfl
    show detForm (Matrix.vecCons _ (fun j => _)) = 0
    rw [h0]
    exact detForm.map_coord_zero (1 : Fin 4) rfl
  · let P : (Fin 3 → ℝ) → (Fin 5 → ℝ) := fun a => vertexHomothety t (L a)
    have hP : ContDiff ℝ ∞ P :=
      ((contDiff_faceCoordinates i).const_smul (t : ℝ)).add contDiff_const
    have hV : IsOpen (P ⁻¹' U) := hU.preimage hP.continuous
    have hSV : S ⊆ P ⁻¹' U := fun a ha => hmem t t.2 a ha
    have hf : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ (g ∘ P) (P ⁻¹' U) :=
      hg.comp hP.contMDiff.contMDiffOn fun _ hx => hx
    have hval : ∀ a ∈ S, ((σ.shrink t).comap i.succAbove).affine I a = (g ∘ P) a := fun a ha =>
      (SmoothSimplex.affine_of_mem _ ha).trans (hσ _).symm
    refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun a ha => ?_
    refine (((σ.shrink t).comap i.succAbove).integrand_eq _ hV hSV hf hval ha).trans ?_
    have hgx : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) I (g ∘ P) a :=
      ((hf a (hSV ha)).contMDiffAt (hV.mem_nhds (hSV ha))).mdifferentiableAt (by simp)
    have hd := mfderiv_comp a ((hι (g (P a))).mdifferentiableAt (by simp)) hgx
    rw [mfderiv_eq_fderiv] at hd
    have hup : HasFDerivAt u (fderiv ℝ u (P a)) (P a) :=
      ((hu.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hSV ha))).hasFDerivAt
    have hPd : HasFDerivAt P ((t : ℝ) • fderiv ℝ L a) a :=
      ((((contDiff_faceCoordinates i).differentiable (by simp)) a).hasFDerivAt.const_smul
        (t : ℝ)).add_const _
    show detForm (Matrix.vecCons (ι (g (P a))) (fun j => mfderiv I 𝓘(ℝ, (Fin 4 → ℝ)) ι (g (P a))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (g ∘ P) a (Pi.single j 1)))) = h t a
    refine congrArg (fun w => detForm (Matrix.vecCons (ι (g (P a))) w)) (funext fun j => ?_)
    refine (congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) => T (Pi.single j 1)) hd).symm.trans ?_
    show fderiv ℝ (u ∘ P) a (Pi.single j 1) = _
    rw [show fderiv ℝ (u ∘ P) a = _ from (hup.comp a hPd).fderiv]
    rfl

variable [IsManifold I ∞ M]

/-- **The volume form of the sphere on boundaries**: for a smooth map to the unit sphere of `ℝ⁴`
the pull-back of `ι_y det` integrates to zero over the boundary of every chain. -/
theorem chainIntegral_sphereForm_chainBoundary (hι : ContMDiff I 𝓘(ℝ, (Fin 4 → ℝ)) ∞ ι)
    (hS : ∀ x, ∑ i, ι x i ^ 2 = 1) (B : SmoothSimplex I M 4 →₀ ℤ) :
    chainIntegral I (pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm sphereForm)) (chainBoundary 3 B) = 0
        := by
  let Ω := pullback I 𝓘(ℝ, (Fin 4 → ℝ)) ι (coordForm sphereForm)
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
    suffices h : chainIntegral I Ω (chainBoundary 3 (Finsupp.single σ 1)) = 0 by
      rw [h, smul_zero]
    choose F hFc hF0 hF using fun i => σ.continuous_integral_shrink hι i
    let G : ℝ → ℝ := fun t => ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * F i t
    have hG : ∀ t : Icc (0 : ℝ) 1,
        chainIntegral I Ω (chainBoundary 3 (Finsupp.single (σ.shrink t) 1)) = G t := fun t => by
      rw [chainBoundary_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, chainIntegral_single, hF i t, zsmul_eq_mul]
      simp
    have h1 : σ.shrink ⟨1, by norm_num⟩ = σ := Subtype.ext (funext fun x =>
      congrArg σ.1 (Subtype.ext (by simp [vertexHomothety])))
    have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ m : ℤ, G t = 2 * π ^ 2 * m := fun t ht =>
      hG ⟨t, ht⟩ ▸ exists_chainIntegral_sphereForm_eq hι hS _ (chainBoundary_chainBoundary 2 _)
    rw [← h1, hG]
    obtain ⟨m, hm⟩ := hint 1 (by norm_num)
    rw [hm]
    have hG0 : G 0 = 0 := Finset.sum_eq_zero fun i _ => by rw [hF0, mul_zero]
    have hGc : ContinuousOn G (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hFc i)
    by_contra hne
    have hm0 : m ≠ 0 := fun h0 => hne (by rw [h0]; simp)
    have hπ : 0 < 2 * π ^ 2 := by positivity
    have hno : ∀ (k : ℤ) (v : ℝ), (v = 1 / 2 ∨ v = -(1 / 2)) → (k : ℝ) ≠ v := by
      rintro k v (rfl | rfl) hk
      · have h2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
        have h3 : 2 * k = 1 := by exact_mod_cast h2
        omega
      · have h2 : ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
        have h3 : 2 * k = -1 := by exact_mod_cast h2
        omega
    obtain ⟨v, hv, hvmem⟩ : ∃ v : ℝ, (v = 1 / 2 ∨ v = -(1 / 2)) ∧
        (2 * π ^ 2 * v ∈ Icc (G 0) (G 1) ∨ 2 * π ^ 2 * v ∈ Icc (G 1) (G 0)) := by
      rw [hG0, hm]
      rcases lt_or_gt_of_ne hm0 with h | h
      · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        exact ⟨-(1 / 2), Or.inr rfl, Or.inr ⟨by nlinarith, by nlinarith⟩⟩
      · have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
        exact ⟨1 / 2, Or.inl rfl, Or.inl ⟨by nlinarith, by nlinarith⟩⟩
    obtain ⟨t, ht, htv⟩ : ∃ t ∈ Icc (0 : ℝ) 1, G t = 2 * π ^ 2 * v := by
      rcases hvmem with h | h
      · exact intermediate_value_Icc zero_le_one hGc h
      · exact intermediate_value_Icc' zero_le_one hGc h
    obtain ⟨k, hk⟩ := hint t ht
    exact hno k v hv (mul_left_cancel₀ hπ.ne' (hk.symm.trans htv))

end Manifold
