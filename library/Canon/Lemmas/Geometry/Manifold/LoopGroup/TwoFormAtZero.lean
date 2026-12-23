/-
The two-form of connections at the zero connection.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicHolonomy
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter

/-!
# The two-form at the zero connection

## Main result

* `LieGroup.IsLoopConnectionForm.apply_zero`: the value is half the integral of the primitives
  paired with the functions.
-/

open Set Function SobolevCircle Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **The two-form at the zero connection.** -/
theorem IsLoopConnectionForm.apply_zero {m : OrthogonalStructure 𝓘(ℝ, E) G}
    {F : LoopConnection E s → ℝ → G}
    {ϖ : LoopConnection E s → LoopConnection E s [⋀^Fin 2]→L[ℝ] ℝ}
    (hϖ : IsLoopConnectionForm m F ϖ) (hF : IsHolonomy F) (α β : LoopAlgebra E s) :
    ϖ (0 : LoopConnection E s)
        ![Vec.incl (sub_le_self s zero_le_one) α, Vec.incl (sub_le_self s zero_le_one) β] =
      1 / 2 * ∫ t in (0 : ℝ)..1,
        (m.formCLM (∫ u in (0 : ℝ)..t, Vec.vals hs.out α (u : AddCircle (1 : ℝ)))
            (Vec.vals hs.out β (t : AddCircle (1 : ℝ))) -
          m.formCLM (∫ u in (0 : ℝ)..t, Vec.vals hs.out β (u : AddCircle (1 : ℝ)))
            (Vec.vals hs.out α (t : AddCircle (1 : ℝ)))) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  let M := Matrix (Fin n) (Fin n) ℂ
  let eE : 𝔤 →L[ℝ] E := (e.symm : 𝔤 →L[ℝ] E)
  obtain ⟨B, hBe, -, -, -⟩ := LoopGauge.exists_invariant_extension hι hu h𝔤
    (m.formCLM.bilinearComp eE eE) (fun X Y => m.isSymm.eq _ _) (fun g X Y X' Y' hX hY => by
      have hX' : e.symm X' = ChartCalculus.chartAd 𝓘(ℝ, E) g (e.symm X) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hX]))
      have hY' : e.symm Y' = ChartCalculus.chartAd 𝓘(ℝ, E) g (e.symm Y) :=
        e.injective (Subtype.ext (by rw [e.apply_symm_apply, hAd, e.apply_symm_apply, hY]))
      show m.formCLM (e.symm X') (e.symm Y') = m.formCLM (e.symm X) (e.symm Y)
      rw [hX', hY', ChartCalculus.chartAd_eq_adjointRep]
      exact m.adjoint_invariant g _ _)
  have hB : ∀ X Y : E, B (e X) (e Y) = m.formCLM X Y := fun X Y => by
    rw [hBe]
    simp [eE]
  obtain ⟨H, hH, hHsm, -, -⟩ :=
    LoopGauge.exists_groupTransport (T := (1 : ℝ)) (E := E) hι hinj hu h𝔤 hs.out
  have hFH := rep_isHolonomy hι hinj hu h𝔤 he hF
  have h0 : (0 : LoopConnection E s) = Vec.incl (sub_le_self s zero_le_one) (0 : LoopAlgebra E s) :=
    (map_zero _).symm
  rw [h0]
  refine (hϖ.2 0 α β).trans ?_
  rw [connectionIntegral_eq_pathForm hι hinj he hu h𝔤 m hB hFH hH hHsm]
  have hone : ∀ t, LoopGauge.transport (1 : ℝ) hs.out
      (Vec.map 𝔤.subtypeL (Vec.map (e : E →L[ℝ] 𝔤) (0 : LoopConnection E s))) t = 1 := fun t => by
    have hc := hF.apply_const (c := fun _ => (1 : G)) contMDiff_const
      (fun _ _ => (mul_one 1).symm) (v := 0)
      (DFunLike.congr_fun (mfderiv_const (c := (1 : G)) (x := (0 : ℝ))) (1 : ℝ)) t
    rw [map_zero] at hc
    rw [← hFH, hc, map_one]
  have hh : LoopGauge.transportPath hs.out
      (Vec.incl (sub_le_self s zero_le_one) (Vec.map (e : E →L[ℝ] 𝔤) (0 : LoopAlgebra E s))) = 1 :=
    ContinuousMap.ext fun t => by
      rw [Vec.incl_map, ← h0]
      exact hone t
  have hcj : ∀ f : C(Icc (0 : ℝ) 1, M), LoopGauge.pathConj (1 : C(Icc (0 : ℝ) 1, M)) f = f :=
    fun f => ContinuousMap.ext fun t => by simp
  let L : E →L[ℝ] M := 𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)
  have hL : ∀ X, L X = (e X : M) := fun X => rfl
  rw [hh, LoopGauge.pathForm_apply, hcj, hcj, LoopGauge.pathPairing_apply,
    LoopGauge.pathPairing_apply]
  have hint : ∀ x y : LoopAlgebra E s, IntervalIntegrable (fun t : ℝ => m.formCLM
      (∫ u in (0 : ℝ)..t, Vec.vals hs.out x (u : AddCircle (1 : ℝ)))
      (Vec.vals hs.out y (t : AddCircle (1 : ℝ)))) volume 0 1 := fun x y => by
    have hc : ∀ z : LoopAlgebra E s, Continuous
        fun t : ℝ => Vec.vals hs.out z (t : AddCircle (1 : ℝ)) :=
      fun z => (map_continuous _).comp (AddCircle.continuous_mk' 1)
    exact ((m.formCLM.continuous.comp (intervalIntegral.continuous_primitive
      (fun a b => (hc x).intervalIntegrable a b) 0)).clm_apply (hc y)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hint α β) (hint β α)]
  refine congrArg₂ (· * ·) (one_div _).symm (congrArg₂ (· - ·) ?_ ?_)
  all_goals
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht, LoopGauge.pathPrimitive_apply,
      ← hB, ← hL, ← hL, ← L.intervalIntegral_comp_comm]
    · refine congrArg₂ (fun a b => B a b) (intervalIntegral.integral_congr fun u hu => ?_) (by
        simp [L])
      rw [uIcc_of_le ht.1] at hu
      rw [IccExtend_of_mem _ _ ⟨hu.1, hu.2.trans ht.2⟩]
      simp [L]
    · exact ((map_continuous _).comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _

end LieGroup
