/-
Phase functions in the norm of order one on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.FirstOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFunction

/-!
# Phase functions in the norm of order one

Phase functions and their gradients take paths of pairs to paths of functions.  These maps are
bounded and continuous in the norm of order one on the cylinder.

## Main definition

* `FurtherProofs.MonopoleKnot.IsPathMap e T`: such maps of paths.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_pathSize_le`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isCauchyPath`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {L : Type*} [NormedAddCommGroup L]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The maps `T s` of paths of functions, with a parameter `s`, are bounded and continuous in the
norm of order one on the cylinder, uniformly on compact sets of parameters. -/
structure IsPathMap (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (T : L → (ℝ → Y → W) → ℝ → Y → V) : Prop where
  isSmoothFunctionFamily : ∀ s u, IsSmoothFunctionFamily u → IsSmoothFunctionFamily (T s u)
  exists_le : ∀ K : Set L, IsCompact K → ∀ R : ℝ≥0, ∃ C : ℝ≥0, ∀ s ∈ K, ∀ u,
    IsSmoothFunctionFamily u → pathSize e (cylinderMeasure e) Finset.univ 1 u ≤ R →
      pathSize e (cylinderMeasure e) Finset.univ 1 (T s u) ≤ C
  isCauchyPath : ∀ s u, (∀ n, IsSmoothFunctionFamily (u n)) → IsCauchyPath e 1 u →
    IsCauchyPath e 1 fun n => T s (u n)

namespace IsPathMap

variable {T T' : L → (ℝ → Y → W) → ℝ → Y → V}

theorem self : IsPathMap e fun (_ : L) (u : ℝ → Y → W) => u where
  isSmoothFunctionFamily _ _ h := h
  exists_le _ _ R := ⟨R, fun _ _ _ _ h => h⟩
  isCauchyPath _ _ _ h := h

theorem congr (hT : IsPathMap e T) (h : ∀ s u, IsSmoothFunctionFamily u → T' s u = T s u) :
    IsPathMap e T' where
  isSmoothFunctionFamily s u hu := h s u hu ▸ hT.isSmoothFunctionFamily s u hu
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    exact ⟨C, fun s hs u hu hR => h s u hu ▸ hC s hs u hu hR⟩
  isCauchyPath s u hu huc := by
    simpa only [h _ _ (hu _)] using hT.isCauchyPath s u hu huc

variable (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

theorem add (hT : IsPathMap e T) (hT' : IsPathMap e T') :
    IsPathMap e fun s u t y => T s u t y + T' s u t y where
  isSmoothFunctionFamily s u hu :=
    (hT.isSmoothFunctionFamily s u hu).add (hT'.isSmoothFunctionFamily s u hu)
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    obtain ⟨C', hC'⟩ := hT'.exists_le K hK R
    refine ⟨2 * (C + C'), fun s hs u hu hR => (pathSize_add_le he 1
      (hT.isSmoothFunctionFamily s u hu) (hT'.isSmoothFunctionFamily s u hu)).trans ?_⟩
    push_cast
    gcongr
    exacts [hC s hs u hu hR, hC' s hs u hu hR]
  isCauchyPath s u hu huc := (hT.isCauchyPath s u hu huc).add he (hT'.isCauchyPath s u hu huc)
    (fun n => hT.isSmoothFunctionFamily s _ (hu n)) fun n => hT'.isSmoothFunctionFamily s _ (hu n)

variable [CompactSpace Y]

/-- Bounded functions of smoothing operators. -/
theorem comp {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) {T : L → (ℝ → Y → W) → ℝ → Y → ℝ}
    (hT : IsPathMap e T) : IsPathMap e fun s u t y => φ (T s u t y) where
  isSmoothFunctionFamily s u hu := hφ.contDiff.contMDiff.comp (hT.isSmoothFunctionFamily s u hu)
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    obtain ⟨C', hC'⟩ := exists_pathSize_comp_le he hφ
    refine ⟨C' * (1 + C), fun s hs u hu hR => (hC' _ (hT.isSmoothFunctionFamily s u hu)).trans ?_⟩
    push_cast
    gcongr
    exact hC s hs u hu hR
  isCauchyPath s u hu huc := (hT.isCauchyPath s u hu huc).comp he
    (fun n => hT.isSmoothFunctionFamily s _ (hu n)) hφ

section

variable [T2Space Y]

/-- Smoothing operators. -/
theorem smoothing {A : (Y → V) → Y → ℝ} (hA : IsSmoothing e A) (hT : IsPathMap e T) :
    IsPathMap e fun s u t => A (T s u t) where
  isSmoothFunctionFamily s u hu :=
    hA.isSmoothFunctionFamily he (hT.isSmoothFunctionFamily s u hu)
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    obtain ⟨C', hC'⟩ := hA.exists_pathSize_le he
    refine ⟨C' * C, fun s hs u hu hR => (hC' _ (hT.isSmoothFunctionFamily s u hu)).trans ?_⟩
    push_cast
    gcongr
    exact hC s hs u hu hR
  isCauchyPath s u hu huc := hA.isCauchyPath he le_rfl (hT.isCauchyPath s u hu huc)
    fun n => hT.isSmoothFunctionFamily s _ (hu n)

/-- Smoothing operators on products. -/
theorem comp_mul [Nonempty Y] {A : (Y → V) → Y → ℝ} (hA : IsSmoothing e A) {B : (Y → ℝ) → Y → ℝ}
    (hB : IsSmoothing e B) {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) (hT : IsPathMap e T)
    {S : L → (ℝ → Y → W) → ℝ → Y → ℝ} (hS : IsPathMap e S) :
    IsPathMap e fun s u t => B fun y => φ (A (T s u t) y) * S s u t y where
  isSmoothFunctionFamily s u hu := hB.isSmoothFunctionFamily he
    (((hT.smoothing he hA).comp he hφ).isSmoothFunctionFamily s u hu |>.smul
      (hS.isSmoothFunctionFamily s u hu))
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    obtain ⟨C', hC'⟩ := hS.exists_le K hK R
    obtain ⟨D, hD⟩ := hB.exists_pathSize_comp_mul_le he hA hφ
    refine ⟨D * ((1 + C) * C'), fun s hs u hu hR => (hD _ _ (hT.isSmoothFunctionFamily s u hu)
      (hS.isSmoothFunctionFamily s u hu)).trans ?_⟩
    push_cast
    gcongr
    exacts [hC s hs u hu hR, hC' s hs u hu hR]
  isCauchyPath s u hu huc := hB.isCauchyPath_comp_mul he hA hφ
    (fun n => hT.isSmoothFunctionFamily s _ (hu n)) (fun n => hS.isSmoothFunctionFamily s _ (hu n))
    (hT.isCauchyPath s u hu huc) (hS.isCauchyPath s u hu huc)

end

variable [NormedSpace ℝ L]

theorem const {v : L → Y → V} (hv : IsSmoothFunctionFamily v) :
    IsPathMap e fun s (_ : ℝ → Y → W) _ => v s where
  isSmoothFunctionFamily s _ _ := isSmoothFunctionFamily_const (hv.contMDiff s)
  exists_le K hK _ := by
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
    have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
    obtain ⟨C, hC⟩ := exists_pathSize_const_le (ρ := cylinderMeasure e) he hK 1 hv
    exact ⟨C, fun s hs _ _ _ => hC s hs⟩
  isCauchyPath s u _ _ := by
    simp [IsCauchyPath, pathSize_zero_fun]

/-- Coefficients. -/
theorem clm {B : L → Y → V →L[ℝ] V'} (hB : IsSmoothFunctionFamily B) (hT : IsPathMap e T) :
    IsPathMap e fun s u t y => B s y (T s u t y) where
  isSmoothFunctionFamily s u hu :=
    ((hB.contMDiff s).comp contMDiff_snd).clm_apply (hT.isSmoothFunctionFamily s u hu)
  exists_le K hK R := by
    obtain ⟨C, hC⟩ := hT.exists_le K hK R
    obtain ⟨C', hC'⟩ := exists_pathSize_clm_le (ρ := cylinderMeasure e) (D := Finset.univ) he hK 1
      hB
    refine ⟨C' * C, fun s hs u hu hR => (hC' s hs _ (hT.isSmoothFunctionFamily s u hu)).trans ?_⟩
    push_cast
    gcongr
    exact hC s hs u hu hR
  isCauchyPath s u hu huc := by
    obtain ⟨C, hC⟩ := exists_pathSize_clm_le (ρ := cylinderMeasure e) (D := Finset.univ) he
      (isCompact_singleton (x := s)) 1 hB
    refine (hT.isCauchyPath s u hu huc).of_le (C := C) fun n m => ?_
    simp only [← map_sub]
    exact hC s rfl _ ((hT.isSmoothFunctionFamily s _ (hu n)).sub
      (hT.isSmoothFunctionFamily s _ (hu m)))

end IsPathMap

variable [CompactSpace Y] [T2Space Y] [Nonempty Y] [NormedSpace ℝ L]
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {c : L → MonopoleFloer.Field Y → ℝ}
  {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
include he

/-- **Phase functions and their gradients** as maps of paths. -/
theorem IsPhaseFunction.isPathMap (hc : IsPhaseFunction e c G) :
    IsPathMap e (fun s (u : ℝ → Y → FieldValue) t (_ : Y) =>
        c s (fun y => (u t y).1, fun y => (u t y).2)) ∧
      IsPathMap e fun s (u : ℝ → Y → FieldValue) t =>
        fieldFunction (G s (fun y => (u t y).1, fun y => (u t y).2)) := by
  have hm : IsSmoothing e fun (g : Y → ℝ) _ => 1 * ∫ y, 1 * g y ∂frameVolume e :=
    .mean (ζ := fun _ => 1) (ν := fun _ => 1) contMDiff_const contMDiff_const (.id ℝ ℝ)
  simp only [one_mul] at hm
  induction hc with
  | @const r hr =>
    exact ⟨.const he (v := fun s (_ : Y) => r s) (hr.contMDiff.comp contMDiff_fst),
      .const he (v := fun _ (_ : Y) => 0) contMDiff_const⟩
  | @form ν hν =>
    let B : (Fin 3 → ℝ) →ₗ[ℝ] FieldValue →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
      (fun ν v => ∑ k, v.1 k * ν k)
      (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [Finset.mul_sum, mul_left_comm])
      (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [Finset.mul_sum, mul_assoc])
    exact ⟨(IsPathMap.self.clm he (hν.clm_comp B.toContinuousBilinearMap)).smoothing he hm,
      (IsPathMap.const he (hν.clm_comp
        ((4 : ℝ) • ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℍ[ℝ]))).congr fun s u _ =>
          funext fun t => funext fun y => Prod.ext rfl (smul_zero (4 : ℝ)).symm⟩
  | @affine A B φ U β hA hB hAB hφ hU hβ =>
    let D : ℍ[ℝ] →ₗ[ℝ] FieldValue →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪u, v.2⟫)
      (fun _ _ _ => by simp [inner_add_left]) (fun _ _ _ => by simp [inner_smul_left])
      (fun _ _ _ => by simp [inner_add_right]) (fun _ _ _ => by simp [inner_smul_right])
    let D' : ℍ[ℝ] →ₗ[ℝ] ℝ →ₗ[ℝ] FieldValue := LinearMap.mk₂ ℝ (fun u r => (0, r • u))
      (fun _ _ _ => by simp) (fun c u r => Prod.ext (smul_zero c).symm (smul_comm r c u))
      (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [mul_smul])
    have hA' := hA.comp_clm (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])
    have hb := (IsPathMap.self.clm he (hU.clm_comp D.toContinuousBilinearMap)).add he
      (.const he hβ)
    have hE (k : Fin 3) := (IsPathMap.self.comp_mul he hA' (hB k) hφ.deriv hb).clm he
      (B := fun _ _ => ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single k 4, 0) : FieldValue))
      contMDiff_const
    refine ⟨IsPathMap.self.comp_mul he hA' hm hφ hb,
      ((((hE 0).add he (hE 1)).add he (hE 2)).add he (((IsPathMap.self.smoothing he hA').comp he
        hφ).clm he (hU.clm_comp D'.toContinuousBilinearMap))).congr fun s u _ =>
          funext fun t => funext fun y => Prod.ext (funext fun k => ?_) ?_⟩
    · fin_cases k <;> simp [D, D', fieldFunction, mul_comm (4 : ℝ)]
    · simp [D, D', fieldFunction]
  | add _ _ ihc ihc' => exact ⟨ihc.1.add he ihc'.1, ihc.2.add he ihc'.2⟩
  | congr _ h ih =>
    have h1 {u : ℝ → Y → FieldValue} (hu : IsSmoothFunctionFamily u) (t : ℝ) :
        IsSmoothField (fun y => (u t y).1, fun y => (u t y).2) :=
      ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp (hu.contMDiff t),
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp (hu.contMDiff t)⟩
    exact ⟨ih.1.congr fun s u hu => funext fun t => funext fun _ => (h s _ (h1 hu t)).1,
      ih.2.congr fun s u hu => funext fun t => congrArg fieldFunction (h s _ (h1 hu t)).2⟩

/-- **Phase functions and their gradients are bounded** in the norm of order one. -/
theorem IsPhaseFunction.exists_pathSize_le (hc : IsPhaseFunction e c G) {K : Set L}
    (hK : IsCompact K) (R : ℝ≥0) : ∃ C : ℝ≥0, ∀ s ∈ K, ∀ z : ℝ → MonopoleFloer.Field Y,
      IsSmoothFamily z →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => fieldFunction (z t)) ≤ R →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t (_ : Y) => c s (z t)) ≤ C ∧
        pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => fieldFunction (G s (z t))) ≤ C := by
  obtain ⟨C, hC⟩ := (hc.isPathMap he).1.exists_le K hK R
  obtain ⟨C', hC'⟩ := (hc.isPathMap he).2.exists_le K hK R
  refine ⟨C + C', fun s hs z hz hR => ?_⟩
  push_cast
  exact ⟨(hC s hs _ (isSmoothFamily_iff.1 hz) hR).trans le_self_add,
    (hC' s hs _ (isSmoothFamily_iff.1 hz) hR).trans le_add_self⟩

/-- **Phase functions and their gradients are continuous** in the norm of order one. -/
theorem IsPhaseFunction.isCauchyPath (hc : IsPhaseFunction e c G) (s : L)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hzc : IsCauchyPath e 1 fun n t => fieldFunction (z n t)) :
    IsCauchyPath e 1 (fun n t (_ : Y) => c s (z n t)) ∧
      IsCauchyPath e 1 fun n t => fieldFunction (G s (z n t)) :=
  have h (n : ℕ) : IsSmoothFunctionFamily fun t => fieldFunction (z n t) :=
    isSmoothFamily_iff.1 (hz n)
  ⟨(hc.isPathMap he).1.isCauchyPath s (fun n t => fieldFunction (z n t)) h hzc,
    (hc.isPathMap he).2.isCauchyPath s (fun n t => fieldFunction (z n t)) h hzc⟩

end FurtherProofs.MonopoleKnot
