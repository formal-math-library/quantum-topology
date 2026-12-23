/-
Coordinates on a surface in the boundary of a manifold.
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.ModelSpaceChart

/-!
# Coordinates on a surface in the boundary

A surface in the boundary of a 3-manifold has near each of its points the coordinates of any
parametrised piece of the boundary there.

## Main statements

* `FurtherTheory.GraphHQFT.exists_lift`: these coordinates are differentiable.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

section Lift

variable {L W : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
  [TopologicalSpace W]  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]

/-- The coordinates of the boundary of the half-space. -/
def tangential : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (i.succ))

theorem eq_of_tangential {v w : EuclideanSpace ℝ (Fin (2 + 1))} (h : v 0 = w 0)
    (h' : tangential v = tangential w) : v = w := by
  ext i
  refine Fin.cases h (fun i => ?_) i
  exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u i) h'

/-- A surface in the boundary has near a point the coordinates of a parametrised piece of the
boundary; they are continuous, and differentiable at the point. -/
theorem exists_lift {j : EuclideanSpace ℝ (Fin 2) → W} {i : L → W}
    {q₀ : EuclideanSpace ℝ (Fin 2)} {a : L}
    (hj : ContMDiffAt (𝓡 2) (𝓡∂ (2 + 1)) ∞ j q₀)
    (hjb : ∀ᶠ q in 𝓝 q₀, j q ∈ (𝓡∂ (2 + 1)).boundary W)
    (hji : Function.Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) j q₀))
    (hi : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) i a) (hic : Continuous i)
    (hib : ∀ᶠ m in 𝓝 a, i m ∈ (𝓡∂ (2 + 1)).boundary W) (h : i a = j q₀) :
    ∃ χ : L → EuclideanSpace ℝ (Fin 2), MDifferentiableAt (𝓡 2) (𝓡 2) χ a ∧ χ a = q₀ ∧
      ∀ᶠ m in 𝓝 a, ContinuousAt χ m ∧ j (χ m) = i m := by
  let φ := extChartAt (𝓡∂ (2 + 1)) (j q₀)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) j q₀
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q => tangential (φ (j q))
  have hG : ContDiffAt ℝ ∞ G q₀ := by
    have h := ((contMDiffAt_extChartAt (I := 𝓡∂ (2 + 1)) (n := ∞) (x := j q₀)).comp q₀ hj)
    exact tangential.contDiff.contDiffAt.comp q₀ (contMDiffAt_iff_contDiffAt.1 h)
  have hD : HasFDerivAt (φ ∘ j) D q₀ := by
    have h : HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓡∂ (2 + 1)) q₀ j) D (range (𝓡 2))
      (extChartAt (𝓡 2) q₀ q₀) := (hj.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h
  have hDi : Function.Injective (tangential.comp D) := fun v w h => hji (eq_of_tangential
    ((Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary (hj.mdifferentiableAt (by simp))
      hjb.self_of_nhds v).trans (Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary
        (hj.mdifferentiableAt (by simp)) hjb.self_of_nhds w).symm) h)
  let e := (LinearEquiv.ofInjectiveEndo (tangential.comp D).toLinearMap hDi).toContinuousLinearEquiv
  have he : HasStrictFDerivAt G e.toContinuousLinearMap q₀ := by
    refine hG.hasStrictFDerivAt' ?_ (by simp)
    exact tangential.hasFDerivAt.comp q₀ hD
  have hφi : MDifferentiableAt (𝓡 2) (𝓡 2) (fun m => tangential (φ (i m))) a := by
    have h₁ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ (i a) :=
      h ▸ mdifferentiableAt_extChartAt (mem_chart_source _ (j q₀))
    exact tangential.differentiableAt.mdifferentiableAt.comp a (h₁.comp a hi)
  let g := he.localInverse G e q₀
  have hg : g (tangential (φ (i a))) = q₀ := h ▸ he.localInverse_apply_image
  have hχ : MDifferentiableAt (𝓡 2) (𝓡 2) (fun m => g (tangential (φ (i m)))) a := by
    have h₂ : DifferentiableAt ℝ g (tangential (φ (i a))) :=
      h ▸ he.to_localInverse.hasFDerivAt.differentiableAt
    exact h₂.mdifferentiableAt.comp a hφi
  refine ⟨_, hχ, hg, ?_⟩
  have h₁ := hχ.continuousAt.tendsto
  rw [hg] at h₁
  have hs : φ.source ∈ 𝓝 (j q₀) := extChartAt_source_mem_nhds _
  have h₂ : Tendsto (fun m => tangential (φ (i m))) (𝓝 a) (𝓝 (G q₀)) := by
    have := hφi.continuousAt.tendsto
    rwa [h] at this
  filter_upwards [h₁ hjb, hib, h₁ (hj.continuousAt hs), hi.continuousAt (h ▸ hs),
    h₂ he.eventually_right_inverse, h₂ ((he.toOpenPartialHomeomorph G).open_target.mem_nhds
      he.image_mem_toOpenPartialHomeomorph_target)] with m h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨((he.toOpenPartialHomeomorph G).continuousAt_symm h₈).comp
    (f := fun m => tangential (φ (i m))) (tangential.continuous.continuousAt.comp
      (f := fun m => φ (i m)) ((continuousAt_extChartAt' h₆).comp hic.continuousAt)), ?_⟩
  have hb : ∀ {w : W}, w ∈ (𝓡∂ (2 + 1)).boundary W → w ∈ φ.source → φ w 0 = 0 := fun hw hs =>
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (by rwa [← extChartAt_source (𝓡∂ (2 + 1))])).1 hw
  exact φ.injOn h₅ h₆ (eq_of_tangential ((hb h₃ h₅).trans (hb h₄ h₆).symm) h₇)

end Lift

section Box

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} {e : Bool}
  {q : EuclideanSpace ℝ (Fin 2)}

/-- The orientation of the half-space. -/
def halfSpaceOrientation :
    HQFT.ManifoldOrientation (𝓡∂ (2 + 1)) (EuclideanHalfSpace (2 + 1)) where
  sign _ := 1
  eventually_coherent x := .of_forall fun y => by
    rw [Manifold.tangentCoordChange_modelSpace_eq_id]
    simp

/-- The half-space at the place `q` of the level `e` of space. -/
def halfBox (e : Bool) (q : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    ℝ × ℝ × ℝ :=
  (q 0 + v 1, level e + cond e (-1) 1 * v 0, q 1 + v 2)

/-- The linear part of `halfBox`. -/
def halfBoxLin (e : Bool) : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 1).prod
    (((cond e (-1) 1 : ℝ) • EuclideanSpace.proj 0).prod (EuclideanSpace.proj 2))

theorem hasFDerivAt_halfBox (e : Bool) (q : EuclideanSpace ℝ (Fin 2)) (v) :
    HasFDerivAt (halfBox e q) (halfBoxLin e) v := by
  have h : halfBox e q = fun v => (q 0, level e, q 1) + halfBoxLin e v := by
    funext v
    rfl
  rw [h]
  exact (halfBoxLin e).hasFDerivAt.const_add _

/-- The differential of a thick box read in the half-space. -/
theorem hasMFDerivAt_halfBox (y : EuclideanHalfSpace (2 + 1)) :
    HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (halfBox e q ∘ (𝓡∂ (2 + 1))) y (halfBoxLin e) :=
  (hasFDerivAt_halfBox e q _).hasMFDerivAt.comp y (𝓡∂ (2 + 1)).hasMFDerivAt

theorem preservesAt_halfBox (y : EuclideanHalfSpace (2 + 1)) :
    halfSpaceOrientation.toOrientation.PreservesAt
      (cond e (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
      (halfBox e q ∘ (𝓡∂ (2 + 1))) y := by
  have h₃ : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 := by simp
  have hd : ((Module.Basis.ofEquivFun spaceCoord).det fun i =>
      halfBoxLin e ((EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis i)) = cond e 1 (-1) := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    cases e <;> simp [Module.Basis.toMatrix_apply, halfBoxLin, spaceCoord]
  have h₂ : halfSpaceOrientation.toOrientation.toFun y =
      ((EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.reindex
        (finCongr h₃.symm)).orientation := rfl
  have h : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (halfBox e q ∘ (𝓡∂ (2 + 1))) y = halfBoxLin e :=
    (hasMFDerivAt_halfBox y).mfderiv
  cases e
  · refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg h₃ finrank_space
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (Module.Basis.ofEquivFun spaceCoord)
      h₂ rfl ?_
    rw [h]
    exact lt_of_eq_of_lt hd (by norm_num)
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos h₃ finrank_space
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (Module.Basis.ofEquivFun spaceCoord)
      h₂ rfl ?_
    rw [h]
    exact lt_of_lt_of_eq (by norm_num) hd.symm

/-- The face `e` of a box. -/
def face (f : ℝ × ℝ × ℝ → W.W) (e : Bool) (q : EuclideanSpace ℝ (Fin 2)) : W.W :=
  f (q 0, level e, q 1)

/-- The boundary of the half-space. -/
def halfSpaceEdge : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (2 + 1) => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0, EuclideanSpace.proj 0, EuclideanSpace.proj 1])

theorem boundaryOrientationDet_halfSpaceEdge :
    HQFT.boundaryOrientationDet halfSpaceEdge = -1 := by
  unfold HQFT.boundaryOrientationDet
  rw [Matrix.det_fin_three]
  have h : ∀ v : Fin 2 → ℝ, (Fin.cons 0 v : Fin (2 + 1) → ℝ) 2 = v 1 := fun v => rfl
  simp [halfSpaceEdge, h]

/-- **A face of a thick box on the boundary**: it is a smooth piece of the boundary, and its
orientation is that of the boundary for the upper face `e = true` and the opposite one for the lower
face. -/
theorem isThick_face (hf : IsThick W F f) (he : e ∈ F) (hq : (q 0, level e, q 1) ∈ box) :
    ContMDiffAt (𝓡 2) (𝓡∂ (2 + 1)) ∞ (face f e) q ∧
      (∀ᶠ q' in 𝓝 q, face f e q' ∈ (𝓡∂ (2 + 1)).boundary W.W) ∧
      0 < cond e (-1) 1 * (((W.orientation.sign (face f e q) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (face f e) q)) := by
  obtain ⟨U, hU, hbU, hs, -, H⟩ := hf
  have hlev : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hw : ∀ s z : ℝ, (s, level e, z) ∈ within F := fun s z => ⟨fun _ => hlev.1, fun _ => hlev.2⟩
  have hj : Continuous fun q : EuclideanSpace ℝ (Fin 2) => ((q 0, level e, q 1) : ℝ × ℝ × ℝ) := by
    fun_prop
  have hjU : ∀ᶠ q' in 𝓝 q, ((q' 0, level e, q' 1) : ℝ × ℝ × ℝ) ∈ U ∩ within F := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (hU.mem_nhds (hbU hq))] with q' h
    exact ⟨h, hw _ _⟩
  refine ⟨?_, hjU.mono fun q' h => (H _ h).2.1.2 ⟨e, he, rfl⟩, ?_⟩
  · have h₁ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin 2) => ((q 0, level e, q 1) : ℝ × ℝ × ℝ)) q := by
      refine ContDiffAt.contMDiffAt ?_
      fun_prop
    exact ContMDiffWithinAt.contMDiffAt 
      (s := {q' : EuclideanSpace ℝ (Fin 2) | ((q' 0, level e, q' 1) : ℝ × ℝ × ℝ) ∈ U ∩ within F})
      ((hs _ ⟨hbU hq, hw _ _⟩).comp q h₁.contMDiffWithinAt fun q' h => h) hjU
  set p : ℝ × ℝ × ℝ := (q 0, level e, q 1) with hp
  have hpU : p ∈ U ∩ within F := ⟨hbU hq, hw _ _⟩
  let M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p
  have hM : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p M :=
    (((hs _ hpU).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU.1))
        self_mem_nhdsWithin)).hasMFDerivWithinAt
  let y₀ : EuclideanHalfSpace (2 + 1) := ⟨0, le_rfl⟩
  let A : EuclideanHalfSpace (2 + 1) → ℝ × ℝ × ℝ := halfBox e q ∘ (𝓡∂ (2 + 1))
  have hA₀ : A y₀ = p := by
    change halfBox e q 0 = p
    simp [halfBox, hp]
  have hAs : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ A := by
    have h : ContDiff ℝ ∞ (halfBox e q) := by
      unfold halfBox
      fun_prop
    exact h.contMDiff.comp (𝓡∂ (2 + 1)).contMDiff
  have hA₁ : ∀ y : EuclideanHalfSpace (2 + 1), y.1 0 ≤ 1 → A y ∈ within F := fun y h => by
    have h₀ : 0 ≤ y.1 0 := y.2
    change (_ → 0 ≤ level e + cond e (-1) 1 * y.1 0) ∧ (_ → level e + cond e (-1) 1 * y.1 0 ≤ 1)
    cases e <;> simp [level] <;> constructor <;> intro <;> linarith
  have hT : ∀ᶠ y in 𝓝 y₀, A y ∈ U ∩ within F := by
    have h₁ : Continuous fun y : EuclideanHalfSpace (2 + 1) => y.1 0 := by fun_prop
    filter_upwards [hAs.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hA₀ ▸ hpU.1)),
      h₁.continuousAt.eventually_le_const (show (y₀.1 0 : ℝ) < 1 by simp [y₀])] with y h h'
    exact ⟨h, hA₁ y h'⟩
  have hAd : HasMFDerivAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (f ∘ A) y₀ (M.comp (halfBoxLin e)) := by
    have h := HasMFDerivWithinAt.comp (s := {y | A y ∈ U ∩ within F}) (u := within F) y₀
      (hA₀ ▸ hM) (hasMFDerivAt_halfBox y₀).hasMFDerivWithinAt fun y h => h.2
    exact h.hasMFDerivAt hT
  have hAf : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (f ∘ A) y₀ :=
    ContMDiffWithinAt.contMDiffAt (s := {y | A y ∈ U ∩ within F})
      (ContMDiffWithinAt.comp y₀ (hA₀ ▸ hs _ hpU) (hAs y₀).contMDiffWithinAt fun y h => h) hT
  let o : Manifold.Orientation (𝓡∂ (2 + 1)) W.W :=
    cond e W.orientation.toOrientation (-W.orientation.toOrientation)
  have hS : ∀ y : EuclideanHalfSpace (2 + 1), A y ∈ U ∩ within F → 0 < y.1 0 → y.1 0 < 1 →
      halfSpaceOrientation.toOrientation.PreservesAt o (f ∘ A) y := fun y hy h₀ h₁ => by
    have hl : (A y).2.1 ∈ Ioo (0 : ℝ) 1 := by
      change level e + cond e (-1) 1 * y.1 0 ∈ Ioo (0 : ℝ) 1
      cases e <;> simp [level] <;> constructor <;> linarith
    have hn : within F ∈ 𝓝 (A y) := by
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hl)] with p hp
      exact ⟨fun _ => hp.1.le, fun _ => hp.2.le⟩
    have hi : f (A y) ∈ (𝓡∂ (2 + 1)).interior W.W := by
      refine (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      obtain ⟨e', -, h⟩ := (H _ hy).2.1.1 hb
      rw [h] at hl
      cases e' <;> simp [level] at hl
    have hfo := preservesAt_swap_iff.1 ((H _ hy).2.2 hi)
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (A y) :=
      ((hs _ hy).contMDiffAt (inter_mem (hU.mem_nhds hy.1) hn)).mdifferentiableAt (by simp)
    refine Manifold.Orientation.PreservesAt.comp ?_ (preservesAt_halfBox y) hfd
      ((hAs y).mdifferentiableAt (by simp))
    cases e
    exacts [Manifold.Orientation.preservesAt_neg_neg_iff.2 hfo, hfo]
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    M.comp (halfBoxLin e)
  have hDb : Function.Bijective D := by
    have h : Function.Injective D := (H _ hpU).1.comp fun v w h => by
      have h₁ : v 1 = w 1 := congrArg (·.1) h
      have h₂ : cond e (-1) 1 * v 0 = cond e (-1) 1 * w 0 := congrArg (·.2.1) h
      have h₃ : v 2 = w 2 := congrArg (·.2.2) h
      have h₀ : v 0 = w 0 := by cases e <;> simpa using h₂
      ext i
      fin_cases i
      exacts [h₀, h₁, h₃]
    exact ⟨h, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h⟩
  have hP : halfSpaceOrientation.toOrientation.PreservesAt o (f ∘ A) y₀ := by
    refine Manifold.Orientation.preservesAt_of_mem_closure (hAf.of_le (by simp))
      (hAd.mfderiv ▸ hDb) ?_
    let c : ℝ → EuclideanHalfSpace (2 + 1) := fun t => ⟨|t| • EuclideanSpace.single 0 1, by simp⟩
    have hc : Continuous c := (continuous_abs.smul continuous_const).subtype_mk _
    have hc₀ : c 0 = y₀ := Subtype.ext (by simp [c, y₀])
    have hc₁ : Tendsto c (𝓝[>] 0) (𝓝 y₀) := hc₀ ▸ hc.continuousAt.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc₁ ?_
    filter_upwards [hc₁ hT, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht ht'
    refine hS _ ht ?_ ?_
    · simpa [c] using ht'.1.ne'
    · simpa [c, abs_of_pos ht'.1] using ht'.2
  have hj' : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (face f e) q (D.comp halfSpaceEdge) := by
    have h₁ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => ((q 0, level e, q 1) : ℝ × ℝ × ℝ))
        ((halfBoxLin e).comp halfSpaceEdge) q := by
      have h : (fun q : EuclideanSpace ℝ (Fin 2) => ((q 0, level e, q 1) : ℝ × ℝ × ℝ)) = fun q =>
          (0, level e, 0) + (halfBoxLin e).comp halfSpaceEdge q := by
        funext q
        simp [halfBoxLin, halfSpaceEdge]
      rw [h]
      exact ((halfBoxLin e).comp halfSpaceEdge).hasFDerivAt.const_add _
    have h₂ := HasMFDerivWithinAt.comp (s := univ) (u := within F) q hM
      h₁.hasMFDerivAt.hasMFDerivWithinAt
      fun q' _ => hw _ _
    exact hasMFDerivWithinAt_univ.1 h₂
  have hb : face f e q ∈ (𝓡∂ (2 + 1)).boundary W.W := (H _ hpU).2.1.2 ⟨e, he, rfl⟩
  have hfA : (f ∘ A) y₀ = face f e q := congrArg f hA₀
  have h₀ : ∀ v, D (halfSpaceEdge v) 0 = 0 := fun v => by
    have h := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hj'.mdifferentiableAt hb v
    rwa [hj'.mfderiv] at h
  have h₁ : D (EuclideanSpace.single 0 1) 0 * HQFT.boundaryOrientationDet (D.comp halfSpaceEdge) =
      -LinearMap.det D.toLinearMap := by
    rw [HQFT.boundaryOrientationDet_comp_left D h₀, boundaryOrientationDet_halfSpaceEdge,
      mul_neg_one]
  have h₂ : 0 ≤ D (EuclideanSpace.single 0 1) 0 := by
    have h := HQFT.mfderiv_single_zero_nonneg hAd.mdifferentiableAt (hfA ▸ hb)
    rwa [hAd.mfderiv] at h
  have h₃ : halfSpaceOrientation.toOrientation.PreservesAt W.orientation.toOrientation (f ∘ A) y₀ ↔
      0 < ((W.orientation.sign (face f e q) : ℤ) : ℝ) * LinearMap.det D.toLinearMap := by
    refine (HQFT.ManifoldOrientation.preservesAt_toOrientation_iff halfSpaceOrientation
      W.orientation (f := f ∘ A) y₀).trans ?_
    rw [hAd.mfderiv, hfA]
    change 0 < (((1 * _ : ℤˣ) : ℤ) : ℝ) * _ ↔ _
    rw [one_mul]
    rfl
  have h₄ : LinearMap.det D.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective D.toLinearMap hDb)).ne_zero
  have h₅ : ((W.orientation.sign (face f e q) : ℤ) : ℝ) ≠ 0 := by simp
  rw [hj'.mfderiv]
  change 0 < _ * (_ * HQFT.boundaryOrientationDet (D.comp halfSpaceEdge))
  set σ := ((W.orientation.sign (face f e q) : ℤ) : ℝ)
  set d := LinearMap.det D.toLinearMap
  set b := HQFT.boundaryOrientationDet (D.comp halfSpaceEdge)
  set a := D (EuclideanSpace.single 0 1) 0
  have h₆ : a * (σ * b) = -(σ * d) := by linear_combination σ * h₁
  cases e
  · have h₇ : σ * d < 0 := (not_lt.1 fun h => (h₃.2 h).not_neg hP).lt_of_ne (mul_ne_zero h₅ h₄)
    rw [cond_false, one_mul]
    exact pos_of_mul_pos_right (h₆ ▸ neg_pos.2 h₇) h₂
  · have h₇ : 0 < σ * d := h₃.1 hP
    rw [cond_true, neg_one_mul]
    refine pos_of_mul_pos_right (a := a) ?_ h₂
    rw [mul_neg, h₆, neg_neg]
    exact h₇

end Box

end FurtherTheory.GraphHQFT
