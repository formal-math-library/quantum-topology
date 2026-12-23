/-
Unit fields as vector fields of the manifold.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Unit fields are smooth vector fields of length one

A `UnitField` is given by its components in the charts of an atlas.  These are the components of
exactly one smooth section of the tangent bundle, and every smooth section of length one arises in
this way.

## Main results

* `InstantonFloer.Admissible.UnitField.existsUnique_section`: the section of a unit field.
* `InstantonFloer.Admissible.UnitField.exists_of_contMDiff`: the unit field of a section.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.Marking

noncomputable section

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {i j : A.Index} {x : Coord 3}

namespace InstantonWeb.BifoldAtlas

/-- The differential of a chart is invertible. -/
theorem isInvertible_mfderiv_chart (hx : x ∈ A.domain i) :
    (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x).IsInvertible :=
  have h := A.bijective_mfderiv i x hx (isFree_of_mem_domain hx)
  ⟨_, ContinuousLinearEquiv.coe_ofBijective (E := Coord 3) (F := EuclideanSpace ℝ (Fin 3)) _
    (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2)⟩

/-- The differentials of two charts differ by that of the change of charts. -/
theorem mfderiv_chart_fderiv {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ)
    (hx : x ∈ U) (v : Coord 3) : (mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (ψ x) (fderiv ℝ ψ x v) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x v := by
  obtain ⟨hU, -, hψ, hs, he⟩ := h
  have e : A.chart j ∘ ψ =ᶠ[𝓝 x] A.chart i := eventually_of_mem (hU.mem_nhds hx) he
  refine Eq.trans ?_ (DFunLike.congr_fun e.mfderiv_eq v)
  rw [mfderiv_comp x ((A.contMDiffAt_chart j _ (hψ hx)
    (isFree_of_mem_domain (hψ hx))).mdifferentiableAt (by simp))
    ((hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl

end InstantonWeb.BifoldAtlas

namespace InstantonFloer.Admissible.UnitField

open BifoldAtlas

variable [IsManifold I ∞ M] {g : BifoldMetric A}

/-- **A unit field is one vector field of the manifold**: its components in the charts are those of
exactly one section of the tangent bundle, which is smooth. -/
theorem existsUnique_section (ξ : UnitField g) : ∃! V : ∀ p : M, TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle I M)) ∧
      ∀ i, ∀ x ∈ A.domain i,
        mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = V (A.chart i x) := by
  have key {i j x y} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) :
      (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) y (ξ.toFun j y) := by
    obtain ⟨U, ψ, hU, hxU, hi, rfl, hψ⟩ := A.exists_lift i j x hx y hy h
    rw [← ξ.fderiv_lift i j U ψ ⟨hU, hi, hψ⟩ x hxU]
    exact (mfderiv_chart_fderiv ⟨hU, hi, hψ⟩ hxU _).symm
  choose i x hx he using A.exists_chart
  let V (p : M) : TangentSpace I p := (mfderiv 𝓘(ℝ, Coord 3) I (A.chart (i p)) (x p)
    (ξ.toFun (i p) (x p)) : EuclideanSpace ℝ (Fin 3))
  have hV {j y} (hy : y ∈ A.domain j) :
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) y (ξ.toFun j y) = V (A.chart j y) :=
    key hy (hx _) (he _).symm
  have hsm {j y} (hy : y ∈ A.domain j) : ContMDiffAt I I.tangent ∞
      (fun p => (⟨p, V p⟩ : TangentBundle I M)) (A.chart j y) := by
    have hc {y} (hy : y ∈ A.domain j) := A.contMDiffAt_chart j y hy (isFree_of_mem_domain hy)
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) I ∞ (A.chart j) y :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem ((A.isOpen_domain j).mem_nhds hy) fun _ => hc)
        (A.bijective_mfderiv j y hy (isFree_of_mem_domain hy))
    let s : M → Coord 3 := hl.localInverse
    have hs := hl.localInverse_contMDiffAt
    have hsy : s (A.chart j y) = y := hl.localInverse_left_inv hl.localInverse_mem_target
    have hy' : s (A.chart j y) ∈ A.domain j := by rwa [hsy]
    have hinv {q : M} (hq : q ∈ hl.localInverse.source) (hq' : s q ∈ A.domain j) :
        (mfderiv I 𝓘(ℝ, Coord 3) s q).IsInvertible ∧ (mfderiv I 𝓘(ℝ, Coord 3) s q).inverse =
          mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (s q) := by
      have h₁ : mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (s q) ∘L mfderiv I 𝓘(ℝ, Coord 3) s q =
          .id ℝ (EuclideanSpace ℝ (Fin 3)) :=
        (mfderiv_comp q ((hc hq').mdifferentiableAt (by simp))
          (hl.localInverse.mdifferentiableAt (by simp) hq)).symm.trans
            ((hl.localInverse_eqOn_right.eventuallyEq_of_mem
              (hl.localInverse_open_source.mem_nhds hq)).mfderiv_eq.trans mfderiv_id)
      have h₂ : mfderiv I 𝓘(ℝ, Coord 3) s q ∘L mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (s q) =
          .id ℝ (Coord 3) := ContinuousLinearMap.ext fun v =>
        (A.bijective_mfderiv j _ hq' (isFree_of_mem_domain hq')).1 (DFunLike.congr_fun h₁ _)
      exact ⟨.of_inverse h₂ h₁, ContinuousLinearMap.inverse_eq h₂ h₁⟩
    have hW : ContMDiffAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3).tangent ∞
        (fun z => (⟨z, ξ.toFun j z⟩ : TangentBundle 𝓘(ℝ, Coord 3) (Coord 3)))
        (s (A.chart j y)) := by
      rw [hsy]
      exact contMDiffAt_vectorSpace_iff_contDiffAt.2
        ((ξ.contDiffOn_toFun j).contDiffAt ((A.isOpen_domain j).mem_nhds hy))
    refine (hW.mpullback_vectorField_preimage hs
      (hinv hl.localInverse_mem_source hy').1 le_rfl).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source,
      hs.continuousAt.preimage_mem_nhds ((A.isOpen_domain j).mem_nhds hy')] with q hq hq'
    exact congrArg (Bundle.TotalSpace.mk q) ((key (hx q) hq' ((he q).trans
      (hl.localInverse_right_inv hq).symm)).trans (DFunLike.congr_fun (hinv hq hq').2 _).symm)
  exact ⟨V, ⟨fun p => he p ▸ hsm (hx p), fun j y hy => hV hy⟩, fun W hW => funext fun p => by
    have h := (hW.2 _ _ (hx p)).symm.trans (hV (hx p))
    rwa [he p] at h⟩

/-- **Every smooth vector field of length one is a unit field.** -/
theorem exists_of_contMDiff {V : ∀ p : M, TangentSpace I p}
    (hV : ContMDiff I I.tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle I M)))
    (h1 : ∀ i, ∀ x ∈ A.domain i, ∀ v : Coord 3,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x v = V (A.chart i x) →
        ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν = 1) :
    ∃ ξ : UnitField g, ∀ i, ∀ x ∈ A.domain i,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = V (A.chart i x) := by
  have h {i x} (hx : x ∈ A.domain i) : mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
      (VectorField.mpullback 𝓘(ℝ, Coord 3) I (A.chart i) V x) = V (A.chart i x) :=
    (isInvertible_mfderiv_chart hx).self_apply_inverse _
  refine ⟨⟨fun i => VectorField.mpullback 𝓘(ℝ, Coord 3) I (A.chart i) V, fun i x hx => ?_,
    fun i x hx => h1 i x hx _ (h hx), fun i j U ψ hl r hr => ?_⟩, fun i x hx => h hx⟩
  · exact (contMDiffAt_vectorSpace_iff_contDiffAt.1 ((hV _).mpullback_vectorField_preimage
      (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)) (isInvertible_mfderiv_chart hx)
      le_rfl)).contDiffWithinAt
  · refine (A.bijective_mfderiv j _ (hl.2.2.1 hr) (isFree_of_mem_domain (hl.2.2.1 hr))).1 ?_
    refine ((mfderiv_chart_fderiv hl hr _).trans (h (hl.2.1 hr))).trans (Eq.trans ?_
      (h (hl.2.2.1 hr)).symm)
    exact congrArg (fun p => (V p : EuclideanSpace ℝ (Fin 3))) (hl.2.2.2.2 r hr).symm

end InstantonFloer.Admissible.UnitField
