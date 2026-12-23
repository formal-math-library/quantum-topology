/-
Metrics which change the line element of a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.UnitField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Metrics which change the line element of a circle

The product of a surface and a torus gets other metrics: the line element of the second circle is
multiplied with a function on this circle.  The product metric may be given by other frames.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSmoothFamily_diagonal`: the metrics, for any smooth family
  of functions.
* `FurtherProofs.InstantonKnot.exists_isSmoothFamily_of_periodic`: the same in other frames.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {v : Λ × ℝ → ℝ}

/-- A smooth family of periodic functions on the line is one of functions on the circle. -/
private theorem contMDiff_lift (hv : ContDiff ℝ ∞ v)
    (hv1 : ∀ l, Function.Periodic (fun t => v (l, t)) 1) :
    ContMDiff (𝓘(ℝ, Λ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun z : Λ × FlatTorus 2 => v (z.1, z.2.lift 1) := by
  intro z
  have h1 : ContMDiffAt (𝓘(ℝ, Λ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun w : Λ × FlatTorus 2 => v (w.1, extChartAt (𝓡 2) z.2 w.2 1)) z := by
    have h2 : ContMDiffAt (𝓘(ℝ, Λ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun w : Λ × FlatTorus 2 => extChartAt (𝓡 2) z.2 w.2 1) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.contMDiffAt).comp z
        ((contMDiffAt_extChartAt (n := ∞)).comp z contMDiffAt_snd)
    exact (hv.contMDiff.contMDiffAt).comp z (contMDiffAt_fst.prodMk_space h2)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 2) z.2)] with w hw
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1
    ((FlatTorus.proj_extChartAt z.2 hw).trans w.2.proj_lift.symm) 1
  have h2 := (hv1 w.1).int_mul n (extChartAt (𝓡 2) z.2 w.2 1)
  rwa [mul_one, ← hn, add_sub_cancel] at h2

omit [IsManifold I ∞ B] in
/-- The factor of the second circle. -/
private theorem contMDiff_inv_lift (hv : ContDiff ℝ ∞ v) (hv0 : ∀ z, 0 < v z)
    (hv1 : ∀ l, Function.Periodic (fun t => v (l, t)) 1) :
    ContMDiff (𝓘(ℝ, Λ).prod (I.prod (𝓡 2))) 𝓘(ℝ, ℝ) ∞
      fun z : Λ × (B × FlatTorus 2) => (v (z.1, z.2.2.lift 1))⁻¹ :=
  ((contMDiff_lift hv hv1).comp (contMDiff_fst.prodMk
    (contMDiff_snd.comp contMDiff_snd))).inv₀ fun _ => (hv0 _).ne'

/-- The field of the second circle. -/
private def circleField (I : ModelWithCorners ℝ E H) (p : B × FlatTorus 2) :
    TangentSpace (I.prod (𝓡 2)) p :=
  ((0, (√π)⁻¹ • EuclideanSpace.single 1 1) : E × EuclideanSpace ℝ (Fin 2))

private theorem frame_three (T₂ : MetricFrame I B 2) (p : B × FlatTorus 2) :
    (T₂.prod squareTorus).frame (3 : Fin (2 + 2)) p = circleField I p :=
  productFrame_natAdd T₂.frame squareTorus.frame 1 p

private theorem contMDiff_circleField (T₂ : MetricFrame I B 2) :
    ContMDiff (I.prod (𝓡 2)) ((I.prod (𝓡 2)).prod 𝓘(ℝ, E × EuclideanSpace ℝ (Fin 2))) ∞
      fun p : B × FlatTorus 2 => (⟨p, circleField I p⟩ : TangentBundle (I.prod (𝓡 2)) _) := by
  intro p
  have hk := (T₂.prod squareTorus).mem_source_index p
  set k := (T₂.prod squareTorus).index p
  have h1 := ((T₂.prod squareTorus).isLocalFrameOn k).contMDiffAt
    ((T₂.prod squareTorus).isOpen_source k) hk (3 : Fin (2 + 2))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  refine congrArg (Bundle.TotalSpace.mk q) (Eq.trans ?_ (sum_smul_productFrame (fun l =>
    productTurn (T₂.turn k.1 q.1) (squareTorus.turn k.2 q.2) (Fin.natAdd 2 1) l) q).symm)
  simp only [productTurn_natAdd_castAdd, productTurn_natAdd_natAdd]
  have h2 (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
      w 1 = ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j • w j := by simp [Fin.sum_univ_two]
  refine Prod.ext ?_ (h2 fun j => (√π)⁻¹ • EuclideanSpace.single j 1)
  show (0 : E) = ∑ i, (0 : ℝ) • (T₂.frame i q.1 : E)
  exact (Finset.sum_eq_zero fun i _ => zero_smul ℝ (T₂.frame i q.1 : E)).symm

section Frame

variable {T₂ : MetricFrame I B 2} {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  (hT : T.frame = (T₂.prod squareTorus).frame)
include hT

private theorem coeff_circleField (p : B × FlatTorus 2) (i : Fin 4) :
    T.coeff i p (circleField I p) = (Pi.single 3 1 : Fin 4 → ℝ) i := by
  have h : circleField I p = T.frame 3 p := by rw [hT, ← frame_three T₂]
  rw [← T.coeff_sum_smul p (Pi.single 3 1 : Fin 4 → ℝ) i, h]
  simp [Pi.single_apply, ite_smul]

/-- The metrics in the frames of the product. -/
private theorem exists_isSmoothFamily (hv : ContDiff ℝ ∞ v) (hv0 : ∀ z, 0 < v z)
    (hv1 : ∀ l, Function.Periodic (fun t => v (l, t)) 1) :
    ∃ G : Λ → T.Stretch, MetricFrame.IsSmoothFamily G ∧
      (∀ l x y, (G l).toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (l, y 1))⁻¹]) ∧
        ∀ l p, (G l).toFun p =
          stretchMatrix (fun i => T.coeff i p (circleField I p)) (v (l, p.2.lift 1))⁻¹ := by
  have h1 (p : B × FlatTorus 2) : ∑ i, T.coeff i p (circleField I p) ^ 2 = 1 := by
    refine (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (coeff_circleField hT p i)).trans ?_
    simp [Pi.single_apply]
  obtain ⟨G, hG, hG'⟩ := MetricFrame.exists_isSmoothFamily_stretchMatrix (T := T)
    (contMDiff_circleField T₂) h1 (contMDiff_inv_lift hv hv0 hv1) fun z => inv_pos.2 (hv0 _)
  refine ⟨G, hG, fun l x y => ?_, hG'⟩
  have h4 : v (l, (FlatTorus.proj y).lift 1) = v (l, y 1) := by
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj y).proj_lift.symm 1
    have h5 := (hv1 l).int_mul n (y 1)
    rwa [mul_one, ← hn, add_sub_cancel] at h5
  rw [hG', funext (coeff_circleField hT _), h4]
  refine (stretchMatrix_single 3 _).trans (congrArg Matrix.diagonal (funext fun i => ?_))
  fin_cases i <;> simp

/-- **Metrics which change the line element of a circle**, in the frames of the product. -/
theorem exists_isSmoothFamily_diagonal (hv : ContDiff ℝ ∞ v) (hv0 : ∀ z, 0 < v z)
    (hv1 : ∀ l, Function.Periodic (fun t => v (l, t)) 1) :
    ∃ G : Λ → T.Stretch, MetricFrame.IsSmoothFamily G ∧ ∀ l x y,
      (G l).toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (l, y 1))⁻¹] :=
  have ⟨G, hG, hG', _⟩ := exists_isSmoothFamily hT hv hv0 hv1
  ⟨G, hG, hG'⟩

end Frame

/-- **Metrics which change the line element of a circle**, in any frames. -/
theorem exists_isSmoothFamily_of_periodic {T₂ : MetricFrame I B 2}
    {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
    (hT : (T₂.prod squareTorus).IsIsometry T (.refl _)) (hv : ContDiff ℝ ∞ v) (hv0 : ∀ z, 0 < v z)
    (hv1 : ∀ l, Function.Periodic (fun t => v (l, t)) 1) :
    ∃ G : Λ → T.Stretch, MetricFrame.IsSmoothFamily G ∧ (∀ l x, ((G l).toFun x).PosDef) ∧
      ∀ l, ∃ G₀ : (T₂.prod squareTorus).Stretch,
        (∀ x y, G₀.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (l, y 1))⁻¹]) ∧
          ((T₂.prod squareTorus).stretch G₀).IsIsometry (T.stretch (G l)) (.refl _) := by
  have h3 (p : B × FlatTorus 2) : mfderiv (I.prod (𝓡 2)) (I.prod (𝓡 2))
      (OpenPartialHomeomorph.refl (B × FlatTorus 2)) p (circleField I p) = circleField I p :=
    congrArg (fun L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ] E × EuclideanSpace ℝ (Fin 2) =>
      L (circleField I p)) mfderiv_id
  have h2 (p : B × FlatTorus 2) : ∑ i, T.coeff i p (circleField I p) ^ 2 = 1 := by
    have h4 := hT.sum_coeff_sq_eq (x := p) trivial (circleField I p)
    rw [h3] at h4
    refine h4.trans ((Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) (coeff_circleField (T := T₂.prod squareTorus) rfl p i)).trans ?_)
    simp [Pi.single_apply]
  obtain ⟨G, hG, hG'⟩ := MetricFrame.exists_isSmoothFamily_stretchMatrix (T := T)
    (contMDiff_circleField T₂) h2 (contMDiff_inv_lift hv hv0 hv1) fun z => inv_pos.2 (hv0 _)
  obtain ⟨G₀, -, hd, hG₀⟩ := exists_isSmoothFamily (T := T₂.prod squareTorus) rfl hv hv0 hv1
  refine ⟨G, hG, fun l x => ?_, fun l => ⟨G₀ l, hd l, ?_⟩⟩
  · rw [hG']
    exact posDef_stretchMatrix (by simpa [dotProduct, ← sq] using h2 x) (inv_pos.2 (hv0 _))
  · exact hT.stretch_stretchMatrix (fun x _ => h3 x) (fun x _ => hG' l x) fun x _ => hG₀ l x

end FurtherProofs.InstantonKnot
