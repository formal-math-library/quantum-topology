/-
The elementary skein cobordisms of the example.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Critical
import Canon.Lemmas.InstantonFloer.CubeExample.Metric

/-!
# The skein cobordisms of the example

On the surface of the edge from the link `j` to the link `j - 1` the time has one critical point,
the centre at the time `1/2`, a saddle: off the centre the equations are already regular in the
space directions.

## Main definitions and results

* `InstantonFloer.CubeExample.exampleSaddleCobordism`: the skein cobordism with its metric, for
  every integer.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace InstantonFloer.CubeExample

/-- **Example.**  The elementary skein cobordism of the example with its metric. -/
def exampleSaddleCobordism (i : ℤ) : SaddleCobordism exampleCube i where
  surface := exampleSaddle.edgeSurface (fun _ => i) (fun _ => i - 1)
  left := vertexForm (i : ZMod 3)
  right := vertexForm ((i - 1 : ℤ) : ZMod 3)
  metric := edgeForm (i : ZMod 3)
  isSaddle := by
    obtain ⟨n, K, hK⟩ := exists_links
    refine ⟨n, K, hK, ?_⟩
    have h : ((i : ℤ) : ZMod 3) = ((i - 1 : ℤ) : ZMod 3) + 1 := by push_cast; ring
    have e : Prod.swap ⁻¹' exampleSaddle.edgeSurface (fun _ : Fin 1 => i) (fun _ => i - 1) =
        exampleSlab (i : ZMod 3) := by
      refine Eq.trans ?_
        (pieceSurface_exampleCube (v := fun _ => (i : ZMod 3))
          (u := fun _ => ((i - 1 : ℤ) : ZMod 3)) h)
      rw [CubeSaddleData.edgeSurface, preimage_preimage]
      rfl
    rw [e]
    exact isEdgeCobordism_exampleSlab hK (v := fun _ => (i : ZMod 3))
      (u := fun _ => ((i - 1 : ℤ) : ZMod 3)) h
  morse := by
    have hE := edgeSurface_exampleSaddle (v := fun _ : Fin 1 => i) (u := fun _ => i - 1) (by ring)
    have hC := cylindricalCompletion_exampleSaddle (v := fun _ : Fin 1 => i) (u := fun _ => i - 1)
      (by ring)
    have hmem : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / 8 → saddleParam (i : ZMod 3) q ∈
        exampleSaddle.edgeSurface (fun _ : Fin 1 => i) (fun _ => i - 1) := fun q hq => by
      rw [hE]
      exact ⟨(saddleParam_mem _ hq).2, (saddleParam_mem _ hq).1, mem_univ _⟩
    have h0 : saddleParam (i : ZMod 3) 0 = (1 / 2, 0) := by
      refine Prod.ext (by simp [saddleParam]) ?_
      show Knot.saddleTurn (i : ZMod 3) _ = 0
      rw [LinearIsometryEquiv.map_eq_zero_iff]
      ext k
      fin_cases k <;> simp
    refine ⟨(1 / 2, 0), h0 ▸ hmem 0 (by norm_num), rfl,
      ⟨{q | q.1 ^ 2 + q.2 ^ 2 < 1 / 8}, saddleParam (i : ZMod 3),
        isOpen_lt (by fun_prop) continuous_const, by norm_num, h0,
        (ContMDiff.prodMk (contMDiff_iff_contDiff.2 (contDiff_saddleParam (i : ZMod 3)).fst)
          (contMDiff_iff_contDiff.2 (contDiff_saddleParam _).snd)).contMDiffOn,
        injective_mfderiv_saddleParam _, fun q hq => ⟨hmem q hq, rfl⟩⟩, fun x hx hne => ?_⟩
    rw [hC] at hx ⊢
    obtain ⟨γ, w, hγ0, hγ, hw, hev⟩ := exists_curve_exampleSurface _ hx hne
    have hd := hγ.differentiableAt
    refine ⟨γ, hγ0, hd.fst.mdifferentiableAt.prodMk hd.snd.mdifferentiableAt, hev, ?_⟩
    have h1 : HasDerivAt (fun r => (γ r).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h1.deriv]
    exact hw
  left_isCone := isConeAnglePiMetric_vertexForm _
  right_isCone := isConeAnglePiMetric_vertexForm _
  metric_isCone := by
    rw [cylindricalCompletion_exampleSaddle (v := fun _ : Fin 1 => i) (u := fun _ => i - 1)
      (by ring)]
    exact isConeAnglePiMetric_edgeForm _
  collar := ⟨1 / 16, by norm_num, fun x => ⟨fun hx => eq_cylinderForm (edgeForm_of_le _ hx),
    fun hx => by
      refine (eq_cylinderForm (edgeForm_of_ge _ (by linarith))).trans ?_
      push_cast
      rfl⟩⟩
  product_off x hx := eq_cylinderForm (edgeForm_of_outside _
    (not_le.1 fun hle => hx ⟨x.2, mem_closedBall_zero_iff.2 hle, rfl⟩))

end InstantonFloer.CubeExample
