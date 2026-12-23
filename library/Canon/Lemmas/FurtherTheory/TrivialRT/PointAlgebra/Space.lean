import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Exponents
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.EquatorSpace
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Factors

/-!
# States on the sphere with one circle

The space of the sphere with one circle is a copy of the centre of the algebra of the circle, and
this algebra acts there by multiplication.

## Main results

* `FurtherTheory.EulerExamples.Equator.range_eq_range_centralState`: the space.
* `FurtherTheory.EulerExamples.Equator.mulEdge_centralState`: the action.
-/

open CategoryTheory Finset DefectTQFT DefectTQFT.Ribbonisation DefectTQFT.StratifiedComplex
open FurtherTheory.EulerRT

universe u

noncomputable section

namespace FurtherTheory.EulerExamples.Equator

variable {k : Type u} [Field k] {σ : SurfaceLabel k}

theorem sum_coord_mul_counit {x : σ.carrier} (hx : x ∈ Subalgebra.center k σ.carrier)
    (b : Fin σ.rank) (p q : σ.carrier) :
    ∑ j : Fin σ.rank, σ.coord b (x * σ.vec j) *
      σ.frobenius.counit (p * σ.copairingVec j * q) =
        σ.frobenius.counit (x * (p * σ.copairingVec b * q)) := by
  have hc (y : σ.carrier) : x * y = y * x := (Subalgebra.mem_center_iff.1 hx y).symm
  have h := σ.toSurfaceAlgebra.lift_copairing_mul_comm (σ.coord b)
    (σ.frobenius.counit ∘ₗ LinearMap.mulRight k q ∘ₗ LinearMap.mulLeft k p) hc 1
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, one_mul] at h
  rw [Fin.sum_univ_eq_sum_range fun j => σ.coord b (x * σ.vec j) *
    σ.frobenius.counit (p * σ.copairingVec j * q), h, ← Fin.sum_univ_eq_sum_range fun j =>
      σ.coord b (σ.vec j) * σ.frobenius.counit (p * (x * σ.copairingVec j) * q)]
  have hb (j : Fin σ.rank) : σ.coord b (σ.vec j) = if j = b then 1 else 0 := by
    rw [σ.coord_of_lt b.2, σ.vec_of_lt j.2, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  simp only [hb, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [← mul_assoc p, ← hc p]
  simp only [mul_assoc]

/-- Multiplication at one edge of the circle. -/
theorem mulEdge_centralState (x c : Subalgebra.center k σ.carrier) :
    mulEdge (side σ 1) (x : σ.carrier) (centralState σ.toSurfaceAlgebra exitVec c) =
      centralState σ.toSurfaceAlgebra exitVec (x * c) := by
  classical
  funext b
  let v (i : Fin 3) : σ.carrier := σ.copairingVec (b.1 (side σ i))
  have hv (j : Fin σ.rank) : exitVec (Function.update b.1 (side σ 1) j, b.2) =
      v 0 * σ.copairingVec j * v 2 := by
    have h (i : Fin 3) (hi : i ≠ 1) :
        σ.copairingVec (Function.update b.1 (side σ 1) j (side σ i)) = v i :=
      congrArg (fun r => σ.copairingVec (Fin.val r))
        (Function.update_of_ne (fun e => hi ((side_bijective σ).1 e)) _ b.1)
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (h 0 (by decide))
      (congrArg (fun r => σ.copairingVec (Fin.val r)) (Function.update_self _ _ b.1)))
        (h 2 (by decide))
  refine (mulEdge_apply _ _ _ b).trans ((sum_congr rfl fun j _ => ?_).trans
    ((sum_coord_mul_counit x.2 (b.1 (side σ 1)) (c * v 0) (v 2)).trans ?_))
  · exact congrArg (fun y => σ.coord (b.1 (side σ 1)) (x * σ.vec j) * σ.frobenius.counit y)
      ((congrArg ((c : σ.carrier) * ·) (hv j)).trans (by simp only [mul_assoc]))
  · change σ.frobenius.counit (x * (c * v 0 * v 1 * v 2)) =
      σ.frobenius.counit (x * c * (v 0 * v 1 * v 2))
    simp only [mul_assoc]

variable {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
  {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
    Z.obj X →ₗ[k] (EndColouring X.complex → k)}

/-- The space of the sphere with one circle. -/
theorem range_eq_range_centralState (hZ : IsEulerRTTheory Z ι)
    (μ : EndFraming (equatorObj σ).complex) : LinearMap.range (ι (equatorObj σ) μ) =
      LinearMap.range (centralState σ.toSurfaceAlgebra exitVec) :=
  let ⟨d⟩ := nonempty_eulerFraming (thinCylinder (equatorObj σ)) μ μ
  (hZ.2.1 _ μ _ d (toHom_thinCylinder _)).trans (range_value d)

end FurtherTheory.EulerExamples.Equator
