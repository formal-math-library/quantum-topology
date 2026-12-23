/-
The curl of the Hennings algorithm with its base point moved past a passage.
-/
import Canon.Hennings.Bead
import Canon.Lemmas.Hopf.RibbonCurl
import Canon.Lemmas.Hopf.UnimodularOfPivotal

/-!
# The two base points of the curl

The diagram of the unknot with one crossing of writhe `1` and Whitney degree `0` has two arcs,
so two places for the base point.  With the base point before the overpassage its rotational
Gauss code is `[(0, true, 1), (0, false, -1)]`, and the Hennings algorithm gives `λ(G S(u)) = λ(v)`
in a ribbon Hopf algebra with Drinfeld element `u`, ribbon element `v` and balancing element
`G = u v⁻¹`.  With the base point between the two passages the code is
`[(0, false, -1), (0, true, 1)]`, and the algorithm gives `λ(G u) = λ(G² v)`.

For a right integral `λ` on a unimodular Hopf algebra the two scalars agree, since
`λ(x y) = λ(S²(y) x)`.  Conversely, if they agree and `λ(v) ≠ 0`, the Hopf algebra is unimodular:
a right integral on a Hopf algebra that is not unimodular vanishes at `G² z` for every central
element `z`.

## Main results

* `Hennings.bracket_curl_pos_rotate`: the scalar of the second code is `λ(G² v)`.
* `Hennings.isUnimodular_of_bracket_curl_pos_rotate`: if it is `λ(v) ≠ 0`, then `H` is
  unimodular.
-/

namespace Hennings

open HopfAlgebra TensorProduct

section Ring

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) {ι : Type*} [Fintype ι]
  (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- The curl of writhe `1` with its base point between the underpassage and the overpassage:
for a pivotal `G` its scalar is `λ(G ∑ S(t) s)`. -/
theorem bracket_curl_pos_rotate_eq (hG : Hopf.IsPivotalElem k (G : H)) :
    bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, -1), (0, true, 1)]) = lam (↑G * ∑ j, antipode k (t j) * s j) := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  have h1 : ∀ x : H, antipodePow k G 1 x = antipode k x := fun x => by simp [antipodePow]
  have h2 : ∀ x : H, antipodePow k G (-1) x = ↑G⁻¹ * antipode k x * ↑G := fun x => by
    simp [antipodePow]
  rw [bracket, Hopf.sum_fun_fin_one, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.univ_unique, Finset.prod_singleton, sub_zero, zpow_one, word, bead,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true, Bool.false_eq_true, if_false,
    h1, h2, hG.antipode_antipode, hinv]
  congr 2
  simp [mul_assoc]

/-- In a ribbon Hopf algebra the curl of writhe `1` with its base point between the two
passages has the scalar `λ(G² v)`, where `G` is the balancing element. -/
theorem bracket_curl_pos_rotate (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j) :
    bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, -1), (0, true, 1)]) = lam (↑G * ↑G * v) := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  rw [bracket_curl_pos_rotate_eq G lam s t hp, Hopf.sum_antipode_mul_eq hR,
    ← Hopf.balancingElement_mul hv.isUnit_ribbon, ← hG, mul_assoc]

end Ring

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] (G : Hˣ)
  {ι : Type*} [Fintype ι] (lam : H →ₗ[k] k) (s t : ι → H) {R : H ⊗[k] H} {v : H}

/-- Let `H` be a finite-dimensional ribbon Hopf algebra over a field with a right integral `λ`
such that `λ(v) ≠ 0`.  If the curl of writhe `1` with its base point between the two passages
has the scalar `λ(v)` of the curl with its base point before them, then `H` is unimodular. -/
theorem isUnimodular_of_bracket_curl_pos_rotate (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : H) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v ≠ 0)
    (h : bracket lam G s t (fun _ : Fin 1 => true) (fun _ : Fin 1 => 0)
      (fun _ => [(0, false, -1), (0, true, 1)]) = lam v) : Hopf.IsUnimodular k H := by
  have hp : Hopf.IsPivotalElem k (G : H) := hG ▸ hv.isPivotalElem_balancingElement
  refine Hopf.isUnimodular_of_rightIntegralOn_pivotal_sq_mul_central_ne_zero hp hlam hv.central ?_
  rw [← bracket_curl_pos_rotate G lam s t hv hG hR, h]
  exact hne

end Field

end Hennings
