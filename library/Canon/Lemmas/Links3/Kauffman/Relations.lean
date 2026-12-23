import Canon.Lemmas.Links3.Kauffman.Coordinates
import Canon.Lemmas.Links3.YangBaxter.AdjacentOperator
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# A Kauffman braiding on tensor powers

The crossing of a Kauffman braiding on `V`, and the cap followed by the cup, act on two neighbouring
factors of a tensor power of `V`.  These operators satisfy the relations of the
Birman–Wenzl–Murakami algebra (`Published3.KauffmanBraiding.relations`).
-/

open TensorProduct

namespace Published3

/-- The two forms of the operator on two neighbouring factors of a tensor power agree. -/
theorem adjacentSite_eq_adjacentOperator {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] {n : ℕ} (i : Fin (n - 1)) (X : Module.End k (V ⊗[k] V)) :
    _root_.YangBaxter.adjacentSite k V n i X = TensorPower.adjacentOperator k V n i X := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have hne : (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := by simp [Fin.ext_iff]
  induction X using _root_.YangBaxter.end_tensor_induction with
  | hmap A B =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      TensorPower.adjacentOperator_tprod i hne rfl rfl, TensorProduct.map_tmul,
      TensorPower.insertTwo_tmul, Function.update_comm hne]
    exact _root_.YangBaxter.twoSite_map_tprod hne A B f
  | hadd X Y hX hY =>
    rw [map_add, hX, hY, ← YangBaxter.adjacentHom_apply, ← YangBaxter.adjacentHom_apply,
      ← YangBaxter.adjacentHom_apply, map_add]

namespace KauffmanBraiding

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q r : Kˣ}
  (D : KauffmanBraiding K V q r)

include D in
/-- The space of a Kauffman braiding has finite dimension, as it is dual to itself. -/
theorem finiteDimensional : FiniteDimensional K V := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset D.cup
  refine ⟨s.image Prod.snd, top_unique fun v _ => ?_⟩
  rw [← D.capLeft_cup v, hs, tmul_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [TensorProduct.assoc_symm_tmul, capLeft_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ hx)))

/-- The crossing on the factors `i` and `i + 1` of a tensor power. -/
noncomputable def crossingAt (n : ℕ) (i : Fin (n - 1)) : (Module.End K (⨂[K]^n V))ˣ :=
  Units.map (YangBaxter.adjacentHom K V n i : _ →* _)
    (LinearMap.GeneralLinearGroup.ofLinearEquiv D.crossing)

/-- The cap followed by the cup on the factors `i` and `i + 1` of a tensor power. -/
noncomputable def cupCapAt (n : ℕ) (i : Fin (n - 1)) : Module.End K (⨂[K]^n V) :=
  TensorPower.adjacentOperator K V n i (D.cap.smulRight D.cup)

/-- The crossings and the operators cap followed by cup satisfy the relations of the
Birman–Wenzl–Murakami algebra. -/
theorem relations (n : ℕ) : BWMAlgebra.Relations r (D.cap D.cup) ((q : K)⁻¹ - q) (D.crossingAt n)
    (D.cupCapAt n) := by
  have := D.finiteDimensional
  let b := Module.finBasis K V
  have h := (KauffmanMatrices.ofBraiding b D).relations b (n := n)
  have h1 : (KauffmanMatrices.ofBraiding b D).siteCrossing b n = D.crossingAt n := by
    refine funext fun i => Units.ext ?_
    rw [KauffmanMatrices.siteCrossing_val, adjacentSite_eq_adjacentOperator]
    change TensorPower.adjacentOperator K V n i
      (squareOp b ((squareOp b).symm D.crossing.toLinearMap)) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have h2 : (KauffmanMatrices.ofBraiding b D).siteCupCap b n = D.cupCapAt n := by
    refine funext fun i => ?_
    rw [KauffmanMatrices.siteCupCap, adjacentSite_eq_adjacentOperator]
    refine congrArg (TensorPower.adjacentOperator K V n i) (LinearMap.ext fun x => ?_)
    refine (squareOp_vecMulVec b _ _ x).trans ?_
    refine congrArg₂ (fun f c => f x • c) (capOf_coord b D.cap) (cupOf_repr b D.cup)
  have h3 : (KauffmanMatrices.ofBraiding b D).cap ⬝ᵥ (KauffmanMatrices.ofBraiding b D).cup =
      D.cap D.cup := by
    conv_rhs => rw [← (b.tensorProduct b).sum_repr D.cup, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Module.Basis.tensorProduct_apply', smul_eq_mul, mul_comm]
    rfl
  rwa [h1, h2, h3, neg_sub] at h

end KauffmanBraiding

end Published3
