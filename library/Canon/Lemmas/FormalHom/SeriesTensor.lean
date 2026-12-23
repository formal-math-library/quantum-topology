/-
Linear maps out of modules of formal series of tensors.
-/
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.Quantization.SeriesCalculus
import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix

/-!
# Series of linear maps on tensor products of formal series of vectors

A linear map out of the module `V⟦h⟧` of formal series of vectors into a separated module is
determined by its values on the vectors of `V`, and one out of `(V ⊗ W)⟦h⟧` by its values on the
tensor products of two formal series.  So the series of linear maps that are built from others by
tensor products can be computed on these.

* `FormalHom.Series.linearMap_ext`, `FormalHom.Series.linearMap_ext_tensor`,
  `FormalHom.Series.linearMap_ext_tensor_tensor`: the three criteria.
* `FormalHom.Series.ofHom_seriesTensor_tmul`: the tensor product of two series of linear maps.
* `FormalHom.Series.ofHom_assoc_tmul`, `FormalHom.Series.ofHom_comm_tmul`,
  `FormalHom.Series.ofHom_tensorTensorTensorComm_tmul`: the exchange of brackets and of factors.
* `FormalHom.Series.eq_iff_ofHom_oneSeries`: a series of linear maps from `k` is determined by its
  value on the series `1`.
-/

open PowerSeries
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesProd)

noncomputable section

namespace FormalHom

/-- The formal series of scalars `1`. -/
abbrev oneSeries (k : Type*) [CommRing k] : Series k :=
  Series.mk (Pi.single 0 1)

namespace Series

variable {k : Type*} [CommRing k] {V W Z V' W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z] [AddCommGroup V'] [Module k V']
  [AddCommGroup W'] [Module k W']

section Ext

variable {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]

/-- Two linear maps from `V⟦h⟧` to a separated module agree if they agree on the vectors. -/
theorem linearMap_ext {f g : Series V →ₗ[k⟦X⟧] N}
    (h : ∀ v : V, f (mk (Pi.single 0 v)) = g (mk (Pi.single 0 v))) : f = g := by
  have key (n : ℕ) : ∀ x : Series V, ∃ y : N, f x - g x = (X ^ n : k⟦X⟧) • y := by
    induction n with
    | zero => exact fun x => ⟨f x - g x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro x
      obtain ⟨x', hx⟩ := exists_eq_mk_single_add_X_smul k x
      obtain ⟨y, hy⟩ := ih x'
      exact ⟨y, by rw [hx, map_add, map_add, h, map_smul, map_smul, add_sub_add_left_eq_sub,
        ← smul_sub, hy, smul_smul, pow_succ']⟩
  refine LinearMap.ext fun x => sub_eq_zero.1 ?_
  exact (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => key n x

/-- Two linear maps from `(V ⊗ W)⟦h⟧` to a separated module agree if they agree on the tensor
products of two formal series. -/
theorem linearMap_ext_tensor {f g : Series (V ⊗[k] W) →ₗ[k⟦X⟧] N}
    (h : ∀ v w, f (tmul k v w) = g (tmul k v w)) : f = g := by
  refine linearMap_ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [Pi.single_zero]; exact (map_zero f).trans (map_zero g).symm
  | tmul v w => rw [← tmul_mk_single, h]
  | add x y hx hy =>
    rw [Pi.single_add]
    exact (map_add f _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g _ _).symm)

/-- Two linear maps from `((V ⊗ W) ⊗ Z)⟦h⟧` to a separated module agree if they agree on the tensor
products of three formal series. -/
theorem linearMap_ext_tensor_tensor {f g : Series ((V ⊗[k] W) ⊗[k] Z) →ₗ[k⟦X⟧] N}
    (h : ∀ v w z, f (tmul k (tmul k v w) z) = g (tmul k (tmul k v w) z)) : f = g :=
  linearMap_ext_tensor fun t z => LinearMap.congr_fun
    (f := f ∘ₗ (tmulBilin k (V ⊗[k] W) Z).flip z) (g := g ∘ₗ (tmulBilin k (V ⊗[k] W) Z).flip z)
    (linearMap_ext_tensor fun v w => h v w z) t

end Ext

/-- A series of linear maps on a vector. -/
theorem ofHom_mk_single (a : ℕ → V →ₗ[k] W) (v : V) :
    ofHom a (mk (Pi.single 0 v)) = mk fun n => a n v :=
  Series.ext (funext fun n => applySeries_single a v n)

/-- The series of a single linear map acts on each coefficient. -/
theorem ofHom_seriesConst (f : V →ₗ[k] W) (v : Series V) :
    ofHom (seriesConst f) v = mk fun n => f (v.coeff n) := by
  rw [FormalLinearMap.seriesConst_eq_const]
  exact Series.ext (applySeries_const f v.coeff)

/-- The series of the identity is the identity. -/
theorem ofHom_seriesConst_id (v : Series V) :
    ofHom (seriesConst (LinearMap.id : V →ₗ[k] V)) v = v :=
  ofHom_seriesConst _ _

/-- The composite of two series of linear maps. -/
theorem ofHom_seriesComp (b : ℕ → W →ₗ[k] Z) (a : ℕ → V →ₗ[k] W) (v : Series V) :
    ofHom (seriesComp b a) v = ofHom b (ofHom a v) :=
  LinearMap.congr_fun (ofHom_comp b a) v

/-- The tensor product of two series of linear maps on a tensor product of formal series. -/
theorem ofHom_seriesTensor_tmul (a : ℕ → V →ₗ[k] V') (b : ℕ → W →ₗ[k] W') (v : Series V)
    (w : Series W) :
    ofHom (seriesTensor a b) (tmul k v w) = tmul k (ofHom a v) (ofHom b w) := by
  have h₁ (w : W) : ofHom (seriesTensor a b) ∘ₗ (tmulBilin k V W).flip (mk (Pi.single 0 w)) =
      (tmulBilin k V' W').flip (ofHom b (mk (Pi.single 0 w))) ∘ₗ ofHom a := by
    refine linearMap_ext fun v => ?_
    change ofHom (seriesTensor a b) (tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 w))) =
      tmul k (ofHom a (mk (Pi.single 0 v))) (ofHom b (mk (Pi.single 0 w)))
    rw [tmul_mk_single, ofHom_mk_single, ofHom_mk_single, ofHom_mk_single]
    refine Series.ext (funext fun n => ?_)
    rw [coeff_tmul]
    simp [seriesTensor, LinearMap.sum_apply]
  have h₂ : ofHom (seriesTensor a b) ∘ₗ tmulBilin k V W v =
      tmulBilin k V' W' (ofHom a v) ∘ₗ ofHom b :=
    linearMap_ext fun w => LinearMap.congr_fun (h₁ w) v
  exact LinearMap.congr_fun h₂ w

/-- The exchange of the two factors. -/
theorem ofHom_comm_tmul (v : Series V) (w : Series W) :
    ofHom (seriesConst (TensorProduct.comm k V W).toLinearMap) (tmul k v w) = tmul k w v := by
  rw [ofHom_seriesConst]
  refine Series.ext (funext fun n => ?_)
  rw [coeff_mk, coeff_tmul, coeff_tmul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  rfl

/-- The tensor product of formal series of vectors is associative. -/
theorem ofHom_assoc_tmul (v : Series V) (w : Series W) (z : Series Z) :
    ofHom (seriesConst (TensorProduct.assoc k V W Z).toLinearMap) (tmul k (tmul k v w) z) =
      tmul k v (tmul k w z) := by
  let α : Series ((V ⊗[k] W) ⊗[k] Z) →ₗ[k⟦X⟧] Series (V ⊗[k] (W ⊗[k] Z)) :=
    ofHom (seriesConst (TensorProduct.assoc k V W Z).toLinearMap)
  have h₁ (v : V) (w : W) : α ∘ₗ tmulBilin k (V ⊗[k] W) Z
      (tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 w))) =
        tmulBilin k V (W ⊗[k] Z) (mk (Pi.single 0 v)) ∘ₗ tmulBilin k W Z (mk (Pi.single 0 w)) := by
    refine linearMap_ext fun z => ?_
    change α (tmul k (tmul k _ _) _) = tmul k _ (tmul k _ _)
    rw [tmul_mk_single, tmul_mk_single, tmul_mk_single, tmul_mk_single]
    refine (ofHom_seriesConst _ _).trans (Series.ext (funext fun n => ?_))
    rcases n with _ | n
    · rfl
    · exact map_zero _
  have h₂ (v : V) (z : Series Z) : α ∘ₗ (tmulBilin k (V ⊗[k] W) Z).flip z ∘ₗ
      tmulBilin k V W (mk (Pi.single 0 v)) =
        tmulBilin k V (W ⊗[k] Z) (mk (Pi.single 0 v)) ∘ₗ (tmulBilin k W Z).flip z :=
    linearMap_ext fun w => LinearMap.congr_fun (h₁ v w) z
  have h₃ : α ∘ₗ (tmulBilin k (V ⊗[k] W) Z).flip z ∘ₗ (tmulBilin k V W).flip w =
      (tmulBilin k V (W ⊗[k] Z)).flip (tmul k w z) :=
    linearMap_ext fun v => LinearMap.congr_fun (h₂ v z) w
  exact LinearMap.congr_fun h₃ v

/-- The exchange of the two middle factors. -/
theorem ofHom_tensorTensorTensorComm_tmul (v : Series V) (w : Series W) (v' : Series V')
    (w' : Series W') :
    ofHom (seriesConst (TensorProduct.tensorTensorTensorComm k V W V' W').toLinearMap)
      (tmul k (tmul k v w) (tmul k v' w')) = tmul k (tmul k v v') (tmul k w w') := by
  let α : Series ((V ⊗[k] W) ⊗[k] (V' ⊗[k] W')) →ₗ[k⟦X⟧] Series ((V ⊗[k] V') ⊗[k] (W ⊗[k] W')) :=
    ofHom (seriesConst (TensorProduct.tensorTensorTensorComm k V W V' W').toLinearMap)
  have h₁ (v : V) (w : W) (v' : V') : α ∘ₗ tmulBilin k (V ⊗[k] W) (V' ⊗[k] W')
      (tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 w))) ∘ₗ
        tmulBilin k V' W' (mk (Pi.single 0 v')) =
      tmulBilin k (V ⊗[k] V') (W ⊗[k] W') (tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 v'))) ∘ₗ
        tmulBilin k W W' (mk (Pi.single 0 w)) := by
    refine linearMap_ext fun w' => ?_
    change α (tmul k (tmul k _ _) (tmul k _ _)) = tmul k (tmul k _ _) (tmul k _ _)
    rw [tmul_mk_single, tmul_mk_single, tmul_mk_single, tmul_mk_single, tmul_mk_single,
      tmul_mk_single]
    refine (ofHom_seriesConst _ _).trans (Series.ext (funext fun n => ?_))
    rcases n with _ | n
    · rfl
    · exact map_zero _
  have h₂ (v : V) (w : W) (w' : Series W') : α ∘ₗ tmulBilin k (V ⊗[k] W) (V' ⊗[k] W')
      (tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 w))) ∘ₗ (tmulBilin k V' W').flip w' =
      (tmulBilin k (V ⊗[k] V') (W ⊗[k] W')).flip (tmul k (mk (Pi.single 0 w)) w') ∘ₗ
        tmulBilin k V V' (mk (Pi.single 0 v)) :=
    linearMap_ext fun v' => LinearMap.congr_fun (h₁ v w v') w'
  have h₃ (v : V) (v' : Series V') (w' : Series W') :
      α ∘ₗ (tmulBilin k (V ⊗[k] W) (V' ⊗[k] W')).flip (tmul k v' w') ∘ₗ
        tmulBilin k V W (mk (Pi.single 0 v)) =
      tmulBilin k (V ⊗[k] V') (W ⊗[k] W') (tmul k (mk (Pi.single 0 v)) v') ∘ₗ
        (tmulBilin k W W').flip w' :=
    linearMap_ext fun w => LinearMap.congr_fun (h₂ v w w') v'
  have h₄ : α ∘ₗ (tmulBilin k (V ⊗[k] W) (V' ⊗[k] W')).flip (tmul k v' w') ∘ₗ
        (tmulBilin k V W).flip w =
      (tmulBilin k (V ⊗[k] V') (W ⊗[k] W')).flip (tmul k w w') ∘ₗ (tmulBilin k V V').flip v' :=
    linearMap_ext fun v => LinearMap.congr_fun (h₃ v v' w') w
  exact LinearMap.congr_fun h₄ v

/-- A vector as a tensor product with the series `1` on the left. -/
theorem ofHom_lid_symm (v : Series V) :
    ofHom (seriesConst (TensorProduct.lid k V).symm.toLinearMap) v = tmul k (oneSeries k) v := by
  refine LinearMap.congr_fun (g := tmulBilin k k V (oneSeries k)) (linearMap_ext fun v => ?_) v
  change _ = tmul k (mk (Pi.single 0 1)) (mk (Pi.single 0 v))
  rw [tmul_mk_single]
  refine (ofHom_seriesConst _ _).trans (Series.ext (funext fun n => ?_))
  rcases n with _ | n
  · rfl
  · exact map_zero _

/-- A vector as a tensor product with the series `1` on the right. -/
theorem ofHom_rid_symm (v : Series V) :
    ofHom (seriesConst (TensorProduct.rid k V).symm.toLinearMap) v = tmul k v (oneSeries k) := by
  refine LinearMap.congr_fun (g := (tmulBilin k V k).flip (oneSeries k))
    (linearMap_ext fun v => ?_) v
  change _ = tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 1))
  rw [tmul_mk_single]
  refine (ofHom_seriesConst _ _).trans (Series.ext (funext fun n => ?_))
  rcases n with _ | n
  · rfl
  · exact map_zero _

/-- The identification `k ⊗ V = V` on a tensor product with the series `1`. -/
theorem ofHom_lid_tmul (v : Series V) :
    ofHom (seriesConst (TensorProduct.lid k V).toLinearMap) (tmul k (oneSeries k) v) = v := by
  rw [← ofHom_lid_symm, ofHom_seriesConst, ofHom_seriesConst]
  exact Series.ext (funext fun n => (TensorProduct.lid k V).apply_symm_apply (v.coeff n))

/-- The identification `V ⊗ k = V` on a tensor product with the series `1`. -/
theorem ofHom_rid_tmul (v : Series V) :
    ofHom (seriesConst (TensorProduct.rid k V).toLinearMap) (tmul k v (oneSeries k)) = v := by
  rw [← ofHom_rid_symm, ofHom_seriesConst, ofHom_seriesConst]
  exact Series.ext (funext fun n => (TensorProduct.rid k V).apply_symm_apply (v.coeff n))

/-- Every series of scalars is a multiple of `1`. -/
theorem eq_smul_oneSeries (c : Series k) : c = PowerSeries.mk c.coeff • oneSeries k := by
  refine Series.ext (funext fun n => ?_)
  rw [coeff_smul_apply, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := fun hj => hne (by
      rw [Finset.mem_antidiagonal] at hij
      simp_all)
    simp [hj]
  · exact fun h => absurd (Finset.mem_antidiagonal.2 (add_zero n)) h

/-- Series of linear maps that agree on all formal series are equal. -/
theorem eq_of_forall_ofHom {a b : ℕ → V →ₗ[k] W} (h : ∀ v, ofHom a v = ofHom b v) : a = b :=
  ofHom_injective (LinearMap.ext h)

/-- Two series of linear maps from `k` agree if they agree on the series `1`. -/
theorem eq_iff_ofHom_oneSeries {x y : ℕ → k →ₗ[k] V} :
    x = y ↔ ofHom x (oneSeries k) = ofHom y (oneSeries k) := by
  refine ⟨fun h => h ▸ rfl, fun h => funext fun n => LinearMap.ext_ring ?_⟩
  rw [ofHom_mk_single, ofHom_mk_single] at h
  exact congrFun (congrArg coeff h) n

/-- A formal series of vectors as a series of linear maps from `k`. -/
theorem ofHom_ofSeq (v : ℕ → V) : ofHom (ofSeq v) (oneSeries k) = mk v := by
  rw [ofHom_mk_single]
  exact Series.ext (funext fun n => one_smul k (v n))

/-- The product of two formal series of vectors for a given multiplication. -/
theorem ofHom_seriesProd (μ : ℕ → V ⊗[k] V →ₗ[k] V) (x y : ℕ → k →ₗ[k] V) :
    ofHom (seriesProd μ x y) (oneSeries k) =
      ofHom μ (tmul k (ofHom x (oneSeries k)) (ofHom y (oneSeries k))) := by
  rw [seriesProd, ofHom_seriesComp, ofHom_seriesComp, ofHom_lid_symm, ofHom_seriesTensor_tmul]

end Series

end FormalHom

end
