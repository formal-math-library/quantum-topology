/-
Coordinates of topologically free algebras and of their completed tensor products.
-/
import Canon.Lemmas.FormalHom.SeriesTensor
import Canon.Lemmas.Hadic.Bialgebra

/-!
# Coordinates in modules of formal series of vectors

Let `A` and `B` be algebras over `k⟦X⟧`, `h = X`, that are as modules the formal series `V⟦h⟧` and
`W⟦h⟧` of vectors.  Then the completed tensor product `A ⊗̂ B` is `(V ⊗ W)⟦h⟧`, and the maps between
such algebras are given by series of linear maps.

## Main definitions

* `Hadic.Coordinates k V A`: the isomorphisms of `V⟦h⟧` with `A`.
* `Hadic.tensorEquiv e f`: the coordinates of `A ⊗̂ B`.
* `Hadic.scalarCoordinates k`: those of the ring `k⟦X⟧`.

## Main statements

* `Hadic.completedTensorMap_tensorEquiv`, `Hadic.completedTensorComm_tensorEquiv`,
  `Hadic.completedTensorAssoc_tensorEquiv`: the tensor product of two maps, the flip and the
  exchange of the brackets.
* `Hadic.tensorEquiv_mul`: the product of `A ⊗̂ B`.
* `Hadic.exists_eq_add_X_smul_iff`: two elements agree modulo `h` when their coordinates have the
  same constant term.
-/

open PowerSeries FormalHom FormalHom.Series
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst seriesPairMul)

noncomputable section

namespace Hadic

/-- Coordinates of an algebra `A` over `k⟦X⟧` in the module `V⟦h⟧` of formal series of vectors: an
isomorphism of modules. -/
abbrev Coordinates (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V] (A : Type*)
    [Ring A] [Algebra k⟦X⟧ A] : Type _ :=
  Series V ≃ₗ[k⟦X⟧] A

variable {k : Type*} [CommRing k] {V W V' W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  {A B A' B' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]
  [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The map from `A ⊗̂ B` to `(V ⊗ W)⟦h⟧` that sends `a ⊗̂ b` to the tensor product of the
coordinates of `a` and of `b`. -/
def tensorCoordinate (e : Coordinates k V A) (f : Coordinates k W B) :
    completedTensor k A B →ₗ[k⟦X⟧] Series (V ⊗[k] W) :=
  completionLinearLift k (TensorProduct.lift
    ((tmulBilin k V W).compl₁₂ e.symm.toLinearMap f.symm.toLinearMap))

theorem tensorCoordinate_tmul (e : Coordinates k V A) (f : Coordinates k W B) (a : A) (b : B) :
    tensorCoordinate e f (Hadic.tmul k a b) = FormalHom.Series.tmul k (e.symm a) (f.symm b) := by
  rw [tensorCoordinate, completionLinearLift_lift_tmul]
  rfl

theorem tensorCoordinate_bijective (e : Coordinates k V A) (f : Coordinates k W B) :
    Function.Bijective (tensorCoordinate e f) := by
  have h : Function.Bijective (moduleCompletionLift k (TensorProduct.lift
      ((tmulBilin k V W).compl₁₂ e.symm.toLinearMap f.symm.toLinearMap))) := by
    have hΨ (m : Series V ⊗[k⟦X⟧] Series W) : TensorProduct.lift
        ((tmulBilin k V W).compl₁₂ e.symm.toLinearMap f.symm.toLinearMap)
          (TensorProduct.congr e f m) = TensorProduct.lift (tmulBilin k V W) m := by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    refine moduleCompletionLift_bijective k _ (fun b hb => eq_zero_of_X_smul_eq_zero k hb)
      (fun b => ?_) fun m hm => ?_
    · obtain ⟨b', hb'⟩ := exists_eq_mk_single_add_X_smul k b
      exact ⟨TensorProduct.congr e f (constTensor k V W (b.coeff 0)), b', by
        rw [hΨ, lift_tmulBilin_constTensor]; exact hb'⟩
    · obtain ⟨m, rfl⟩ := (TensorProduct.congr e f).surjective m
      obtain ⟨b, hb⟩ := hm
      obtain ⟨m', hm'⟩ := exists_eq_constTensor_add_X_smul k m
      rw [hΨ] at hb
      have h0 : (TensorProduct.lift (tmulBilin k V W) m).coeff 0 = 0 := by
        rw [hb, coeff_X_smul, shift_zero]
      rw [h0, map_zero, zero_add] at hm'
      exact ⟨TensorProduct.congr e f m', by rw [← map_smul, ← hm']⟩
  exact h.comp (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).bijective

/-- The coordinates of a completed tensor product: if `A` is `V⟦h⟧` and `B` is `W⟦h⟧`, then `A ⊗̂ B`
is `(V ⊗ W)⟦h⟧`. -/
def tensorEquiv (e : Coordinates k V A) (f : Coordinates k W B) :
    Coordinates k (V ⊗[k] W) (completedTensor k A B) :=
  (LinearEquiv.ofBijective _ (tensorCoordinate_bijective e f)).symm

variable (e : Coordinates k V A) (f : Coordinates k W B) (e' : Coordinates k V' A')
  (f' : Coordinates k W' B')

/-- The tensor product of two formal series is the tensor product of two elements. -/
theorem tensorEquiv_tmul (v : Series V) (w : Series W) :
    tensorEquiv e f (FormalHom.Series.tmul k v w) = Hadic.tmul k (e v) (f w) := by
  rw [tensorEquiv, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
    tensorCoordinate_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The tensor product of two algebra maps is that of their series of linear maps. -/
theorem completedTensorMap_tensorEquiv {φ : A →ₐ[k⟦X⟧] A'} {ψ : B →ₐ[k⟦X⟧] B'}
    {a : ℕ → V →ₗ[k] V'} {b : ℕ → W →ₗ[k] W'} (hφ : ∀ v, φ (e v) = e' (ofHom a v))
    (hψ : ∀ w, ψ (f w) = f' (ofHom b w)) (t : Series (V ⊗[k] W)) :
    completedTensorMap k φ ψ (tensorEquiv e f t) =
      tensorEquiv e' f' (ofHom (seriesTensor a b) t) := by
  have h : (completedTensorMap k φ ψ).toLinearMap ∘ₗ (tensorEquiv e f).toLinearMap =
      (tensorEquiv e' f').toLinearMap ∘ₗ ofHom (seriesTensor a b) :=
    linearMap_ext_tensor fun v w => by
      change completedTensorMap k φ ψ (tensorEquiv e f (FormalHom.Series.tmul k v w)) =
        tensorEquiv e' f' (ofHom (seriesTensor a b) (FormalHom.Series.tmul k v w))
      rw [tensorEquiv_tmul, ofHom_seriesTensor_tmul, tensorEquiv_tmul, completedTensorMap_tmul,
        hφ, hψ]
  exact LinearMap.congr_fun h t

/-- The flip exchanges the factors of each coefficient. -/
theorem completedTensorComm_tensorEquiv (t : Series (V ⊗[k] W)) :
    completedTensorComm k A B (tensorEquiv e f t) =
      tensorEquiv f e (ofHom (seriesConst (TensorProduct.comm k V W).toLinearMap) t) := by
  have h : (completedTensorComm k A B).toLinearMap ∘ₗ (tensorEquiv e f).toLinearMap =
      (tensorEquiv f e).toLinearMap ∘ₗ
        ofHom (seriesConst (TensorProduct.comm k V W).toLinearMap) :=
    linearMap_ext_tensor fun v w => by
      change completedTensorComm k A B (tensorEquiv e f (FormalHom.Series.tmul k v w)) =
        tensorEquiv f e (ofHom _ (FormalHom.Series.tmul k v w))
      rw [tensorEquiv_tmul, ofHom_comm_tmul, tensorEquiv_tmul, completedTensorComm_tmul]
  exact LinearMap.congr_fun h t

/-- The associativity map moves the brackets of each coefficient. -/
theorem completedTensorAssoc_tensorEquiv (t : Series ((V ⊗[k] V) ⊗[k] V)) :
    completedTensorAssoc k A (tensorEquiv (tensorEquiv e e) e t) =
      tensorEquiv e (tensorEquiv e e)
        (ofHom (seriesConst (TensorProduct.assoc k V V V).toLinearMap) t) := by
  let F : Series ((V ⊗[k] V) ⊗[k] V) →ₗ[k⟦X⟧] completedTensor k A (completedTensor k A A) :=
    { toFun := fun t => completedTensorAssoc k A (tensorEquiv (tensorEquiv e e) e t)
      map_add' := fun x y =>
        (congrArg (completedTensorAssoc k A) (map_add (tensorEquiv (tensorEquiv e e) e) x y)).trans
          (map_add (completedTensorAssoc k A) _ _)
      map_smul' := fun r x =>
        (congrArg (completedTensorAssoc k A)
          (map_smul (tensorEquiv (tensorEquiv e e) e) r x)).trans
            (map_smul (completedTensorAssoc k A) _ _) }
  have h₁ (v w z : Series V) : tensorEquiv (tensorEquiv e e) e
      (FormalHom.Series.tmul k (FormalHom.Series.tmul k v w) z) =
        Hadic.tmul k (Hadic.tmul k (e v) (e w)) (e z) :=
    (tensorEquiv_tmul _ _ _ _).trans (congrArg (Hadic.tmul k · (e z)) (tensorEquiv_tmul _ _ _ _))
  have h₂ (v w z : Series V) : tensorEquiv e (tensorEquiv e e)
      (FormalHom.Series.tmul k v (FormalHom.Series.tmul k w z)) =
        Hadic.tmul k (e v) (Hadic.tmul k (e w) (e z)) :=
    (tensorEquiv_tmul _ _ _ _).trans (congrArg (Hadic.tmul k (e v)) (tensorEquiv_tmul _ _ _ _))
  have h : F = (tensorEquiv e (tensorEquiv e e)).toLinearMap ∘ₗ
      ofHom (seriesConst (TensorProduct.assoc k V V V).toLinearMap) :=
    linearMap_ext_tensor_tensor fun v w z =>
      (congrArg (completedTensorAssoc k A) (h₁ v w z)).trans
        ((completedTensorAssoc_tmul k A _ _ _).trans ((h₂ v w z).symm.trans
          (congrArg (tensorEquiv e (tensorEquiv e e)) (ofHom_assoc_tmul v w z).symm)))
  exact LinearMap.congr_fun h t

/-- The product of `A ⊗̂ B` is given by the products of `A` and of `B`. -/
theorem tensorEquiv_mul {m : ℕ → V ⊗[k] V →ₗ[k] V} {m' : ℕ → W ⊗[k] W →ₗ[k] W}
    (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hm' : ∀ x y, f x * f y = f (ofHom m' (FormalHom.Series.tmul k x y)))
    (s t : Series (V ⊗[k] W)) : tensorEquiv e f s * tensorEquiv e f t =
      tensorEquiv e f (ofHom (seriesPairMul m m') (FormalHom.Series.tmul k s t)) := by
  have h₁ (v : Series V) (w : Series W) :
      LinearMap.mulLeft k⟦X⟧ (tensorEquiv e f (FormalHom.Series.tmul k v w)) ∘ₗ
        (tensorEquiv e f).toLinearMap = (tensorEquiv e f).toLinearMap ∘ₗ
          ofHom (seriesPairMul m m') ∘ₗ tmulBilin k _ _ (FormalHom.Series.tmul k v w) := by
    refine linearMap_ext_tensor fun v' w' => ?_
    change tensorEquiv e f (FormalHom.Series.tmul k v w) *
      tensorEquiv e f (FormalHom.Series.tmul k v' w') = tensorEquiv e f (ofHom (seriesPairMul m m')
        (FormalHom.Series.tmul k (FormalHom.Series.tmul k v w) (FormalHom.Series.tmul k v' w')))
    rw [tensorEquiv_tmul, tensorEquiv_tmul, tmul_mul_tmul, hm, hm', ← tensorEquiv_tmul,
      seriesPairMul, ofHom_seriesComp, ofHom_tensorTensorTensorComm_tmul, ofHom_seriesTensor_tmul]
  have h₂ : LinearMap.mulRight k⟦X⟧ (tensorEquiv e f t) ∘ₗ (tensorEquiv e f).toLinearMap =
      (tensorEquiv e f).toLinearMap ∘ₗ ofHom (seriesPairMul m m') ∘ₗ (tmulBilin k _ _).flip t :=
    linearMap_ext_tensor fun v w => LinearMap.congr_fun (h₁ v w) t
  exact LinearMap.congr_fun h₂ s

/-- When the image of an element of `A ⊗̂ B` under one map is the product of its images under two
others, for maps that are tensor products. -/
theorem completedTensorMap_eq_mul_iff {m : ℕ → V' ⊗[k] V' →ₗ[k] V'} {m' : ℕ → W' ⊗[k] W' →ₗ[k] W'}
    (hm : ∀ x y, e' x * e' y = e' (ofHom m (FormalHom.Series.tmul k x y)))
    (hm' : ∀ x y, f' x * f' y = f' (ofHom m' (FormalHom.Series.tmul k x y)))
    {φ φ₁ φ₂ : A →ₐ[k⟦X⟧] A'} {ψ ψ₁ ψ₂ : B →ₐ[k⟦X⟧] B'} {a a₁ a₂ : ℕ → V →ₗ[k] V'}
    {b b₁ b₂ : ℕ → W →ₗ[k] W'} (hφ : ∀ v, φ (e v) = e' (ofHom a v))
    (hφ₁ : ∀ v, φ₁ (e v) = e' (ofHom a₁ v)) (hφ₂ : ∀ v, φ₂ (e v) = e' (ofHom a₂ v))
    (hψ : ∀ w, ψ (f w) = f' (ofHom b w)) (hψ₁ : ∀ w, ψ₁ (f w) = f' (ofHom b₁ w))
    (hψ₂ : ∀ w, ψ₂ (f w) = f' (ofHom b₂ w)) (t : Series (V ⊗[k] W)) :
    completedTensorMap k φ ψ (tensorEquiv e f t) = completedTensorMap k φ₁ ψ₁ (tensorEquiv e f t) *
        completedTensorMap k φ₂ ψ₂ (tensorEquiv e f t) ↔
      ofHom (seriesTensor a b) t = ofHom (seriesPairMul m m') (FormalHom.Series.tmul k
        (ofHom (seriesTensor a₁ b₁) t) (ofHom (seriesTensor a₂ b₂) t)) := by
  rw [completedTensorMap_tensorEquiv e f e' f' hφ hψ,
    completedTensorMap_tensorEquiv e f e' f' hφ₁ hψ₁,
    completedTensorMap_tensorEquiv e f e' f' hφ₂ hψ₂, tensorEquiv_mul e' f' hm hm',
    (tensorEquiv e' f').injective.eq_iff]

/-- The identity map is the series of the identity. -/
theorem id_apply_coordinates (x : Series V) :
    AlgHom.id k⟦X⟧ A (e x) = e (ofHom (seriesConst (LinearMap.id : V →ₗ[k] V)) x) :=
  congrArg e (ofHom_seriesConst_id x).symm

/-- Two elements agree modulo `h` when their coordinates have the same constant term. -/
theorem exists_eq_add_X_smul_iff (x y : Series V) :
    (∃ c : A, e x = e y + (X : k⟦X⟧) • c) ↔ x.coeff 0 = y.coeff 0 := by
  have h := exists_eq_X_smul_iff (k := k) (x - y)
  rw [coeff_sub, Pi.sub_apply, sub_eq_zero] at h
  rw [← h]
  refine ⟨fun ⟨c, hc⟩ => ⟨e.symm c, e.injective ?_⟩, fun ⟨z, hz⟩ => ⟨e z, ?_⟩⟩
  · rw [map_sub, hc, add_sub_cancel_left, map_smul, LinearEquiv.apply_symm_apply]
  · rw [← map_smul, ← hz, map_sub, add_sub_cancel]

/-- The coordinates of the ring `k⟦X⟧`: its elements are the formal series of scalars. -/
def scalarCoordinates (k : Type*) [CommRing k] : Coordinates k k k⟦X⟧ where
  toFun v := PowerSeries.mk v.coeff
  invFun r := mk fun n => PowerSeries.coeff n r
  map_add' v w := PowerSeries.ext fun n => by simp
  map_smul' r v := PowerSeries.ext fun n => by
    rw [RingHom.id_apply, smul_eq_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      coeff_smul_apply]
    simp
  left_inv v := Series.ext (funext fun n => PowerSeries.coeff_mk n v.coeff)
  right_inv r := PowerSeries.ext fun n => PowerSeries.coeff_mk n _

theorem coeff_scalarCoordinates (v : Series k) (n : ℕ) :
    PowerSeries.coeff n (scalarCoordinates k v) = v.coeff n :=
  PowerSeries.coeff_mk n v.coeff

/-- The product of two formal series of scalars. -/
theorem scalarCoordinates_lid_tmul (x y : Series k) : scalarCoordinates k (ofHom (seriesConst
    (TensorProduct.lid k k).toLinearMap) (FormalHom.Series.tmul k x y)) =
      scalarCoordinates k x * scalarCoordinates k y := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul]
  simp only [coeff_scalarCoordinates]
  rw [ofHom_seriesConst, coeff_mk, coeff_tmul, map_sum]
  rfl

theorem scalarCoordinates_oneSeries : scalarCoordinates k (oneSeries k) = 1 :=
  PowerSeries.ext fun n => by
    change PowerSeries.coeff n (PowerSeries.mk (Pi.single 0 1)) = _
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n <;> simp

end Hadic

end
