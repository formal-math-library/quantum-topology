import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Published2.FrobeniusExtension.System
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

/-!
# Restriction and induction of bimodules along a Frobenius extension

Let `A/S` be a ring extension, given by a homomorphism `f : S → A`, with a Frobenius system
`(E, x, y)`. A map `g` from the restriction of a bimodule `V` to a bimodule `W` gives the map
`v ↦ ∑ g (v x i) ⊗ y i` from `V` to `W ⊗_S A`, and `w ⊗ a ↦ w E a` is a map from the restriction of
`W ⊗_S A` to `W`.

## Main definitions

* `Published2.FrobeniusSystem.toInduced`, `Published2.FrobeniusSystem.ofInduced`: these maps.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra Subfactor

universe w u

namespace Published2.FrobeniusSystem

variable {k : Type w} [CommRing k] {S A D : Type u} [Ring S] [Ring A] [Ring D] [Algebra k S]
  [Algebra k A] [Algebra k D] {f : S →ₐ[k] A} (F : FrobeniusSystem f)

/-- The map `E` is linear over `S` on the left. -/
theorem map_mul_left (s : S) (a : A) : F.E (f s * a) = s * F.E a := by
  simpa using F.map_mul_mul s a 1

/-- The map `E` is linear over `S` on the right. -/
theorem map_mul_right (a : A) (s : S) : F.E (a * f s) = F.E a * s := by
  simpa using F.map_mul_mul 1 a s

variable {V : ModuleCat.{u} (D ⊗[k] Aᵐᵒᵖ)} {W : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)}

/-- A map from the restriction of `V` to `W`, as an additive map on `V`. -/
noncomputable def ofRestrict (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) : V →+ W :=
  g.hom.toAddMonoidHom

theorem ofRestrict_smul (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) (d : D) (s : S)
    (v : V) : ofRestrict g ((d ⊗ₜ[k] op (f s)) • v) = (d ⊗ₜ[k] op s) • ofRestrict g v :=
  g.hom.map_smul (d ⊗ₜ[k] op s) v

/-- A factor from `S` moves across the tensor sign of `W ⊗_S A`. -/
theorem smul_tmul_extension (d : D) (s : S) (w : W) (a : A) :
    bimodTensor.tmul ((d ⊗ₜ[k] op s) • w) (algBimod.equiv f (AlgHom.id k A) a) =
      bimodTensor.tmul ((d ⊗ₜ[k] (1 : Sᵐᵒᵖ)) • w)
        (algBimod.equiv f (AlgHom.id k A) (f s * a)) := by
  have h := bimodTensor.tmul_balanced ((d ⊗ₜ[k] (1 : Sᵐᵒᵖ)) • w) s
    (algBimod.equiv f (AlgHom.id k A) a)
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, algBimod.smul_equiv,
    unop_one, map_one, mul_one] at h
  exact h

theorem sum_tmul_smul (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) (d : D) (a : Aᵐᵒᵖ)
    (v : V) :
    ∑ i, bimodTensor.tmul (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • (d ⊗ₜ[k] a) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y i)) =
      (d ⊗ₜ[k] a) • ∑ i, bimodTensor.tmul (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y i)) := by
  have hl (i : Fin F.n) : ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • (d ⊗ₜ[k] a) • v) =
      ∑ j, (d ⊗ₜ[k] op (F.E (F.y j * a.unop * F.x i))) •
        ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x j)) • v) := by
    have h : ((1 : D) ⊗ₜ[k] op (F.x i)) * (d ⊗ₜ[k] a) =
        ∑ j, (d ⊗ₜ[k] op (f (F.E (F.y j * a.unop * F.x i)))) * ((1 : D) ⊗ₜ[k] op (F.x j)) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← op_mul,
        ← TensorProduct.tmul_sum, mul_assoc]
      rw [← Finset.op_sum, F.sum_mul_map, op_mul, op_unop]
    simp only [← ofRestrict_smul, ← mul_smul, h, Finset.sum_smul, map_sum]
  have hr (j : Fin F.n) : (d ⊗ₜ[k] a) • bimodTensor.tmul
      (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x j)) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y j)) =
      ∑ i, bimodTensor.tmul ((d ⊗ₜ[k] op (F.E (F.y j * a.unop * F.x i))) •
        ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x j)) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y i)) := by
    simp only [smul_tmul_extension]
    rw [bimodTensor.smul_tmul, algBimod.smul_equiv, map_one, one_mul, AlgHom.id_apply]
    simp only [← bimodTensor.tmulₗ_apply]
    rw [← map_sum, ← map_sum, F.sum_map_mul]
  simp only [Finset.smul_sum, hr, hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bimodTensor.tmulₗ_apply, map_sum, LinearMap.sum_apply]
  rfl

/-- The map `V → W ⊗_S A`, `v ↦ ∑ g (v x i) ⊗ y i`, that belongs to a map `g` of the restriction
of `V` to `W`. -/
noncomputable def toInduced (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) :
    V ⟶ bimodTensor W (algBimod f (AlgHom.id k A)) :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun v => ∑ i, bimodTensor.tmul
        (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y i)))
      (fun v v' => by
        rw [← Finset.sum_add_distrib]
        simp only [smul_add, map_add, bimodTensor.add_tmul]))
    (fun d a v => F.sum_tmul_smul g d a v)

theorem toInduced_apply (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) (v : V) :
    (F.toInduced g).hom v = ∑ i, bimodTensor.tmul
        (ofRestrict g (((1 : D) ⊗ₜ[k] op (F.x i)) • v))
        (algBimod.equiv f (AlgHom.id k A) (F.y i)) :=
  rfl

theorem toInduced_add (g g' : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) :
    F.toInduced (g + g') = F.toInduced g + F.toInduced g' := by
  ext v
  change _ = (F.toInduced g).hom v + (F.toInduced g').hom v
  rw [toInduced_apply, toInduced_apply, toInduced_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => bimodTensor.add_tmul _ _ _

theorem toInduced_smul (c : k) (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) :
    F.toInduced (c • g) = c • F.toInduced g := by
  ext v
  change _ = c • (F.toInduced g).hom v
  rw [toInduced_apply, toInduced_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (bimodTensor.base_smul_tmul _ _ _).symm

/-- The bilinear map `(w, a) ↦ w E a`. -/
noncomputable def ofInducedAux (W : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)) :
    W →ₗ[k] algBimod f (AlgHom.id k A) →ₗ[k] W :=
  LinearMap.mk₂ k
    (fun w a => ((1 : D) ⊗ₜ[k] op (F.E ((algBimod.equiv f (AlgHom.id k A)).symm a))) • w)
    (fun w w' a => smul_add _ _ _)
    (fun c w a => smul_comm _ _ _)
    (fun w a a' => by rw [map_add, map_add, op_add, TensorProduct.tmul_add, add_smul])
    (fun c w a => by
      rw [algBimod.equiv_symm_base_smul, map_smul, op_smul, TensorProduct.tmul_smul, smul_assoc])

theorem ofInducedAux_apply (w : W) (a : A) :
    F.ofInducedAux W w (algBimod.equiv f (AlgHom.id k A) a) =
      ((1 : D) ⊗ₜ[k] op (F.E a)) • w :=
  rfl

/-- The linear map `W ⊗_S A → W`, `w ⊗ a ↦ w E a`. -/
noncomputable def ofInducedLinear (W : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)) :
    bimodTensor W (algBimod f (AlgHom.id k A)) →ₗ[k] W :=
  bimodTensor.liftK (F.ofInducedAux W) (fun w s a => by
    obtain ⟨a, rfl⟩ := (algBimod.equiv f (AlgHom.id k A)).surjective a
    rw [algBimod.smul_equiv, ofInducedAux_apply, ofInducedAux_apply, unop_one, map_one, mul_one,
      map_mul_left, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, op_mul])

theorem ofInducedLinear_tmul (w : W) (a : A) :
    F.ofInducedLinear W (bimodTensor.tmul w (algBimod.equiv f (AlgHom.id k A) a)) =
      ((1 : D) ⊗ₜ[k] op (F.E a)) • w :=
  bimodTensor.liftK_tmul _ _ _ _

theorem ofInducedLinear_smul (d : D) (s : S) (t : bimodTensor W (algBimod f (AlgHom.id k A))) :
    F.ofInducedLinear W ((d ⊗ₜ[k] op (f s)) • t) = (d ⊗ₜ[k] op s) • F.ofInducedLinear W t := by
  induction t using bimodTensor.induction with
  | h w a =>
    obtain ⟨a, rfl⟩ := (algBimod.equiv f (AlgHom.id k A)).surjective a
    rw [bimodTensor.smul_tmul, algBimod.smul_equiv, ofInducedLinear_tmul, ofInducedLinear_tmul,
      map_one, one_mul, unop_op, AlgHom.id_apply, map_mul_right, ← mul_smul, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      mul_one, op_mul]
  | hadd t t' h h' => rw [smul_add, map_add, h, h', map_add, smul_add]

/-- The map `W ⊗_S A → W`, `w ⊗ a ↦ w E a`, from the restriction of `W ⊗_S A`. -/
noncomputable def ofInduced (W : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)) :
    (restrictBimod (AlgHom.id k D) f).obj (bimodTensor W (algBimod f (AlgHom.id k A))) ⟶ W :=
  bimodTensor.homOfPure
    (show bimodTensor W (algBimod f (AlgHom.id k A)) →+ W from
      (F.ofInducedLinear W).toAddMonoidHom)
    (fun d s t => F.ofInducedLinear_smul d s.unop t)

/-- The first composite of the two constructions is `v ↦ g (v ∑ x i E (y i)) = g v`. -/
theorem map_toInduced_comp (g : (restrictBimod (AlgHom.id k D) f).obj V ⟶ W) :
    (restrictBimod (AlgHom.id k D) f).map (F.toInduced g) ≫ F.ofInduced W = g := by
  suffices key : ∀ v : V, F.ofInducedLinear W ((F.toInduced g).hom v) = ofRestrict g v from
    ModuleCat.hom_ext (LinearMap.ext key)
  intro v
  rw [toInduced_apply, map_sum]
  simp only [ofInducedLinear_tmul, ← ofRestrict_smul, ← mul_smul]
  rw [← map_sum, ← Finset.sum_smul]
  have h : ∑ i, ((1 : D) ⊗ₜ[k] op (f (F.E (F.y i)))) * ((1 : D) ⊗ₜ[k] op (F.x i)) = 1 := by
    have h1 := F.sum_mul_map 1
    simp only [mul_one] at h1
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul, ← TensorProduct.tmul_sum]
    rw [← Finset.op_sum, h1, op_one, Algebra.TensorProduct.one_def]
  rw [h, one_smul]

/-- The second composite of the two constructions is the identity: on `W ⊗_S A` it is
`w ⊗ a ↦ w ⊗ ∑ E (a x i) y i`. -/
theorem toInduced_map_comp (h : V ⟶ bimodTensor W (algBimod f (AlgHom.id k A))) :
    F.toInduced ((restrictBimod (AlgHom.id k D) f).map h ≫ F.ofInduced W) = h := by
  ext v
  rw [toInduced_apply]
  change ∑ i, bimodTensor.tmul (F.ofInducedLinear W (h.hom (((1 : D) ⊗ₜ[k] op (F.x i)) • v)))
    (algBimod.equiv f (AlgHom.id k A) (F.y i)) = h.hom v
  simp only [map_smul]
  generalize h.hom v = t
  induction t using bimodTensor.induction with
  | h w a =>
    obtain ⟨a, rfl⟩ := (algBimod.equiv f (AlgHom.id k A)).surjective a
    have h1 (i : Fin F.n) : bimodTensor.tmul (F.ofInducedLinear W (((1 : D) ⊗ₜ[k] op (F.x i)) •
        bimodTensor.tmul w (algBimod.equiv f (AlgHom.id k A) a)))
          (algBimod.equiv f (AlgHom.id k A) (F.y i)) =
        bimodTensor.tmul w (algBimod.equiv f (AlgHom.id k A) (f (F.E (a * F.x i)) * F.y i)) := by
      rw [bimodTensor.smul_tmul, algBimod.smul_equiv, ofInducedLinear_tmul, map_one, one_mul,
        unop_op, AlgHom.id_apply, smul_tmul_extension, ← Algebra.TensorProduct.one_def, one_smul,
        one_smul]
    simp only [h1]
    simp only [← bimodTensor.tmulₗ_apply]
    rw [← map_sum, ← map_sum, F.sum_map_mul]
  | hadd t t' ht ht' =>
    simp only [smul_add, map_add, bimodTensor.add_tmul, Finset.sum_add_distrib, ht, ht']

end Published2.FrobeniusSystem
