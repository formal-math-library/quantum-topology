/-
From a Hopf triplet to a morphism out of the Drinfeld double.
-/
import Canon.Lemmas.Hopf.DoubleTripletMaps
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# A triplet gives a morphism out of the Drinfeld double

Let `H` and `K` be finite-dimensional Hopf algebras and `f₁ : H* → K`, `f₂ : H → K` linear maps.
When the evaluation and the two pairings given by `f₂` and `f₁` form a Hopf triplet, `f₁` and
`f₂` are maps of Hopf algebras from `H*cop` and `H`, they satisfy the commutation relation of
the Drinfeld double, and so `f ⊗ h ↦ f₁ f * f₂ h` is a morphism of bialgebras from `D(H)` to `K`
(`Hopf.IsTriplet.exists_doubleHom`).  This is the converse of
`Hopf.isTriplet_doubleRestrictions`.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

omit [FiniteDimensional k K] in
/-- Two elements with the same values under every form in the dual are equal. -/
theorem eq_of_forall_dual_eq {x y : K} (h : ∀ p : Dual k K, p x = p y) : x = y :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
    rw [map_sub, sub_eq_zero]
    exact h ((Dual.linearEquiv k K).symm φ)

/-- Two tensors with the same values under all products of two forms are equal. -/
theorem tensor_eq_of_forall_dualDistrib_eq {s t : K ⊗[k] K}
    (h : ∀ p q : Dual k K, Dual.dualDistrib k K (p ⊗ₜ q) s = Dual.dualDistrib k K (p ⊗ₜ q) t) :
    s = t :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
    rw [map_sub, sub_eq_zero]
    obtain ⟨w, rfl⟩ := (Dual.dualDistribEquiv k K).surjective φ
    change Dual.dualDistrib k K w s = Dual.dualDistrib k K w t
    induction w with
    | zero => simp
    | tmul p q => exact h p q
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- A doublet pairing on `Hcop × K*` comes from a map of Hopf algebras. -/
theorem map_laws_of_rightPairing {f₂ : H →ₗ[k] K} (h : IsDoubletPairing (rightPairing f₂)) :
    (∀ x y, f₂ (x * y) = f₂ x * f₂ y) ∧ f₂ 1 = 1 ∧
      (∀ x, Coalgebra.comul (R := k) (f₂ x) = TensorProduct.map f₂ f₂ (Coalgebra.comul x)) ∧
      ∀ x, Coalgebra.counit (R := k) (f₂ x) = Coalgebra.counit (R := k) x := by
  refine ⟨fun x y => eq_of_forall_dual_eq (k := k) fun p => ?_, eq_of_forall_dual_eq (k := k) fun p => ?_,
    fun x => tensor_eq_of_forall_dualDistrib_eq fun p q => ?_, fun x => ?_⟩
  · rw [← mul'_map_dual_comul p f₂ f₂ x y]
    exact h.mul_left x y p
  · exact h.one_left p
  · rw [← Dual.mul_apply_eq_dualDistrib p q (f₂ x)]
    refine (h.mul_right x p q).trans ?_
    refine (mul'_map_comm (Dual.linearEquiv k K q ∘ₗ f₂) (Dual.linearEquiv k K p ∘ₗ f₂)
      (Coalgebra.comul (R := k) (A := H) x)).trans ?_
    generalize Coalgebra.comul (R := k) (A := H) x = t
    induction t with
    | zero => simp
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  · exact (Dual.one_apply (R := k) (H := K) (f₂ x)).symm.trans (h.one_right x)

/-- A doublet pairing on `K* × H*cop,op` comes from a map of Hopf algebras. -/
theorem map_laws_of_leftPairing {f₁ : Dual k H →ₗ[k] K}
    (h : IsDoubletPairing (leftPairing f₁)) :
    (∀ x y, f₁ (x * y) = f₁ x * f₁ y) ∧ f₁ 1 = 1 ∧
      (∀ x, Coalgebra.comul (R := k) (f₁ x) =
        TensorProduct.map f₁ f₁ (TensorProduct.comm k _ _ (Dual.comul k H x))) ∧
      ∀ x, Coalgebra.counit (R := k) (f₁ x) = Dual.counit k H x := by
  refine ⟨fun x y => eq_of_forall_dual_eq (k := k) fun p => ?_, eq_of_forall_dual_eq (k := k) fun p => ?_,
    fun x => tensor_eq_of_forall_dualDistrib_eq fun p q => ?_, fun x => ?_⟩
  · rw [← mul'_map_dual_comul p f₁ f₁ x y, ← mul'_map_comm]
    refine (h.mul_right p y x).trans ?_
    exact (mul'_map_comm _ _ _).symm
  · exact h.one_right p
  · rw [← Dual.mul_apply_eq_dualDistrib p q (f₁ x)]
    refine (h.mul_left p q x).trans ?_
    change LinearMap.mul' k k (TensorProduct.map (Dual.linearEquiv k K p ∘ₗ f₁)
      (Dual.linearEquiv k K q ∘ₗ f₁)
      (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H x))) = _
    generalize TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H x) = t
    induction t with
    | zero => simp
    | tmul a b => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  · exact (Dual.one_apply (R := k) (H := K) (f₁ x)).symm.trans (h.one_left x)

/-- A form at a translated argument on the left, as a linear map of the argument. -/
def leftShift (f : Dual k H) : H →ₗ[k] Dual k H :=
  (Dual.linearEquiv k H).symm.toLinearMap ∘ₗ
    (LinearMap.mul k H).compr₂ (Dual.linearEquiv k H f)

omit [FiniteDimensional k H] in
theorem leftShift_eq (f : Dual k H) (c : H) : leftShift f c = translate k c 1 f :=
  Dual.ext fun y => (congrArg f (mul_one (c * y)).symm).trans (translate_apply c 1 f y).symm

omit [FiniteDimensional k H] [FiniteDimensional k K] in
/-- The two sides of the relation of the double depend on a decomposition of a coproduct only
through the tensor. -/
theorem sum_mul_translate_eq (f₁ : Dual k H →ₗ[k] K) (f₂ : H →ₗ[k] K) (f : Dual k H) (x : H)
    {κ μ : Type*} (J : Finset κ) (u v : κ → H) (hJ : ∑ j ∈ J, u j ⊗ₜ[k] v j = comul x)
    (L : Finset μ) (u' v' : μ → H) (hL : ∑ l ∈ L, u' l ⊗ₜ[k] v' l = comul x)
    (h : ∑ j ∈ J, f₂ (u j) * f₁ (translate k (v j) 1 f) =
      ∑ j ∈ J, f₁ (translate k 1 (u j) f) * f₂ (v j)) :
    ∑ l ∈ L, f₂ (u' l) * f₁ (translate k (v' l) 1 f) =
      ∑ l ∈ L, f₁ (translate k 1 (u' l) f) * f₂ (v' l) := by
  let F : H ⊗[k] H →ₗ[k] K :=
    LinearMap.mul' k K ∘ₗ TensorProduct.map f₂ (f₁ ∘ₗ leftShift f) -
      LinearMap.mul' k K ∘ₗ TensorProduct.map
        (f₁ ∘ₗ LinearMap.applyₗ f ∘ₗ (rightTranslate k H).toLinearMap) f₂
  have hF : ∀ u v : H, F (u ⊗ₜ v) =
      f₂ u * f₁ (translate k v 1 f) - f₁ (translate k 1 u f) * f₂ v := fun u v => by
    simp [F, leftShift_eq, rightTranslate]
  have e := congrArg F (hJ.trans hL.symm)
  simp only [map_sum, hF, Finset.sum_sub_distrib, h, sub_self] at e
  exact sub_eq_zero.1 e.symm

omit [FiniteDimensional k H] in
/-- The identity between the three pairings gives the relation of the double at one form. -/
theorem sum_mul_translate_of_pairings (f₁ : Dual k H →ₗ[k] K) (f₂ : H →ₗ[k] K) (f : Dual k H)
    {ι κ : Type*} (I : Finset ι) (al ar : ι → Dual k H)
    (hq : ∀ u v : H, ∑ i ∈ I, ar i u * al i v = f (u * v)) (J : Finset κ) (bl br : κ → H)
    (h : ∀ c : Dual k K,
      (∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ (ℛ k c).index,
        ar i (bl j) * (ℛ k c).left l (f₂ (br j)) * (ℛ k c).right l (f₁ (al i))) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ (ℛ k c).index,
        al i (br j) * (ℛ k c).right l (f₂ (bl j)) * (ℛ k c).left l (f₁ (ar i))) :
    ∑ j ∈ J, f₂ (br j) * f₁ (translate k (bl j) 1 f) =
      ∑ j ∈ J, f₁ (translate k 1 (br j) f) * f₂ (bl j) := by
  refine eq_of_forall_dual_eq (k := k) fun c => ?_
  have hw : ∀ u v : K, ∑ l ∈ (ℛ k c).index, (ℛ k c).left l u * (ℛ k c).right l v = c (u * v) :=
    sum_apply_mul_apply (K := K) c _ _ _ (ℛ k c).eq
  have e₁ : ∀ x : H, translate k x 1 f = ∑ i ∈ I, ar i x • al i := fun x => Dual.ext fun y => by
    rw [translate_apply, mul_one, Dual.finsetSum_apply, ← hq x y]
    rfl
  have e₂ : ∀ x : H, translate k 1 x f = ∑ i ∈ I, al i x • ar i := fun x => Dual.ext fun y => by
    rw [translate_apply, one_mul, Dual.finsetSum_apply, ← hq y x]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key := h c
  rw [Finset.sum_comm, Finset.sum_comm (s := I)] at key
  rw [← Dual.linearEquiv_apply, ← Dual.linearEquiv_apply]
  simp only [e₁, e₂, map_sum, map_smul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
    Finset.sum_mul, smul_eq_mul, Dual.linearEquiv_apply, ← hw]
  simp only [mul_assoc] at key
  exact key.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => congrArg _ (mul_comm _ _))

/-- In a triplet given by two maps into `K` these maps satisfy the relation of the double. -/
theorem IsTriplet.sum_mul_translate {f₁ : Dual k H →ₗ[k] K} {f₂ : H →ₗ[k] K}
    (h : IsTriplet (evalPairing (k := k) (H := H)) (rightPairing f₂) (leftPairing f₁))
    (f : Dual k H) (x : H) :
    ∑ j ∈ (ℛ k x).index, f₂ ((ℛ k x).left j) * f₁ (translate k ((ℛ k x).right j) 1 f) =
      ∑ j ∈ (ℛ k x).index, f₁ (translate k 1 ((ℛ k x).left j) f) * f₂ ((ℛ k x).right j) := by
  let a : OpCop k (Dual k H) := f
  let b : Cop k H := x
  exact sum_mul_translate_eq f₁ f₂ f x (ℛ k b).index (ℛ k b).right (ℛ k b).left
    (sum_tmul_swap (k := k) (M := H) (ℛ k b).index (ℛ k b).left (ℛ k b).right _ (ℛ k b).eq)
    _ _ _ (ℛ k x).eq
    (sum_mul_translate_of_pairings f₁ f₂ f (ℛ k a).index (ℛ k a).left (ℛ k a).right
      (sum_apply_mul_apply (K := H) f (ℛ k a).index (ℛ k a).right (ℛ k a).left
        (sum_tmul_swap (k := k) (M := Dual k H) (ℛ k a).index (ℛ k a).left (ℛ k a).right _
          (ℛ k a).eq))
      (ℛ k b).index (ℛ k b).left (ℛ k b).right fun c => h.compat a b c)

/-- In a triplet given by two maps into `K` the map `f ⊗ x ↦ f₁ f * f₂ x` takes the product
`(1 ⊗ x) (f ⊗ 1)` of the double to `f₂ x * f₁ f`. -/
theorem IsTriplet.doubleLift_one_tmul {φ : Dual k H →ₐ[k] K} {ψ : H →ₐ[k] K}
    (h : IsTriplet (evalPairing (k := k) (H := H)) (rightPairing ψ.toLinearMap)
      (leftPairing φ.toLinearMap)) (x : H) (f : Dual k H) :
    doubleLift φ ψ (doubleMul k (DrinfeldDouble.antipodeInv_antipode k H)
      (DrinfeldDouble.antipode_antipodeInv k H) (1 ⊗ₜ[k] x) (f ⊗ₜ[k] 1)) = ψ x * φ f := by
  have hT := DrinfeldDouble.antipodeInv_antipode k H
  have hT' := DrinfeldDouble.antipode_antipodeInv k H
  set T := DrinfeldDouble.antipodeInv k H
  set r := ℛ k x
  set r₁ := fun i => ℛ k (r.left i)
  set r₂ := fun i => ℛ k (r.right i)
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] K :=
    LinearMap.mul' k K ∘ₗ
      TensorProduct.map (φ.toLinearMap ∘ₗ LinearMap.applyₗ f ∘ₗ (biTranslate k hT hT').toLinearMap)
        ψ.toLinearMap ∘ₗ (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
          (TensorProduct.comm k H H).toLinearMap.lTensor H
  let G' : H ⊗[k] (H ⊗[k] H) →ₗ[k] K :=
    LinearMap.mul' k K ∘ₗ
      TensorProduct.map ψ.toLinearMap (φ.toLinearMap ∘ₗ leftShift f ∘ₗ LinearMap.mul' k H ∘ₗ
        TensorProduct.map T LinearMap.id ∘ₗ (TensorProduct.comm k H H).toLinearMap)
  have hG : ∀ a b c : H, G (a ⊗ₜ (b ⊗ₜ c)) = φ (translate k (T c) a f) * ψ b := fun a b c => by
    simp [G, biTranslate_tmul]
  have hG' : ∀ a b c : H, G' (a ⊗ₜ (b ⊗ₜ c)) = ψ a * φ (translate k (T c * b) 1 f) :=
    fun a b c => by simp [G', leftShift_eq]
  have e := congrArg G (sum_tmul_tmul_eq r r₁ r₂)
  have e' := congrArg G' (sum_tmul_tmul_eq r r₁ r₂)
  simp only [map_sum, hG, hG'] at e e'
  have hl : doubleLift φ ψ (doubleMul k hT hT' (1 ⊗ₜ[k] x) (f ⊗ₜ[k] 1)) =
      ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index,
        φ (translate k (T ((r₂ i).right j)) (r.left i) f) * ψ ((r₂ i).left j) := by
    have hc : comulOuter k H x = ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index,
        ((r.left i ⊗ₜ[k] (r₂ i).right j) ⊗ₜ[k] (r₂ i).left j) := by
      simp only [comulOuter, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
      rw [← r.eq]
      simp only [map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
        AlgHom.id_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (r₂ i).eq]
      simp [tmul_sum]
    rw [doubleMul_one_tmul, doubleRight_apply, hc]
    simp [biTranslate_tmul]
  rw [hl, ← e]
  have hs : ∀ (a c : H) (g : Dual k H), translate k 1 a (translate k c 1 g) = translate k c a g :=
    fun a c g => Dual.ext fun y => by simp [mul_assoc]
  have hs' : ∀ (b c : H) (g : Dual k H),
      translate k b 1 (translate k c 1 g) = translate k (c * b) 1 g :=
    fun b c g => Dual.ext fun y => by simp [mul_assoc]
  have hmid : ∀ i, ∑ j ∈ (r₁ i).index,
      φ (translate k (T (r.right i)) ((r₁ i).left j) f) * ψ ((r₁ i).right j) =
      ∑ j ∈ (r₁ i).index,
        ψ ((r₁ i).left j) * φ (translate k (T (r.right i) * (r₁ i).right j) 1 f) := fun i => by
    have := h.sum_mul_translate (translate k (T (r.right i)) 1 f) (r.left i)
    simp only [AlgHom.toLinearMap_apply, hs, hs'] at this
    exact this.symm
  simp only [hmid]
  rw [e']
  have hε : ∀ i, ∑ j ∈ (r₂ i).index,
      ψ (r.left i) * φ (translate k (T ((r₂ i).right j) * (r₂ i).left j) 1 f) =
      ψ (counit (R := k) (r.right i) • r.left i) * φ f := fun i => by
    rw [← Finset.mul_sum]
    simp only [← leftShift_eq, ← map_sum]
    rw [sum_antipodeInv_mul hT hT' _ _ _ (r₂ i).eq, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, map_smul, leftShift_eq, smul_mul_assoc, mul_smul_comm]
    congr 3
    exact Dual.ext fun y => by simp
  simp only [hε, ← Finset.sum_mul, ← map_sum]
  congr 2
  have h3 := congrArg (TensorProduct.rid k H) (lTensor_counit_comul (R := k) x)
  rw [← r.eq] at h3
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h3
  exact h3

open DrinfeldDouble in
/-- **A triplet gives a morphism out of the Drinfeld double.** -/
theorem IsTriplet.exists_doubleHom {f₁ : Dual k H →ₗ[k] K} {f₂ : H →ₗ[k] K}
    (h : IsTriplet (evalPairing (k := k) (H := H)) (rightPairing f₂) (leftPairing f₁)) :
    ∃ φ : DrinfeldDouble k H →ₐc[k] K,
      (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ inl k H = f₁ ∧
        (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ inr k H = f₂ := by
  obtain ⟨m₂, o₂, c₂, u₂⟩ := map_laws_of_rightPairing h.isDoubletPairing_snd
  obtain ⟨m₁, o₁, c₁, u₁⟩ := map_laws_of_leftPairing h.isDoubletPairing_trd
  let g₁ : Dual k H →ₐ[k] K := AlgHom.ofLinearMap f₁ o₁ m₁
  let g₂ : H →ₐ[k] K := AlgHom.ofLinearMap f₂ o₂ m₂
  let F : DrinfeldDouble k H →ₐ[k] K := AlgHom.ofLinearMap (doubleLift g₁ g₂)
    (by
      change doubleLift g₁ g₂ ((1 : Dual k H) ⊗ₜ[k] (1 : H)) = 1
      simp [g₁, g₂, o₁, o₂])
    fun s t => by
      rw [DrinfeldDouble.mul_def, DrinfeldDouble.mul_eq_doubleMul]
      exact doubleLift_doubleMul _ _ g₁ g₂ (IsTriplet.doubleLift_one_tmul (φ := g₁) (ψ := g₂) h) s t
  have hl : ∀ f, F (inl k H f) = f₁ f := fun f => by
    change doubleLift g₁ g₂ (f ⊗ₜ[k] (1 : H)) = _
    simp [g₁, g₂, o₂]
  have hr : ∀ x, F (inr k H x) = f₂ x := fun x => by
    change doubleLift g₁ g₂ ((1 : Dual k H) ⊗ₜ[k] x) = _
    simp [g₁, g₂, o₁]
  have hl' : F.toLinearMap ∘ₗ inl k H = f₁ := LinearMap.ext hl
  have hr' : F.toLinearMap ∘ₗ inr k H = f₂ := LinearMap.ext hr
  have hext : ∀ {A : Type u} [Semiring A] [Algebra k A] {F' G' : DrinfeldDouble k H →ₐ[k] A},
      (∀ f, F' (inl k H f) = G' (inl k H f)) → (∀ x, F' (inr k H x) = G' (inr k H x)) →
        F' = G' := by
    intro A _ _ F' G' hl hr
    refine AlgHom.toLinearMap_injective (TensorProduct.ext' fun f x => ?_)
    change F' (f ⊗ₜ[k] x : Dual k H ⊗[k] H) = G' (f ⊗ₜ[k] x : Dual k H ⊗[k] H)
    rw [← inl_mul_inr k H f x, map_mul, map_mul, hl, hr]
  refine ⟨BialgHom.ofAlgHom F
    (hext (fun f => ?_) fun x => ?_) (hext (fun f => ?_) fun x => ?_), hl', hr'⟩
  · change Coalgebra.counit (R := k) (F (inl k H f)) =
      Dual.counit k H f * Coalgebra.counit (R := k) (1 : H)
    rw [hl, u₁, Bialgebra.counit_one, mul_one]
  · change Coalgebra.counit (R := k) (F (inr k H x)) =
      Dual.counit k H 1 * Coalgebra.counit (R := k) x
    rw [hr, u₂, Dual.counit_one, one_mul]
  · change TensorProduct.map F.toLinearMap F.toLinearMap (DrinfeldDouble.comul k H (inl k H f)) =
      Coalgebra.comul (R := k) (F (inl k H f))
    rw [DrinfeldDouble.comul_inl, hl, c₁, ← hl']
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm
  · change TensorProduct.map F.toLinearMap F.toLinearMap (DrinfeldDouble.comul k H (inr k H x)) =
      Coalgebra.comul (R := k) (F (inr k H x))
    rw [DrinfeldDouble.comul_inr, hr, c₂, ← hr']
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm

end Hopf
