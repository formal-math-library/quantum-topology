/-
Hopf triplets through maps out of the Drinfeld doubles of their doublets.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.FormPairings
import Canon.Lemmas.Hopf.OpCop
import Canon.Lemmas.FurtherNotions.HopfTriplet.Double

/-!
# Hopf triplets through Drinfeld doubles

Let `A`, `B` and `C` be finite-dimensional Hopf algebras with pairings `P` on `A × B`, `Q` on
`B × C` and `R` on `C × A` that form three Hopf doublets.  Chaidez, Cotler and Cui call them a Hopf
triplet when the three maps

`D(Aop, Bcop) → C*`, `D(Bop, Ccop) → A*`, `D(Cop, Acop) → B*`

from Drinfeld doubles to duals, the first of which is `a ⊗ b ↦ (c ↦ ∑ R c₁ a * Q b c₂)`, are maps of
Hopf algebras.  The structure `Hopf.IsTriplet` asks for an identity between the three pairings.  The
two conditions agree, and each of the three maps alone decides.

## Main definitions

* `FurtherNotions.Op k A`: the opposite Hopf algebra.
* `FurtherNotions.IsHopfHom f`: the linear map `f` is a map of Hopf algebras.
* `FurtherNotions.tripletMap hP Q R`: the map from the double of `(Aop, Bcop)` to the dual of `C`.

## Main results

* `FurtherNotions.tripletMap_of_tmul`: its values, by the formula above.
* `FurtherNotions.isHopfHom_tripletMap_iff`: three doublets form a triplet exactly when the first map is
  a map of Hopf algebras.
* `FurtherNotions.isTriplet_iff_isHopfHom_tripletMap`: a triplet is three doublets whose three maps are
  maps of Hopf algebras.

## Implementation notes

The antipode of the opposite and of the co-opposite algebra is the inverse of the antipode, so the
result holds for all finite-dimensional Hopf algebras.  For involutory ones the double is that of
the source, by `FurtherNotions.straighten_eq_doubleCrossing`.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv Hopf

noncomputable section

namespace FurtherNotions

section HopfHom

variable {k H I : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Semiring I]
  [HopfAlgebra k I]

/-- A linear map between Hopf algebras is a **map of Hopf algebras** when it intertwines the
products, units, coproducts, counits and antipodes. -/
structure IsHopfHom (f : H →ₗ[k] I) : Prop where
  /-- The map is multiplicative. -/
  map_mul : ∀ x y, f (x * y) = f x * f y
  /-- The map keeps the unit. -/
  map_one : f 1 = 1
  /-- The map keeps the coproduct. -/
  map_comul : ∀ x, comul (R := k) (f x) = TensorProduct.map f f (comul (R := k) x)
  /-- The map keeps the counit. -/
  map_counit : ∀ x, counit (R := k) (f x) = counit (R := k) x
  /-- The map keeps the antipode. -/
  map_antipode : ∀ x, f (antipode k x) = antipode k (f x)

/-- A map of Hopf algebras is the same as a morphism of bialgebras. -/
theorem isHopfHom_iff_exists_bialgHom (f : H →ₗ[k] I) :
    IsHopfHom f ↔ ∃ F : H →ₐc[k] I, ∀ x, F x = f x := by
  constructor
  · intro h
    exact ⟨BialgHom.ofAlgHom (AlgHom.ofLinearMap f h.map_one h.map_mul)
      (AlgHom.ext h.map_counit) (AlgHom.ext fun x => (h.map_comul x).symm), fun _ => rfl⟩
  · rintro ⟨F, hF⟩
    have e : f = (F : H →ₗ[k] I) := LinearMap.ext fun x => (hF x).symm
    subst e
    exact ⟨map_mul F, map_one F, fun x => (CoalgHomClass.map_comp_comul_apply F x).symm,
      CoalgHomClass.counit_comp_apply F, bialgHom_antipode F⟩

end HopfHom

section OpCop

/-- The **opposite Hopf algebra** of `A`: the product reversed, and the coproduct of `A`. -/
abbrev Op (k A : Type*) := Cop k (OpCop k A)

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- The coproduct of the opposite algebra is that of `A`. -/
theorem comul_op (a : Op k A) : comul (R := k) a = comul (R := k) (A := A) a := by
  have e : ∀ t : A ⊗[k] A, TensorProduct.comm k A A (TensorProduct.comm k A A t) = t := fun t => by
    induction t with
    | zero => simp
    | tmul p q => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact e _

/-- A pairing of `A` and `B` as a pairing of the opposite of `A` and the co-opposite of `B`. -/
def opCop (P : A →ₗ[k] B →ₗ[k] k) : Op k A →ₗ[k] Cop k B →ₗ[k] k := P

/-- A doublet pairing is one for the opposite and the co-opposite algebra. -/
theorem isDoubletPairing_opCop [FiniteDimensional k A] [FiniteDimensional k B]
    {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P) : IsDoubletPairing (opCop P) where
  mul_left x y b := (h.mul_left y x b).trans (mul'_map_comm (P x) (P y) _).symm
  mul_right x b c := (h.mul_right x b c).trans (congrArg
    (fun t => LinearMap.mul' k k (TensorProduct.map (P.flip c) (P.flip b) t)) (comul_op x).symm)
  one_left b := h.one_left b
  one_right x := h.one_right x

/-- The coproduct of the co-opposite algebra as a sum, from that of `B`. -/
theorem sum_right_tmul_left (b : B) :
    ∑ j ∈ (ℛ k b).index, (ℛ k b).right j ⊗ₜ[k] (ℛ k b).left j =
      comul (R := k) (A := Cop k B) b := by
  refine Eq.trans ?_ (congrArg (TensorProduct.comm k B B) (ℛ k b).eq)
  rw [map_sum]
  rfl

end OpCop

section Sums

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  [Ring C] [HopfAlgebra k C] (P : A →ₗ[k] B →ₗ[k] k) (φ : A →ₐ[k] Dual k C) (ψ : B →ₐ[k] Dual k C)

/-- One side of the relation of the double, for maps to a dual, on elements. -/
theorem onSnd_mul_onFst_mul_scalar_apply {ι κ : Type*} {a : A} {b : B} (c : C) {s : Finset ι}
    {l r : ι → A} (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) {t : Finset κ} {m n : κ → B}
    (hb : ∑ j ∈ t, m j ⊗ₜ[k] n j = comul b) :
    (onSnd A (toConv ψ.toLinearMap) * onFst B (toConv φ.toLinearMap) *
      scalarMap (Dual k C) (pairingForm P)) (a ⊗ₜ b) c =
    ∑ i ∈ s, ∑ j ∈ t, ∑ z ∈ (ℛ k c).index,
      P (r i) (n j) * ψ (m j) ((ℛ k c).left z) * φ (l i) ((ℛ k c).right z) := by
  rw [convMul_tmul_eq_sum _ _ ha hb]
  simp only [onSnd_mul_onFst_tmul, Dual.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [scalarMap_apply, ← Algebra.commutes, ← Algebra.smul_def, Dual.smul_apply,
    Dual.mul_apply _ _ _ _ _ (ℛ k c).eq.symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

/-- The other side of the relation of the double, for maps to a dual, on elements. -/
theorem scalar_mul_onFst_mul_onSnd_apply {ι κ : Type*} {a : A} {b : B} (c : C) {s : Finset ι}
    {l r : ι → A} (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) {t : Finset κ} {m n : κ → B}
    (hb : ∑ j ∈ t, m j ⊗ₜ[k] n j = comul b) :
    (scalarMap (Dual k C) (pairingForm P) * (onFst B (toConv φ.toLinearMap) *
      onSnd A (toConv ψ.toLinearMap))) (a ⊗ₜ b) c =
    ∑ i ∈ s, ∑ j ∈ t, ∑ z ∈ (ℛ k c).index,
      P (l i) (m j) * ψ (n j) ((ℛ k c).right z) * φ (r i) ((ℛ k c).left z) := by
  rw [convMul_tmul_eq_sum _ _ ha hb]
  simp only [onFst_mul_onSnd_tmul, Dual.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [scalarMap_apply, ← Algebra.smul_def, Dual.smul_apply,
    Dual.mul_apply _ _ _ _ _ (ℛ k c).eq.symm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm

end Sums

section Rotate

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  [Ring C] [HopfAlgebra k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k}

/-- The three algebras of a triplet may be shifted cyclically. -/
theorem isTriplet_rotate (h : IsTriplet P Q R) : IsTriplet Q R P where
  isDoubletPairing_fst := h.isDoubletPairing_snd
  isDoubletPairing_snd := h.isDoubletPairing_trd
  isDoubletPairing_trd := h.isDoubletPairing_fst
  compat b c a := by
    refine Finset.sum_comm_cycle.trans (Eq.trans ?_ ((h.compat a b c).trans (Eq.trans ?_
      Finset.sum_comm_cycle.symm)))
    all_goals
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring

end Rotate

section ToDual

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  [Ring C] [HopfAlgebra k C] {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}

/-- The map of algebras `a ↦ (c ↦ R c a)` from the opposite of `A` to the dual of `C`. -/
def toDualFst (hR : IsDoubletPairing R) : Op k A →ₐ[k] Dual k C :=
  AlgHom.ofLinearMap (show Op k A →ₗ[k] Dual k C from
    (Dual.linearEquiv k C).symm.toLinearMap ∘ₗ R.flip)
    (Dual.ext fun c => hR.one_right c) fun a a' => Dual.ext fun c => by
      refine (hR.mul_right c a' a).trans ?_
      rw [← (ℛ k c).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
      exact (Dual.mul_apply _ _ _ _ _ (ℛ k c).eq.symm).symm

/-- The map of algebras `b ↦ (c ↦ Q b c)` from the co-opposite of `B` to the dual of `C`. -/
def toDualSnd (hQ : IsDoubletPairing Q) : Cop k B →ₐ[k] Dual k C :=
  AlgHom.ofLinearMap (show Cop k B →ₗ[k] Dual k C from
    (Dual.linearEquiv k C).symm.toLinearMap ∘ₗ Q)
    (Dual.ext fun c => hQ.one_left c) fun b b' => Dual.ext fun c => by
      refine (hQ.mul_left b b' c).trans ?_
      rw [← (ℛ k c).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
      exact (Dual.mul_apply _ _ _ _ _ (ℛ k c).eq.symm).symm

/-- Pairing the image of a tensor under a map into the dual with a pure tensor. -/
theorem dualDistrib_map {M : Type*} [AddCommGroup M] [Module k M] (f : M →ₗ[k] Dual k C)
    (t : M ⊗[k] M) (x y : C) :
    Dual.dualDistrib k C (TensorProduct.map f f t) (x ⊗ₜ y) =
      LinearMap.mul' k k (TensorProduct.map (((Dual.linearEquiv k C).toLinearMap ∘ₗ f).flip x)
        (((Dual.linearEquiv k C).toLinearMap ∘ₗ f).flip y) t) := by
  induction t with
  | zero => simp
  | tmul p q => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

variable [FiniteDimensional k C]

/-- The map from the opposite of `A` keeps the coproduct. -/
theorem comul_toDualFst (hR : IsDoubletPairing R) (a : Op k A) :
    TensorProduct.map (toDualFst hR).toLinearMap (toDualFst hR).toLinearMap (comul (R := k) a) =
      comul (R := k) (toDualFst hR a) := by
  refine ((Dual.comul_eq_iff k C _ _).2 fun x y => ?_).symm
  refine (dualDistrib_map (toDualFst hR).toLinearMap _ x y).trans ?_
  refine Eq.trans ?_ (hR.mul_left x y a).symm
  exact congrArg (fun t => LinearMap.mul' k k (TensorProduct.map (R x) (R y) t)) (comul_op a)

/-- The map from the co-opposite of `B` keeps the coproduct. -/
theorem comul_toDualSnd (hQ : IsDoubletPairing Q) (b : Cop k B) :
    TensorProduct.map (toDualSnd hQ).toLinearMap (toDualSnd hQ).toLinearMap (comul (R := k) b) =
      comul (R := k) (toDualSnd hQ b) := by
  refine ((Dual.comul_eq_iff k C _ _).2 fun x y => ?_).symm
  refine (dualDistrib_map (toDualSnd hQ).toLinearMap _ x y).trans ?_
  refine Eq.trans ?_ (hQ.mul_right b x y).symm
  exact mul'_map_comm (Q.flip x) (Q.flip y) _

end ToDual

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] [Ring C] [HopfAlgebra k C]
  {P : A →ₗ[k] B →ₗ[k] k}

/-- The map `a ⊗ b ↦ (c ↦ ∑ R c₁ a * Q b c₂)` from the double of `(Aop, Bcop)` to the dual of
`C`. -/
def tripletMap (hP : IsDoubletPairing P) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) :
    DoubletDouble (isDoubletPairing_opCop hP) →ₗ[k] Dual k C :=
  LinearMap.mul' k (Dual k C) ∘ₗ
    TensorProduct.map ((Dual.linearEquiv k C).symm.toLinearMap ∘ₗ R.flip)
      ((Dual.linearEquiv k C).symm.toLinearMap ∘ₗ Q) ∘ₗ
    (DoubletDouble.of (isDoubletPairing_opCop hP)).symm.toLinearMap

/-- The map from the double to the dual on elements. -/
theorem tripletMap_of_tmul (hP : IsDoubletPairing P) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (a : A) (b : B) (c : C) :
    tripletMap hP Q R (DoubletDouble.of (isDoubletPairing_opCop hP) (a ⊗ₜ b)) c =
      ∑ i ∈ (ℛ k c).index, R ((ℛ k c).left i) a * Q b ((ℛ k c).right i) :=
  Dual.mul_apply _ _ _ _ _ (ℛ k c).eq.symm

/-- The maps to the dual of `C` satisfy the relation of the double of `(Aop, Bcop)` exactly when the
three doublets form a triplet. -/
theorem exchange_iff_isTriplet (hP : IsDoubletPairing P) {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hQ : IsDoubletPairing Q) (hR : IsDoubletPairing R) :
    Exchange (opCop P) (toDualFst hR) (toDualSnd hQ) ↔ IsTriplet P Q R := by
  have hl : ∀ (a : A) (b : B) (c : C), _ = _ := fun a b c =>
    onSnd_mul_onFst_mul_scalar_apply (opCop P) (toDualFst hR) (toDualSnd hQ) c
      ((ℛ k a).eq.trans (comul_op a).symm) (sum_right_tmul_left b)
  have hr : ∀ (a : A) (b : B) (c : C), _ = _ := fun a b c =>
    scalar_mul_onFst_mul_onSnd_apply (opCop P) (toDualFst hR) (toDualSnd hQ) c
      ((ℛ k a).eq.trans (comul_op a).symm) (sum_right_tmul_left b)
  constructor
  · intro h
    exact ⟨hP, hQ, hR, fun a b c => (hl a b c).symm.trans
      ((congrArg (fun F : WithConv (Op k A ⊗[k] Cop k B →ₗ[k] Dual k C) => F (a ⊗ₜ b) c) h).trans
        (hr a b c))⟩
  · intro h
    exact WithConv.ext (TensorProduct.ext' fun a b => Dual.ext fun c =>
      (hl a b c).trans ((h.compat a b c).trans (hr a b c).symm))

variable [FiniteDimensional k C]

/-- Three doublets form a **Hopf triplet** exactly when the map from the double of the first to the
dual of the third algebra is a map of Hopf algebras. -/
theorem isHopfHom_tripletMap_iff (hP : IsDoubletPairing P) {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hQ : IsDoubletPairing Q) (hR : IsDoubletPairing R) :
    IsHopfHom (tripletMap hP Q R) ↔ IsTriplet P Q R := by
  rw [← exchange_iff_isTriplet hP hQ hR]
  set h := isDoubletPairing_opCop hP
  constructor
  · intro H
    let F : DoubletDouble h →ₐ[k] Dual k C := AlgHom.ofLinearMap _ H.map_one H.map_mul
    have e := (DoubletDouble.exchange_inl_inr h).comp F
    have e₁ : F.comp (DoubletDouble.inl h) = toDualFst hR := AlgHom.ext fun a => by
      change toDualFst hR a * toDualSnd hQ 1 = _
      rw [map_one, mul_one]
    have e₂ : F.comp (DoubletDouble.inr h) = toDualSnd hQ := AlgHom.ext fun b => by
      change toDualFst hR 1 * toDualSnd hQ b = _
      rw [map_one, one_mul]
    rwa [e₁, e₂] at e
  · intro he
    let F : DoubletDouble h →ₐ[k] Dual k C := DoubletDouble.lift h he
    have hl : ∀ a, F (DoubletDouble.inl h a) = toDualFst hR a := fun a => by
      change toDualFst hR a * toDualSnd hQ 1 = _
      rw [map_one, mul_one]
    have hr : ∀ b, F (DoubletDouble.inr h b) = toDualSnd hQ b := fun b => by
      change toDualFst hR 1 * toDualSnd hQ b = _
      rw [map_one, one_mul]
    refine (isHopfHom_iff_exists_bialgHom _).2 ⟨BialgHom.ofAlgHom F
      (DoubletDouble.algHom_ext h (fun a => ?_) fun b => ?_)
      (DoubletDouble.algHom_ext h (fun a => ?_) fun b => ?_), fun x => rfl⟩
    · change counit (R := k) (F (DoubletDouble.inl h a)) = counit (R := k) (DoubletDouble.inl h a)
      rw [hl, DoubletDouble.counit_inl]
      exact hR.one_left a
    · change counit (R := k) (F (DoubletDouble.inr h b)) = counit (R := k) (DoubletDouble.inr h b)
      rw [hr, DoubletDouble.counit_inr]
      exact hQ.one_right b
    · change TensorProduct.map F.toLinearMap F.toLinearMap
        (comul (R := k) (DoubletDouble.inl h a)) = comul (R := k) (F (DoubletDouble.inl h a))
      have e : F.toLinearMap ∘ₗ (DoubletDouble.inl h).toLinearMap = (toDualFst hR).toLinearMap :=
        LinearMap.ext hl
      rw [hl, DoubletDouble.comul_inl, ← comul_toDualFst, ← e]
      exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm
    · change TensorProduct.map F.toLinearMap F.toLinearMap
        (comul (R := k) (DoubletDouble.inr h b)) = comul (R := k) (F (DoubletDouble.inr h b))
      have e : F.toLinearMap ∘ₗ (DoubletDouble.inr h).toLinearMap = (toDualSnd hQ).toLinearMap :=
        LinearMap.ext hr
      rw [hr, DoubletDouble.comul_inr, ← comul_toDualSnd, ← e]
      exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _).symm

/-- A **Hopf triplet** is three doublets for which the three maps from their doubles to the duals
are maps of Hopf algebras, as in the definition of Chaidez, Cotler and Cui. -/
theorem isTriplet_iff_isHopfHom_tripletMap {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k} :
    IsTriplet P Q R ↔
      ∃ (hP : IsDoubletPairing P) (hQ : IsDoubletPairing Q) (hR : IsDoubletPairing R),
        IsHopfHom (tripletMap hP Q R) ∧ IsHopfHom (tripletMap hQ R P) ∧
          IsHopfHom (tripletMap hR P Q) := by
  constructor
  · intro h
    have h' := isTriplet_rotate h
    exact ⟨h.isDoubletPairing_fst, h.isDoubletPairing_snd, h.isDoubletPairing_trd,
      (isHopfHom_tripletMap_iff _ h.isDoubletPairing_snd h.isDoubletPairing_trd).2 h,
      (isHopfHom_tripletMap_iff _ h.isDoubletPairing_trd h.isDoubletPairing_fst).2 h',
      (isHopfHom_tripletMap_iff _ h.isDoubletPairing_fst h.isDoubletPairing_snd).2
        (isTriplet_rotate h')⟩
  · rintro ⟨hP, hQ, hR, h, -, -⟩
    exact (isHopfHom_tripletMap_iff hP hQ hR).1 h

end FurtherNotions
