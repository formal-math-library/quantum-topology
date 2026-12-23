/-
Doublets as morphisms into the co-opposite dual, and the restrictions of a morphism out of a
Drinfeld double as morphisms of bialgebras.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.TripletToDouble
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Doublets and morphisms of bialgebras

For a finite-dimensional second algebra a doublet is the same as a morphism of bialgebras into the
co-opposite of the dual.  The two restrictions of a morphism out of a Drinfeld double are
morphisms of Hopf algebras, and the morphism is their product.  A bundled triplet takes the
value `1` at the units and has only finitely many group-like elements in each of its algebras.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace HandleCalculus

universe u

variable {k A B H K : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [Ring K] [HopfAlgebra k K]
  [FiniteDimensional k K]

/-- For a finite-dimensional `B`, a form on `A × B` is a doublet exactly when `x ↦ P x` is a
morphism of bialgebras from `A` to the dual of `B` with the opposite coproduct. -/
theorem isDoubletPairing_iff_exists_bialgHom [FiniteDimensional k B] (P : A →ₗ[k] B →ₗ[k] k) :
    IsDoubletPairing P ↔
      ∃ f : A →ₐc[k] Cop k (Dual k B), ∀ a, Dual.linearEquiv k B (f a) = P a := by
  have hsum : ∀ (g : A →ₗ[k] Dual k B) (t : A ⊗[k] A) (b c : B),
      Dual.dualDistrib k B (TensorProduct.comm k _ _ (TensorProduct.map g g t)) (c ⊗ₜ[k] b) =
        LinearMap.mul' k k (TensorProduct.map (((Dual.linearEquiv k B).toLinearMap ∘ₗ g).flip b)
          (((Dual.linearEquiv k B).toLinearMap ∘ₗ g).flip c) t) := by
    intro g t b c
    induction t with
    | zero => simp
    | tmul p q => simp [mul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hcc : ∀ t : Dual k B ⊗[k] Dual k B,
      TensorProduct.comm k _ _ (TensorProduct.comm k _ _ t) = t := fun t => by
    induction t with
    | zero => simp
    | tmul p q => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro h
    have hmul : ∀ x y : A, (Dual.linearEquiv k B).symm (P (x * y)) =
        (Dual.linearEquiv k B).symm (P x) * (Dual.linearEquiv k B).symm (P y) := fun x y =>
      Dual.ext fun b => (h.mul_left x y b).trans (by
        rw [Dual.mul_apply _ _ (ℛ k b).index (ℛ k b).left (ℛ k b).right (ℛ k b).eq.symm,
          ← (ℛ k b).eq]
        simp)
    let f : A →ₐ[k] Cop k (Dual k B) := AlgHom.ofLinearMap
      ((Dual.linearEquiv k B).symm.toLinearMap ∘ₗ P)
      (Dual.ext (R := k) (H := B) fun b => (h.one_left b).trans (Dual.one_apply b).symm)
      hmul
    refine ⟨BialgHom.ofAlgHom f (AlgHom.ext fun a => h.one_right a) (AlgHom.ext fun a => ?_),
      fun a => rfl⟩
    change TensorProduct.map f.toLinearMap f.toLinearMap (comul (R := k) a) =
      TensorProduct.comm k _ _ (Dual.comul k B ((Dual.linearEquiv k B).symm (P a)))
    apply (TensorProduct.comm k (Dual k B) (Dual k B)).injective
    refine Eq.trans ?_ (hcc _).symm
    refine ((Dual.comul_eq_iff k B _ _).2 fun c b => ?_).symm
    refine (hsum ((Dual.linearEquiv k B).symm.toLinearMap ∘ₗ P) _ b c).trans ?_
    exact (h.mul_right a c b).symm
  · rintro ⟨f, hf⟩
    have hf' : ∀ a b, P a b = (show Dual k B from f a) b :=
      fun a b => by rw [← hf]; rfl
    refine ⟨fun x y b => ?_, fun x b c => ?_, fun b => ?_, fun x => ?_⟩
    · rw [hf', map_mul]
      refine (Dual.mul_apply (show Dual k B from f x) (show Dual k B from f y) (ℛ k b).index (ℛ k b).left
        (ℛ k b).right (ℛ k b).eq.symm).trans ?_
      rw [← (ℛ k b).eq]
      simp [hf']
    · let g : A →ₗ[k] Dual k B := (f : A →ₗ[k] Cop k (Dual k B))
      have e : TensorProduct.map g g (comul (R := k) x) =
          TensorProduct.comm k _ _ (Dual.comul k B (g x)) :=
        CoalgHomClass.map_comp_comul_apply f x
      have h1 := (Dual.comul_eq_iff k B (g x) _).1
        ((hcc _).symm.trans (congrArg (TensorProduct.comm k (Dual k B) (Dual k B)) e).symm) b c
      have hP : (Dual.linearEquiv k B).toLinearMap ∘ₗ g = P := LinearMap.ext hf
      have h2 := (hsum g (comul (R := k) x) c b).symm.trans h1
      rw [hP] at h2
      exact (hf' x (b * c)).trans h2.symm
    · rw [hf', map_one]
      exact Dual.one_apply b
    · rw [hf']
      exact CoalgHomClass.counit_comp_apply f x

/-- The restrictions of a morphism out of the double to the forms, with the opposite coproduct,
and to `H` are morphisms of Hopf algebras, they give the pairings of the triplet, and the
morphism is their product. -/
theorem exists_restrictions_doubleTriplet (φ : DrinfeldDouble k H →ₐc[k] K) :
    ∃ (φ₁ : Cop k (Dual k H) →ₐc[k] K) (φ₂ : H →ₐc[k] K),
      (∀ (q : Dual k H) (p : Dual k K), (doubleTriplet φ).pairCA p q = p (φ₁ q)) ∧
        (∀ (h : H) (p : Dual k K), (doubleTriplet φ).pairBC h p = p (φ₂ h)) ∧
        (∀ (q : Dual k H) (h : H),
          φ (DrinfeldDouble.inl k H q * DrinfeldDouble.inr k H h) = φ₁ q * φ₂ h) ∧
        (∀ q, φ₁ (HopfAlgebra.antipode k q) = HopfAlgebra.antipode k (φ₁ q)) ∧
        ∀ h, φ₂ (HopfAlgebra.antipode k h) = HopfAlgebra.antipode k (φ₂ h) := by
  let f : Cop k (Dual k H) →ₐ[k] K := AlgHom.ofLinearMap
    ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inl k H) (map_one φ)
    fun x y => (congrArg φ (DrinfeldDouble.inl_mul_inl k H x y).symm).trans (map_mul φ _ _)
  let φ₁ : Cop k (Dual k H) →ₐc[k] K := BialgHom.ofAlgHom f
    (AlgHom.ext fun q => (CoalgHomClass.counit_comp_apply φ (DrinfeldDouble.inl k H q)).trans (by
      change Dual.counit k H q * Coalgebra.counit (R := k) (1 : H) = _
      rw [Bialgebra.counit_one, mul_one]
      rfl))
    (AlgHom.ext fun q => by
      change TensorProduct.map f.toLinearMap f.toLinearMap
          (TensorProduct.comm k _ _ (Dual.comul k H q)) =
        Coalgebra.comul (R := k) (φ (DrinfeldDouble.inl k H q))
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply φ _)
      refine Eq.trans ?_ (congrArg (TensorProduct.map (φ : DrinfeldDouble k H →ₗ[k] K)
        (φ : DrinfeldDouble k H →ₗ[k] K)) (DrinfeldDouble.comul_inl k H q).symm)
      change TensorProduct.map f.toLinearMap f.toLinearMap
          (TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H q)) = _
      generalize TensorProduct.comm k (Dual k H) (Dual k H) (Dual.comul k H q) = t
      induction t with
      | zero => exact (map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm
      | tmul a b => rfl
      | add x y hx hy =>
        refine (map_add _ _ _).trans ((congr (congrArg (· + ·) hx) hy).trans ?_)
        rw [map_add, map_add])
  exact ⟨φ₁, φ.comp (DrinfeldDouble.inrBialgHom k H), fun q p => rfl, fun h p => rfl,
    fun q h => map_mul φ _ _, Hopf.bialgHom_antipode φ₁,
    Hopf.bialgHom_antipode (φ.comp (DrinfeldDouble.inrBialgHom k H))⟩

/-- A bundled triplet takes the value `1` at the units. -/
theorem triplet_apply_one (T : Triplet k) :
    T.pairAB 1 1 = 1 ∧ T.pairBC 1 1 = 1 ∧ T.pairCA 1 1 = 1 :=
  ⟨(T.isTriplet.isDoubletPairing_fst.one_left 1).trans Bialgebra.counit_one,
    (T.isTriplet.isDoubletPairing_snd.one_left 1).trans Bialgebra.counit_one,
    (T.isTriplet.isDoubletPairing_trd.one_left 1).trans Bialgebra.counit_one⟩

/-- The algebras of a bundled triplet have only finitely many group-like elements. -/
theorem finite_groupLike_triplet (T : Triplet k) :
    {a : T.algA | IsGroupLikeElem k a}.Finite ∧ {b : T.algB | IsGroupLikeElem k b}.Finite ∧
      {c : T.algC | IsGroupLikeElem k c}.Finite :=
  ⟨Set.finite_coe_iff.1 linearIndepOn_isGroupLikeElem.linearIndependent.finite,
    Set.finite_coe_iff.1 linearIndepOn_isGroupLikeElem.linearIndependent.finite,
    Set.finite_coe_iff.1 linearIndepOn_isGroupLikeElem.linearIndependent.finite⟩

end HandleCalculus
