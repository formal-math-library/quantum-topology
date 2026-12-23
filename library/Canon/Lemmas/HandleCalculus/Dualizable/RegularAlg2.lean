/-
Endomorphisms of modules over a dualizable algebra have generalised inverses.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.Dual
import Canon.Lemmas.HandleCalculus.Dualizable.Retract
import Canon.Lemmas.HandleCalculus.Dualizable.Snake
import Canon.Morita.SymmetricMonoidal
import Canon.Lemmas.HandleCalculus.Dualizable.LinearInverse

/-!
# Regularity of modules over a dualizable algebra

Let an algebra `A` over a field have, in the Morita bicategory, a dual with one snake whose
coevaluation satisfies a triangle identity.  The triangle gives a finite dual basis of the
coevaluation over `A ⊗ A'`, so the snake shows that `A` is, as a bimodule over itself, a retract
of finitely many products `N ⊗ A` with `A` acting on the left on `N` alone.  So the endomorphisms
of every module over `A` have generalised inverses, as those of vector spaces do.

* `HandleCalculus.DualIf.exists_genInverse_alg2`: this statement.
-/

open CategoryTheory CategoryTheory.Bicategory MulOpposite
open scoped TensorProduct

universe u

namespace HandleCalculus

open Morita Morita.Bimodule Snake

variable {k : Type u} [Field k]

/-- An endomorphism of a bimodule over the field has a generalised inverse. -/
theorem exists_genInverse_unit (X : Alg2.of k k ⟶ Alg2.of k k) (R : X ⟶ X) :
    ∃ S : X ⟶ X, R ≫ S ≫ R = R := by
  obtain ⟨g, hg⟩ := exists_linearMap_genInverse (BimoduleCat.Hom.toLinearMap R)
  have hl : ∀ (a : k) (x : X.carrier), X.str.lsmul a x = a • x := fun a x => by
    show X.str.lsmul (algebraMap k k a) x = a • x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hr : ∀ (a : kᵐᵒᵖ) (x : X.carrier), X.str.rsmul a x = a.unop • x := fun a x => by
    show X.str.rsmul (algebraMap k kᵐᵒᵖ a.unop) x = a.unop • x
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  exact ⟨BimoduleCat.Hom.mk' g ⟨fun a x => by rw [hl, hl]; exact g.map_smul a x,
    fun a x => by rw [hr, hr]; exact g.map_smul a.unop x⟩, BimoduleCat.Hom.ext (LinearMap.ext hg)⟩

/-- A finite dual basis from one triangle identity. -/
theorem exists_dualBasis {P : Alg2.{u} k} {M : Alg2.of k k ⟶ P} {R : P ⟶ Alg2.of k k}
    (η : 𝟙 (Alg2.of k k) ⟶ M ≫ R) (ε : R ≫ M ⟶ 𝟙 P)
    (h : leftZigzag η ε = (λ_ M).hom ≫ (ρ_ M).inv) :
    ∃ (n : ℕ) (m : Fin n → M.carrier) (ξ : Fin n → M.carrier →ₗ[k] P.carrier),
      (∀ i b x, ξ i (M.str.rsmul (op b) x) = ξ i x * b) ∧
        ∀ x, ∑ i, M.str.rsmul (op (ξ i x)) (m i) = x := by
  have hsum : ∀ z : Tensor M.str R.str, ∃ (n : ℕ) (m : Fin n → M.carrier)
      (r : Fin n → R.carrier), z = ∑ i, tmul M.str R.str (m i) (r i) := by
    intro z
    induction z using Tensor.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | tmul x y => exact ⟨1, fun _ => x, fun _ => y, by simp⟩
    | add z w hz hw =>
      obtain ⟨n, m, r, rfl⟩ := hz
      obtain ⟨n', m', r', rfl⟩ := hw
      exact ⟨n + n', Fin.append m m', Fin.append r r', by simp [Fin.sum_univ_add]⟩
  obtain ⟨n, m, r, hr⟩ := hsum (η (1 : k))
  let ξ : Fin n → M.carrier →ₗ[k] P.carrier := fun i =>
    (BimoduleCat.Hom.toLinearMap ε).comp (tmul R.str M.str (r i))
  refine ⟨n, m, ξ, fun i b x => ?_, fun x => ?_⟩
  · exact ε.map_rsmul (op b) (tmul R.str M.str (r i) x)
  · have h' := congrArg (fun f => (ρ_ M).hom
      (f (tmul (Bimodule.regular k k) M.str 1 x))) h
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id] at h'
    refine Eq.trans ?_ (h'.trans ?_)
    · show _ = (ρ_ M).hom ((M ◁ ε) ((α_ M R M).hom (tmul (M.str.tensor R.str) M.str (η (1 : k)) x)))
      rw [hr]
      simp only [map_sum, LinearMap.sum_apply]
      rfl
    · show (((ρ_ M).inv ≫ (ρ_ M).hom) : M ⟶ M) (M.str.lsmul 1 x) = x
      rw [Iso.inv_hom_id, map_one]
      rfl

variable {A : Alg2.{u} k}

/-- The left module `N` restricted to `A`. -/
abbrev leftPart {A' : Alg2.{u} k} (N : Alg2.tensorObj A' A ⟶ Alg2.of k k) : A ⟶ Alg2.of k k :=
  BimoduleCat.of (N.str.restrict Algebra.TensorProduct.includeRight (AlgHom.id k kᵐᵒᵖ))

variable (A) in
/-- The algebra `A` as a right module over itself. -/
abbrev rightPart : Alg2.of k k ⟶ A :=
  BimoduleCat.of ((Bimodule.regular k A.carrier).restrict (Algebra.ofId k A.carrier)
    (AlgHom.id k A.carrierᵐᵒᵖ))

set_option maxHeartbeats 800000 in
/-- Finitely many maps of the identity of a dualizable algebra into composites through the
ground field, with maps back, which sum to the identity. -/
theorem exists_split_alg2 {A' : Alg2.{u} k} {M : Alg2.of k k ⟶ Alg2.tensorObj A A'}
    {N : Alg2.tensorObj A' A ⟶ Alg2.of k k} {R : Alg2.tensorObj A A' ⟶ Alg2.of k k}
    (η : 𝟙 (Alg2.of k k) ⟶ M ≫ R) (ε : R ≫ M ⟶ 𝟙 _)
    (hzig : leftZigzag η ε = (λ_ M).hom ≫ (ρ_ M).inv)
    (Φ : (BimoduleCat.of (snake (A := A.carrier) (A' := A'.carrier) M.str N.str) :
        Alg2.tensorObj (Alg2.of k k) A ⟶ A) ≅
      Alg2.companion (A := Alg2.tensorObj (Alg2.of k k) A) (B := A)
        (Algebra.TensorProduct.lid k A.carrier)) :
    ∃ (n : ℕ) (φ : A ⟶ Alg2.of k k) (p : Fin n → (𝟙 A ⟶ φ ≫ rightPart A))
      (s : Fin n → (φ ≫ rightPart A ⟶ 𝟙 A)),
      ∑ i, s i (p i (1 : A.carrier)) = (1 : A.carrier) := by
  obtain ⟨n, m, ξ, hξ, hm⟩ := exists_dualBasis (P := Alg2.tensorObj A A') η ε hzig
  let sM : Bimodule k k (A.carrier ⊗[k] A'.carrier) M.carrier := M.str
  let sN : Bimodule k (A'.carrier ⊗[k] A.carrier) k N.carrier := N.str
  let lid := (Algebra.TensorProduct.lid k A.carrier).toLinearMap
  let down : Tensor (sM.extTensor (Bimodule.regular k A.carrier)) (lastThree sN) →ₗ[k]
      k ⊗[k] A.carrier := BimoduleCat.Hom.toLinearMap Φ.hom
  let up : k ⊗[k] A.carrier →ₗ[k]
      Tensor (sM.extTensor (Bimodule.regular k A.carrier)) (lastThree sN) :=
    BimoduleCat.Hom.toLinearMap Φ.inv
  have hdl : ∀ (b : k ⊗[k] A.carrier) z, down ((snake sM sN).lsmul b z) = b * down z :=
    fun b z => Φ.hom.map_lsmul b z
  have hdr : ∀ (a : A.carrierᵐᵒᵖ) z, down ((snake sM sN).rsmul a z) =
      down z * (Algebra.TensorProduct.lid k A.carrier).symm a.unop :=
    fun a z => Φ.hom.map_rsmul a z
  have hul : ∀ (b v : k ⊗[k] A.carrier), up (b * v) = (snake sM sN).lsmul b (up v) :=
    fun b v => Φ.inv.map_lsmul b v
  have hur : ∀ (a : A.carrierᵐᵒᵖ) (v : k ⊗[k] A.carrier),
      up (v * (Algebra.TensorProduct.lid k A.carrier).symm a.unop) =
        (snake sM sN).rsmul a (up v) :=
    fun a v => Φ.inv.map_rsmul a v
  let J : A.carrier ⊗[k] N.carrier →ₗ[k] Tensor (leftPart N).str (rightPart A).str :=
    TensorProduct.lift (tmul (leftPart N).str (rightPart A).str).flip
  let K : Tensor (leftPart N).str (rightPart A).str →ₗ[k] A.carrier ⊗[k] N.carrier :=
    Tensor.lift (TensorProduct.mk k A.carrier N.carrier).flip fun c x b => by
      show b ⊗ₜ[k] sN.rsmul (op c) x = (algebraMap k A.carrier c * b) ⊗ₜ[k] x
      rw [← Algebra.smul_def, TensorProduct.smul_tmul]
      show b ⊗ₜ[k] sN.rsmul (algebraMap k kᵐᵒᵖ c) x = _
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hJl : ∀ a y, J ((core sN).lsmul a y) =
      (leftPart N ≫ rightPart A).str.lsmul a (J y) := fun a y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b x => exact congrArg (tmul _ _ _) (one_mul b)
  have hJr : ∀ a y, J ((core sN).rsmul a y) =
      (leftPart N ≫ rightPart A).str.rsmul a (J y) := fun a y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b x =>
      show tmul _ _ (sN.rsmul (op 1) x) (b * a.unop) = tmul _ _ x (b * a.unop)
      rw [op_one, map_one]
      rfl
  have hKJ : ∀ y, K (J y) = y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b x => rfl
  have hKl : ∀ a z, K ((leftPart N ≫ rightPart A).str.lsmul a z) = (core sN).lsmul a (K z) :=
    fun a z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul x b => exact congrArg (· ⊗ₜ[k] _) (one_mul (b : A.carrier)).symm
  have hKr : ∀ a z, K ((leftPart N ≫ rightPart A).str.rsmul a z) = (core sN).rsmul a (K z) :=
    fun a z => by
      induction z using Tensor.induction_on with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul x b =>
        show (HMul.hMul (α := A.carrier) (β := A.carrier) b a.unop) ⊗ₜ[k] x =
          (HMul.hMul (α := A.carrier) (β := A.carrier) b a.unop) ⊗ₜ[k] sN.rsmul (op 1) x
        rw [op_one, map_one]
        rfl
  refine ⟨n, leftPart N,
    fun i => BimoduleCat.Hom.mk' (J.comp ((readSnake sN (ξ i) (hξ i)).comp
      (up.comp (TensorProduct.mk k k A.carrier 1)))) ⟨fun a v => ?_, fun a v => ?_⟩,
    fun i => BimoduleCat.Hom.mk' (lid.comp (down.comp ((insert sM sN (m i)).comp K)))
      ⟨fun a z => ?_, fun a z => ?_⟩, ?_⟩
  · show J (readSnake sN (ξ i) (hξ i) (up (1 ⊗ₜ[k] (a * (v : A.carrier))))) =
      (leftPart N ≫ rightPart A).str.lsmul a (J (readSnake sN (ξ i) (hξ i) (up (1 ⊗ₜ[k] v))))
    rw [← hJl, ← readSnake_lsmul, ← hul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · show J (readSnake sN (ξ i) (hξ i)
      (up (1 ⊗ₜ[k] (HMul.hMul (α := A.carrier) (β := A.carrier) v a.unop)))) =
      (leftPart N ≫ rightPart A).str.rsmul a (J (readSnake sN (ξ i) (hξ i) (up (1 ⊗ₜ[k] v))))
    rw [← hJr, ← readSnake_rsmul, ← hur, Algebra.TensorProduct.lid_symm_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · show lid (down (insert sM sN (m i) (K _))) = a * lid (down (insert sM sN (m i) (K z)))
    rw [hKl, insert_lsmul, hdl]
    generalize down (insert sM sN (m i) (K z)) = v
    simp [lid]
  · show lid (down (insert sM sN (m i) (K _))) = lid (down (insert sM sN (m i) (K z))) * a.unop
    rw [hKr, insert_rsmul, hdr]
    generalize down (insert sM sN (m i) (K z)) = v
    simp [lid]
  · show ∑ i, lid (down (insert sM sN (m i)
      (K (J (readSnake sN (ξ i) (hξ i) (up (1 ⊗ₜ[k] 1))))))) = 1
    simp only [hKJ, ← map_sum]
    refine (congrArg (fun z => lid (down z)) (sum_insert_readSnake sN m ξ hξ hm _)).trans ?_
    show lid ((Φ.inv ≫ Φ.hom) ((1 : k) ⊗ₜ[k] (1 : A.carrier))) = 1
    rw [Iso.inv_hom_id]
    exact (TensorProduct.lid_tmul (1 : A.carrier) (1 : k)).trans (one_smul _ _)

/-- **Over a dualizable algebra the endomorphisms of every module have generalised inverses.** -/
theorem DualIf.exists_genInverse_alg2 (h : DualIf (Alg2.symMonBicat k) A)
    (X : Alg2.of k k ⟶ A) (R : X ⟶ X) : ∃ S : X ⟶ X, R ≫ S ≫ R = R := by
  obtain ⟨A', M, N, R', η, ε, hzig, ⟨Φ⟩⟩ := h
  obtain ⟨n, φ, p, s, hps⟩ := exists_split_alg2 (A := A) (A' := A') (M := M) (N := N) η ε hzig Φ
  obtain ⟨y, hy⟩ := exists_genInverse_unit (X ≫ φ) (R ▷ φ)
  choose S hS using fun i => exists_comp_comp_eq_of_factor R φ (rightPart A) (p i) (s i) y hy
  refine ⟨BimoduleCat.Hom.mk' (∑ i, BimoduleCat.Hom.toLinearMap (S i))
    ⟨fun a x => ?_, fun a x => ?_⟩, BimoduleCat.Hom.ext (LinearMap.ext fun x => ?_)⟩
  · simp
  · simp
  · show R ((∑ i, BimoduleCat.Hom.toLinearMap (S i)) (R x)) = R x
    have hi : ∀ i, R (S i (R x)) = X.str.rsmul (op (s i (p i (1 : A.carrier)))) (R x) :=
      fun i => congrArg (fun f : X ⟶ X => f x) (hS i)
    rw [LinearMap.sum_apply, map_sum]
    simp only [BimoduleCat.Hom.toLinearMap_apply, hi]
    rw [← LinearMap.sum_apply, ← map_sum]
    simp only [← opAddEquiv_apply, ← map_sum, hps]
    simp only [opAddEquiv_apply, op_one, map_one]
    rfl

end HandleCalculus
