/-
Contractions and products.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Stages
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.FiniteStability

/-!
# Contractions of products

The tensor product of reduced algebras over `ℂ`, one of finite type, is reduced, the points of
the latter separating.  Hence a contraction tensored with a reduced algebra of finite type is the
contraction of the product.

## Main results

* `GarsideBaxter.MooreTachikawa.isReduced_tensorProduct`: tensor products are reduced.
* `GarsideBaxter.MooreTachikawa.IsContraction.prod_left`: contracting one factor of a product.
-/

noncomputable section

open TensorProduct RightComodule

namespace GarsideBaxter.MooreTachikawa

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The points of a reduced algebra of finite type separate its tensor products. -/
theorem tensor_eq_zero_of_forall_point [IsReduced B] [Algebra.FiniteType ℂ B] {x : A ⊗[ℂ] B}
    (h : ∀ χ : B →ₐ[ℂ] ℂ, TensorProduct.rid ℂ A (χ.toLinearMap.lTensor A x) = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ A
  have key : ∀ (χ : B →ₐ[ℂ] ℂ) (z : A ⊗[ℂ] B) i,
      b.repr (TensorProduct.rid ℂ A (χ.toLinearMap.lTensor A z)) i =
        χ (TensorProduct.equivFinsuppOfBasisLeft b z i) := fun χ z i ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul m c =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  exact IsReduced.eq_zero _ (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    fun χ ↦ by rw [← key, h, map_zero, Finsupp.zero_apply])

/-- A tensor product of reduced algebras over `ℂ`, the second of finite type, is reduced. -/
theorem isReduced_tensorProduct [IsReduced A] [IsReduced B] [Algebra.FiniteType ℂ B] :
    IsReduced (A ⊗[ℂ] B) :=
  ⟨fun x hx ↦ tensor_eq_zero_of_forall_point fun χ ↦ by
    let f : A ⊗[ℂ] B →ₐ[ℂ] A :=
      (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id ℂ A) χ)
    have hf : ∀ z, f z = TensorProduct.rid ℂ A (χ.toLinearMap.lTensor A z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => simp [f]
    rw [← hf]
    exact IsReduced.eq_zero _ (hx.map f)⟩

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Z : HamiltonianAlgebra fun _ : γ ↦ G} {i j : κ → α} {e : γ → α}

/-- The diagonal action of a pair of the first factor of a product. -/
theorem pairAct_prod_inl (Y : HamiltonianAlgebra fun _ : β ↦ G) (k : κ) (g : G.Point)
    (z : (prod X Y).carrier) :
    pairAct (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) k g z =
      Algebra.TensorProduct.map (pairAct X i j k g) (AlgHom.id ℂ Y.carrier) z := by
  show ((prod X Y).action (.inl (i k))).act g (((prod X Y).action (.inl (j k))).act g z) = _
  rw [prod_act_inl, prod_act_inl]
  exact (DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦ rfl :
    Algebra.TensorProduct.map (pairAct X i j k g) (AlgHom.id ℂ Y.carrier) =
      (Algebra.TensorProduct.map ((X.action (i k)).act g) (AlgHom.id ℂ Y.carrier)).comp
        (Algebra.TensorProduct.map ((X.action (j k)).act g) (AlgHom.id ℂ Y.carrier))) z).symm

/-- The invariants of pairs of the first factor of a product. -/
theorem pairInvariants_prod_inl (Y : HamiltonianAlgebra fun _ : β ↦ G)
    (x : X.carrier ⊗[ℂ] Y.carrier) :
    x ∈ pairInvariants (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) ↔
      x ∈ (Algebra.TensorProduct.map (pairInvariants X i j).val (AlgHom.id ℂ Y.carrier)).range := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ Y.carrier
  let E := TensorProduct.equivFinsuppOfBasisRight (M := X.carrier) b
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hcoef : ∀ (f : X.carrier →ₐ[ℂ] X.carrier) (z : X.carrier ⊗[ℂ] Y.carrier) m,
        E (Algebra.TensorProduct.map f (AlgHom.id ℂ Y.carrier) z) m = f (E z m) := fun f z m ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
      | tmul u v =>
        simp [E]
    have hinv : ∀ m, E x m ∈ pairInvariants X i j := fun m ↦ mem_pairInvariants.mpr fun k g ↦ by
      exact (hcoef _ _ m).symm.trans (congrArg (fun z ↦ E z m)
        ((pairAct_prod_inl Y k g x).symm.trans (mem_pairInvariants.mp hx k g)))
    rw [← E.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    exact Subalgebra.sum_mem _ fun m _ ↦
      ⟨(⟨E x m, hinv m⟩ : pairInvariants X i j) ⊗ₜ b m, rfl⟩
  · rintro ⟨y, rfl⟩
    refine mem_pairInvariants.mpr fun k g ↦ (pairAct_prod_inl Y k g _).trans ?_
    exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦
      congrArg (· ⊗ₜ[ℂ] v) (mem_pairInvariants.mp u.2 k g) :
        (Algebra.TensorProduct.map (pairAct X i j k g) (AlgHom.id ℂ Y.carrier)).comp
          (Algebra.TensorProduct.map (pairInvariants X i j).val (AlgHom.id ℂ Y.carrier)) =
            Algebra.TensorProduct.map (pairInvariants X i j).val (AlgHom.id ℂ Y.carrier)) y

/-- The radical of the moment ideal of pairs of the first factor of a product. -/
theorem radical_pairIdeal_prod_inl (Y : HamiltonianAlgebra fun _ : β ↦ G) [IsReduced Y.carrier]
    [Algebra.FiniteType ℂ Y.carrier] :
    (pairIdeal (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j)).radical =
      (pairIdeal X i j).radical.map
        (Algebra.TensorProduct.includeLeft : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier) := by
  have hI : pairIdeal (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) = (pairIdeal X i j).map
      (Algebra.TensorProduct.includeLeft : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier) := by
    rw [pairIdeal, pairIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun v ↦ Ideal.span (Set.range v)) (funext fun p ↦
      (congrArg₂ (· + ·) (prod_comoment_inl _ _) (prod_comoment_inl _ _)).trans
        (TensorProduct.add_tmul _ _ _).symm)
  rw [hI]
  refine le_antisymm (fun (x : X.carrier ⊗[ℂ] Y.carrier) ⟨n, hn⟩ ↦ ?_) (Ideal.map_radical_le _)
  have : IsReduced (X.carrier ⧸ (pairIdeal X i j).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (pairIdeal X i j).radical_isRadical
  have : IsReduced ((X.carrier ⧸ (pairIdeal X i j).radical) ⊗[ℂ] Y.carrier) :=
    isReduced_tensorProduct
  have hk := Algebra.TensorProduct.rTensor_ker (R := ℂ) (C := Y.carrier)
    (Ideal.Quotient.mkₐ ℂ (pairIdeal X i j).radical) Ideal.Quotient.mk_surjective
  rw [show RingHom.ker (Ideal.Quotient.mkₐ ℂ (pairIdeal X i j).radical) =
    (pairIdeal X i j).radical from Ideal.Quotient.mkₐ_ker ℂ _] at hk
  have hx : x ^ n ∈ (pairIdeal X i j).radical.map
      (Algebra.TensorProduct.includeLeft : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier) :=
    Ideal.map_mono Ideal.le_radical hn
  rw [← hk, RingHom.mem_ker, map_pow] at hx
  exact hk.le (RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hx⟩))

/-- A contraction tensored with a reduced algebra of finite type is the contraction of the
product. -/
theorem IsContraction.prod_left (hZ : IsContraction X i j e Z)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) [IsReduced Y.carrier]
    [Algebra.FiniteType ℂ Y.carrier] :
    IsContraction (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j) (Sum.map e id) (prod Z Y) := by
  obtain ⟨π, hπ⟩ := hZ
  let S := pairInvariants X i j
  let Φ := Algebra.TensorProduct.map S.val (AlgHom.id ℂ Y.carrier)
  obtain ⟨π', hπ', hπΦ⟩ := hπ.isInvariantQuotient.exists_tensor Y.carrier
  let S' := pairInvariants (prod X Y) (Sum.inl ∘ i) (Sum.inl ∘ j)
  let ι : S' →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := S'.val
  let φ : S' →ₐ[ℂ] Φ.range := ι.codRestrict _ fun x ↦ (pairInvariants_prod_inl Y (ι x)).mp x.2
  have hφv : ∀ x : S', (φ x : X.carrier ⊗[ℂ] Y.carrier) = ι x := fun x ↦ rfl
  have hφs : Function.Surjective φ := fun z ↦
    ⟨⟨z.1, (pairInvariants_prod_inl Y z.1).mpr z.2⟩, Subtype.ext rfl⟩
  let lift' : S ⊗[ℂ] Y.carrier → S' := fun y ↦
    ⟨Φ y, (pairInvariants_prod_inl Y (Φ y)).mpr ⟨y, rfl⟩⟩
  have hφ : ∀ y, π'.comp φ (lift' y) = Algebra.TensorProduct.map π (AlgHom.id ℂ Y.carrier) y :=
    fun y ↦ hπΦ y
  have lift : ∀ x : S', ∃ y, x = lift' y := fun x ↦ by
    obtain ⟨y, hy⟩ := (pairInvariants_prod_inl Y (ι x)).mp x.2
    exact ⟨y, Subtype.ext hy.symm⟩
  refine ⟨π'.comp φ, ⟨hπ'.1.comp hφs, fun x ↦ (hπ'.2 (φ x)).trans ?_⟩,
    fun x x' ↦ ?_, ?_, ?_⟩
  · rw [radical_pairIdeal_prod_inl]
    rfl
  · obtain ⟨y, rfl⟩ := lift x
    obtain ⟨y', rfl⟩ := lift x'
    obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_bracket (φ := S.val) (π := π) Y.poisson
      (P := X.poisson) (Q := Z.poisson) hπ.bracket y y'
    exact ⟨lift' w, hw, (hφ w).trans (hw'.trans
      (congrArg₂ (fun u v ↦ (prod Z Y).poisson.bracket u v) (hφ y) (hφ y').symm.symm).symm)⟩
  · rintro (c | b) g x <;> obtain ⟨y, rfl⟩ := lift x
    · obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := S.val) (π := π)
        (f := (X.action (e c)).act g) (f' := (Z.action c).act g) (hπ.act c g)
        (AlgHom.id ℂ Y.carrier) y
      exact ⟨lift' w, hw.trans (DFunLike.congr_fun (prod_act_inl (e c) g) (Φ y)).symm,
        (hφ w).trans (hw'.trans ((DFunLike.congr_fun (prod_act_inl c g) _).symm.trans
          (congrArg (((prod Z Y).action (.inl c)).act g) (hφ y).symm)))⟩
    · obtain ⟨w, hw, hw'⟩ := TensorProduct.exists_lift_map (φ := S.val) (π := π)
        (f := AlgHom.id ℂ X.carrier) (f' := AlgHom.id ℂ Z.carrier) (fun s ↦ ⟨s, rfl, rfl⟩)
        ((Y.action b).act g) y
      exact ⟨lift' w, hw.trans (DFunLike.congr_fun (prod_act_inr b g) (Φ y)).symm,
        (hφ w).trans (hw'.trans ((DFunLike.congr_fun (prod_act_inr b g) _).symm.trans
          (congrArg (((prod Z Y).action (.inr b)).act g) (hφ y).symm)))⟩
  · rintro (c | b) ξ
    · obtain ⟨r, hr, hr'⟩ := hπ.comoment c ξ
      refine ⟨lift' (r ⊗ₜ 1), ?_, ?_⟩
      · exact (congrArg (· ⊗ₜ[ℂ] (1 : Y.carrier)) hr).trans (prod_comoment_inl (e c) ξ).symm
      · exact (hφ _).trans ((congrArg (· ⊗ₜ[ℂ] (1 : Y.carrier)) hr').trans
          (prod_comoment_inl c ξ).symm)
    · refine ⟨lift' ( (1 ⊗ₜ (Y.action b).comoment ξ)), ?_, ?_⟩
      · exact (prod_comoment_inr b ξ).symm
      · exact (hφ _).trans ((congrArg (· ⊗ₜ[ℂ] (Y.action b).comoment ξ) (map_one π)).trans
          (prod_comoment_inr b ξ).symm)

end GarsideBaxter.MooreTachikawa
