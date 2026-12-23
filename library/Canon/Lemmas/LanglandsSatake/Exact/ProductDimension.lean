import Canon.Lemmas.LanglandsSatake.Exact.ProductSquares
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.Unicity.Density
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The dimension of a product

Over an algebraically closed field the tensor product of two domains is a domain, and the Krull
dimension of a tensor product of algebras of finite type is the sum of the dimensions. So a closed
subset of a product of two varieties with all the pairs of rational points of two affine immersed
pieces has dimension at least the sum of their dimensions.

## Main results

* `LanglandsSatake.ringKrullDim_tensorProduct`
* `LanglandsSatake.prop_prod_map_left`: properties of a product of two maps.
* `LanglandsSatake.ringKrullDim_add_le_topologicalKrullDim`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Topology

namespace LanglandsSatake

variable {k : Type u} [Field k]

/-- The tensor product of two domains over an algebraically closed field is a domain: a product of
two nonzero elements stays nonzero at a rational point of the first factor. -/
theorem isDomain_tensorProduct [IsAlgClosed k] (A B : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B] : IsDomain (A ⊗[k] B) := by
  classical
  have : Nontrivial (A ⊗[k] B) := (Algebra.TensorProduct.includeLeft_injective (S := k)
    (algebraMap k B).injective).nontrivial (α := A)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) (Module.Free.chooseBasis k B)
  suffices NoZeroDivisors (A ⊗[k] B) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 fun h₀ : e x = 0 => h.1 (e.map_eq_zero_iff.1 h₀)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fun h₀ : e y = 0 => h.2 (e.map_eq_zero_iff.1 h₀)
  -- The coefficients of both elements lie in an algebra of finite type with a rational point at
  -- which the two chosen ones do not vanish.
  let S := Algebra.adjoin k (↑((e x).support.image (e x) ∪ (e y).support.image (e y)) : Set A)
  have : Algebra.FiniteType k S := S.fg_iff_finiteType.1 (Subalgebra.fg_adjoin_finset _)
  have hmem : ∀ (z : A ⊗[k] B) (_ : (e z).support.image (e z) ⊆
      (e x).support.image (e x) ∪ (e y).support.image (e y)) l, e z l ∈ S := fun z hz l => by
    by_cases hl : l ∈ (e z).support
    · exact Algebra.subset_adjoin (hz (Finset.mem_image_of_mem _ hl))
    · rw [Finsupp.notMem_support_iff.1 hl]
      exact zero_mem S
  have hx := hmem x Finset.subset_union_left
  have hy := hmem y Finset.subset_union_right
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (c := (⟨_, hx i⟩ * ⟨_, hy j⟩ : S)) fun h₀ =>
      mul_ne_zero hi hj (congrArg Subtype.val h₀)
  rw [map_mul, mul_ne_zero_iff] at hφ
  let ι := Algebra.TensorProduct.map S.val (AlgHom.id k B)
  let ψ : S ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ)
    (AlgHom.id k B) fun _ _ => Commute.all _ _
  have hlift : ∀ (z : A ⊗[k] B) (hz : ∀ l, e z l ∈ S) (l₀), φ ⟨_, hz l₀⟩ ≠ 0 →
      ∃ w, ι w = z ∧ ψ w ≠ 0 := fun z hz l₀ hl₀ => by
    refine ⟨∑ l ∈ (e z).support, (⟨_, hz l⟩ : S) ⊗ₜ[k] Module.Free.chooseBasis k B l, ?_,
      fun h₀ => hl₀ ?_⟩
    · conv_rhs => rw [← e.symm_apply_apply z,
        TensorProduct.equivFinsuppOfBasisRight_symm_apply]
      simp [ι, e, Finsupp.sum]
    · simp only [ψ, map_sum, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        Algebra.ofId_apply, AlgHom.id_apply, ← Algebra.smul_def] at h₀
      by_cases hl : l₀ ∈ (e z).support
      · exact linearIndependent_iff'.1 (Module.Free.chooseBasis k B).linearIndependent _ _ h₀ l₀ hl
      · rw [show (⟨_, hz l₀⟩ : S) = 0 from Subtype.ext (Finsupp.notMem_support_iff.1 hl),
          map_zero]
  obtain ⟨u, hux, hu⟩ := hlift x hx i hφ.1
  obtain ⟨v, hvy, hv⟩ := hlift y hy j hφ.2
  refine mul_ne_zero hu hv ?_
  rw [← map_mul, show u * v = 0 from
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) S.val.toLinearMap
      Subtype.val_injective (((map_mul ι u v).trans ((congrArg₂ (· * ·) hux hvy).trans hxy)).trans
        (map_zero ι).symm), map_zero]

/-- **The dimension of a tensor product** of algebras of finite type over a field is the sum of the
dimensions. -/
theorem ringKrullDim_tensorProduct (A B : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    [Algebra.FiniteType k A] [CommRing B] [Algebra k B] [Nontrivial B] [Algebra.FiniteType k B] :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨t, h, hh, hhi⟩ := exists_integral_inj_algHom_of_fg k B
  rw [Algebra.FiniteType.ringKrullDim_eq_of_integral_inj k g hg hgi,
    Algebra.FiniteType.ringKrullDim_eq_of_integral_inj k h hh hhi]
  let G := Algebra.TensorProduct.map g h
  let e := ((MvPolynomial.renameEquiv k (finSumFinEquiv (m := s) (n := t)).symm).trans
    (MvPolynomial.tensorEquivSum k (Fin s) (Fin t) k).symm)
  have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := MvPolynomial (Fin t) k)
    g.toLinearMap hg
  have h₂ := Module.Flat.lTensor_preserves_injective_linearMap (M := A) h.toLinearMap hh
  have hG : Function.Injective G := by
    have e : G.toLinearMap = h.toLinearMap.lTensor A ∘ₗ g.toLinearMap.rTensor _ :=
      TensorProduct.ext' fun _ _ => rfl
    exact fun x y hxy => h₁ (h₂ ((LinearMap.congr_fun e x).symm.trans
      (hxy.trans (LinearMap.congr_fun e y))))
  have hGi : G.toRingHom.IsIntegral := by
    intro x
    induction x with
    | zero => exact RingHom.isIntegralElem_zero _
    | add x y hx hy => exact RingHom.IsIntegralElem.add _ hx hy
    | tmul a b =>
      rw [show (a ⊗ₜ[k] b : A ⊗[k] B) = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
      refine RingHom.IsIntegralElem.mul _ ?_ ?_
      · refine RingHom.IsIntegralElem.of_comp
          (f := (Algebra.TensorProduct.includeLeftRingHom :
            MvPolynomial (Fin s) k →+* MvPolynomial (Fin s) k ⊗[k] MvPolynomial (Fin t) k)) ?_
        rw [show G.toRingHom.comp (Algebra.TensorProduct.includeLeftRingHom) =
          (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] B).comp g.toRingHom from
            RingHom.ext fun p => by simp [G]]
        exact (hgi a).map Algebra.TensorProduct.includeLeftRingHom
      · refine RingHom.IsIntegralElem.of_comp
          (f := (Algebra.TensorProduct.includeRight :
            MvPolynomial (Fin t) k →ₐ[k] MvPolynomial (Fin s) k ⊗[k] MvPolynomial (Fin t) k
            ).toRingHom) ?_
        rw [show G.toRingHom.comp (Algebra.TensorProduct.includeRight :
            MvPolynomial (Fin t) k →ₐ[k] MvPolynomial (Fin s) k ⊗[k] MvPolynomial (Fin t) k
            ).toRingHom = (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom.comp
              h.toRingHom from RingHom.ext fun p => by simp [G]]
        exact (hhi b).map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
  rw [Algebra.FiniteType.ringKrullDim_eq_of_integral_inj k (G.comp e.toAlgHom)
    (hG.comp e.injective) ((RingHom.isIntegral_of_surjective _ e.surjective).trans _ _ hGi),
    Nat.cast_add]

/-- The product with an identity is cartesian over the first projections. -/
theorem isPullback_prod_map_id_right {C : Type*} [Category C] [HasBinaryProducts C] {A A' : C}
    (f : A' ⟶ A) (B : C) : IsPullback (prod.map f (𝟙 B)) prod.fst prod.fst f := by
  refine IsPullback.of_iso (isPullback_prod_map_id B f) (prod.braiding B A') (prod.braiding B A)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · ext <;> simp
  all_goals simp [prod.lift_fst]

/-- A product of two maps over a scheme has each property of both that is stable under base change
and composition. -/
theorem prop_prod_map_left (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {S : Scheme.{u}} {A A' B B' : Over S} (f : A' ⟶ A) (g : B' ⟶ B)
    (hf : P f.left) (hg : P g.left) : P (prod.map f g).left := by
  have h₁ : P (prod.map f (𝟙 B')).left :=
    P.of_isPullback ((isPullback_prod_map_id_right f B').map (Over.forget S)).flip hf
  have h₂ : P (prod.map (𝟙 A) g).left :=
    P.of_isPullback ((isPullback_prod_map_id A g).map (Over.forget S)).flip hg
  rw [show prod.map f g = prod.map f (𝟙 B') ≫ prod.map (𝟙 A) g by
    rw [prod.map_map, Category.comp_id, Category.id_comp], Over.comp_left]
  exact P.comp_mem _ _ h₁ h₂

variable (R S : Type u) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The product of two spectra is the spectrum of the tensor product. -/
def parameterProdIso : (parameterSpace (k := k) R ⨯ parameterSpace (k := k) S).left ≅
    Spec (CommRingCat.of (R ⊗[k] S)) :=
  Over.prodLeftIsoPullback _ _ ≪≫ pullbackSpecIso k R S

/-- The product of the spectra of two domains is irreducible. -/
theorem irreducibleSpace_parameterProd [IsAlgClosed k] [IsDomain R] [IsDomain S] :
    IrreducibleSpace ↥(parameterSpace (k := k) R ⨯ parameterSpace (k := k) S).left := by
  have := isDomain_tensorProduct (k := k) R S
  exact (parameterProdIso R S).hom.homeomorph.irreducibleSpace_iff.2
    (inferInstanceAs (IrreducibleSpace (PrimeSpectrum (R ⊗[k] S))))

variable {R S} [Algebra.FiniteType k R] [Algebra.FiniteType k S] [Nontrivial R] [Nontrivial S]
  [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} (f : parameterSpace (k := k) R ⟶ A)
  (g : parameterSpace (k := k) S ⟶ B)

/-- **Dimension of a subset with all pairs.** A closed subset of a product with all the pairs of
rational points of two immersed affine pieces has at least the sum of their dimensions. -/
theorem ringKrullDim_add_le_topologicalKrullDim [IsPreimmersion f.left] [IsPreimmersion g.left]
    {W : Set (A ⨯ B).left} (hW : IsClosed W)
    (h : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A ⨯ B,
      (z ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈ Set.range f.left →
      (z ≫ prod.snd).left (IsLocalRing.closedPoint k) ∈ Set.range g.left →
      z.left (IsLocalRing.closedPoint k) ∈ W) :
    ringKrullDim R + ringKrullDim S ≤ topologicalKrullDim ↥W := by
  let T := parameterSpace (k := k) R ⨯ parameterSpace (k := k) S
  let F := prod.map f g
  have : MorphismProperty.IsStableUnderComposition @IsPreimmersion.{u} :=
    ⟨fun f g _ _ => IsPreimmersion.comp f g⟩
  have : IsPreimmersion F.left := prop_prod_map_left @IsPreimmersion.{u} f g ‹_› ‹_›
  have : LocallyOfFiniteType (parameterSpace (k := k) R).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).2
      (RingHom.finiteType_algebraMap.2 ‹_›)
  have : LocallyOfFiniteType (parameterSpace (k := k) S).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})).2
      (RingHom.finiteType_algebraMap.2 ‹_›)
  have : LocallyOfFiniteType T.hom := by
    rw [show T.hom = (Over.prodLeftIsoPullback _ _).hom ≫ pullback.fst _ _ ≫
      (parameterSpace (k := k) R).hom by
        rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]]
    infer_instance
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  have hsub : closedPoints T.left ⊆ F.left ⁻¹' W := fun t ht => by
    obtain ⟨⟨φ, hφ⟩, he⟩ := (pointEquivClosedPoint T.hom).surjective ⟨t, ht⟩
    let z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T := Over.homMk φ hφ
    have hz : z.left (IsLocalRing.closedPoint k) = t := congrArg Subtype.val he
    have := h (z ≫ F)
      ⟨(z ≫ prod.fst).left (IsLocalRing.closedPoint k), by
        rw [Category.assoc, prod.map_fst, ← Category.assoc]; rfl⟩
      ⟨(z ≫ prod.snd).left (IsLocalRing.closedPoint k), by
        rw [Category.assoc, prod.map_snd, ← Category.assoc]; rfl⟩
    rw [← hz]
    exact this
  have hall : ∀ t, F.left t ∈ W := fun t =>
    (hW.preimage F.left.continuous).closure_subset_iff.2 hsub
      ((closure_closedPoints (X := T.left)).symm ▸ Set.mem_univ t)
  refine (ringKrullDim_tensorProduct (k := k) R S).symm.le.trans ?_
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine (IsHomeomorph.topologicalKrullDim_eq _
    (parameterProdIso R S).hom.homeomorph.isHomeomorph).ge.trans ?_
  exact (F.left.isEmbedding.isInducing.codRestrict hall).topologicalKrullDim_le

end LanglandsSatake

end
