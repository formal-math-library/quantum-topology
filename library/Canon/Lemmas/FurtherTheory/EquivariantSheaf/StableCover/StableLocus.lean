import Canon.Lemmas.AlgebraicGeometry.SpecAction
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Diagram

/-!
# Stable opens and the weights of functions

Let the multiplicative group act on a scheme over the complex numbers, and let `U` be a stable
affine open.  The locus where a function on `U` of one weight does not vanish is stable, and the
functions that vanish off a stable open form a homogeneous ideal.

## Main results

* `FurtherTheory.EquivariantSheaf.isStableOpen_basicOpen`
* `FurtherTheory.EquivariantSheaf.basicOpen_coeff_le`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SmoothLifting
open LaurentPolynomial LaurentCoaction TensorProduct
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- The range of a product of an identity with a morphism. -/
theorem mem_range_whiskerLeft {S : Scheme.{0}} {G U X : Over S} (j : U ⟶ X) {z : (G ⊗ X).left}
    (hz : (snd G X).left z ∈ Set.range j.left) : z ∈ Set.range (G ◁ j).left := by
  have h := Scheme.Pullback.range_map G.hom U.hom G.hom X.hom (𝟙 G.left) j.left (𝟙 S)
    (by simp) (by simp)
  rw [← id_tensorHom, Over.tensorHom_left]
  exact h ▸ ⟨⟨_, rfl⟩, hz⟩

variable {X : Over (Spec (.of ℂ))} {U V : X.left.Opens} {B : Type} [CommRing B] [Algebra ℂ B]

/-- The locus where a function does not vanish, on points with values in an algebra. -/
theorem mem_basicOpen_iff (hU : IsAffineOpen U) (y : Functions X.hom U →ₐ[ℂ] B)
    (v : PrimeSpectrum B) (f : Functions X.hom U) :
    (specOver y ≫ affineOver hU).left v ∈ X.left.basicOpen (U := U) f ↔ y f ∉ v.asIdeal := by
  have h : (affineOver hU).left ⁻¹ᵁ X.left.basicOpen (U := U) f = PrimeSpectrum.basicOpen f :=
    hU.fromSpec_preimage_basicOpen f
  change (specOver y).left v ∈ (affineOver hU).left ⁻¹ᵁ X.left.basicOpen (U := U) f ↔ _
  rw [h]
  rfl

/-- The value of functions at a point of an affine scheme. -/
def residueHom {A : Type} [CommRing A] [Algebra ℂ A] (p : PrimeSpectrum A) :
    A →ₐ[ℂ] p.asIdeal.ResidueField :=
  IsScalarTower.toAlgHom ℂ A _

/-- It is zero on the functions in the prime ideal of the point. -/
theorem residueHom_eq_zero_iff {A : Type} [CommRing A] [Algebra ℂ A] (p : PrimeSpectrum A) (r : A) :
    residueHom p r = 0 ↔ r ∈ p.asIdeal :=
  Ideal.algebraMap_residueField_eq_zero

/-- The generic point of the multiplicative group over the residue field of a point. -/
theorem comap_constantHom_residueHom {A : Type} [CommRing A] [Algebra ℂ A] (p : PrimeSpectrum A) :
    PrimeSpectrum.comap ((constantHom _).comp (residueHom p)).toRingHom ⟨⊥, Ideal.isPrime_bot⟩ =
      p :=
  PrimeSpectrum.ext (Ideal.ext fun r => by
    refine Iff.trans ?_ (residueHom_eq_zero_iff p r)
    exact map_eq_zero_iff (C : p.asIdeal.ResidueField →+* _) (RingHom.injective _))

variable [ModObj multiplicativeGroup X]

/-- A stable open contains a point with values in a scheme where it contains a translate. -/
theorem preimage_smul_le (hV : IsStableOpen multiplicativeGroup V) {S : Over (Spec (.of ℂ))}
    (g : S ⟶ multiplicativeGroup) (x : S ⟶ X) :
    (g • x).left ⁻¹ᵁ V ≤ x.left ⁻¹ᵁ V := by
  have h (g : S ⟶ multiplicativeGroup) (x : S ⟶ X) : x.left ⁻¹ᵁ V ≤ (g • x).left ⁻¹ᵁ V := by
    intro s hs
    have h₁ : (lift g x).left s ∈ (snd multiplicativeGroup X).left ⁻¹ᵁ V := by
      change (lift g x ≫ snd _ _).left s ∈ V
      rw [lift_snd]
      exact hs
    exact hV h₁
  have h₁ := h g⁻¹ (g • x)
  rwa [inv_smul_smul] at h₁

variable (hU : IsAffineOpen U) (hs : IsStableOpen multiplicativeGroup U)

/-- **The functions that vanish off a stable open form a homogeneous ideal.** -/
theorem basicOpen_coeff_le (hV : IsStableOpen multiplicativeGroup V) {f : Functions X.hom U}
    (hf : X.left.basicOpen (U := U) f ≤ V) (d : ℤ) :
    X.left.basicOpen (U := U) ((affineCoaction (stableAction hU hs) f).coeff d) ≤ V := by
  intro y hy
  by_contra hyV
  let ρ := affineCoaction (stableAction hU hs)
  let j := affineOver hU
  obtain ⟨p, rfl⟩ : ∃ p : PrimeSpectrum (Functions X.hom U), j.left p = y :=
    hU.range_fromSpec.ge (X.left.basicOpen_le _ hy)
  let x := residueHom p
  let x' := (constantHom p.asIdeal.ResidueField).comp x
  let t := unitT p.asIdeal.ResidueField
  let y' := (laurentValue x' t).comp ρ
  have h₁ : specOver y' ≫ j = specOver (unitPoint t⁻¹) • (specOver x' ≫ j) := by
    rw [← lift_comp_eq_smul _ (stableAction_affineOver hU hs), lift_unitPoint_comp, inv_inv]
  have h₂ := comap_constantHom_residueHom p
  have h₃ : y' f = 0 := by
    by_contra h₄
    have h₅ := hf ((mem_basicOpen_iff hU y' ⟨⊥, Ideal.isPrime_bot⟩ f).2 h₄)
    have h₆ := preimage_smul_le hV _ (specOver x' ≫ j) (h₁ ▸ h₅)
    exact hyV (h₂ ▸ h₆)
  have h₄ : x ((ρ f).coeff d) = 0 :=
    (coeff_eval₂_C_comp x.toRingHom (ρ f) d).symm.trans (congrArg (fun q => q.coeff d) h₃)
  have h₅ : p ∈ PrimeSpectrum.basicOpen ((ρ f).coeff d) :=
    (hU.fromSpec_preimage_basicOpen ((ρ f).coeff d)).le hy
  exact h₅ ((residueHom_eq_zero_iff _ _).1 h₄)

/-- **The locus where a function of one weight does not vanish is stable.** -/
theorem isStableOpen_basicOpen {d : ℤ} {f : Functions X.hom U}
    (hf : f ∈ piece (affineCoaction (stableAction hU hs)) d) :
    IsStableOpen multiplicativeGroup (X.left.basicOpen (U := U) f) := by
  intro z hz
  let A := Functions X.hom U
  let j := affineOver hU
  let l := lift (specOver (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A))
    (specOver (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A))
  obtain ⟨v, hv⟩ : ∃ v, (l ≫ multiplicativeGroup ◁ j).left v = z := by
    obtain ⟨w, rfl⟩ := mem_range_whiskerLeft j (hU.range_fromSpec.ge (X.left.basicOpen_le _ hz))
    let e : multiplicativeGroup ⊗ (Spec (.of A)).asOver (Spec (.of ℂ)) ≅
        (Spec (.of (ℂ[T;T⁻¹] ⊗[ℂ] A))).asOver (Spec (.of ℂ)) := SpecAction.productIso ℂ ℂ[T;T⁻¹] A
    have he : e.hom ≫ l = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (lift_fst _ _)).trans
        (SpecAction.productIso_hom_fst.trans (Category.id_comp _).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (lift_snd _ _)).trans
        (SpecAction.productIso_hom_snd.trans (Category.id_comp _).symm)))
    refine ⟨e.hom.left w, ?_⟩
    change (e.hom ≫ l ≫ multiplicativeGroup ◁ j).left w = _
    rw [← Category.assoc, he, Category.id_comp]
  subst hv
  have h₁ : (l ≫ multiplicativeGroup ◁ j) ≫ snd _ _ =
      specOver (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A) ≫ j := by
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]
  have h₂ : (l ≫ multiplicativeGroup ◁ j) ≫ γ[multiplicativeGroup, X] =
      specOver ((laurentTensor A).comp (affineCoaction (stableAction hU hs))) ≫ j := by
    rw [Category.assoc, ← stableAction_affineOver hU hs, ← Category.assoc,
      lift_includeLeft_includeRight_comp]
  have h₃ : (specOver (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A) ≫ j).left v ∈
      X.left.basicOpen (U := U) f := h₁ ▸ hz
  change ((l ≫ multiplicativeGroup ◁ j) ≫ γ[multiplicativeGroup, X]).left v ∈
    X.left.basicOpen (U := U) f
  rw [h₂]
  refine (mem_basicOpen_iff hU _ v f).2 fun h => (mem_basicOpen_iff hU _ v f).1 h₃ ?_
  have h₄ : laurentTensor A (affineCoaction (stableAction hU hs) f) = T (-d) ⊗ₜ f := by
    rw [(mem_piece _).1 hf, laurentTensor_C_mul_T]
  have h₅ : (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A) f =
      (T d ⊗ₜ 1) * (T (-d) ⊗ₜ f) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← T_add, add_neg_cancel, T_zero, one_mul]
    rfl
  rw [h₅, ← h₄]
  exact v.asIdeal.mul_mem_left _ h

end FurtherTheory.EquivariantSheaf
