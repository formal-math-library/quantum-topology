import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SuspensionProducts
import Canon.Lemmas.HigherFusion.Suspension.AnticommutingRoots
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
import Canon.Lemmas.TensorCat.SignAlgebra

/-!
# The square of the algebra on an invertible line of order two

Let `z` be an object of a symmetric category with `z ⊗ z ≅ 𝟙`. The algebra `𝟙 ⊕ z` is a separable
monad `parityMonad` of the delooping. When `z` braids with itself by `-1`, as the odd line of
super vector spaces does, the two generators in the product of the monad with itself anticommute,
so this product splits. When it braids with itself by `1` the product is commutative, so the
product of the two generators is a central point that is no multiple of the unit.

## Main results

* `HigherFusion.parityMonad`: the monad.
* `HigherFusion.exists_monadSplitting_tensorMonad_parityMonad`: for the braiding `-1` the square
  splits.
* `HigherFusion.exists_monadSplitting_tensorMonad_clifford`: the case of super vector spaces.
* `HigherFusion.exists_central_point_tensorMonad_parityMonad`: for the braiding `1` the square has
  a central point that is no multiple of the unit.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped MonObj

noncomputable section

namespace HigherFusion

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasFiniteBiproducts C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  {z : C} (φ : z ⊗ z ≅ 𝟙_ C)
  (hφ : φ.hom ▷ z ≫ (λ_ z).hom = (α_ z z z).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom)

include hφ

/-- The monad `𝟙 ⊕ z` of the delooping. -/
@[reducible]
def parityMonObj :
    @MonObj (MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C)
      (CategoryTheory.instCategoryEndMonoidal (MonoidalSingleObj.star C))
      (CategoryTheory.instMonoidalCategoryHom (MonoidalSingleObj.star C))
      (CyclicAlgebra.obj z 1) :=
  let ψ := CyclicAlgebra.squareMap z φ.hom
  let h := CyclicAlgebra.squareMap_central hφ
  @MonObj.mk (MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C)
    (CategoryTheory.instCategoryEndMonoidal (MonoidalSingleObj.star C))
    (CategoryTheory.instMonoidalCategoryHom (MonoidalSingleObj.star C))
    (CyclicAlgebra.obj z 1) (CyclicAlgebra.unit z 1) (CyclicAlgebra.mul z 1 ψ)
    (CyclicAlgebra.unit_whiskerRight_mul z 1 ψ) (CyclicAlgebra.whiskerLeft_unit_mul z 1 ψ)
    (CyclicAlgebra.mul_assoc z 1 ψ h)

/-- The separable monad `𝟙 ⊕ z` of the delooping, with `z ⊗ z ≅ 𝟙` as square. -/
def parityMonad (h2 : (2 : k) ≠ 0) : Bicategory.SeparableMonad (MonoidalSingleObj C) :=
  { obj := MonoidalSingleObj.star C
    p := CyclicAlgebra.obj z 1
    monObj := parityMonObj φ hφ
    separable := by
      let ψ := CyclicAlgebra.squareMap z φ.hom
      have : IsIso ψ := (whiskerLeftIso z (ρ_ z) ≪≫ φ).isIso_hom
      obtain ⟨s, hs, hl, hr⟩ := CyclicAlgebra.isSeparableAlgebra z 1 ψ k
        (CyclicAlgebra.squareMap_central hφ) (by exact_mod_cast h2)
      exact ⟨@Bicategory.SeparabilitySection.mk (MonoidalSingleObj C) _ (MonoidalSingleObj.star C)
        (CyclicAlgebra.obj z 1) (parityMonObj φ hφ) s hs hl.symm hr.symm⟩ }

omit hφ in
/-- The generator is the inclusion of the line. -/
theorem gen_eq_incl (ψ : BraidRep.tensorPow z 2 ⟶ 𝟙_ C) :
    (ρ_ z).hom ≫ CyclicAlgebra.gen z 1 ψ = CyclicAlgebra.incl z 1 1 :=
  (CyclicAlgebra.rightUnitor_hom_gen z 1 ψ).trans (CyclicAlgebra.pow_val z 1 ψ 1)

/-- The generator squares to the unit. -/
theorem gen_tensorHom_gen_mul :
    (CyclicAlgebra.gen z 1 (CyclicAlgebra.squareMap z φ.hom) ⊗ₘ
        CyclicAlgebra.gen z 1 (CyclicAlgebra.squareMap z φ.hom)) ≫
      CyclicAlgebra.mul z 1 (CyclicAlgebra.squareMap z φ.hom) =
    φ.hom ≫ CyclicAlgebra.unit z 1 := by
  have h := (CyclicAlgebra.pow_succ_eq_tensorHom_mul z 1 (CyclicAlgebra.squareMap z φ.hom)
    (CyclicAlgebra.squareMap_central hφ) 1).symm.trans
    (CyclicAlgebra.pow_last z 1 (CyclicAlgebra.squareMap z φ.hom))
  rw [← CyclicAlgebra.rightUnitor_hom_gen] at h
  rw [← cancel_epi (z ◁ (ρ_ z).hom)]
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rfl

variable [SymmetricCategory C]

set_option maxHeartbeats 800000 in
/-- **When the line braids with itself by `-1`, the square of `𝟙 ⊕ z` splits.** -/
theorem exists_monadSplitting_tensorMonad_parityMonad [IsIdempotentComplete C] (h2 : (2 : k) ≠ 0)
    (I : k) (hI : I * I = -1) (hβ : (β_ z z).hom = -𝟙 (z ⊗ z)) :
    let Q := tensorMonad (parityMonad φ hφ h2) (parityMonad φ hφ h2)
    ∃ (b : MonoidalSingleObj C) (l : Q.obj ⟶ b) (r : b ⟶ Q.obj)
      (S : Bicategory.MonadSplitting Q.p l r), IsSplitEpi S.adj.counit := by
  intro Q
  obtain ⟨e, he₁, he₂⟩ := exists_iso_tensorMonad (parityMonad φ hφ h2) (parityMonad φ hφ h2)
  let ψ := CyclicAlgebra.squareMap z φ.hom
  let _ := monadAlgebra Q
  let _ := CyclicAlgebra.monObj z 1 ψ (CyclicAlgebra.squareMap_central hφ)
  let A := CyclicAlgebra.obj z 1
  let e' : (Q.p : C) ≅ A ⊗ A := e
  have hone : η[(Q.p : C)] ≫ e'.hom = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := he₁
  have hmul : μ[(Q.p : C)] ≫ e'.hom = (e'.hom ⊗ₘ e'.hom) ≫ tensorδ A A A A ≫ (μ[A] ⊗ₘ μ[A]) := he₂
  have hδ : tensorδ A A A A = tensorμ A A A A := by
    simp [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding A A]
  have hη : η[(Q.p : C)] = ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])) ≫ e'.inv :=
    (Iso.eq_comp_inv _).2 hone
  have prod : ∀ {X₁ X₂ Y₁ Y₂ : C} (x₁ : X₁ ⟶ A) (x₂ : X₂ ⟶ A) (y₁ : Y₁ ⟶ A) (y₂ : Y₂ ⟶ A),
      pairProd ((x₁ ⊗ₘ x₂) ≫ e'.inv) ((y₁ ⊗ₘ y₂) ≫ e'.inv) =
        tensorμ X₁ X₂ Y₁ Y₂ ≫ (pairProd x₁ y₁ ⊗ₘ pairProd x₂ y₂) ≫ e'.inv := by
    intro X₁ X₂ Y₁ Y₂ x₁ x₂ y₁ y₂
    rw [← cancel_mono e'.hom]
    simp only [pairProd, Category.assoc, hmul, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Category.comp_id, hδ]
    rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom]
  let g : z ⟶ A := CyclicAlgebra.gen z 1 ψ
  have hgg : pairProd g g = φ.hom ≫ η[A] := gen_tensorHom_gen_mul φ hφ
  let a : z ⟶ (Q.p : C) := (ρ_ z).inv ≫ (g ⊗ₘ η[A]) ≫ e'.inv
  let b : z ⟶ (Q.p : C) := (λ_ z).inv ≫ (η[A] ⊗ₘ g) ≫ e'.inv
  have haa : pairProd a a = φ.hom ≫ η[(Q.p : C)] := by
    have hc : ((ρ_ z).inv ⊗ₘ (ρ_ z).inv) ≫ tensorμ z (𝟙_ C) z (𝟙_ C) ≫
        (φ.hom ⊗ₘ (λ_ (𝟙_ C)).hom) = φ.hom ≫ (λ_ (𝟙_ C)).inv := by
      simp only [tensorμ, braiding_tensorUnit_left]
      monoidal
    rw [← comp_pairProd, prod, hgg, pairProd_one_left, ← tensorHom_comp_tensorHom, hη]
    simp only [Category.assoc, reassoc_of% hc]
  have hab : pairProd a b = (g ⊗ₘ g) ≫ e'.inv := by
    have hc : ((ρ_ z).inv ⊗ₘ (λ_ z).inv) ≫ tensorμ z (𝟙_ C) (𝟙_ C) z ≫
        ((ρ_ z).hom ⊗ₘ (λ_ z).hom) = 𝟙 _ := by
      simp only [tensorμ, braiding_tensorUnit_left]
      monoidal
    rw [← comp_pairProd, prod, pairProd_one_left, pairProd_one_right, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, reassoc_of% hc]
  have hbb : pairProd b b = φ.hom ≫ η[(Q.p : C)] := by
    have hc : ((λ_ z).inv ⊗ₘ (λ_ z).inv) ≫ tensorμ (𝟙_ C) z (𝟙_ C) z ≫
        ((λ_ (𝟙_ C)).hom ⊗ₘ φ.hom) = φ.hom ≫ (λ_ (𝟙_ C)).inv := by
      simp only [tensorμ, braiding_tensorUnit_right]
      monoidal
    rw [← comp_pairProd, prod, hgg, pairProd_one_left, ← tensorHom_comp_tensorHom, hη]
    simp only [Category.assoc, reassoc_of% hc]
  have hba : pairProd b a = -pairProd a b := by
    have hc : ((λ_ z).inv ⊗ₘ (ρ_ z).inv) ≫ tensorμ (𝟙_ C) z z (𝟙_ C) ≫
        ((λ_ z).hom ⊗ₘ (ρ_ z).hom) = (β_ z z).hom := by
      simp only [tensorμ]
      monoidal
    rw [← comp_pairProd, prod, pairProd_one_left, pairProd_one_right, ← tensorHom_comp_tensorHom,
      hab]
    simp only [Category.assoc, reassoc_of% hc, hβ, Preadditive.neg_comp, Category.id_comp]
  have hincl : ∀ i : Fin 2, ∃ (X : C) (u : BraidRep.tensorPow z i ≅ X) (x : X ⟶ A),
      CyclicAlgebra.incl z 1 i = u.hom ≫ x ∧
        ((X = 𝟙_ C ∧ HEq x η[A]) ∨ (X = z ∧ HEq x g)) := by
    intro i
    fin_cases i
    · exact ⟨_, Iso.refl _, η[A], (Category.id_comp _).symm, Or.inl ⟨rfl, HEq.rfl⟩⟩
    · exact ⟨_, ρ_ z, g, (gen_eq_incl ψ).symm, Or.inr ⟨rfl, HEq.rfl⟩⟩
  have hspan : ∀ {Z : C} (f f' : (Q.p : C) ⟶ Z), η[(Q.p : C)] ≫ f = η[(Q.p : C)] ≫ f' →
      a ≫ f = a ≫ f' → b ≫ f = b ≫ f' → pairProd a b ≫ f = pairProd a b ≫ f' → f = f' := by
    intro Z f f' h₁ ha hb hab'
    rw [← cancel_epi e'.inv]
    simp only [hη, a, b, hab, Category.assoc, cancel_epi] at h₁ ha hb hab'
    refine CyclicAlgebra.hom_ext_whiskerRight z 1 fun i =>
      CyclicAlgebra.hom_ext_whiskerLeft z 1 fun j => ?_
    obtain ⟨X, u, x, hx, hX⟩ := hincl i
    obtain ⟨Y, u', y, hy, hY⟩ := hincl j
    rw [← MonoidalCategory.tensorHom_def'_assoc, ← MonoidalCategory.tensorHom_def'_assoc, hx, hy,
      ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
    congr 1
    rcases hX with ⟨rfl, hX⟩ | ⟨rfl, hX⟩ <;> rcases hY with ⟨rfl, hY⟩ | ⟨rfl, hY⟩ <;>
      cases hX <;> cases hY <;> assumption
  let p₀ : A ⟶ 𝟙_ C := CyclicAlgebra.proj z 1 0
  let p₁ : A ⟶ z := CyclicAlgebra.proj z 1 1 ≫ (ρ_ z).hom
  have h00 : η[A] ≫ p₀ = 𝟙 _ := CyclicAlgebra.incl_proj_self z 1 0
  have h01 : η[A] ≫ p₁ = 0 := by
    change CyclicAlgebra.incl z 1 0 ≫ CyclicAlgebra.proj z 1 1 ≫ _ = 0
    exact (CyclicAlgebra.incl_proj_ne_assoc z 1 (i := 0) (j := 1) (by decide) _).trans zero_comp
  have h10 : g ≫ p₀ = 0 := by
    rw [← cancel_epi (ρ_ z).hom, reassoc_of% gen_eq_incl ψ, comp_zero]
    exact CyclicAlgebra.incl_proj_ne z 1 (by decide)
  have h11 : g ≫ p₁ = 𝟙 z := by
    rw [← cancel_epi (ρ_ z).hom, reassoc_of% gen_eq_incl ψ, Category.comp_id]
    exact CyclicAlgebra.incl_proj_self_assoc z 1 1 _
  let c : (Q.p : C) ⟶ 𝟙_ C :=
    e'.hom ≫ ((p₀ ⊗ₘ p₀) ≫ (λ_ (𝟙_ C)).hom + (-I) • ((p₁ ⊗ₘ p₁) ≫ φ.hom))
  obtain ⟨pt, hp, hcorner, hpc, d, hd⟩ := exists_point_of_anticommuting I hI h2 φ hφ a b
    haa hbb hba hspan c
    (by simp [hη, c, h00, h01])
    (by simp [a, c, h00, h01, h10, h11])
    (by simp [b, c, h00, h01, h10, h11])
    (by simp [hab, c, h10, h11])
  exact exists_monadSplitting_of_point Q pt c hp hcorner hpc d hd

omit hφ in
/-- The points of a commutative algebra are central. -/
theorem point_comm {A : C} [MonObj A] [IsCommMonObj A] (x : 𝟙_ C ⟶ A) :
    (λ_ A).inv ≫ x ▷ A ≫ μ[A] = (ρ_ A).inv ≫ A ◁ x ≫ μ[A] := by
  rw [← IsCommMonObj.mul_comm A, BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left]
  simp

/-- **When the line braids with itself by `1`, the square of `𝟙 ⊕ z` has a central point that is
no multiple of the unit.** -/
theorem exists_central_point_tensorMonad_parityMonad (h2 : (2 : k) ≠ 0)
    (hβ : (β_ z z).hom = 𝟙 (z ⊗ z)) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    let Q := tensorMonad (parityMonad φ hφ h2) (parityMonad φ hφ h2)
    ∃ x : 𝟙 Q.obj ⟶ Q.p,
      (Bicategory.leftUnitor Q.p).inv ≫ Bicategory.whiskerRight x Q.p ≫ Bicategory.monadMul Q.p =
          (Bicategory.rightUnitor Q.p).inv ≫ Bicategory.whiskerLeft Q.p x ≫
            Bicategory.monadMul Q.p ∧
        ∀ c : k, (x : 𝟙_ C ⟶ (Q.p : C)) ≠
          c • (Bicategory.monadUnit Q.p : 𝟙_ C ⟶ (Q.p : C)) := by
  intro Q
  obtain ⟨e, he₁, he₂⟩ := exists_iso_tensorMonad (parityMonad φ hφ h2) (parityMonad φ hφ h2)
  let ψ := CyclicAlgebra.squareMap z φ.hom
  let _ := monadAlgebra Q
  let _ := CyclicAlgebra.monObj z 1 ψ (CyclicAlgebra.squareMap_central hφ)
  let A := CyclicAlgebra.obj z 1
  have : IsCommMonObj A :=
    CyclicAlgebra.isCommMonObj z 1 ψ hβ (CyclicAlgebra.squareMap_central hφ)
  let e' : (Q.p : C) ≅ A ⊗ A := e
  have hone : η[(Q.p : C)] ≫ e'.hom = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) := he₁
  have hmul : μ[(Q.p : C)] ≫ e'.hom = (e'.hom ⊗ₘ e'.hom) ≫ tensorδ A A A A ≫ (μ[A] ⊗ₘ μ[A]) := he₂
  have hδ : tensorδ A A A A = tensorμ A A A A := by
    simp [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding A A]
  have : IsCommMonObj (Q.p : C) := ⟨by
    rw [← cancel_mono e'.hom, Category.assoc, hmul, ← BraidedCategory.braiding_naturality_assoc,
      hδ, ← MonObj.tensorObj.mul_def, IsCommMonObj.mul_comm]⟩
  let g : z ⟶ A := CyclicAlgebra.gen z 1 ψ
  let x : 𝟙_ C ⟶ (Q.p : C) := φ.inv ≫ (g ⊗ₘ g) ≫ e'.inv
  refine ⟨x, point_comm x, fun c h => ?_⟩
  let p₁ : A ⟶ z := CyclicAlgebra.proj z 1 1 ≫ (ρ_ z).hom
  have h01 : η[A] ≫ p₁ = 0 := by
    change CyclicAlgebra.incl z 1 0 ≫ CyclicAlgebra.proj z 1 1 ≫ _ = 0
    exact (CyclicAlgebra.incl_proj_ne_assoc z 1 (i := 0) (j := 1) (by decide) _).trans zero_comp
  have h11 : g ≫ p₁ = 𝟙 z := by
    rw [← cancel_epi (ρ_ z).hom, reassoc_of% gen_eq_incl ψ, Category.comp_id]
    exact CyclicAlgebra.incl_proj_self_assoc z 1 1 _
  have h' : x ≫ e'.hom ≫ (p₁ ⊗ₘ p₁) ≫ φ.hom =
      (c • η[(Q.p : C)]) ≫ e'.hom ≫ (p₁ ⊗ₘ p₁) ≫ φ.hom := congrArg (· ≫ _) h
  simp [x, h11, Linear.smul_comp, reassoc_of% hone, tensorHom_comp_tensorHom_assoc, h01] at h'
  exact hne h'

end General

/-- **In super vector spaces the square of the Clifford algebra splits.** -/
theorem exists_monadSplitting_tensorMonad_clifford :
    let P := parityMonad (k := ℂ) SignAlgebra.oddSquareIso SignAlgebra.oddSquareIso_central
      two_ne_zero
    let Q := tensorMonad P P
    ∃ (b : MonoidalSingleObj SVec.1) (l : Q.obj ⟶ b) (r : b ⟶ Q.obj)
      (S : Bicategory.MonadSplitting Q.p l r), IsSplitEpi S.adj.counit :=
  exists_monadSplitting_tensorMonad_parityMonad (k := ℂ) SignAlgebra.oddSquareIso
    SignAlgebra.oddSquareIso_central two_ne_zero Complex.I Complex.I_mul_I
    SVec.braiding_fermion_fermion

end HigherFusion
