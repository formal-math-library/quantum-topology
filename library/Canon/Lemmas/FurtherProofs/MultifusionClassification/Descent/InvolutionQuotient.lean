import Canon.Lemmas.Bicategory.EilenbergMoore
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable

/-!
# Quotients by involutions in a bicategory

Let `θ` be a 1-endomorphism of an object `a` with a coherent isomorphism `θ ≫ θ ≅ 𝟙 a`, and let `2`
be invertible. Then `𝟙 a ⊕ θ` is a separable monad, and its splitting is the quotient of `a` by `θ`.

## Main definitions and results

* `IsInvolutionQuotient μ β`: an object over `a` whose 1-morphisms to it are those to `a` on which
  `θ` acts;
* `exists_isInvolutionQuotient`: quotients exist if separable monads split.
-/

universe w w' v u

open CategoryTheory Bicategory Limits TensorCat

namespace FurtherProofs.MultifusionClassification

variable {B : Type u} [Bicategory.{w', v} B] {a b : B} {θ : a ⟶ a}

/-- The 2-morphisms between 1-morphisms to `b` are those between their composites with `r` that
commute with the action of an involution. -/
structure IsInvolutionQuotient (μ : θ ≫ θ ≅ 𝟙 a) {r : b ⟶ a} (β : r ≫ θ ⟶ r) : Prop where
  /-- The action is an involution. -/
  act_act : β ▷ θ ≫ β = (α_ r θ θ).hom ≫ r ◁ μ.hom ≫ (ρ_ r).hom
  /-- The 2-morphisms are determined by their composites. -/
  injective {c : B} {f g : c ⟶ b} {η η' : f ⟶ g} (h : η ▷ r = η' ▷ r) : η = η'
  /-- The 2-morphisms that commute with the action are composites. -/
  exists_whiskerRight {c : B} {f g : c ⟶ b} (ψ : f ≫ r ⟶ g ≫ r)
    (h : ((α_ f r θ).hom ≫ f ◁ β) ≫ ψ = ψ ▷ θ ≫ (α_ g r θ).hom ≫ g ◁ β) : ∃ η : f ⟶ g, η ▷ r = ψ

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  (μ : θ ≫ θ ≅ 𝟙 a) (hμ : μ.hom ▷ θ ≫ (λ_ θ).hom = (α_ θ θ θ).hom ≫ θ ◁ μ.hom ≫ (ρ_ θ).hom)

include hμ

/-- The separable monad `𝟙 a ⊕ θ`. -/
theorem exists_involutionMonad (h2 : (2 : k) ≠ 0) [HasFiniteBiproducts (a ⟶ a)]
    [MonoidalPreadditive (a ⟶ a)] [MonoidalLinear k (a ⟶ a)] :
    ∃ (T : a ⟶ a) (_ : MonObj T) (g : θ ⟶ T) (p : T ⟶ 𝟙 a) (q : T ⟶ θ), IsSeparableMonad T ∧
      g ▷ θ ≫ T ◁ g ≫ monadMul T = μ.hom ≫ monadUnit T ∧ monadUnit T ≫ p = 𝟙 _ ∧
        p ≫ monadUnit T + q ≫ g = 𝟙 T := by
  let φ : BraidRep.tensorPow θ 2 ⟶ MonoidalCategory.tensorUnit (a ⟶ a) :=
    θ ◁ (ρ_ θ).hom ≫ μ.hom
  have hφ : MonoidalCategory.whiskerRight φ θ ≫ (MonoidalCategory.leftUnitor θ).hom =
      (FrobeniusSchur.tensorPowShift θ 2).hom ≫ MonoidalCategory.whiskerLeft θ φ ≫
        (MonoidalCategory.rightUnitor θ).hom := by
    change (θ ◁ (ρ_ θ).hom ≫ μ.hom) ▷ θ ≫ (λ_ θ).hom =
      ((α_ θ (θ ≫ 𝟙 a) θ).hom ≫ θ ◁ ((α_ θ (𝟙 a) θ).hom ≫ θ ◁ ((λ_ θ).hom ≫ (ρ_ θ).inv))) ≫
        θ ◁ (θ ◁ (ρ_ θ).hom ≫ μ.hom) ≫ (ρ_ θ).hom
    rw [comp_whiskerRight, Category.assoc, hμ]
    bicategory
  have : IsIso φ := inferInstanceAs (IsIso (θ ◁ (ρ_ θ).hom ≫ μ.hom))
  obtain ⟨s, hs, hl, hr⟩ := CyclicAlgebra.isSeparableAlgebra θ 1 φ k hφ (by exact_mod_cast h2)
  let T : a ⟶ a := CyclicAlgebra.obj θ 1
  let _ : MonObj T := CyclicAlgebra.monObj θ 1 φ hφ
  let g : θ ⟶ T := CyclicAlgebra.gen θ 1 φ
  have e₁ : (ρ_ θ).hom ≫ g = CyclicAlgebra.pow θ 1 φ 1 := CyclicAlgebra.rightUnitor_hom_gen θ 1 φ
  have e₂ := (CyclicAlgebra.pow_succ_eq_tensorHom_mul θ 1 φ hφ 1).symm.trans
    (CyclicAlgebra.pow_last θ 1 φ)
  change (g ▷ (θ ≫ 𝟙 a) ≫ T ◁ CyclicAlgebra.pow θ 1 φ 1) ≫ monadMul T =
    (θ ◁ (ρ_ θ).hom ≫ μ.hom) ≫ monadUnit T at e₂
  rw [← e₁, whiskerLeft_comp, ← whisker_exchange_assoc, Category.assoc, Category.assoc,
    Category.assoc, cancel_epi] at e₂
  let p : T ⟶ 𝟙 a := CyclicAlgebra.proj θ 1 0
  let q : T ⟶ θ ≫ 𝟙 a := CyclicAlgebra.proj θ 1 1
  refine ⟨T, inferInstance, g, p, q ≫ (ρ_ θ).hom, ⟨s, hl.symm, hr.symm, hs⟩, e₂,
    CyclicAlgebra.incl_proj_self θ 1 0, ?_⟩
  rw [Category.assoc, e₁]
  exact (congrArg (fun t => p ≫ monadUnit T + q ≫ t) (CyclicAlgebra.pow_val θ 1 φ 1)).trans
    ((Fin.sum_univ_two _).symm.trans (CyclicAlgebra.sum_proj_incl θ 1))

/-- **Quotients by involutions exist** if separable monads split. -/
theorem exists_isInvolutionQuotient (h2 : (2 : k) ≠ 0) (hB : SeparableMonadsSplit B)
    [HasFiniteBiproducts (a ⟶ a)] [MonoidalPreadditive (a ⟶ a)] [MonoidalLinear k (a ⟶ a)]
    (ha : ∀ {c : B} (f : c ⟶ a) {g h : a ⟶ a} (η η' : g ⟶ h), f ◁ (η + η') = f ◁ η + f ◁ η') :
    ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (β : r ≫ θ ⟶ r),
      IsInvolutionQuotient μ β ∧ Nonempty (Retract (𝟙 a) (l ≫ r)) := by
  obtain ⟨T, _, g, p, q, hT, hg, hp, hpq⟩ := exists_involutionMonad μ hμ h2
  obtain ⟨b, l, r, S, ⟨⟨s, hs⟩⟩⟩ := hB a T hT
  let R := SplitAlgebra.rightModule S
  have hR : r ◁ monadUnit T ≫ R.actCod = (ρ_ r).hom :=
    ((Iso.inv_comp_eq _).1 R.actCod_one).trans (Category.comp_id _)
  have hR' : r ◁ monadMul T ≫ R.actCod = (α_ r T T).inv ≫ R.actCod ▷ T ≫ R.actCod := R.actCod_assoc
  refine ⟨b, l, r, r ◁ g ≫ R.actCod, ⟨?_, fun h => eq_of_whiskerRight_eq_of_counit hs h, ?_⟩,
    ⟨⟨S.adj.unit, S.ψ.hom ≫ p, by rw [← Category.assoc, S.unit_ψ, hp]⟩⟩⟩
  · calc _ = (r ◁ g) ▷ θ ≫ (r ≫ T) ◁ g ≫ R.actCod ▷ T ≫ R.actCod := by
          rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
      _ = (α_ r θ θ).hom ≫ r ◁ (g ▷ θ ≫ T ◁ g) ≫ (α_ r T T).inv ≫ R.actCod ▷ T ≫ R.actCod := by
          bicategory
      _ = (α_ r θ θ).hom ≫ r ◁ (g ▷ θ ≫ T ◁ g ≫ monadMul T) ≫ R.actCod := by
          simp only [whiskerLeft_comp, Category.assoc, hR']
      _ = _ := by rw [hg, whiskerLeft_comp, Category.assoc, hR]
  · intro c f f' ψ h
    have := S.full_compFunctor hs (c := c)
    have h₀ (f : c ⟶ b) : (f ≫ r) ◁ monadUnit T ≫ (α_ f r T).hom ≫ f ◁ R.actCod =
        (ρ_ (f ≫ r)).hom :=
      ((Iso.inv_comp_eq _).1 (R.comp_actCod_one f)).trans (Category.comp_id _)
    have h₁ (f : c ⟶ b) : (f ≫ r) ◁ g ≫ (α_ f r T).hom ≫ f ◁ R.actCod =
        (α_ f r θ).hom ≫ f ◁ (r ◁ g ≫ R.actCod) := by
      bicategory
    have hψ : ((α_ f r T).hom ≫ f ◁ R.actCod) ≫ ψ = ψ ▷ T ≫ (α_ f' r T).hom ≫ f' ◁ R.actCod := by
      have e {η η' : (f ≫ r) ≫ T ⟶ f' ≫ r}
          (h : (f ≫ r) ◁ monadUnit T ≫ η = (f ≫ r) ◁ monadUnit T ≫ η')
          (h' : (f ≫ r) ◁ g ≫ η = (f ≫ r) ◁ g ≫ η') : η = η' := by
        rw [← Category.id_comp η, ← Category.id_comp η', ← whiskerLeft_id, ← hpq, ha,
          Preadditive.add_comp, Preadditive.add_comp]
        simp only [whiskerLeft_comp, Category.assoc, h, h']
      refine e ?_ ?_
      · rw [whisker_exchange_assoc, h₀, ← Category.assoc, h₀, rightUnitor_naturality]
      · rw [whisker_exchange_assoc, h₁, ← Category.assoc, h₁, h]
    obtain ⟨η, hη⟩ := (R.compFunctor c).map_surjective (X := f) (Y := f') ⟨ψ, hψ⟩
    exact ⟨η, congrArg MonadLMod.Hom.hom hη⟩

end FurtherProofs.MultifusionClassification
