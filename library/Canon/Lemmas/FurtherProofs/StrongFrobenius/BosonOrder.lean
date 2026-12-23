/-
The order of the twist of the bimodules over the algebra of a boson.
-/
import Canon.Lemmas.Bimod.BosonTwist

/-!
# The order of the twist of the bimodules over the algebra of a boson

Let `g` be an object of the centre of a monoidal category `C`, `ι` a morphism from the object
under `g` to an algebra `A`, and `M` a bimodule over `A` on which the left action of `ι` and the
right action after the half-braiding differ by a scalar `c`.  Then the two actions of the `n`-th
power of `ι` differ by `c ^ n` (`halfBraiding_comp_actRight_eq_pow_smul`).  If the `l`-th power of
`ι` is an isomorphism of the centre from the `l`-th tensor power of `g` to the unit object,
followed by the unit of `A`, the two actions agree, and `c ^ l = 1` (`pow_eq_one_of_halfBraiding`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace FurtherProofs.StrongFrobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] {A : Mon C}

/-- If the left action of a central element `ι` on a bimodule and its right action after the
half-braiding differ by a scalar, then those of the powers of `ι` differ by the powers of the
scalar. -/
theorem halfBraiding_comp_actRight_eq_pow_smul (g : Center C) (ι : g.1 ⟶ A.X) (M : BimodCatB A)
    (c : k) (hc : (g.2.β M.X).hom ≫ BimodCatB.zActRight ι M = c • BimodCatB.zActLeft ι M)
    (e : ∀ n, (BraidRep.tensorPow g n).1 ⟶ A.X) (he0 : e 0 = η[A.X])
    (hes : ∀ n, e (n + 1) = (ι ⊗ₘ e n) ≫ μ[A.X]) (n : ℕ) :
    ((BraidRep.tensorPow g n).2.β M.X).hom ≫ M.X ◁ e n ≫ M.actRight =
      c ^ n • (e n ▷ M.X ≫ M.actLeft) := by
  induction n with
  | zero =>
    rw [he0, pow_zero, one_smul]
    calc ((λ_ M.X).hom ≫ (ρ_ M.X).inv) ≫ M.X ◁ η[A.X] ≫ M.actRight
        = (λ_ M.X).hom := by
          rw [BimodCatB.actRight_one, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = η[A.X] ▷ M.X ≫ M.actLeft := (BimodCatB.one_actLeft M).symm
  | succ n ih =>
    rw [hes]
    let z : C := g.1
    let P : C := (BraidRep.tensorPow g n).1
    calc ((α_ z P M.X).hom ≫ z ◁ ((BraidRep.tensorPow g n).2.β M.X).hom ≫ (α_ z M.X P).inv ≫
          (g.2.β M.X).hom ▷ P ≫ (α_ M.X z P).hom) ≫ M.X ◁ ((ι ⊗ₘ e n) ≫ μ[A.X]) ≫ M.actRight
        = (α_ z P M.X).hom ≫ z ◁ ((BraidRep.tensorPow g n).2.β M.X).hom ≫ (α_ z M.X P).inv ≫
          ((g.2.β M.X).hom ≫ BimodCatB.zActRight ι M) ▷ P ≫ M.X ◁ e n ≫ M.actRight := by
          rw [Bimod.whiskerLeft_tensorHom_comp_mul_comp_actRight (show Bimod A A from M) ι (e n),
            BimodCatB.zActRight_eq]
          simp only [comp_whiskerRight, Category.assoc]
          rw [Iso.hom_inv_id_assoc]
      _ = c • ((α_ z P M.X).hom ≫ z ◁ (((BraidRep.tensorPow g n).2.β M.X).hom ≫ M.X ◁ e n ≫
            M.actRight) ≫ BimodCatB.zActLeft ι M) := by
          rw [hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
            Linear.comp_smul, Linear.comp_smul, ← whisker_exchange_assoc,
            BimodCatB.zActLeft_whiskerRight_actRight, associator_naturality_right_assoc,
            Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
            MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
      _ = c ^ (n + 1) • (((ι ⊗ₘ e n) ≫ μ[A.X]) ▷ M.X ≫ M.actLeft) := by
          rw [ih,
            Bimod.tensorHom_comp_mul_whiskerRight_comp_actLeft (show Bimod A A from M) ι (e n),
            MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
            pow_succ', BimodCatB.zActLeft_eq]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism of the centre to the unit object may be moved from the left of an object to its
right by the half-braiding. -/
theorem halfBraiding_comp_rightUnitor_hom {X : Center C} (ψ : X ⟶ 𝟙_ (Center C)) (φ : X.1 ⟶ 𝟙_ C)
    (hφ : φ = ψ.f) (U : C) :
    (X.2.β U).hom ≫ U ◁ φ ≫ (ρ_ U).hom = φ ▷ U ≫ (λ_ U).hom := by
  have h : φ ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (X.2.β U).hom ≫ U ◁ φ := by
    rw [hφ]
    exact ψ.comm U
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Let the two actions of a central element `ι` on a non-zero bimodule differ by a scalar `c`.
If the `l`-th power of `ι` is an isomorphism of the centre onto the unit object followed by the
unit of the algebra, then `c ^ l = 1`. -/
theorem pow_eq_one_of_halfBraiding (g : Center C) (ι : g.1 ⟶ A.X) (M : BimodCatB A)
    (hM : ¬ IsZero M.X) (c : k)
    (hc : (g.2.β M.X).hom ≫ BimodCatB.zActRight ι M = c • BimodCatB.zActLeft ι M)
    (e : ∀ n, (BraidRep.tensorPow g n).1 ⟶ A.X) (he0 : e 0 = η[A.X])
    (hes : ∀ n, e (n + 1) = (ι ⊗ₘ e n) ≫ μ[A.X]) (l : ℕ)
    (φ : (BraidRep.tensorPow g l).1 ⟶ 𝟙_ C) (hi : IsIso φ)
    (hφ : ((BraidRep.tensorPow g l).2.β M.X).hom ≫ M.X ◁ φ ≫ (ρ_ M.X).hom =
      φ ▷ M.X ≫ (λ_ M.X).hom) (hl : e l = φ ≫ η[A.X]) : c ^ l = 1 := by
  have h := halfBraiding_comp_actRight_eq_pow_smul g ι M c hc e he0 hes l
  rw [hl, MonoidalCategory.whiskerLeft_comp, Category.assoc, BimodCatB.actRight_one, hφ,
    comp_whiskerRight, Category.assoc, BimodCatB.one_actLeft] at h
  have hne : φ ▷ M.X ≫ (λ_ M.X).hom ≠ 0 := by
    intro h0
    have h1 : (λ_ M.X).inv ≫ inv φ ▷ M.X ≫ φ ▷ M.X ≫ (λ_ M.X).hom = 𝟙 M.X := by
      rw [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id]
    rw [h0, comp_zero, comp_zero] at h1
    exact hM ((IsZero.iff_id_eq_zero _).2 h1.symm)
  have h3 : (c ^ l - 1) • (φ ▷ M.X ≫ (λ_ M.X).hom) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hne)

open BraidRep TensorCat in
/-- The same for the powers `p n` of `ι` as morphisms from the tensor powers of the object under
`g`: if the `l`-th one is the trivialisation of the tensor power that comes from an isomorphism
`g^{⊗l} ≅ 𝟙` of the centre, followed by the unit of the algebra, then `c ^ l = 1`. -/
theorem pow_eq_one_of_tensorPow_iso (g : DrinfeldCenter C)
    (ι : (DrinfeldCenter.forget C).obj g ⟶ A.X) (M : BimodCatB A) (hM : ¬ IsZero M.X) (c : k)
    (hc : ((show Center C from g).2.β M.X).hom ≫ BimodCatB.zActRight ι M =
      c • BimodCatB.zActLeft ι M)
    (p : ∀ n, tensorPow ((DrinfeldCenter.forget C).obj g) n ⟶ A.X) (hp0 : p 0 = η[A.X])
    (hps : ∀ n, p (n + 1) = (ι ⊗ₘ p n) ≫ μ[A.X]) (l : ℕ)
    (ψ : tensorPow g l ≅ 𝟙_ (DrinfeldCenter C))
    (hl : p l = (tensorPowIso (DrinfeldCenter.forget C) g l ≪≫ (DrinfeldCenter.forget C).mapIso ψ ≪≫
      (Functor.Monoidal.εIso (DrinfeldCenter.forget C)).symm).hom ≫ η[A.X]) : c ^ l = 1 := by
  let F := DrinfeldCenter.forget C
  refine pow_eq_one_of_halfBraiding (show Center C from g) ι M hM c hc
    (fun n => (tensorPowIso F g n).inv ≫ p n) ?_ (fun n => ?_) l
    (F.map ψ.hom ≫ (Functor.Monoidal.εIso F).inv) ?_
    (halfBraiding_comp_rightUnitor_hom ψ.hom _ (Category.comp_id _) M.X) ?_
  · rw [hp0]
    exact Category.id_comp _
  · have h : (tensorPowIso F g (n + 1)).inv = F.obj g ◁ (tensorPowIso F g n).inv :=
      Category.id_comp _
    have key : ∀ {P Q Z W V : C} (f : P ⟶ Q) (a : Z ⟶ W) (b : Q ⟶ V),
        Z ◁ f ≫ (a ⊗ₘ b) = a ⊗ₘ (f ≫ b) := fun f a b => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h, hps]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ[A.X]) (key _ _ _))
  · exact (inferInstance : IsIso (F.map ψ.hom ≫ (Functor.Monoidal.εIso F).inv))
  · rw [hl]
    change (tensorPowIso F g l).inv ≫ ((tensorPowIso F g l).hom ≫
      (F.map ψ.hom ≫ (Functor.Monoidal.εIso F).inv)) ≫ η[A.X] =
        (F.map ψ.hom ≫ (Functor.Monoidal.εIso F).inv) ≫ η[A.X]
    rw [Category.assoc, Iso.inv_hom_id_assoc]

end FurtherProofs.StrongFrobenius
