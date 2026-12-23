/-
A criterion for linear 2-categories to be finite semisimple.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Linear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Sums
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple

/-!
# Recognition of finite semisimple 2-categories

Let every object of a linear 2-category be a retract of one object `a`, let the category of
1-endomorphisms of `a` be finite semisimple with adjoints, and let idempotent 2-morphisms and the
separable monads on `a` split.  Then the 2-category is that of the finite semisimple module
categories of the multifusion category of 1-endomorphisms, so it is finite semisimple.

## Main results

* `FurtherProofs.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_retracts`: the
  criterion.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {a b : B}

/-- The 1-morphisms between retracts of two objects form a finite semisimple category if those
between the objects do and idempotents split. -/
theorem isFiniteSemisimple_hom_of_retracts {a a' b b' : B}
    (h : Linear.IsFiniteSemisimple k (a ⟶ a')) [IsIdempotentComplete (b ⟶ b')] {l : b ⟶ a}
    {r : a ⟶ b} (t : Retract (𝟙 b) (l ≫ r)) {l' : b' ⟶ a'} {r' : a' ⟶ b'}
    (t' : Retract (𝟙 b') (l' ≫ r')) : Linear.IsFiniteSemisimple k (b ⟶ b') := by
  have hpost {c d e : B} (f : d ⟶ e) : (postcomp c f).Additive ∧ (postcomp c f).Linear k :=
    ⟨⟨fun {_ _ _ _} => LocallyLinear.add_whiskerRight k _ _ f⟩,
      ⟨fun _ _ => LocallyLinear.smul_whiskerRight _ _ f⟩⟩
  have hpre {c d e : B} (f : d ⟶ e) : (precomp c f).Additive ∧ (precomp c f).Linear k :=
    ⟨⟨fun {_ _ _ _} => LocallyLinear.whiskerLeft_add (k := k) f _ _⟩,
      ⟨fun _ _ => LocallyLinear.whiskerLeft_smul f _ _⟩⟩
  let F := precomp b' r ⋙ postcomp a l'
  let G := precomp a' l ⋙ postcomp b r'
  obtain ⟨_, _⟩ := hpost (c := a) l'
  obtain ⟨_, _⟩ := hpost (c := b) r'
  obtain ⟨_, _⟩ := hpre (c := b') r
  obtain ⟨_, _⟩ := hpre (c := a') l
  have : F.Additive := inferInstance
  have : F.Linear k := inferInstance
  have : G.Additive := inferInstance
  let i : 𝟭 (b ⟶ b') ⟶ F ⋙ G :=
    { app := fun g => 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')
      naturality := fun g g' θ => by
        calc θ ≫ (𝟙 g' ⊗≫ t.i ▷ g' ⊗≫ l ◁ r ◁ g' ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r'))
            = 𝟙 g ⊗≫ (𝟙 b ◁ θ ≫ t.i ▷ g') ⊗≫ l ◁ r ◁ g' ◁ t'.i ⊗≫
                𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') := by bicategory
          _ = 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ (θ ▷ 𝟙 b' ≫ g' ◁ t'.i) ⊗≫
                𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') := by rw [whisker_exchange]; bicategory
          _ = (𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')) ≫
                (l ◁ ((r ◁ θ) ▷ l')) ▷ r' := by rw [← whisker_exchange]; bicategory }
  let p : F ⋙ G ⟶ 𝟭 (b ⟶ b') :=
    { app := fun g => 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫ t.r ▷ g ⊗≫ 𝟙 g
      naturality := fun g g' θ => by
        calc (l ◁ ((r ◁ θ) ▷ l')) ▷ r' ≫
              (𝟙 ((l ≫ (r ≫ g') ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g' ◁ t'.r ⊗≫ t.r ▷ g' ⊗≫ 𝟙 g')
            = 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ (θ ▷ (l' ≫ r') ≫ g' ◁ t'.r) ⊗≫
                t.r ▷ g' ⊗≫ 𝟙 g' := by bicategory
          _ = 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫
                ((l ≫ r) ◁ θ ≫ t.r ▷ g') ⊗≫ 𝟙 g' := by rw [← whisker_exchange]; bicategory
          _ = _ := by rw [whisker_exchange]; bicategory }
  have hip (g : b ⟶ b') : i.app g ≫ p.app g = 𝟙 g := by
    calc (𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ t'.i ⊗≫ 𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r')) ≫
          (𝟙 ((l ≫ (r ≫ g) ≫ l') ≫ r') ⊗≫ l ◁ r ◁ g ◁ t'.r ⊗≫ t.r ▷ g ⊗≫ 𝟙 g)
        = 𝟙 g ⊗≫ t.i ▷ g ⊗≫ l ◁ r ◁ g ◁ (t'.i ≫ t'.r) ⊗≫ t.r ▷ g ⊗≫ 𝟙 g := by bicategory
      _ = 𝟙 g ⊗≫ (t.i ≫ t.r) ▷ g ⊗≫ 𝟙 g := by rw [t'.retract]; bicategory
      _ = 𝟙 g := by rw [t.retract]; bicategory
  have := h.1
  have : HasFiniteBiproducts (b ⟶ b') := hasFiniteBiproducts_of_orthogonal fun n f => by
    let g j := F.obj (f j)
    refine ⟨G.obj (⨁ g), fun j => i.app (f j) ≫ G.map (biproduct.ι g j),
      fun j => G.map (biproduct.π g j) ≫ p.app (f j), fun j => ?_, fun j j' hj => ?_⟩
    · rw [Category.assoc, ← Functor.map_comp_assoc, biproduct.ι_π_self,
        CategoryTheory.Functor.map_id]
      exact (congrArg _ (Category.id_comp _)).trans (hip _)
    · rw [Category.assoc, ← Functor.map_comp_assoc, biproduct.ι_π_ne _ hj, Functor.map_zero,
        zero_comp, comp_zero]
  exact h.of_naturalRetract _ _ i p (NatTrans.ext (funext hip))

/-- The 1-endomorphisms of an object form a multifusion category if they are finite semisimple and
have adjoints. -/
theorem isMultifusion_endCat (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (h' : ∀ f : a ⟶ a, HasAdjoints f) : TensorCat.IsMultifusion k (EndCat a) :=
  have h₁ := HomCat.isFiniteAbelian h
  have h₂ := HomCat.isSemisimple h
  { toIsLocallyFinite := h₁.toIsLocallyFinite
    rigid := EndCat.nonempty_rigidCategory h'
    monoidalPreadditiveB := EndCat.monoidalPreadditive k
    monoidalLinear := EndCat.monoidalLinear k
    enoughProjectives := h₁.enoughProjectives
    finite_simples := h₁.finite_simples
    isSemisimpleObject := h₂.isSemisimpleObject }

variable [IsAlgClosed k] [CharZero k]

/-- If the separable monads on `a` split, every finite semisimple module category of the
1-endomorphisms of `a` consists of the 1-morphisms from `a` to an object. -/
theorem exists_equivalence_homModule (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
    (h' : ∀ (p : a ⟶ a) [MonObj p], IsSeparableMonad p →
      ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit)
    [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
    [TensorCat.IsMultifusion k (EndCat a)]
    (M : SemisimpleModuleCat.{w', max v w'} k (EndCat a)) :
    ∃ b : B, Nonempty (Bicategory.Equivalence (homModule a b k (h b)) M) := by
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence k (A := EndCat a)
      (M := M.carrier)
  let _ := monadOfAlgebra R
  obtain ⟨b, l, r, S, hS⟩ := h' R.X.hom (isSeparableMonad_monadOfAlgebra hR)
  have hb : IsIdempotentComplete (HomCat a b) := by
    have := (HomCat.isFiniteAbelian (h b)).toIsLocallyFinite
    exact SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have := SplitAlgebra.homToMod_isEquivalence S (section_ S.adj.counit) (IsSplitEpi.id _) hR hb
  let e₁ := (SplitAlgebra.homToMod S).asEquivalence
  let e₂ := F.asEquivalence
  let _ : e₂.functor.RightLinear (EndCat a) := hF
  have : e₂.functor.Additive := hadd
  have : e₂.functor.Linear k := ⟨fun f t => hlin f t⟩
  let _ := TensorCat.inverseRightLinear (A := EndCat a) e₂
  have : (SplitAlgebra.homToMod S).Additive :=
    ⟨fun {_ _ _ _} => Mod.hom_ext _ _ (LocallyLinear.add_whiskerRight k _ _ r)⟩
  have : (SplitAlgebra.homToMod S).Linear k :=
    ⟨fun _ _ => Mod.hom_ext _ _ (LocallyLinear.smul_whiskerRight _ _ r)⟩
  let e : HomCat a b ≌ M.carrier := e₁.trans e₂.symm
  let G := SplitAlgebra.homToMod S ⋙ e₂.inverse
  let _ : e.functor.RightLinear (EndCat a) := (inferInstance : G.RightLinear (EndCat a))
  have : e.functor.Additive := (inferInstance : G.Additive)
  have : e.functor.Linear k := (inferInstance : G.Linear k)
  exact ⟨b, SemisimpleModuleCat.nonempty_equivalence (N := homModule a b k (h b)) e⟩

/-- **A criterion for finite semisimple 2-categories.**  A linear 2-category in which idempotent
2-morphisms split is finite semisimple if every object is a retract of an object `a` whose category
of 1-endomorphisms is finite semisimple with adjoints and on which separable monads split. -/
theorem isFiniteSemisimpleTwoCategory_of_retracts (a : B)
    (h₁ : Linear.IsFiniteSemisimple k (a ⟶ a)) (h₂ : ∀ f : a ⟶ a, HasAdjoints f)
    (h₃ : ∀ b c : B, IsIdempotentComplete (b ⟶ c))
    (h₄ : ∀ (p : a ⟶ a) [MonObj p], IsSeparableMonad p →
      ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit)
    (h₅ : ∀ b : B, ∃ (l : b ⟶ a) (r : a ⟶ b), Nonempty (Retract (𝟙 b) (l ≫ r))) :
    IsFiniteSemisimpleTwoCategory B k := by
  have h (b : B) : Linear.IsFiniteSemisimple k (a ⟶ b) :=
    let ⟨_, _, ⟨t⟩⟩ := h₅ b
    isFiniteSemisimple_hom_of_retracts h₁ (Retract.ofIso (λ_ (𝟙 a)).symm) t
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := isMultifusion_endCat h₁ h₂
  have := SemisimpleModuleCat.locallyLinear.{w', max v w'} (k := k) (A := EndCat a)
  have hF := homModulePseudofunctor_isLinear k h
  have := hF.additive
  have := hF.linear
  exact ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence
    (homModulePseudofunctor k h)
    (fun b c =>
      let ⟨_, _, ⟨t⟩⟩ := h₅ b
      homModulePseudofunctor_mapFunctor_isEquivalence k h t.i t.r t.retract (h₃ b c))
    (exists_equivalence_homModule h h₄)
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory k (EndCat a))

end FurtherProofs.MultifusionClassification
