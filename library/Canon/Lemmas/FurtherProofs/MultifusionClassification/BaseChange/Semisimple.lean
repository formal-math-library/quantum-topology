/-
The 1-morphisms between values of a base change of a multifusion 2-category are semisimple.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.ActMul
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.ActionSemisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.Evaluation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.MapAction

/-!
# Base changes are semisimple

Let `Φ` be a base change along a braided functor `t` of multifusion categories.  The target of `t`
has a generator `m`, an algebra `A` of the source that acts on it, and a linear section of the
action.  The 1-morphisms between values of `Φ` are retracts of multiples by `m` of values, and the
2-morphisms between the multiples of `Φ f` and `Φ g` are those from `f` to the multiple of `g` by
`A`.  Thus they form a finite semisimple category if the 1-morphisms of the source do.

* `FurtherProofs.MultifusionClassification.IsBaseChange.isFiniteSemisimple_hom`: the statement for
  the 1-morphisms between two values.
* `FurtherProofs.MultifusionClassification.IsBaseChange.isFiniteSemisimple`: base changes of
  multifusion 2-categories to super vector spaces.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive]
  [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'} {i j : ι}

/-- A composite of three morphisms, rewritten factor by factor. -/
private theorem comp_comp_of_eq {C : Type u₁} [Category.{v₁} C] {a b c d b' a₁ a₂ a₃ a₄ : C}
    {p : a ⟶ b} {q : b ⟶ c} {u : c ⟶ d} {u' : b ⟶ b'} {n : b' ⟶ d} (h₁ : q ≫ u = u' ≫ n)
    {r₁ : a ⟶ a₁} {r₂ : a₁ ⟶ a₂} {r₃ : a₂ ⟶ a₃} {r₄ : a₃ ⟶ b'}
    (h₂ : p ≫ u' = r₁ ≫ r₂ ≫ r₃ ≫ r₄) {r : a₃ ⟶ a₄} {z : a₄ ⟶ b'} (h₃ : r₄ = r ≫ z)
    {z' : a₄ ⟶ d} (h₄ : z' = z ≫ n) : (p ≫ q) ≫ u = r₁ ≫ r₂ ≫ r₃ ≫ r ≫ z' := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂, h₃, h₄]
  simp only [Category.assoc]

/-- A functor over `t` respects the algebra structure of the action of an algebra. -/
theorem map_actMul_comp (Φ : X ⟶ restricted t Y) (y : X.toGrayCat.hom i j) {A : E}
    (q : A ⊗ A ⟶ A) :
    ((Φ.functor.fn i j).map y y).map ((actMul X y A A).hom ≫ (centralAct X y).map q) ≫
        (valueActIso Φ y A).hom =
      eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫
        Bicategory.whiskerRight (valueActIso Φ y A).hom _ ≫
          Bicategory.whiskerLeft _ (valueActIso Φ y A).hom ≫
            (actMul Y (Φ.functor.obj i j y) (t.obj A) (t.obj A)).hom ≫
              (centralAct Y (Φ.functor.obj i j y)).map (μ t A A ≫ t.map q) := by
  let G := (Φ.functor.fn i j).map y y
  have h₁ : G.map ((centralAct X y).map q) ≫ (valueActIso Φ y A).hom =
      (valueActIso Φ y (A ⊗ A)).hom ≫ (centralAct Y (Φ.functor.obj i j y)).map (t.map q) :=
    (centralActIso Φ y).hom.naturality q
  have h₂ := map_actMul Φ y A A
  have h₃ := actMul_restricted t Y (Φ.functor.obj i j y) A A
  have h₄ := (centralAct Y (Φ.functor.obj i j y)).map_comp (μ t A A) (t.map q)
  exact (congrArg (· ≫ _) (G.map_comp _ _)).trans (comp_comp_of_eq h₁ h₂ h₃ h₄)

/-- The 2-morphisms between multiples of values of a base change. -/
theorem IsBaseChange.exists_map_comp {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    {x y : X.toGrayCat.hom i j} {m : E'} (m' : E') [ExactPairing m m'] {A : E}
    {e : t.obj A ⊗ m ⟶ m} (he : ∀ a : E, Function.Bijective fun g : a ⟶ A => t.map g ▷ m ≫ e)
    {f g : x ⟶ y} (θ : ((Φ.functor.fn i j).map x y).obj f ≫
        (centralAct Y (Φ.functor.obj i j y)).obj m ⟶ ((Φ.functor.fn i j).map x y).obj g ≫
        (centralAct Y (Φ.functor.obj i j y)).obj m) :
    ∃ η : f ⟶ g ≫ (centralAct X y).obj A,
      Bicategory.whiskerRight (((Φ.functor.fn i j).map x y).map η) _ ≫
        eqToHom (map_comp_comp (Φ.functor.fn i j) _ _ g) ≫
          Bicategory.whiskerLeft _ (Bicategory.whiskerRight (valueActIso Φ y A).hom _ ≫
            (actMul Y (Φ.functor.obj i j y) (t.obj A) m).hom ≫
              (centralAct Y (Φ.functor.obj i j y)).map e) = θ := by
  let y' := Φ.functor.obj i j y
  let J := Y.central.fn i ⋙ Y.toGrayCat.actRight y'
  let w := tensorRightHomEquiv (t.obj A) m m' m e
  have hw : IsUniversalArrow t w := fun a => by
    have h (g : a ⟶ A) : t.map g ≫ w = tensorRightHomEquiv (t.obj a) m m' m (t.map g ▷ m ≫ e) := by
      rw [← Equiv.symm_apply_eq, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    exact (funext h : _ = _) ▸ (tensorRightHomEquiv (t.obj a) m m' m).bijective.comp (he a)
  obtain ⟨ξ, hξ⟩ := exists_of_dual (actMul Y y' m m') (map_dual_unit J m m') (map_dual J m m') θ
  obtain ⟨η, hη⟩ := (hΦ.bijective f g w hw).surjective ξ
  refine ⟨η, (map_comp_actionEv (Φ.functor.fn i j) (map_homEquiv J m m' e) η).trans ?_⟩
  exact (congrArg (fun r => Bicategory.whiskerRight r _ ≫ _) hη).trans hξ

variable [IsAlgClosed k] [CharZero k] [IsMultifusion k E] [IsMultifusion k E']

/-- The 1-morphisms between two values of a base change of multifusion categories form a finite
semisimple category if the 1-morphisms of the source do. -/
theorem IsBaseChange.isFiniteSemisimple_hom {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    {x y : X.toGrayCat.hom i j} (h : Linear.IsFiniteSemisimple k (x ⟶ y))
    [HasFiniteBiproducts (Φ.functor.obj i j x ⟶ Φ.functor.obj i j y)]
    [IsIdempotentComplete (Φ.functor.obj i j x ⟶ Φ.functor.obj i j y)] :
    Linear.IsFiniteSemisimple k (Φ.functor.obj i j x ⟶ Φ.functor.obj i j y) := by
  obtain ⟨m, A, q, e, s, h₁, h₂, h₃, h₄, h₅⟩ := exists_evaluation_section k t
  let y' := Φ.functor.obj i j y
  let J := centralAct Y y'
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k E').rigid
  refine isFiniteSemisimple_of_action (Φ.functor.fn i j) (N := J.obj m) h (valueActIso Φ y A)
    (s := J.map s ≫ (actMul Y y' (t.obj A) m).inv)
    (map_actMul_comp Φ y q) (map_action (Y.central.fn i ⋙ Y.toGrayCat.actRight y') h₃)
    (map_section (Y.central.fn i ⋙ Y.toGrayCat.actRight y') h₅) ?_ (hΦ.exists_map_comp mᘁ h₂) ?_
  · change (J.map s ≫ (actMul Y y' (t.obj A) m).inv) ≫ (actMul Y y' (t.obj A) m).hom ≫ J.map e = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← J.map_comp, h₄, J.map_id]
  · intro h'
    obtain ⟨f, s', ⟨r⟩⟩ := hΦ.exists_retract h'
    obtain ⟨a, ⟨r'⟩⟩ := h₁ s'
    let v : J.obj (t.obj a ⊗ m) ≅
        ((Φ.functor.fn i j).map y y).obj ((centralAct X y).obj a) ≫ J.obj m :=
      (actMul Y y' (t.obj a) m).symm ≪≫
        Bicategory.whiskerRightIso (valueActIso Φ y a).symm (J.obj m)
    exact ⟨f ≫ (centralAct X y).obj a, ⟨r.trans (((r'.map J).trans (Retract.ofIso v)).map
      (Bicategory.precomp y' (((Φ.functor.fn i j).map x y).obj f)) |>.trans
        (Retract.ofIso (eqToIso (map_comp_comp (Φ.functor.fn i j) _ _ f).symm)))⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
  (t : SuperFiberFunctor k E) {X : CentralCat.{u, u} k (Fin 1) E}
  {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The 1-morphisms between values of a base change of a multifusion 2-category form a finite
semisimple category as soon as they have direct sums and their idempotents split. -/
theorem IsBaseChange.isFiniteSemisimple (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ) (x y : X.toGrayCat.hom 0 0)
    (h₁ : HasFiniteBiproducts ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y))
    (h₂ : IsIdempotentComplete
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y)) :
    Linear.IsFiniteSemisimple k
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y) :=
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  hΦ.isFiniteSemisimple_hom (hX.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y)

end FurtherProofs.MultifusionClassification
