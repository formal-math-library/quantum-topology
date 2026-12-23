/-
Values of terms in categories of formal series.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Laws
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Series
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Transfer
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Module

/-!
# Values of terms in categories of formal series

The universal deformed Hopf monoid, reduced modulo the variable, gives constant structure maps in
the category of formal series over the reduction.  This file computes constant terms of values of
terms in this category, and finds which structure maps dominate which.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.ClassicalSeries`: the category of formal series over the universal
  category modulo the variable.
* `FurtherTheorems.EtingofKazhdan.constantMaps`: the constant structure maps.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.HasConstantTerms`: structure maps that agree with the
  constant ones modulo the variable.

## Main results

* `FurtherTheorems.EtingofKazhdan.HopfMaps.HasConstantTerms.dominates`: deformed structure maps
  dominate all structure maps that satisfy the laws of the universal category.
* `FurtherTheorems.EtingofKazhdan.dominates_constantMaps`: the constant structure maps dominate all
  structure maps that satisfy the laws modulo the variable.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open scoped Polynomial MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

section Expansion

variable {k : Type} [CommRing k]

/-- The quotient of a term by the variable: the value of a term is that of its constant part plus
`X` times that of the quotient. -/
def HopfTerm.divX : {a b : Word} → HopfTerm.{w} k[X] a b → HopfTerm.{w} k[X] a b
  | _, _, .comp f g => .add (.comp (divX f) g) (.add (.comp f (divX g))
      (.smul (-Polynomial.X) (.comp (divX f) (divX g))))
  | _, _, .whiskerLeft a f => .whiskerLeft a (divX f)
  | _, _, .whiskerRight f a => .whiskerRight (divX f) a
  | _, _, .add f g => .add (divX f) (divX g)
  | _, _, .smul r f => .add (.smul r.divX f) (.smul (.C (r.coeff 0)) (divX f))
  | a, b, _ => .zero a b

/-- The ring homomorphism from polynomials to polynomials that forgets the terms of positive
degree. -/
def constantPart (k : Type) [CommRing k] : k[X] →+* k[X] :=
  Polynomial.C.comp Polynomial.constantCoeff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k[X] C]
  [MonoidalPreadditive C] [MonoidalLinear k[X] C] [BraidedCategory C] {B : C}

/-- Adding a multiple of zero changes nothing. -/
theorem eq_add_smul_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (r : R) (f : M) :
    f = f + r • (0 : M) := by
  rw [smul_zero, add_zero]

/-- The expansion of the value of a term. -/
theorem HopfMaps.eval_eq_add_smul_divX (K : HopfMaps B) :
    ∀ {a b : Word} (t : HopfTerm.{w} k[X] a b), K.eval (RingHom.id k[X]) t =
      K.eval (constantPart k) t + (Polynomial.X : k[X]) • K.eval (RingHom.id k[X]) t.divX
  | _, _, .comp f g => by
    have hf := sub_eq_iff_eq_add.2 (K.eval_eq_add_smul_divX f)
    have hg := sub_eq_iff_eq_add.2 (K.eval_eq_add_smul_divX g)
    simp only [eval, HopfTerm.divX, ← hf, ← hg, Preadditive.sub_comp, Preadditive.comp_sub,
      Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]
    module
  | _, _, .whiskerLeft a f => by
    change a.obj B ◁ K.eval (RingHom.id k[X]) f = a.obj B ◁ K.eval (constantPart k) f +
      (Polynomial.X : k[X]) • a.obj B ◁ K.eval (RingHom.id k[X]) f.divX
    rw [K.eval_eq_add_smul_divX f, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.whiskerLeft_smul]
  | _, _, .whiskerRight f a => by
    change K.eval (RingHom.id k[X]) f ▷ a.obj B = K.eval (constantPart k) f ▷ a.obj B +
      (Polynomial.X : k[X]) • K.eval (RingHom.id k[X]) f.divX ▷ a.obj B
    rw [K.eval_eq_add_smul_divX f, MonoidalPreadditive.add_whiskerRight,
      MonoidalLinear.smul_whiskerRight]
  | _, _, .add f g => by
    simp only [eval, HopfTerm.divX, K.eval_eq_add_smul_divX f, K.eval_eq_add_smul_divX g]
    module
  | _, _, .smul r f => by
    have hf := sub_eq_iff_eq_add.2 (K.eval_eq_add_smul_divX f)
    have hr : Polynomial.C (r.coeff 0) = r - Polynomial.X * r.divX :=
      eq_sub_of_add_eq' (Polynomial.X_mul_divX_add r)
    have hr' : constantPart k r = r - Polynomial.X * r.divX := hr
    simp only [eval, HopfTerm.divX, RingHom.id_apply, ← hf, hr, hr']
    module
  | _, _, .id a => eq_add_smul_zero _ _
  | _, _, .associator a b c => eq_add_smul_zero _ _
  | _, _, .associatorInv a b c => eq_add_smul_zero _ _
  | _, _, .leftUnitor a => eq_add_smul_zero _ _
  | _, _, .leftUnitorInv a => eq_add_smul_zero _ _
  | _, _, .rightUnitor a => eq_add_smul_zero _ _
  | _, _, .rightUnitorInv a => eq_add_smul_zero _ _
  | _, _, .braiding a b => eq_add_smul_zero _ _
  | _, _, .zero a b => eq_add_smul_zero _ _
  | _, _, .mul => eq_add_smul_zero _ _
  | _, _, .one => eq_add_smul_zero _ _
  | _, _, .comul => eq_add_smul_zero _ _
  | _, _, .counit => eq_add_smul_zero _ _
  | _, _, .antipode => eq_add_smul_zero _ _
  | _, _, .antipodeInv => eq_add_smul_zero _ _
  | _, _, .cobracket => eq_add_smul_zero _ _

end Expansion

section ConstantTerm

variable {k : Type} [CommRing k]

variable (k) in
/-- The category of formal series over the universal category modulo the variable. -/
abbrev ClassicalSeries : Type (w + 1) :=
  Series (Reduction (Polynomial.X : k[X]) (Universal.{w} (Polynomial.X : k[X])))

/-- The class of a term modulo the variable. -/
def HopfTerm.red {a b : Word} (t : HopfTerm.{w} k[X] a b) :
    (⟨⟨a⟩⟩ : Reduction (Polynomial.X : k[X]) (Universal.{w} (Polynomial.X : k[X]))) ⟶ ⟨⟨b⟩⟩ :=
  Reduction.red Polynomial.X (Universal.ofTerm t)

/-- The comparison of the tensor powers of the letter with the words. -/
def wordIso : (a : Word) → ((a.obj (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)).obj ≅ ⟨⟨a⟩⟩)
  | .unit => Iso.refl _
  | .letter => Iso.refl _
  | .tensor a b => wordIso a ⊗ᵢ wordIso b

/-- The constant terms of the structure maps are those of the universal Hopf monoid. -/
structure HopfMaps.HasConstantTerms (L : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)) :
    Prop where
  mul : L.mul.coeff 0 = HopfTerm.red .mul
  one : L.one.coeff 0 = HopfTerm.red .one
  comul : L.comul.coeff 0 = HopfTerm.red .comul
  counit : L.counit.coeff 0 = HopfTerm.red .counit
  antipode : L.antipode.coeff 0 = HopfTerm.red .antipode
  antipodeInv : L.antipodeInv.coeff 0 = HopfTerm.red .antipodeInv
  cobracket : L.cobracket.coeff 0 = HopfTerm.red .cobracket

/-- The class of a multiple of a term. -/
theorem HopfTerm.red_smul (r : k[X]) {a b : Word} (t : HopfTerm.{w} k[X] a b) :
    HopfTerm.red.{w} (.smul r t) = r.coeff 0 • HopfTerm.red t := by
  change Reduction.red Polynomial.X (r • Universal.ofTerm t) =
    Reduction.red Polynomial.X (Polynomial.C (r.coeff 0) • Universal.ofTerm t)
  refine Reduction.red_eq_iff.2 ⟨r.divX • Universal.ofTerm t, ?_⟩
  rw [smul_smul, ← add_smul, add_comm, Polynomial.X_mul_divX_add]

/-- The constant term of a multiple of a series. -/
theorem Series.coeff_zero_smul {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {Y Z : Series C} (p : k[X]) (f : Y ⟶ Z) : (p • f).coeff 0 = p.coeff 0 • f.coeff 0 := by
  have h : p • f = (Polynomial.X : k[X]) • p.divX • f + Polynomial.C (p.coeff 0) • f := by
    rw [smul_smul, ← add_smul, Polynomial.X_mul_divX_add]
  rw [h, Series.coeff_add, Series.X_smul, Series.coeff_shift_zero, zero_add]
  exact congrArg (fun g : Y ⟶ Z => g.coeff 0)
    (polynomialLinear_C_smul (Series.shift k) Series.shift_comp Series.comp_shift _ f)

/-- The constant term of the value of a term is the class of the term. -/
theorem HopfMaps.coeff_zero_eval {L : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)}
    (hL : L.HasConstantTerms) {ρ : k[X] →+* k[X]} (hρ : ∀ r, (ρ r).coeff 0 = r.coeff 0) :
    ∀ {a b : Word} (t : HopfTerm.{w} k[X] a b),
      (L.eval ρ t).coeff 0 ≫ (wordIso b).hom = (wordIso a).hom ≫ HopfTerm.red t
  | _, _, .id a => by
    refine (congrArg (· ≫ _) (Series.coeff_id_zero _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | _, _, .comp s t => by
    change (L.eval ρ s ≫ L.eval ρ t).coeff 0 ≫ _ = _ ≫ HopfTerm.red s ≫ HopfTerm.red t
    rw [Series.coeff_comp_zero, Category.assoc, coeff_zero_eval hL hρ t,
      reassoc_of% (coeff_zero_eval hL hρ s)]
  | _, _, .whiskerLeft a t => by
    change _ ◁ (L.eval ρ t).coeff 0 ≫ ((wordIso a).hom ⊗ₘ _) =
      ((wordIso a).hom ⊗ₘ _) ≫ _ ◁ HopfTerm.red t
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      coeff_zero_eval hL hρ t, Category.id_comp, Category.comp_id]
  | _, _, .whiskerRight t a => by
    change (L.eval ρ t).coeff 0 ▷ _ ≫ (_ ⊗ₘ (wordIso a).hom) =
      (_ ⊗ₘ (wordIso a).hom) ≫ HopfTerm.red t ▷ _
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      coeff_zero_eval hL hρ t, Category.id_comp, Category.comp_id]
  | _, _, .associator a b c => by
    change Series.Hom.coeff (Series.const (α_ _ _ _).hom) 0 ≫ _ = _
    rw [Series.coeff_const_zero]
    exact (associator_naturality _ _ _).symm
  | _, _, .associatorInv a b c => by
    change Series.Hom.coeff (Series.const (α_ _ _ _).inv) 0 ≫ _ = _
    rw [Series.coeff_const_zero]
    exact (associator_inv_naturality _ _ _).symm
  | _, _, .leftUnitor a => by
    change Series.Hom.coeff (Series.const (λ_ _).hom) 0 ≫ _ =
      (𝟙 (𝟙_ _) ⊗ₘ (wordIso a).hom) ≫ (λ_ _).hom
    rw [Series.coeff_const_zero, id_tensorHom, leftUnitor_naturality]
  | _, _, .leftUnitorInv a => by
    change Series.Hom.coeff (Series.const (λ_ _).inv) 0 ≫ (𝟙 (𝟙_ _) ⊗ₘ (wordIso a).hom) =
      _ ≫ (λ_ _).inv
    rw [Series.coeff_const_zero, id_tensorHom, leftUnitor_inv_naturality]
  | _, _, .rightUnitor a => by
    change Series.Hom.coeff (Series.const (ρ_ _).hom) 0 ≫ _ =
      ((wordIso a).hom ⊗ₘ 𝟙 (𝟙_ _)) ≫ (ρ_ _).hom
    rw [Series.coeff_const_zero, tensorHom_id, rightUnitor_naturality]
  | _, _, .rightUnitorInv a => by
    change Series.Hom.coeff (Series.const (ρ_ _).inv) 0 ≫ ((wordIso a).hom ⊗ₘ 𝟙 (𝟙_ _)) =
      _ ≫ (ρ_ _).inv
    rw [Series.coeff_const_zero, tensorHom_id, rightUnitor_inv_naturality]
  | _, _, .braiding a b => by
    change Series.Hom.coeff (Series.const (β_ _ _).hom) 0 ≫ _ = _
    rw [Series.coeff_const_zero]
    exact (BraidedCategory.braiding_naturality _ _).symm
  | _, _, .zero a b => by
    refine (congrArg (· ≫ _) (Series.coeff_zero 0)).trans ?_
    exact Limits.zero_comp.trans Limits.comp_zero.symm
  | _, _, .add s t => by
    change Series.Hom.coeff (L.eval ρ s + L.eval ρ t) 0 ≫ _ = _ ≫ (HopfTerm.red s + HopfTerm.red t)
    rw [Series.coeff_add, Preadditive.add_comp, Preadditive.comp_add, coeff_zero_eval hL hρ s,
      coeff_zero_eval hL hρ t]
  | _, _, .smul r t => by
    change Series.Hom.coeff (ρ r • L.eval ρ t) 0 ≫ _ = _
    rw [Series.coeff_zero_smul, hρ, HopfTerm.red_smul, Linear.smul_comp, Linear.comp_smul,
      coeff_zero_eval hL hρ t]
  | _, _, .mul => by
    change L.mul.coeff 0 ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ HopfTerm.red .mul
    rw [hL.mul, Category.comp_id, id_tensorHom_id, Category.id_comp]
  | _, _, .one => (Category.comp_id _).trans (hL.one.trans (Category.id_comp _).symm)
  | _, _, .comul => by
    change L.comul.coeff 0 ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ HopfTerm.red .comul
    rw [hL.comul, id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | _, _, .counit => (Category.comp_id _).trans (hL.counit.trans (Category.id_comp _).symm)
  | _, _, .antipode => (Category.comp_id _).trans (hL.antipode.trans (Category.id_comp _).symm)
  | _, _, .antipodeInv =>
    (Category.comp_id _).trans (hL.antipodeInv.trans (Category.id_comp _).symm)
  | _, _, .cobracket => by
    change L.cobracket.coeff 0 ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ HopfTerm.red .cobracket
    rw [hL.cobracket, id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (k) in
/-- The structure maps of the universal Hopf monoid modulo the variable, constant in `ħ`. -/
@[simps]
def constantMaps : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k) where
  mul := Series.const (HopfTerm.red.{w} (k := k) .mul)
  one := Series.const (HopfTerm.red.{w} (k := k) .one)
  comul := Series.const (HopfTerm.red.{w} (k := k) .comul)
  counit := Series.const (HopfTerm.red.{w} (k := k) .counit)
  antipode := Series.const (HopfTerm.red.{w} (k := k) .antipode)
  antipodeInv := Series.const (HopfTerm.red.{w} (k := k) .antipodeInv)
  cobracket := Series.const (HopfTerm.red.{w} (k := k) .cobracket)

/-- The constant terms of the constant structure maps. -/
theorem hasConstantTerms_constantMaps : (constantMaps.{w} k).HasConstantTerms :=
  ⟨Series.coeff_const_zero _, Series.coeff_const_zero _, Series.coeff_const_zero _,
    Series.coeff_const_zero _, Series.coeff_const_zero _, Series.coeff_const_zero _,
    Series.coeff_const_zero _⟩

/-- A series without constant term is a multiple of the variable. -/
theorem Series.exists_eq_X_smul {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {Y Z : Series C} {f : Y ⟶ Z} (hf : f.coeff 0 = 0) :
    ∃ g : Y ⟶ Z, f = (Polynomial.X : k[X]) • g := by
  refine ⟨⟨fun n => f.coeff (n + 1)⟩, ?_⟩
  ext n
  rw [Series.X_smul]
  cases n with
  | zero => exact hf
  | succ n => rfl

/-- Modulo the variable every morphism between tensor powers is the value of a term. -/
theorem HopfMaps.HasConstantTerms.isDense {L : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)}
    (hL : L.HasConstantTerms) : HopfMaps.IsDense.{w} (Polynomial.X : k[X]) L := by
  intro a b g
  obtain ⟨t, ht⟩ : ∃ t : HopfTerm.{w} k[X] a b,
      HopfTerm.red t = (wordIso a).inv ≫ g.coeff 0 ≫ (wordIso b).hom := by
    generalize (wordIso a).inv ≫ g.coeff 0 ≫ (wordIso b).hom = f
    induction f using Reduction.ind with | _ f
    induction f using Universal.ind with | _ t
    exact ⟨t, rfl⟩
  have h := HopfMaps.coeff_zero_eval hL (ρ := RingHom.id k[X]) (fun _ => rfl) t
  rw [ht, Iso.hom_inv_id_assoc, cancel_mono] at h
  obtain ⟨g', hg⟩ := Series.exists_eq_X_smul (k := k) (f := g - L.eval (RingHom.id k[X]) t) <| by
    rw [Series.coeff_sub, h, sub_self]
  exact ⟨t, g', sub_eq_iff_eq_add'.1 hg⟩

/-- The class of a term vanishes if the value of the term has no constant term. -/
theorem HopfMaps.HasConstantTerms.red_eq_zero
    {L : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)} (hL : L.HasConstantTerms) {a b : Word}
    {t : HopfTerm.{w} k[X] a b} (ht : (L.eval (RingHom.id k[X]) t).coeff 0 = 0) :
    HopfTerm.red t = 0 := by
  have h := HopfMaps.coeff_zero_eval hL (ρ := RingHom.id k[X]) (fun _ => rfl) t
  rw [ht, Limits.zero_comp] at h
  rw [← cancel_epi (wordIso a).hom, ← h, Limits.comp_zero]

/-- Structure maps that satisfy the laws of the universal category and have the constant terms of
the universal Hopf monoid dominate all structure maps that satisfy these laws. -/
theorem HopfMaps.HasConstantTerms.dominates {L : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)}
    (hL : L.HasConstantTerms)
    (hL' : HopfMaps.IsModel.{w} L (RingHom.id k[X]) Polynomial.X) {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k[X] C] [SymmetricCategory C] {B : C}
    {A : HopfMaps B} (hA : HopfMaps.IsModel.{w} A (RingHom.id k[X]) Polynomial.X) :
    HopfMaps.Dominates.{w} (Polynomial.X : k[X]) L A := by
  intro a b n
  induction n with
  | zero => exact fun t _ => ⟨A.eval (RingHom.id k[X]) t, by simp⟩
  | succ n ih =>
    rintro t ⟨g, hg⟩
    have h₀ : HopfTerm.red.{w} t = HopfTerm.red (.zero a b) := hL.red_eq_zero <| by
      rw [hg, pow_succ', mul_smul, Series.X_smul, Series.coeff_shift_zero]
    obtain ⟨e, he⟩ := Reduction.red_eq_iff.1 h₀
    induction e using Universal.ind with | _ t'
    have he' : Universal.ofTerm t = Universal.ofTerm (.smul Polynomial.X t') :=
      he.trans (zero_add _)
    obtain ⟨f, hf⟩ := ih t' ⟨g, by
      rw [← sub_eq_zero]
      apply Series.eq_zero_of_X_smul (k := k)
      rw [smul_sub, smul_smul, ← pow_succ', ← hg, hL' _ _ he']
      exact sub_self _⟩
    refine ⟨f, ?_⟩
    rw [hA _ _ he', pow_succ', mul_smul, ← hf]
    rfl

/-- A constant multiple of a constant series. -/
theorem Series.constantPart_smul_const {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {Y Z : Series C} (r : k[X]) (f : Y.obj ⟶ Z.obj) :
    constantPart k r • (Series.const f : Y ⟶ Z) = Series.const (r.coeff 0 • f) := by
  refine (polynomialLinear_C_smul (Series.shift k) Series.shift_comp Series.comp_shift _ _).trans ?_
  ext n
  cases n <;> simp

/-- With constant coefficients, the value of a term in constant structure maps is constant. -/
theorem HopfMaps.exists_eval_eq_const : ∀ {a b : Word} (t : HopfTerm.{w} k[X] a b),
    ∃ f, (constantMaps.{w} k).eval (constantPart k) t = Series.const f
  | _, _, .id a => ⟨𝟙 _, rfl⟩
  | _, _, .comp s t => by
    obtain ⟨f, hf⟩ := exists_eval_eq_const s
    obtain ⟨g, hg⟩ := exists_eval_eq_const t
    exact ⟨f ≫ g, by rw [eval, hf, hg, Series.const_comp_const]⟩
  | _, _, .whiskerLeft a t => by
    obtain ⟨f, hf⟩ := exists_eval_eq_const t
    exact ⟨_, (congrArg (_ ◁ ·) hf).trans (Series.whiskerLeft_const _ _)⟩
  | _, _, .whiskerRight t a => by
    obtain ⟨f, hf⟩ := exists_eval_eq_const t
    exact ⟨_, (congrArg (· ▷ _) hf).trans (Series.const_whiskerRight _ _)⟩
  | _, _, .associator a b c => ⟨_, rfl⟩
  | _, _, .associatorInv a b c => ⟨_, rfl⟩
  | _, _, .leftUnitor a => ⟨_, rfl⟩
  | _, _, .leftUnitorInv a => ⟨_, rfl⟩
  | _, _, .rightUnitor a => ⟨_, rfl⟩
  | _, _, .rightUnitorInv a => ⟨_, rfl⟩
  | _, _, .braiding a b => ⟨_, rfl⟩
  | _, _, .zero a b => ⟨0, by
    rw [eval]
    ext n
    cases n <;> simp⟩
  | _, _, .add s t => by
    obtain ⟨f, hf⟩ := exists_eval_eq_const s
    obtain ⟨g, hg⟩ := exists_eval_eq_const t
    refine ⟨f + g, ?_⟩
    rw [eval, hf, hg]
    ext n
    cases n <;> simp
  | _, _, .smul r t => by
    obtain ⟨f, hf⟩ := exists_eval_eq_const t
    exact ⟨r.coeff 0 • f, by rw [eval, hf, Series.constantPart_smul_const]⟩
  | _, _, .mul => ⟨_, rfl⟩
  | _, _, .one => ⟨_, rfl⟩
  | _, _, .comul => ⟨_, rfl⟩
  | _, _, .counit => ⟨_, rfl⟩
  | _, _, .antipode => ⟨_, rfl⟩
  | _, _, .antipodeInv => ⟨_, rfl⟩
  | _, _, .cobracket => ⟨_, rfl⟩

variable (k) in
/-- The constant structure maps satisfy the laws of the universal Hopf monoid modulo the
variable. -/
theorem isClassical_constantMaps :
    HopfMaps.IsClassical.{w} (constantMaps.{w} k) (constantPart k) Polynomial.X := by
  intro a b s t hst
  have hs := HopfMaps.coeff_zero_eval (hasConstantTerms_constantMaps (k := k))
    (ρ := constantPart k) (fun r => Polynomial.coeff_C_zero) s
  have ht := HopfMaps.coeff_zero_eval (hasConstantTerms_constantMaps (k := k))
    (ρ := constantPart k) (fun r => Polynomial.coeff_C_zero) t
  have h := hs.trans ((congrArg ((wordIso a).hom ≫ ·) hst).trans ht.symm)
  rw [cancel_mono] at h
  obtain ⟨f, hf⟩ := HopfMaps.exists_eval_eq_const s
  obtain ⟨g, hg⟩ := HopfMaps.exists_eval_eq_const t
  rw [hf, hg, Series.coeff_const_zero, Series.coeff_const_zero] at h
  rw [hf, hg, h]

/-- The constant structure maps dominate all structure maps that satisfy the laws of the universal
Hopf monoid modulo the variable. -/
theorem dominates_constantMaps {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear k[X] C] [MonoidalPreadditive C] [MonoidalLinear k[X] C] [SymmetricCategory C] {B : C}
    {D : HopfMaps B} (hD : HopfMaps.IsClassical.{w} D (constantPart k) Polynomial.X) :
    HopfMaps.Dominates.{w} (Polynomial.X : k[X]) (constantMaps.{w} k) D := by
  intro a b n
  induction n with
  | zero => exact fun t _ => ⟨D.eval (RingHom.id k[X]) t, by simp⟩
  | succ n ih =>
    rintro t ⟨g, hg⟩
    have h₀ : HopfTerm.red.{w} t = HopfTerm.red (.zero a b) :=
      (hasConstantTerms_constantMaps (k := k)).red_eq_zero <| by
        rw [hg, pow_succ', mul_smul, Series.X_smul, Series.coeff_shift_zero]
    have hK : (constantMaps.{w} k).eval (constantPart k) t = 0 :=
      isClassical_constantMaps k _ _ h₀
    have hD' : D.eval (constantPart k) t = 0 := hD _ _ h₀
    rw [HopfMaps.eval_eq_add_smul_divX, hK, zero_add] at hg
    obtain ⟨f, hf⟩ := ih t.divX ⟨g, by
      rw [← sub_eq_zero]
      apply Series.eq_zero_of_X_smul (k := k)
      rw [smul_sub, smul_smul, ← pow_succ', ← hg, sub_self]⟩
    exact ⟨f, by rw [HopfMaps.eval_eq_add_smul_divX, hD', zero_add, hf, smul_smul, ← pow_succ']⟩

end ConstantTerm

end FurtherTheorems.EtingofKazhdan
