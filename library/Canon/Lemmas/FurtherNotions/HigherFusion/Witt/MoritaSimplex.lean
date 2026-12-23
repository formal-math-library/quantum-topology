import Canon.Lemmas.FurtherNotions.CentralEnd.Lift
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextsOver
import Canon.Lemmas.FurtherNotions.WittBimodule.Centralizers
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Simplices of the Morita 4-category

The simplices of the 4-groupoid of objects of the Morita 4-category of braided multifusion
categories are linear Gray categories whose 1-morphisms are 2-faithful and 2-dominant.  Strings of
Witt equivalences over a braided category `E` are these simplices with an identification of `E` with
the Müger centre of each of their braided categories.

## Main definitions

* `FurtherNotions.MugerFibre.IsMoritaSimplex`: the simplices.

## Main results

* `FurtherNotions.MugerFibre.exists_contextOver_iff`: strings of Witt equivalences over `E` are
  simplices with an identification of the Müger centres with `E`.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion LinearTwoCat TensorCat
open FurtherProofs.GrayCategories FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion FurtherNotions.WittBimodule

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {ι : Type}

/-- A strict 2-functor that makes a 1-morphism `p` with `e ▷ p = 0` a split one kills `e`. -/
theorem castEnd_map_eq_zero {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
    {a b : B} {c : C} (h : f a = c) {e : 𝟙 a ⟶ 𝟙 a} {p : a ⟶ b} (he : e ▷ p = 0) {q : f b ⟶ c}
    (z : eqToHom h.symm ≫ (F.map a b).obj p ≫ q ≅ 𝟙 c) :
    (castEnd h).map ((F.map a a).map e) = 0 := by
  subst h
  have h₁ : (F.map a a).map e ▷ (F.map a b).obj p = 0 := by
    have := (F.linear a b).1
    have h := F.map_whiskerRight e p
    rw [he, Functor.map_zero] at h
    rw [← cancel_epi (eqToHom (F.map_comp (𝟙 a) p)),
      ← cancel_mono (eqToHom (F.map_comp (𝟙 a) p).symm)]
    simpa using h.symm
  have h₂ {b c : C} {p p' : b ⟶ c} {d : C} (q : c ⟶ d) : (0 : p ⟶ p') ▷ q = 0 := by
    simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : p ⟶ p') q
  change (F.map a a).map e = 0
  refine CentralEnd.whiskerRight_injective (z.symm ≪≫ λ_ _) ?_
  rw [whiskerRight_comp, h₁, h₂, h₂, zero_comp, comp_zero]

/-- If the endomorphisms of the unit of `i` act faithfully on `x`, then the unit is a condensate of
the product of `x` with a right dual. -/
theorem exists_condensation_unit {D : LinearGrayCat.{w, u} k ι} {i j : ι} {x : D.hom i j}
    {y : D.hom j i} (hi : IsMultifusion k (D.EndUnit i)) (hxy : D.IsDualPair x y)
    (hadj : ∀ f : D.unit i ⟶ D.tensor x y, HasAdjoints f)
    (hx : ∀ e : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i), (D.actRight x).map e = 0 → e = 0) :
    ∃ (f : D.unit i ⟶ D.tensor x y) (g : D.tensor x y ⟶ D.unit i) (S : 𝟙 (D.unit i) ⟶ f ≫ g)
      (R : f ≫ g ⟶ 𝟙 (D.unit i)), S ≫ R = 𝟙 _ := by
  obtain ⟨ev, coev, ⟨z⟩, -⟩ := hxy
  obtain ⟨⟨g, ⟨A⟩⟩, -⟩ := hadj coev
  obtain ⟨r, hr⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple (C := D.EndUnit i) k A.unit
  refine ⟨coev, g, A.unit, r, (sub_eq_zero.1 (hx _ ?_)).symm⟩
  refine castEnd_map_eq_zero (D.right x) (D.unit_tensor x) (p := coev) ?_ z
  refine ShortProofs.FusionTwo.eq_zero_of_comp_unit A _ ?_
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc]
  exact sub_eq_zero.2 hr.symm

section

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X : CentralCat.{w, u} k ι E} {i j : ι}

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The endomorphisms of the unit of `i` act faithfully on a Witt equivalence from `i`. -/
theorem eq_zero_of_isWittEquivalence {x : X.toGrayCat.hom i j} (hx : X.IsWittEquivalence x)
    (e : 𝟙 (X.toGrayCat.unit i) ⟶ 𝟙 (X.toGrayCat.unit i))
    (he : (X.toGrayCat.actRight x).map e = 0) : e = 0 := by
  let D := X.toGrayCat
  let F := X.central.fn i
  obtain ⟨_, _⟩ := hx.isNondegenerateOver_left.fullyFaithful
  obtain ⟨_, _⟩ := hx.isNondegenerateOver_left.linear
  have := hx.isWittEquivalenceOver.fullyFaithful.2
  have : (F ⋙ D.centralRight x).Faithful := Functor.Faithful.of_iso (X.central.centreIso x).symm
  obtain ⟨_, _⟩ := (D.right x).linear (D.unit i) (D.unit i)
  have : (D.actRight x).Additive := inferInstanceAs (_ ⋙ castEnd (D.unit_tensor x)).Additive
  obtain ⟨φ, hφ⟩ := F.map_surjective (η F ≫ (e : 𝟙_ (D.EndUnit i) ⟶ _) ≫ ε F)
  have h₀ : (D.actRight x).map (F.map φ) = (D.actRight x).map (F.map 0) := by
    rw [hφ, Functor.map_comp, Functor.map_comp, he, zero_comp, comp_zero, F.map_zero,
      Functor.map_zero]
  have h : φ = 0 := (F ⋙ D.centralRight x).map_injective (DrinfeldCenter.hom_ext h₀)
  rw [h, F.map_zero] at hφ
  rw [← cancel_epi (η F), ← cancel_mono (ε F), Category.assoc, ← hφ, comp_zero, zero_comp]

/-- The simplices of the 4-groupoid of objects of the Morita 4-category of braided multifusion
categories: linear Gray categories in which the unit of each object generates its endomorphisms,
with semisimple categories, adjoints and duals as for multifusion categories, and with invertible
1-morphisms between all objects.  A 1-morphism `x` from `i` to `j` is invertible when it is
2-faithful and 2-dominant: each of the braided categories of endomorphisms of the units of `i` and
`j` is the centralizer of the other in the Drinfeld centre of the endomorphisms of `x`. -/
structure IsMoritaSimplex (D : LinearGrayCat.{w, u} k ι) : Prop where
  /-- The unit of each object generates its endomorphisms. -/
  generates_unit (i : ι) : (D.hom i i).Generates fun _ : PUnit.{1} => D.unit i
  /-- There are 1-morphisms between all objects. -/
  nonempty (i j : ι) : Nonempty (D.hom i j)
  /-- The categories of morphisms between 1-morphisms are finite semisimple. -/
  isFiniteSemisimple {i j : ι} (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- These morphisms have adjoints. -/
  hasAdjoints {i j : ι} {x y : D.hom i j} (f : x ⟶ y) : Bicategory.HasAdjoints f
  /-- The 1-morphisms have duals. -/
  hasDuals : D.HasDuals
  /-- The 1-morphisms are 2-faithful. -/
  two_faithful {i j : ι} (x : D.hom i j) : (D.centralLeft x).Full ∧ (D.centralLeft x).Faithful ∧
    (D.centralLeft x).essImage = centralizer (D.centralRight x).essImage
  /-- The 1-morphisms are 2-dominant. -/
  two_dominant {i j : ι} (x : D.hom i j) : (D.centralRight x).Full ∧ (D.centralRight x).Faithful ∧
    (D.centralRight x).essImage = centralizer (D.centralLeft x).essImage

/-- A linear Gray category with a central functor from `E` is a string of Witt equivalences over `E`
exactly when it is a simplex of the 4-groupoid of objects of the Morita 4-category and the functor
identifies `E` with the Müger centre of each braided category. -/
theorem exists_contextOver_iff {n : ℕ} (X : CentralCat.{w, u} k (Fin (n + 1)) E) :
    (∃ Y : ContextOver.{v₁, u₁, w, u} k E n, Y.1 = X) ↔
      IsMoritaSimplex X.toGrayCat ∧ ∀ i, IsNondegenerateOver k (X.central.fn i) := by
  constructor
  · rintro ⟨Y, rfl⟩
    let D := Y.1.toGrayCat
    have hW {i j} (x : D.hom i j) := ((Y.2.2.1 i j).2 x x).1
    have hB (i) := (hW (D.unit i)).isNondegenerateOver_left
    have hss {i j} (x y : D.hom i j) := ((Y.2.2.1 i j).2 x y).2.1
    have hadj {i j} {x y : D.hom i j} (f : x ⟶ y) := ((Y.2.2.1 i j).2 x y).2.2 f
    have hu (i) (x : D.hom i i) : ∃ (f : x ⟶ D.unit i) (g : D.unit i ⟶ x)
        (s : 𝟙 x ⟶ f ≫ g) (r : f ≫ g ⟶ 𝟙 x), s ≫ r = 𝟙 (𝟙 x) := by
      have := (hss x (D.unit i)).1
      have := (hss (D.unit i) x).1
      exact ShortProofs.WeakEquivalence.isCondensate_const_iff.1 (Y.2.1 i x)
    have hx {i j} {x : D.hom i j} {y : D.hom j i} (hxy : D.IsDualPair x y) :=
      exists_condensation_unit (hB i).isMultifusion hxy hadj (eq_zero_of_isWittEquivalence (hW x))
    refine ⟨⟨Y.2.1, fun i j => (Y.2.2.1 i j).1, hss, hadj, Y.2.2.2, fun {i j} x => ?_,
      fun {i j} x => ?_⟩, hB⟩
    · obtain ⟨-, y, hyx⟩ := Y.2.2.2 x
      exact centralLeft_of_condensates (hB j).isMultifusion (hu i (D.tensor x y)) (hx hyx)
    · obtain ⟨⟨y, hxy⟩, -⟩ := Y.2.2.2 x
      exact centralLeft_of_condensates (D := reverse D) (i := j) (j := i) (x := x) (y := y)
        (hB i).isMultifusion (hu j (D.tensor y x)) (hx hxy)
  · rintro ⟨h, hX⟩
    exact ⟨⟨X, h.generates_unit, fun i j => ⟨h.nonempty i j, fun x y =>
      ⟨isWittEquivalence_of_centralizer (hX i) (hX j)
        (isMultifusion_end (h.isFiniteSemisimple x x) fun f => h.hasAdjoints f)
        (h.two_faithful x), h.isFiniteSemisimple x y, h.hasAdjoints⟩⟩, h.hasDuals⟩, rfl⟩

end

end FurtherNotions.MugerFibre
