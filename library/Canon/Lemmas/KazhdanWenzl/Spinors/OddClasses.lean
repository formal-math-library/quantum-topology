/-
Braided fusion categories with an odd number of odd simple objects, whose braiding can be negated on
two odd objects.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Model
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Columns
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.TensorCat.BraidedEquivalence

/-!
# An odd number of odd simple objects

Let all simple objects of a graded braided category be self-dual, the grading being by a group with
two elements, and let the number of odd ones be odd, up to isomorphism. If the braiding is negated
on two odd objects, the result is not braided equivalent to the first category: the product of the
scalars by which the braiding acts on the unit in the squares of the simple objects changes its
sign. The braiding on an even object stays the same.

* `TubaWenzl.BraidedCategorification.not_isBraidedEquivalence_negate`: the two categories are not
  braided equivalent.
* `TubaWenzl.exists_not_isBraidedEquivalence`: the eigenvalues of the braiding on the square of an
  even object do not determine the category.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat groupCohomology

universe w' w v u

namespace TubaWenzl.BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B) (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)

/-- On an object of degree `g` an R-symbol of the negated category is that of `𝒞`, with the sign of
the parity `g`. -/
theorem rSymbol_negate_eq {X Y : (𝒞.negate γ).C} {g : Multiplicative (ZMod 2)}
    (hX : γ.component g (@id 𝒞.C X)) {a : k}
    (h : rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C Y) = a • LinearMap.id) :
    rSymbol k X X Y = (((cyclicBraid (-1 : kˣ) g g : kˣ) : k) * a) • LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  have h1 : ∀ f : (@id 𝒞.C Y) ⟶ (@id 𝒞.C X) ⊗ (@id 𝒞.C X), f ≫ (β_ _ _).hom = a • f :=
    fun f => LinearMap.congr_fun h f
  have h2 : ∀ f : (@id 𝒞.C Y) ⟶ (@id 𝒞.C X) ⊗ (@id 𝒞.C X),
      f ≫ (γ.twistBraiding (cyclicBraid (-1 : kˣ)) (@id 𝒞.C X) (@id 𝒞.C X)).hom =
        (((cyclicBraid (-1 : kˣ) g g : kˣ) : k) * a) • f := fun f => by
    rw [Grading.twistBraiding_hom_of_mem γ _ hX hX, Linear.comp_smul, h1, smul_smul]
  exact h2 f

/-- On an even object the eigenvalues of the braiding are kept. -/
theorem hasEigenvalues_negate_of_even {X Y Z : (𝒞.negate γ).C}
    (hX : γ.component (Multiplicative.ofAdd 0) (@id 𝒞.C X)) {a b c : k}
    (h : HasEigenvalues (@id 𝒞.C X) (@id 𝒞.C Y) (@id 𝒞.C Z) a b c) :
    HasEigenvalues X Y Z a b c := by
  have hc : ∀ x : k, ((cyclicBraid (-1 : kˣ) (Multiplicative.ofAdd (0 : ZMod 2))
      (Multiplicative.ofAdd 0) : kˣ) : k) * x = x := fun x =>
    (congrArg (fun u : kˣ => (u : k) * x) (pow_zero (-1 : kˣ))).trans (by
      rw [Units.val_one, one_mul])
  have key : ∀ {T : (𝒞.negate γ).C} {x : k},
      rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C T) = x • LinearMap.id →
        rSymbol k X X T = x • LinearMap.id := fun {T x} hT =>
    (𝒞.rSymbol_negate_eq γ hX hT).trans (by rw [hc])
  exact ⟨⟨h.1.1, key h.1.2⟩, ⟨h.2.1.1, key h.2.1.2⟩, h.2.2.1, key h.2.2.2⟩

/-- **An odd number of odd simple classes.** If every simple object is self-dual and the number of
classes of odd simple objects is odd, no braided equivalence leads to the category with the
braiding negated on two odd objects. -/
theorem not_isBraidedEquivalence_negate (h2 : (2 : k) ≠ 0) [Finite (SimpleClass 𝒞.C)]
    (hdual : ∀ a : SimpleClass 𝒞.C, Module.finrank k (𝟙_ 𝒞.C ⟶ a.out ⊗ a.out) = 1)
    (hodd : Odd (Nat.card {a : SimpleClass 𝒞.C // γ.component (Multiplicative.ofAdd 1) a.out}))
    (F : 𝒞.C ⥤ (𝒞.negate γ).C) [F.Braided] : ¬ IsBraidedEquivalence k F := by
  classical
  rintro ⟨hF, hE⟩
  have := hF.additive
  have := hF.linear
  let := Fintype.ofFinite (SimpleClass 𝒞.C)
  choose d hd using fun a : SimpleClass 𝒞.C => γ.exists_component_of_simple a.out
  -- the scalar of the braiding on the unit
  have hex : ∀ a : SimpleClass 𝒞.C, ∃ e : k, e ≠ 0 ∧
      rSymbol k a.out a.out (𝟙_ 𝒞.C) = e • LinearMap.id := fun a => by
    obtain ⟨f, hf, hspan⟩ := finrank_eq_one_iff'.1 (hdual a)
    obtain ⟨e, he⟩ := hspan (f ≫ (β_ a.out a.out).hom)
    refine ⟨e, fun h0 => hf ?_, LinearMap.ext fun g => ?_⟩
    · rw [h0, zero_smul] at he
      rw [← cancel_mono (β_ a.out a.out).hom, ← he, Limits.zero_comp]
    · obtain ⟨c, rfl⟩ := hspan g
      rw [rSymbol, Linear.rightComp_apply, Linear.smul_comp, ← he, LinearMap.smul_apply,
        LinearMap.id_apply, smul_comm]
  choose e he0 he using hex
  let s : SimpleClass 𝒞.C → k := fun a => ((cyclicBraid (-1 : kˣ) (d a) (d a) : kˣ) : k)
  let φ : SimpleClass 𝒞.C ≃ SimpleClass 𝒞.C := SimpleClass.equivOfEquivalence F.asEquivalence
  have key : ∀ a, e a = s (φ a) * e (φ a) := fun a => by
    obtain ⟨i⟩ := SimpleClass.nonempty_out_map_iso F a
    have : Nontrivial (𝟙_ 𝒞.C ⟶ a.out ⊗ a.out) :=
      Module.nontrivial_of_finrank_pos (R := k) (hdual a ▸ one_pos)
    exact eigenvalue_eq_of_braided F i.symm (Functor.Monoidal.εIso F).symm (he a)
      (𝒞.rSymbol_negate_eq γ (hd (φ a)) (he (φ a)))
  have hprod : ∏ a, s a = 1 := by
    have h := Finset.prod_congr rfl fun a (_ : a ∈ Finset.univ) => key a
    rw [φ.prod_comp fun a => s a * e a, Finset.prod_mul_distrib] at h
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun a _ => he0 a) (h.symm.trans
      (one_mul _).symm)
  have hs : ∀ a, s a = if γ.component (Multiplicative.ofAdd 1) a.out then -1 else 1 := fun a => by
    have hiff : γ.component (Multiplicative.ofAdd 1) a.out ↔ d a = Multiplicative.ofAdd 1 :=
      ⟨fun h => γ.eq_of_hom_ne_zero (hd a) h (id_nonzero a.out), fun h => h ▸ hd a⟩
    have h01 : ∀ g : Multiplicative (ZMod 2),
        g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 := by decide
    simp only [hiff, s]
    rcases h01 (d a) with h | h
    · rw [h, if_neg (by decide)]
      exact (congrArg Units.val (pow_zero (-1 : kˣ))).trans Units.val_one
    · rw [h, if_pos rfl]
      exact (congrArg Units.val (pow_one (-1 : kˣ))).trans (by rw [Units.val_neg, Units.val_one])
  rw [Finset.prod_congr rfl fun a _ => hs a, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    hodd.neg_one_pow] at hprod
  exact h2 (by linear_combination -hprod)

end TubaWenzl.BraidedCategorification

namespace TubaWenzl

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion ℂ D]

/-- The square of `X` is the direct sum of its three summands. -/
theorem HasThreeSummandSquare.simple_and_nonempty_iso_biprod {C : Type*} [Category C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C] [IsSemisimple C] {X Y Z : C}
    (h : HasThreeSummandSquare X Y Z) : Simple X ∧ Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧
      IsEmpty (Y ≅ 𝟙_ C) ∧ IsEmpty (Z ≅ 𝟙_ C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z)) := by
  have hsum : ∀ S T : C, (GrothendieckRing.mk (S ⊞ T) : GrothendieckRing C) =
      GrothendieckRing.mk S + GrothendieckRing.mk T := fun S T =>
    AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) S T
  refine ⟨h.simple, h.simple_left, h.simple_right, h.left_right,
    ⟨fun e => h.unit_left.false e.symm⟩, ⟨fun e => h.unit_right.false e.symm⟩,
    GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_⟩
  rw [h.mk_sq, hsum, hsum, GrothendieckRing.mk_unit, add_assoc]

/-- **Categories that the eigenvalues do not determine.** Let the simple objects of a braided fusion
category be self-dual and let the number of classes of odd ones be odd, for a grading by a group
with two elements. Let the square of the even simple object `V` be the sum of the unit and of two
other simple objects. Then the Grothendieck ring has two braided categorifications in which the
objects `X` and `X'` of the class of `V` have squares with three matching summands, the same
eigenvalues `a`, `b`, `c` of the braiding and the same self-duality scalar `d`, but which are not
braided equivalent. -/
theorem exists_not_isBraidedEquivalence (γ : Grading (Multiplicative (ZMod 2)) D)
    (hdual : ∀ a : SimpleClass D, Module.finrank ℂ (𝟙_ D ⟶ a.out ⊗ a.out) = 1)
    (hodd : Odd (Nat.card {a : SimpleClass D // γ.component (Multiplicative.ofAdd 1) a.out}))
    {V Y Z : D} (hV : γ.component (Multiplicative.ofAdd 0) V) (h : HasThreeSummandSquare V Y Z) :
    ∃ (𝒞 𝒞' : BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses D))
      (X Y Z : 𝒞.C) (X' Y' Z' : 𝒞'.C) (a b c d : ℂ),
      𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X ∧
      𝒞'.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X' ∧
      𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') ∧
      𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') ∧
      (Simple X ∧ Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
        IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z))) ∧
      (Simple X' ∧ Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
        IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z'))) ∧
      (rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id ∧ rSymbol ℂ X X Y = b • LinearMap.id ∧
        rSymbol ℂ X X Z = c • LinearMap.id) ∧
      (rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id ∧ rSymbol ℂ X' X' Y' = b • LinearMap.id ∧
        rSymbol ℂ X' X' Z' = c • LinearMap.id) ∧
      IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d ∧
      ∀ (F : 𝒞.C ⥤ 𝒞'.C) [F.Braided], ¬ IsBraidedEquivalence ℂ F := by
  let := IsLocallyFinite.toAbelian ℂ D
  let 𝒞 := BraidedCategorification.self ℂ D
  obtain ⟨b, c, a, habc⟩ := h.exists_hasEigenvalues ℂ
  obtain ⟨d, hd, -⟩ := h.exists_loop_of_zigzag ℂ habc
  have habc' := 𝒞.hasEigenvalues_negate_of_even γ hV habc
  have hV := h.simple_and_nonempty_iso_biprod
  refine ⟨𝒞, 𝒞.negate γ, V, Y, Z, V, Y, Z, a, b, c, d, rfl, rfl, rfl, rfl, hV, hV,
    ⟨habc.2.2.2, habc.1.2, habc.2.1.2⟩, ⟨habc'.2.2.2, habc'.1.2, habc'.2.1.2⟩, hd, hd,
    fun F _ => ?_⟩
  have : Finite (SimpleClass 𝒞.C) := SimpleClass.finite_of_isFiniteAbelian ℂ D
  exact 𝒞.not_isBraidedEquivalence_negate γ two_ne_zero hdual hodd F

end TubaWenzl
