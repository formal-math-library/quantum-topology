import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Yoneda

/-!
# Quotients of representable presheaves by free actions of the integers

Let `P` be the quotient of the presheaf of sets represented by an object `X` by an action of the
integers on `X` that is free on the maps to `X`. The category of elements of `P` has a functor
to the group of integers that does not send every endomorphism to `0`, so its nerve is not
weakly contractible, while the colimit of `P` is a point. The homotopy colimit of a diagram of
sets is the nerve of its category of elements, so for such a `P` the homotopy colimit and the
colimit differ up to weak homotopy equivalence.

## Main results

* `HigherCat.not_isWeakEquivalence_toUnit_nerve_of_map_ne_id`: a category with a functor to a
  groupoid that sends an endomorphism to a morphism other than the identity has a nerve that is
  not weakly contractible.
* `HigherCat.not_isWeakEquivalence_toUnit_nerve_elements_of_free`: the nerve of the category of
  elements of `P` is not weakly contractible.
* `HigherCat.isWeakEquivalence_toUnit_colimit_of_surjective`: the colimit of a quotient of a
  representable presheaf, as a diagram of constant simplicial sets, is weakly contractible.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- If a functor from a category to a groupoid sends an endomorphism to a morphism that is not
an identity, then the nerve of the category is not weakly contractible. -/
theorem not_isWeakEquivalence_toUnit_nerve_of_map_ne_id {C D : Type u} [Category.{v} C]
    [Groupoid.{v} D] (Φ : C ⥤ D) {x : C} (g : x ⟶ x) (hg : Φ.map g ≠ 𝟙 (Φ.obj x)) :
    ¬ IsWeakEquivalence (toUnit (nerve C)) := by
  intro h
  have := kanComplex_nerve_of_groupoid D
  obtain ⟨c, hc⟩ := (h (nerve D)).2 (HomotopyClass.mk (nerveMap Φ))
  obtain ⟨c₀, rfl⟩ := Quot.exists_rep c
  obtain ⟨α, hα⟩ := exists_iso_of_homotopyClass_mk_eq
    (φ := nerveMap Φ) (ψ := toUnit (nerve C) ≫ c₀) hc.symm
  have h₁ := hα _ _ (nerve.edgeMk g)
  have h₂ := hα _ _ (nerve.edgeMk (𝟙 x))
  have e : (nerve.edgeMk g).map (toUnit (nerve C) ≫ c₀) =
      (nerve.edgeMk (𝟙 x)).map (toUnit (nerve C) ≫ c₀) := SSet.Edge.ext rfl
  rw [e, ← h₂, homEquiv_map_nerveMap, homEquiv_map_nerveMap, nerve.homEquiv_edgeMk,
    nerve.homEquiv_edgeMk] at h₁
  exact hg (((cancel_mono _).1 h₁).trans (Φ.map_id x))

section Torsor

variable {C : Type} [SmallCategory C] {X : C} {P : Cᵒᵖ ⥤ Type} (q : yoneda.obj X ⟶ P)
  (τ : ℤ → (X ⟶ X))

/-- Let `P` be the quotient of the presheaf represented by `X` by an action `τ` of the integers
on `X` that is free on the maps to `X`. Then the nerve of the category of elements of `P` is
not weakly contractible: the translation by `1` is an endomorphism of the class of the identity
of `X`, and the integers by which chosen representatives differ form a functor to the group of
integers that does not send this endomorphism to `0`. -/
theorem not_isWeakEquivalence_toUnit_nerve_elements_of_free
    (hq : ∀ U, Function.Surjective (q.app U)) (hτ₀ : τ 0 = 𝟙 X)
    (hτ : ∀ m n, τ (m + n) = τ m ≫ τ n)
    (hrel : ∀ (U : Cᵒᵖ) (f g : U.unop ⟶ X), q.app U f = q.app U g ↔ ∃ n : ℤ, g = f ≫ τ n)
    (hfree : ∀ (U : C) (f : U ⟶ X) (n : ℤ), f ≫ τ n = f → n = 0) :
    ¬ IsWeakEquivalence (toUnit (nerve P.Elements)) := by
  choose rep hrep using fun p : P.Elements => hq p.1 p.2
  have huniq : ∀ (U : C) (f : U ⟶ X) (m n : ℤ), f ≫ τ m = f ≫ τ n → m = n := by
    intro U f m n h
    have h' : f ≫ τ (n - m) = f := by
      have : f ≫ τ (n + -m) = (f ≫ τ n) ≫ τ (-m) := by rw [hτ, Category.assoc]
      rw [sub_eq_add_neg, this, ← h, Category.assoc, ← hτ, add_neg_cancel, hτ₀, Category.comp_id]
    have := hfree U f _ h'
    omega
  have hex : ∀ {p p' : P.Elements} (φ : p ⟶ p'),
      ∃ n : ℤ, rep p' = (φ.1.unop ≫ rep p) ≫ τ n := by
    intro p p' φ
    refine (hrel p'.1 _ _).1 ?_
    refine (NatTrans.naturality_apply q φ.1 (rep p)).trans ?_
    rw [hrep, hrep]
    exact φ.2
  choose deg hdeg using @hex
  let Φ : P.Elements ⥤ SingleObj (Multiplicative ℤ) :=
    { obj := fun _ => SingleObj.star _
      map := fun φ => Multiplicative.ofAdd (deg φ)
      map_id := fun p => by
        have h : deg (𝟙 p) = 0 := by
          refine huniq _ (rep p) _ _ ?_
          have h := hdeg (𝟙 p)
          rw [hτ₀, Category.comp_id]
          exact (by simpa using h.symm)
        rw [h]
        rfl
      map_comp := fun {p p' p''} φ ψ => by
        have h : deg (φ ≫ ψ) = deg φ + deg ψ := by
          have hc : (φ ≫ ψ).1.unop = ψ.1.unop ≫ φ.1.unop := rfl
          refine huniq _ ((φ ≫ ψ).1.unop ≫ rep p) _ _ ?_
          rw [← hdeg (φ ≫ ψ), hdeg ψ, hdeg φ, hτ, hc]
          simp only [Category.assoc]
        rw [h]
        change Multiplicative.ofAdd (deg φ + deg ψ) =
          Multiplicative.ofAdd (deg ψ) * Multiplicative.ofAdd (deg φ)
        rw [← ofAdd_add, add_comm] }
  let p₀ : P.Elements := ⟨op X, q.app (op X) (𝟙 X)⟩
  have hp₀ : P.map (τ 1).op p₀.2 = p₀.2 := by
    refine (NatTrans.naturality_apply q (τ 1).op (𝟙 X)).symm.trans ?_
    refine ((hrel (op X) _ _).2 ⟨1, ?_⟩).symm
    change τ 1 ≫ 𝟙 X = 𝟙 X ≫ τ 1
    rw [Category.comp_id, Category.id_comp]
  let g₀ : p₀ ⟶ p₀ := ⟨(τ 1).op, hp₀⟩
  refine not_isWeakEquivalence_toUnit_nerve_of_map_ne_id Φ g₀ ?_
  obtain ⟨m, hm⟩ := (hrel (op X) (𝟙 X) (rep p₀)).1 (hrep p₀).symm
  have h : rep p₀ = (τ 1 ≫ rep p₀) ≫ τ (deg g₀) := hdeg g₀
  rw [hm] at h
  have h' : deg g₀ = -1 := by
    have e : (𝟙 X) ≫ τ m = (𝟙 X) ≫ τ (1 + m + deg g₀) := by
      rw [hτ, hτ]
      simpa only [Category.id_comp, Category.assoc] using h
    have := huniq _ _ _ _ e
    omega
  intro hΦ
  have : Multiplicative.ofAdd (deg g₀) = (1 : Multiplicative ℤ) := hΦ
  rw [h'] at this
  exact absurd (Multiplicative.ofAdd.injective this) (by decide)

/-- The colimit of a quotient of a representable presheaf of sets, regarded as a presheaf of
constant simplicial sets, is the point, hence weakly contractible. -/
theorem isWeakEquivalence_toUnit_colimit_of_surjective
    (hq : ∀ U, Function.Surjective (q.app U)) :
    IsWeakEquivalence (toUnit (colimit (P ⋙ Functor.const SimplexCategoryᵒᵖ))) := by
  let D : Cᵒᵖ ⥤ SSet.{0} := P ⋙ Functor.const SimplexCategoryᵒᵖ
  let pt : 𝟙_ SSet.{0} ⟶ D.obj (op X) :=
    { app := fun k => ↾fun _ => q.app (op X) (𝟙 X)
      naturality := fun k k' θ => by
        ext x
        rfl }
  let c : Cocone D :=
    { pt := 𝟙_ SSet.{0}
      ι := { app := fun U => toUnit _
             naturality := fun U V f => toUnit_unique _ _ } }
  have hc : IsColimit c :=
    { desc := fun s => pt ≫ s.ι.app (op X)
      fac := fun s U => by
        ext k a
        obtain ⟨f, rfl⟩ := hq U a
        have h := congrArg (fun φ : D.obj (op X) ⟶ s.pt => φ.app k (q.app (op X) (𝟙 X)))
          (s.w (f.op : op X ⟶ U))
        refine h.symm.trans ?_
        change (s.ι.app U).app k (P.map f.op (q.app (op X) (𝟙 X))) = _
        refine congrArg ((s.ι.app U).app k) ?_
        exact (NatTrans.naturality_apply q f.op (𝟙 X)).symm.trans
          (congrArg (q.app U) (Category.comp_id f))
      uniq := fun s m hm => by
        rw [← hm (op X)]
        change m = pt ≫ toUnit _ ≫ m
        rw [← Category.assoc, toUnit_unique (pt ≫ toUnit _) (𝟙 _), Category.id_comp] }
  have e : toUnit (colimit D) = (colimit.isoColimitCocone ⟨c, hc⟩).hom := toUnit_unique _ _
  rw [e]
  exact isWeakEquivalence_of_isIso _

end Torsor

end HigherCat
