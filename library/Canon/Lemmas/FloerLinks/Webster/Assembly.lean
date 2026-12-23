import Canon.FoamCategories.Webster.Decategorification
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.FloerLinks.Webster.LinkHomology
import Canon.Lemmas.FloerLinks.Webster.NegativeCrossingClass
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing

/-!
# Webster's theorem from its inputs

Webster's categorification theorem follows from: the existence and exactness of the functors of
diagrams, their behaviour under isotopy and stacking, the existence of the data of the ribbon
element and of the colours, the properties of classes, the values of the slices on classes with
the positive crossing an equivalence, and boundedness for minuscule colours.

## Main results

* `FloerLinks.Webster.webster_categorification_of_inputs`
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : Type v) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- The functor of every diagram exists and every such functor is exact and graded. -/
abbrev HasDiagramFunctors : Prop :=
  ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
    (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
      ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ

/-- Diagrams of isotopic tangles have isomorphic functors. -/
abbrev HasIsotopyInvariance : Prop :=
  ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V] (obj : (I → ℕ) → V),
    Function.Bijective obj →
    ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T T' : Diagram r s)
      Φ Φ', IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
      T.Isotopic obj T' → Nonempty (Φ ≅ Φ')

/-- The composite of the functors of two diagrams is that of their stack. -/
abbrev HasStacking : Prop :=
  ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) Φ Φ',
    IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
    IsDiagramFunctor C D Q w (T.append T') (Φ ⋙ Φ')

/-- The functor of a positive crossing is an equivalence. -/
abbrev HasCrossingEquivalences : Prop :=
  ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))),
    IsPositiveCrossing C D Q (labels C w r) i Φ → Φ.IsEquivalence

variable {C w} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

/-- Every object has exactly one class, every element is a class and classes add up on exact
triangles. -/
abbrev HasClasses : Prop :=
  ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
    (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
    (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
    ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
      (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
      IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
      IsClass Q D col Z z → y = x + z

/-- Positive crossings, cups and caps map classes by their Reshetikhin–Turaev maps. -/
abbrev HasSliceClasses : Prop :=
  (∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))),
    IsPositiveCrossing C D Q (labels C w r) i Φ →
      MapsClasses Q D col (.positive r i (.nil _)) Φ) ∧
  (∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w r)),
    IsCup C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cup r j h (.nil _)) Φ) ∧
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j))),
    IsCap C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cap r j h (.nil _)) Φ

/-- With minuscule colours the homology of a link lives in finitely many bidegrees. -/
abbrev HasMinusculeBound : Prop :=
  ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
    L.IsColouredBy {μ | col.IsMinuscule μ} →
      {p : ℤ × ℤ | ¬Subsingleton (linkHomology C w Q D L hΦ p.1 p.2)}.Finite

omit hC hN S col in
/-- **Webster's theorem from its inputs.** -/
theorem webster_categorification_of_inputs (hS : C.IsSimple) (hN : C.IsNormalized)
    (hD : (D : ℤ) = C.index)
    (hfun : HasDiagramFunctors C k Q w D) (hiso : HasIsotopyInvariance C k Q w D)
    (hstack : HasStacking C k Q w D) (hequiv : HasCrossingEquivalences C k Q w D)
    (hdata : ∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w))
    (hclass : ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      HasClasses k Q D col ∧ HasSliceClasses k Q D col ∧ HasMinusculeBound k Q D col) :
    ((∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
        (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
          ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ) ∧
      ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V]
        (obj : (I → ℕ) → V), Function.Bijective obj →
        (∀ {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (s : Fin m → (I → ℕ) × Bool)
            (f : Tangle obj r s), ∃ T : Diagram r s, T.Draws obj f) ∧
        (∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
            (T T' : Diagram r s) Φ Φ', IsDiagramFunctor C D Q w T Φ →
            IsDiagramFunctor C D Q w T' Φ' → T.Isotopic obj T' → Nonempty (Φ ≅ Φ')) ∧
        ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
          {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) (U : Diagram r t)
          Φ Φ' Ψ, IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
          IsDiagramFunctor C D Q w U Ψ → U.Isotopic obj (T.append T') →
          Nonempty (Ψ ≅ Φ ⋙ Φ')) ∧
    (∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w)) ∧
    ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      ((∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
          (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
          (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
          ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
            (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
            IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
            IsClass Q D col Z z → y = x + z) ∧
        ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s)
          Φ, IsDiagramFunctor C D Q w T Φ → ∀ X x, IsClass Q D col X x →
          IsClass Q D col (Φ.obj X) (rtMap col T x)) ∧
      ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
        let H (i j : ℤ) := linkHomology C w Q D L hΦ i j
        (∀ i j, Module.Finite k (H i j)) ∧
        (∀ i, {j | ¬Subsingleton (H i j)}.Finite) ∧ (∀ j, {i | ¬Subsingleton (H i j)}.Finite) ∧
        (∀ j, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) =
          QSeries.coeff (linkInvariant col L) j) ∧
        (L.IsColouredBy {μ | col.IsMinuscule μ} →
          {p : ℤ × ℤ | ¬Subsingleton (H p.1 p.2)}.Finite) := by
  refine ⟨⟨@hfun, fun V _ _ _ obj hobj => ⟨fun r s f => Diagram.exists_draws hobj f,
    fun T T' => hiso V obj hobj T T',
    fun T T' U Φ Φ' Ψ hΦ hΦ' hΨ hU => hiso V obj hobj U _ Ψ _ hΨ (hstack T T' Φ Φ' hΦ hΦ') hU⟩⟩,
    hdata, fun S col => ?_⟩
  obtain ⟨hcl, ⟨hpos, hcup, hcap⟩, hmin⟩ := hclass S col
  have hmap : ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
      {T : Diagram r s} {Φ}, IsDiagramFunctor C D Q w T Φ → MapsClasses Q D col T Φ := fun hΦ =>
    isClass_rtMap_of_slices (col := col) @hpos
      (fun r i Ψ hΨ => mapsClasses_negative r i (fun X => ((hcl r).1 X).exists)
        (fun X x y hx hy => ((hcl _).1 X).unique hx hy) (hequiv r i) (hpos r i) hΨ)
      @hcup @hcap hΦ
  refine ⟨⟨@hcl, fun T Φ hΦ => hmap hΦ⟩, fun L Φ hΦ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := linkHomology_degreewise_finite L hΦ
  exact ⟨h1, h2, h3, euler_linkHomology hD L hΦ (hmap hΦ),
    fun hL => hmin L Φ hΦ hL⟩

end FloerLinks.Webster
