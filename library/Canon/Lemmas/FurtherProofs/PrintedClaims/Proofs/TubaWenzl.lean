/-
The classification of Tuba and Wenzl for the orthogonal and symplectic groups and their fusion
rings, as printed.
-/
import Canon.KazhdanWenzl.BraidedCategorification.Proofs

/-!
# The classification of Tuba and Wenzl as printed

The library proves the classification of braided categories of orthogonal and symplectic type for
the groups `O(N)` and `Sp(N)`, for their fusion rings and for the formal group `O(∞)`.  The printed
claim is about the groups and the fusion rings only.  Here it stands on its own.

## Main results

* `FurtherProofs.tubaWenzl_classification`: the printed claim.
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl

namespace FurtherProofs

universe v u

-- The statement reads the morphisms of a category off `CategoryStruct`.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **Classification of braided categories of orthogonal and symplectic type** (Tuba and Wenzl).

All categories are braided categorifications over `ℂ` of a ring with a distinguished set.  Three
marked elements of the ring name objects `X`, `X₂`, `X₁₁`, which play the roles of the vector
representation and of the summands `[2]` and `[1, 1]` of `X ⊗ X`.  The braiding of `X` with itself
has the eigenvalues `a`, `b`, `c` when it acts by these scalars on `X₂`, on `X₁₁` and on the unit.

**(a) The representation rings.**  For the orthogonal group of `N × N` matrices, `3 ≤ N`, and for
the symplectic group of `2N × 2N` matrices, `2 ≤ N`:

1. every categorification has the eigenvalues `γ q`, `-γ q⁻¹`, `γ r⁻¹` for `γ = 1` or `γ = i`, a `q`
   that is `1`, `-1` or not a root of unity, and `r = q ^ (N - 1)`, or `r = -q ^ (N - 1)` with `N`
   odd, for the orthogonal group, `r = -q ^ (2 N + 1)` for the symplectic group;
2. each such triple occurs;
3. two categorifications with the same three eigenvalues, and with the same scalar `d(X)` if two of
   the eigenvalues are equal, are equivalent as braided categories, `X` going to `X'`;
4. if the eigenvalues of one are distinct, a second one is equivalent to it as a monoidal category
   exactly when its eigenvalues are, in the same order, the same ones, their inverses, their
   negatives or their negative inverses.

**(b) The fusion rings.**  Let `P` be one of the three sets of Young diagrams
`orthogonalLabels N M`, `orthoSymplecticLabels N M`, `symplecticLabels N M`, with all diagrams of
three boxes in it.  In the first case one more label `κ` is added that the one-box rule joins to
`[M - 1, 1, ..., 1]` of `N - 1` rows only; for `N > 3` the hook `[M, 1, ..., 1]` of `N - 1` rows is
one.  For the categorifications whose simple objects have these labels and obey the one-box rule:

1. the eigenvalues are as before for a triple with `q` a root of unity other than `1` and `-1`,
   `r` equal to `q ^ n` or `-q ^ n`, and `(q, r)` or `(-q, -r)` a parameter pair of the fusion
   category of `P`; there are finitely many such triples;
2. each of them occurs;
3. two categorifications with the same three eigenvalues and `q` neither `i` nor `-i` are equivalent
   as braided categories, `X` going to `X'`. -/
theorem tubaWenzl_classification :
    let eig : ∀ {A : Type 1} [Ring A] {B : Set A} {𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B},
        𝒞.C → 𝒞.C → 𝒞.C → ℂ → ℂ → ℂ → Prop :=
      fun {A} _ B 𝒞 X X₂ X₁₁ a b c =>
        (Nontrivial (X₂ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₂ = a • LinearMap.id) ∧
        (Nontrivial (X₁₁ ⟶ X ⊗ X) ∧ rSymbol ℂ X X X₁₁ = b • LinearMap.id) ∧
          Nontrivial (𝟙_ 𝒞.C ⟶ X ⊗ X) ∧ rSymbol ℂ X X (𝟙_ 𝒞.C) = c • LinearMap.id
    let marks : ∀ {A : Type 1} [Ring A] {B : Set A}
        (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B), A × A × A → 𝒞.C → 𝒞.C → 𝒞.C → Prop :=
      fun 𝒞 x X X₂ X₁₁ => 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧
        𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧ 𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁
    let classified : ∀ {A : Type 1} [Ring A], Set A → A × A × A → (ℂ → ℂ → ℂ → Prop) →
        (ℂ → ℂ → ℂ → Prop → Prop) → Prop :=
      fun {A} _ B x ok exc =>
        (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
          marks 𝒞 x X X₂ X₁₁ →
          ∃ q r γ : ℂ, ok q r γ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        (∀ q r γ : ℂ, ok q r γ →
          ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
            marks 𝒞 x X X₂ X₁₁ ∧ eig X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
          marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a b c →
          exc a b c (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')
    let monoidal : ∀ {A : Type 1} [Ring A], Set A → A × A × A → Prop :=
      fun {A} _ B x =>
        ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
          (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C)
          (a b c a' b' c' : ℂ), marks 𝒞 x X X₂ X₁₁ → marks 𝒞' x X' X₂' X₁₁' →
          eig X X₂ X₁₁ a b c → eig X' X₂' X₁₁' a' b' c' →
          a ≠ b → a ≠ c → b ≠ c → (IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔
            a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
              a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹)
    let allow : (ℂ → ℂ → Prop) → ℂ → ℂ → ℂ → Prop := fun R q r γ =>
      q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q) ∧ R q r
    let coincide : ℂ → ℂ → ℂ → Prop → Prop := fun a b c h => a = b ∨ a = c ∨ b = c → h
    let d₁ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    let d₂ : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
    let d₁₁ : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)
    let labelled : Set YoungDiagram → (∀ {A : Type 1} [Ring A], Set A → A × A × A → Prop) →
        Prop :=
      fun S claim =>
        ∀ (A : Type 1) [Ring A] (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C) (x : A × A × A), IsBoxRuleLabelling S X →
          marks 𝒞 x (X d₁) (X d₂) (X d₁₁) → claim B x
    let realised : Set YoungDiagram → (ℂ → ℂ → ℂ → Prop) → Prop := fun S ok =>
      ∀ q r γ : ℂ, ok q r γ →
        ∃ (A : Type 1) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B)
          (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling S X ∧
            eig (X d₁) (X d₂) (X d₁₁) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)
    let fusion : Set YoungDiagram → ℂ → ℂ → ℂ → Prop := fun S q r γ =>
      (γ = 1 ∨ γ = Complex.I) ∧ IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧
        (∃ n : ℤ, r = q ^ n ∨ r = -q ^ n) ∧
          (IsFusionParameter S q r ∨ IsFusionParameter S (-q) (-r))
    let differ : ℂ → ℂ → ℂ → Prop → Prop := fun a b _ _ => a ≠ b
    let threeBoxes : Set YoungDiagram → Prop := fun P =>
      ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ P
    let fused : Set YoungDiagram → Set YoungDiagram → Prop := fun P S =>
      {t : ℂ × ℂ × ℂ | fusion P t.1 t.2.1 t.2.2}.Finite ∧
        labelled S (fun B x => classified B x (fusion P) differ) ∧ realised S (fusion P)
    (∀ N : ℕ, 3 ≤ N →
      let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
        GrothendieckRing.mk E)
      classified B x (allow fun q r => r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) coincide ∧
        monoidal B x) ∧
    (∀ N : ℕ, 2 ≤ N →
      let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      let E : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
      let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
      let x := (GrothendieckRing.mk V,
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
        GrothendieckRing.mk E - 1)
      classified B x (allow fun q r => r = -q ^ (2 * N + 1)) coincide ∧ monoidal B x) ∧
    ∀ N M : ℕ,
      (let P := orthogonalLabels N M
       let K : Set YoungDiagram := {κ | κ ∉ P ∧ ∀ μ ∈ P, μ ⋖ κ ∨ κ ⋖ μ ↔
         μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 1 ∧ μ.colLen 0 = N - 1}
       threeBoxes P → K.Nonempty ∧ ∀ κ ∈ K, fused P (P ∪ {κ})) ∧
      (let P := orthoSymplecticLabels N M
       threeBoxes P → fused P P) ∧
      (let P := symplecticLabels N M
       threeBoxes P → fused P P) :=
  have h := TubaWenzl.classification_proved.{v, u}
  ⟨h.1, h.2.1, fun N M => ⟨fun h3 => ⟨((h.2.2.1 N M).1 h3).1, fun κ hκ =>
    (((h.2.2.1 N M).1 h3).2 κ hκ).imp_right
      (And.imp_left fun g A _ B 𝒞 X x hX hx => (g A B 𝒞 X x hX hx).1)⟩,
    fun h3 => ((h.2.2.1 N M).2.1 h3).imp_right
      (And.imp_left fun g A _ B 𝒞 X x hX hx => (g A B 𝒞 X x hX hx).1),
    fun h3 => ((h.2.2.1 N M).2.2 h3).imp_right
      (And.imp_left fun g A _ B 𝒞 X x hX hx => (g A B 𝒞 X x hX hx).1)⟩⟩

end FurtherProofs
