import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.KazhdanWenzl.PowerEquivalence
import Canon.Lemmas.KazhdanWenzl.PowerMatch
import Canon.Lemmas.KazhdanWenzl.YoungLabels

/-!
# Hecke data of an object of a tensor category, and the equivalence they give

Let `q` be a generic parameter of a field `k` and `n ≥ 1`. An object `X` of a `k`-linear
monoidal category has *Hecke data* `(n, q, θ)` (`KazhdanWenzl.HeckeDatum`) when

* the Hecke algebras `H_m(q)` map onto the endomorphism algebras of the tensor powers of `X`,
  the generators going to `q - (1 + q) e` for one endomorphism `e` of `X ⊗ X` placed on two
  neighbouring factors, with kernel the elements that act by zero on the Specht modules of
  the Young diagrams with `m` cells and at most `n` rows;
* the unit object is a retract of the `n`-th tensor power, through morphisms `ν`, `ν'` whose
  composite `ν' ≫ ν` is the image of the elements of `H_n(q)` that act as the identity on the
  Specht module of the label `c` (the column with `n` cells) and by zero on the others;
* `(X ⊗ ν) ≫ φ b = θ (ν ⊗ X)` for a fixed element `b` of `H_(n+1)(q)` (the product of the
  generators);
* tensor powers with exponents not congruent modulo `n` have no nonzero morphisms between
  them, and every simple object is a retract of a tensor power.

`KazhdanWenzl.HeckeDatum.isTensorEquivalent`: two semisimple multitensor categories with
objects that have the same Hecke data, `θ ≠ 0`, are tensor equivalent. So the triple
`(n, q, θ)` is a complete invariant.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat HeckeAlgebraB HeckeAlgebraB.Seminormal

universe w v u v' u'

variable {k : Type w} [Field k] {q : k}

/-- **Hecke data.** The object `X` has Hecke data `(n, q, θ)`, with respect to the label `c`
of level `n` and the element `b` of the Hecke algebra on `n + 1` strands: the Hecke algebras
with the generic parameter `q` map onto the endomorphism algebras of the tensor powers of `X`
by `T i ↦ q - (1 + q) e` with an endomorphism `e` of `X ⊗ X` placed on the factors `i + 1`,
`i + 2`, with kernel the elements that act by zero on the Specht modules of the diagrams with
at most `n` rows; the unit object is a retract of the `n`-th tensor power through `ν`, `ν'`
with `ν' ≫ ν` the image of every element that acts as the identity on the Specht module of `c`
and by zero on the others; `(X ⊗ ν) ≫ φ b = θ (ν ⊗ X)`; tensor powers with exponents not
congruent modulo `n` have no nonzero morphisms between them; and every simple object is a
retract of a tensor power. -/
structure HeckeDatum (hgen : IsGeneric q) (n : ℕ) (c : YDn n n)
    (b : HeckeAlgebraB k (q - 1) q (n + 1)) (θ : k)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) : Prop where
  /-- The Hecke homomorphisms and the retraction of the unit object. -/
  exists_hom : ∃ (e : X ⊗ X ⟶ X ⊗ X)
      (φ : ∀ m, HeckeAlgebraB k (q - 1) q m →ₐ[k] End (lpow X m))
      (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C),
      (∀ m, Function.Surjective (φ m)) ∧
      (∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
        q • 𝟙 (lpow X m) - (1 + q) • ePlace e m i) ∧
      (∀ (m : ℕ) (x : HeckeAlgebraB k (q - 1) q m),
        φ m x = 0 ↔ ∀ (μ : YDn n m) (v : Specht hgen μ.toYD), x • v = 0) ∧
      ν ≫ ν' = 𝟙 (𝟙_ C) ∧
      (∀ z : HeckeAlgebraB k (q - 1) q n, (∀ v : Specht hgen c.toYD, z • v = v) →
        (∀ μ : YDn n n, μ ≠ c → ∀ v : Specht hgen μ.toYD, z • v = 0) → ν' ≫ ν = φ n z) ∧
      shiftL (b := 0) (b' := n) ν ≫ φ (n + 1) b = θ • ν ▷ X
  /-- Tensor powers with exponents not congruent modulo `n` have no nonzero morphisms. -/
  hom_eq_zero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0
  /-- Every simple object is a retract of a tensor power. -/
  retract : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m))

namespace HeckeDatum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']

/-- For a label of level `m` there is an element of the Hecke algebra that acts as the
identity on its Specht module and by zero on the Specht modules of the other labels. -/
theorem exists_smul_eq (hgen : IsGeneric q) {n m : ℕ} (c : YDn n m) :
    ∃ z : HeckeAlgebraB k (q - 1) q m, (∀ v : Specht hgen c.toYD, z • v = v) ∧
      ∀ μ : YDn n m, μ ≠ c → ∀ v : Specht hgen μ.toYD, z • v = 0 := by
  classical
  obtain ⟨z, hz⟩ := Specht.action_surjective hgen m
    (Pi.single c.toYD (1 : Module.End k (Specht hgen c.toYD)))
  refine ⟨z, fun v => ?_, fun μ hμ v => ?_⟩
  · have h := congrFun hz c.toYD
    rw [Pi.single_eq_same] at h
    have h' := congrArg (fun f : Module.End k (Specht hgen c.toYD) => f v) h
    exact h'
  · have hne : μ.toYD ≠ c.toYD := fun h => hμ (YDn.toYD_injective n m h)
    have h := congrFun hz μ.toYD
    rw [Pi.single_eq_of_ne hne] at h
    have h' := congrArg (fun f : Module.End k (Specht hgen μ.toYD) => f v) h
    exact h'

/-- **The Hecke data determine the category.** Two semisimple multitensor categories with
objects `X`, `X'` that have the same Hecke data `(n, q, θ)`, `n ≥ 1` and `θ ≠ 0`, are tensor
equivalent. -/
theorem isTensorEquivalent [IsMultitensor k C] [IsSemisimple C] [IsMultitensor k C']
    [IsSemisimple C'] {X : C} {X' : C'} {hgen : IsGeneric q} {n : ℕ} (hn : 0 < n)
    {c : YDn n n} {b : HeckeAlgebraB k (q - 1) q (n + 1)} {θ : k} (hθ : θ ≠ 0)
    (h : HeckeDatum hgen n c b θ X) (h' : HeckeDatum hgen n c b θ X') :
    IsTensorEquivalent k C C' := by
  obtain ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, hb⟩ := h.exists_hom
  obtain ⟨e', φ', μ, μ', hφ', hT', hker', hμ, hz', hb'⟩ := h'.exists_hom
  obtain ⟨z, hz1, hz0⟩ := exists_smul_eq hgen c
  obtain ⟨Φ, -, -, -⟩ := exists_powerIso_of_hecke (e := e) (e' := e') hgen.one_add_ne_zero hn
    φ φ' hφ hφ' hT hT' (fun m x => (hker m x).trans (hker' m x).symm) hν hμ h.hom_eq_zero
    h'.hom_eq_zero z (hz z hz1 hz0) (hz' z hz1 hz0) b hθ hb hb'
  exact Φ.isTensorEquivalent h.retract h'.retract

end HeckeDatum

end KazhdanWenzl
