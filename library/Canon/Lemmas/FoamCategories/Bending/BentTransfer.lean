/-
Inverses of the bent crossing from lifts into a category of thin ladders.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.FoamCategories.Bending.BentWords
import Canon.Lemmas.FoamCategories.Bending.WebCategory
import Canon.Lemmas.FoamCategories.Foamation.RhoSquares
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# From lifts to inverses of the bent squares

If the bent crossing, caps and cups lift the elements of the bent squares, the inverses of these
elements descend to foams.

* `FoamCat.WebsFrom.embedding_exists_hom`, `FoamCat.WebsFrom.embedding_hom_eq`: foams as
  morphisms of formal sums.
* `FoamCat.exists_foamInverse_of_le`, `FoamCat.exists_foamInverse_of_ge`: lifts of the elements of
  the squares into thin ladders, with a sign on the crossing, give the inverses.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {o : Option (List ℕ)}

namespace WebsFrom

variable {x y z : WebsFrom k n o}

/-- Every morphism of one-term sums is the class of a foam. -/
theorem embedding_exists_hom (f : (Mat_.embedding (WebsFrom k n o)).obj x ⟶
    (Mat_.embedding (WebsFrom k n o)).obj y) :
    ∃ m hm, f = (Mat_.embedding (WebsFrom k n o)).map (hom m hm) := by
  obtain ⟨m, hm, e⟩ := exists_hom ((Mat_.embedding _).preimage f)
  exact ⟨m, hm, by rw [← e, Functor.map_preimage]⟩

/-- Classes of foams agree as morphisms of one-term sums exactly when the foams do. -/
theorem embedding_hom_eq {m m' : FoamCell k} {hm : m ∈ foamCells k n o x.word y.word}
    {hm' : m' ∈ foamCells k n o x.word y.word} :
    (Mat_.embedding (WebsFrom k n o)).map (hom m hm) =
        (Mat_.embedding (WebsFrom k n o)).map (hom m' hm') ↔
      FoamEq k n o x.word y.word m m' :=
  ⟨fun h => hom_eq_hom_iff.1 ((Mat_.embedding _).map_injective h),
    fun h => congrArg _ (hom_eq_hom_iff.2 h)⟩

/-- Composites of classes of foams in one-term sums. -/
theorem embedding_hom_comp {m m' : FoamCell k} (hm : m ∈ foamCells k n o x.word y.word)
    (hm' : m' ∈ foamCells k n o y.word z.word) :
    (Mat_.embedding (WebsFrom k n o)).map (hom m hm) ≫
        (Mat_.embedding (WebsFrom k n o)).map (hom m' hm') =
      (Mat_.embedding (WebsFrom k n o)).map (hom (m * m') (mul_mem_cells hm hm')) := by
  rw [← Functor.map_comp, hom_comp_hom]

/-- The identity of a one-term sum. -/
theorem embedding_id :
    𝟙 ((Mat_.embedding (WebsFrom k n o)).obj x) =
      (Mat_.embedding (WebsFrom k n o)).map (hom 1 (one_mem_cells o x.word)) := by
  rw [← id_eq_hom, CategoryTheory.Functor.map_id]

/-- Multiples of classes of foams in one-term sums. -/
theorem embedding_smul (c : k) {m : FoamCell k} (hm : m ∈ foamCells k n o x.word y.word) :
    c • (Mat_.embedding (WebsFrom k n o)).map (hom m hm) =
      (Mat_.embedding (WebsFrom k n o)).map (hom (c • m) (Submodule.smul_mem _ c hm)) :=
  rfl

/-- Sums of classes of foams in one-term sums. -/
theorem embedding_add {m m' : FoamCell k} (hm : m ∈ foamCells k n o x.word y.word)
    (hm' : m' ∈ foamCells k n o x.word y.word) :
    (Mat_.embedding (WebsFrom k n o)).map (hom m hm) +
        (Mat_.embedding (WebsFrom k n o)).map (hom m' hm') =
      (Mat_.embedding (WebsFrom k n o)).map (hom (m + m') (add_mem hm hm')) :=
  rfl

/-- The zero morphism of one-term sums. -/
theorem embedding_zero :
    (0 : (Mat_.embedding (WebsFrom k n o)).obj x ⟶ (Mat_.embedding (WebsFrom k n o)).obj y) =
      (Mat_.embedding (WebsFrom k n o)).map (hom 0 (zero_mem _)) :=
  rfl

/-- Finite sums of classes of foams in one-term sums. -/
theorem embedding_sum {ι : Type*} (s : Finset ι) {m : ι → FoamCell k}
    (hm : ∀ i ∈ s, m i ∈ foamCells k n o x.word y.word)
    {f : ι → ((Mat_.embedding (WebsFrom k n o)).obj x ⟶ (Mat_.embedding (WebsFrom k n o)).obj y)}
    (hf : ∀ i (hi : i ∈ s), f i = (Mat_.embedding (WebsFrom k n o)).map (hom (m i) (hm i hi))) :
    ∑ i ∈ s, f i =
      (Mat_.embedding (WebsFrom k n o)).map (hom (∑ i ∈ s, m i) (sum_mem hm)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, hf j (Finset.mem_insert_self _ _),
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)), embedding_add]
    exact embedding_hom_eq.2 (.of_eq (Finset.sum_insert hj).symm)

end WebsFrom

section Transfer

variable {I : Type w} {Γ : Quiver.{v} I} {ν : Multiset I} {Λ : Type} [DecidableEq Λ]
  {col : Λ → I} [IsDomain k] (c d : I) (x y : ℕ → Λ) (a b : ℕ) (hcd : c ≠ d)
  (hone : Nat.card (Γ.Hom c d) = 1) (hnone : Nat.card (Γ.Hom d c) = 0)
  (hN : Multiset.card ν = a + b) (hx : ∀ i < a, col (x i) = c) (hy : ∀ j < b, col (y j) = d)
  (hxy : IsBlockPair x y a b) {eS eB eW : Naming ν col}
  {w₁ w₂ w₀ : WebsFrom k n o} {T : Mat_ (WebsFrom k n o)}
  {ρ : KLRAlgebra (orientedDatum (k := k) Γ) ν →ₐ[k] End T}
  {ι₁ : (Mat_.embedding (WebsFrom k n o)).obj w₁ ⟶ T}
  {π₁ : T ⟶ (Mat_.embedding (WebsFrom k n o)).obj w₁}
  {ι₂ : (Mat_.embedding (WebsFrom k n o)).obj w₂ ⟶ T}
  {π₂ : T ⟶ (Mat_.embedding (WebsFrom k n o)).obj w₂}
  {ι₀ : (Mat_.embedding (WebsFrom k n o)).obj w₀ ⟶ T}
  {π₀ : T ⟶ (Mat_.embedding (WebsFrom k n o)).obj w₀}
  {P₁ P₂ P₀ : KLRAlgebra (orientedDatum (k := k) Γ) ν} {σ : FoamCell k} {s : k}
include hcd hone hnone hN hx hy hxy

/-- **The inverse in foams for `0 < b ≤ a`.** -/
theorem exists_foamInverse_of_le (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (hb : 0 < b) (hab : b ≤ a)
    (h₁ : IsRetractAt ρ ι₁ π₁ P₁) (h₂ : IsRetractAt ρ ι₂ π₂ P₂) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks a b) P₁) (hP₂ : IsProjector eB (backBlocks a b) P₂)
    (hP₀ : IsProjector eW (weightBlocks a b) P₀) {C : ℕ → FoamCell k} {U : FoamCell k}
    (hs : s * s = 1) (hσm : σ ∈ foamCells k n o w₁.word w₂.word)
    (hCm : ∀ m, C m ∈ foamCells k n o w₁.word w₀.word)
    (hUm : U ∈ foamCells k n o w₀.word w₁.word)
    (hσ : Lifts ρ ι₁ ι₂ (crossElt Γ ν a b)
      (s • (Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom σ hσm)))
    (hcap : ∀ m < a - b, Lifts ρ ι₁ ι₀ (capElt Γ eS.seq ⟨0, by omega⟩ a b m)
      ((Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom (C m) (hCm m))))
    (hcup : Lifts ρ ι₀ ι₁ (tauWord _ (leftWord 0 b))
      ((Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom U hUm))) :
    ∃ (ψ : FoamCell k) (φ : ℕ → FoamCell k),
      ψ ∈ foamCells k n o w₂.word w₁.word ∧
      (∀ l, φ l ∈ foamCells k n o w₀.word w₁.word) ∧
      FoamEq k n o w₁.word w₁.word (σ * ψ + ∑ l ∈ Finset.range (a - b), C l * φ l) 1 ∧
      FoamEq k n o w₂.word w₂.word (ψ * σ) 1 ∧
      (∀ l < a - b, FoamEq k n o w₂.word w₀.word (ψ * C l) 0) ∧
      (∀ l < a - b, FoamEq k n o w₀.word w₂.word (φ l * σ) 0) ∧
      (∀ l < a - b, ∀ l' < a - b,
        FoamEq k n o w₀.word w₀.word (φ l * C l') (if l' = l then 1 else 0)) ∧
      (b < a → FoamEq k n o w₀.word w₁.word (φ (a - b - 1)) ((-1 : k) ^ b • U)) := by
  obtain ⟨ψ, φ, t₀, t₁, t₂, t₃, t₄, t₅⟩ := exists_squareInverse_of_le c d x y a b hcd hone hnone
    hN hx hy hxy hS hB hW hb hab h₁ h₂ h₀ hP₁ hP₂ hP₀ hσ hcap hcup
  obtain ⟨g, hg, rfl⟩ := WebsFrom.embedding_exists_hom ψ
  choose f hf ef using fun l => WebsFrom.embedding_exists_hom (φ l)
  refine ⟨s • g, f, Submodule.smul_mem _ _ hg, hf, ?_, ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl l' hl' => ?_, fun hlt => ?_⟩
  · rw [WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp,
      WebsFrom.embedding_sum (m := fun l => C l * f l) (Finset.range (a - b))
        (fun l _ => mul_mem_cells (hCm l) (hf l))
        (fun l _ => by rw [ef, WebsFrom.embedding_hom_comp]),
      WebsFrom.embedding_add, WebsFrom.embedding_id] at t₅
    simpa only [smul_mul_assoc, mul_smul_comm] using WebsFrom.embedding_hom_eq.1 t₅
  · rw [WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp, WebsFrom.embedding_id] at t₁
    simpa only [smul_mul_assoc, mul_smul_comm] using WebsFrom.embedding_hom_eq.1 t₁
  · have e := t₂ l hl
    rw [WebsFrom.embedding_hom_comp, WebsFrom.embedding_zero] at e
    simpa only [smul_mul_assoc, smul_zero] using (WebsFrom.embedding_hom_eq.1 e).smul s
  · have e := t₃ l hl
    rw [ef, WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp, WebsFrom.embedding_zero] at e
    simpa only [mul_smul_comm, smul_zero, smul_smul, hs, one_smul] using
      (WebsFrom.embedding_hom_eq.1 e).smul s
  · have e := t₄ l' hl' l hl
    rw [ef, WebsFrom.embedding_hom_comp] at e
    split_ifs at e ⊢
    · rw [WebsFrom.embedding_id] at e
      exact WebsFrom.embedding_hom_eq.1 e
    · rw [WebsFrom.embedding_zero] at e
      exact WebsFrom.embedding_hom_eq.1 e
  · have e := t₀ (a - b - 1) (by omega)
    rw [ef, WebsFrom.embedding_smul] at e
    exact WebsFrom.embedding_hom_eq.1 e

/-- **The inverse in foams for `0 < a ≤ b`.** -/
theorem exists_foamInverse_of_ge (hS : IsSplitWord eS x y a b) (hB : IsBackWord eB x y a b)
    (hW : IsWeightWord eW x y a b) (ha : 0 < a) (hab : a ≤ b)
    (h₁ : IsRetractAt ρ ι₁ π₁ P₁) (h₂ : IsRetractAt ρ ι₂ π₂ P₂) (h₀ : IsRetractAt ρ ι₀ π₀ P₀)
    (hP₁ : IsProjector eS (splitBlocks a b) P₁) (hP₂ : IsProjector eB (backBlocks a b) P₂)
    (hP₀ : IsProjector eW (weightBlocks a b) P₀) {U : ℕ → FoamCell k} {C : FoamCell k}
    (hs : s * s = 1) (hσm : σ ∈ foamCells k n o w₁.word w₂.word)
    (hUm : ∀ m, U m ∈ foamCells k n o w₀.word w₂.word)
    (hCm : C ∈ foamCells k n o w₂.word w₀.word)
    (hσ : Lifts ρ ι₁ ι₂ (crossElt Γ ν a b)
      (s • (Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom σ hσm)))
    (hcup : ∀ m < b - a, Lifts ρ ι₀ ι₂ (unitElt Γ eB.seq ⟨a + b - 1, by omega⟩ a b m)
      ((Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom (U m) (hUm m))))
    (hcap : Lifts ρ ι₂ ι₀
      (tauWord _ (leftWord 0 (b - 1)) * tauWord _ (leftWord (b - 1) a))
      ((Mat_.embedding (WebsFrom k n o)).map (WebsFrom.hom C hCm))) :
    ∃ (ψ : FoamCell k) (χ : ℕ → FoamCell k),
      ψ ∈ foamCells k n o w₂.word w₁.word ∧
      (∀ l, χ l ∈ foamCells k n o w₂.word w₀.word) ∧
      FoamEq k n o w₁.word w₁.word (σ * ψ) 1 ∧
      FoamEq k n o w₂.word w₂.word (ψ * σ + ∑ l ∈ Finset.range (b - a), χ l * U l) 1 ∧
      (∀ l < b - a, FoamEq k n o w₁.word w₀.word (σ * χ l) 0) ∧
      (∀ l < b - a, FoamEq k n o w₀.word w₁.word (U l * ψ) 0) ∧
      (∀ l < b - a, ∀ l' < b - a,
        FoamEq k n o w₀.word w₀.word (U l' * χ l) (if l' = l then 1 else 0)) ∧
      (a < b → FoamEq k n o w₂.word w₀.word (χ (b - a - 1)) ((-1 : k) ^ (b - 1) • C)) := by
  obtain ⟨ψ, χ, t₀, t₁, t₂, t₃, t₄, t₅⟩ := exists_squareInverse_of_ge c d x y a b hcd hone hnone
    hN hx hy hxy hS hB hW ha hab h₁ h₂ h₀ hP₁ hP₂ hP₀ hσ hcup hcap
  obtain ⟨g, hg, rfl⟩ := WebsFrom.embedding_exists_hom ψ
  choose f hf ef using fun l => WebsFrom.embedding_exists_hom (χ l)
  refine ⟨s • g, f, Submodule.smul_mem _ _ hg, hf, ?_, ?_, fun l hl => ?_, fun l hl => ?_,
    fun l hl l' hl' => ?_, fun hlt => ?_⟩
  · rw [WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp, WebsFrom.embedding_id] at t₁
    simpa only [smul_mul_assoc, mul_smul_comm] using WebsFrom.embedding_hom_eq.1 t₁
  · rw [WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp,
      WebsFrom.embedding_sum (m := fun l => f l * U l) (Finset.range (b - a))
        (fun l _ => mul_mem_cells (hf l) (hUm l))
        (fun l _ => by rw [ef, WebsFrom.embedding_hom_comp]),
      WebsFrom.embedding_add, WebsFrom.embedding_id] at t₅
    simpa only [smul_mul_assoc, mul_smul_comm] using WebsFrom.embedding_hom_eq.1 t₅
  · have e := t₂ l hl
    rw [ef, WebsFrom.embedding_smul, WebsFrom.embedding_hom_comp, WebsFrom.embedding_zero] at e
    simpa only [smul_mul_assoc, smul_zero, smul_smul, hs, one_smul] using
      (WebsFrom.embedding_hom_eq.1 e).smul s
  · have e := t₃ l hl
    rw [WebsFrom.embedding_hom_comp, WebsFrom.embedding_zero] at e
    simpa only [mul_smul_comm, smul_zero] using (WebsFrom.embedding_hom_eq.1 e).smul s
  · have e := t₄ l' hl' l hl
    rw [ef, WebsFrom.embedding_hom_comp] at e
    split_ifs at e ⊢
    · rw [WebsFrom.embedding_id] at e
      exact WebsFrom.embedding_hom_eq.1 e
    · rw [WebsFrom.embedding_zero] at e
      exact WebsFrom.embedding_hom_eq.1 e
  · have e := t₀ (b - a - 1) (by omega)
    rw [ef, WebsFrom.embedding_smul] at e
    exact WebsFrom.embedding_hom_eq.1 e

end Transfer

end FoamCat
