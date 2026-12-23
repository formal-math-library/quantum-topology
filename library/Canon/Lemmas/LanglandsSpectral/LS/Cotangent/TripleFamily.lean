import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SingleDegree

/-!
# Splitting families of modules

A family in degrees `-1`, `0`, `1` splits into its term in degree minus one and the rest, and a
family in non-negative degrees into its lowest term and the rest.

## Main definitions

* `LanglandsSpectral.tripleFamily`, with `tripleToNegOne` and `tripleToTail`.
* `LanglandsSpectral.headMap`, `LanglandsSpectral.restMap`.

## Main results

* `LanglandsSpectral.bijective_tripleToNegOne_tripleToTail`.
* `LanglandsSpectral.bijective_headMap_restMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- The sequence of two modules in degrees zero and one. -/
abbrev pairSequence (L₀ L₁ : ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => L₀
  | 1 => L₁
  | _ + 2 => ModuleCat.of R PUnit.{u + 1}

/-- The family of three modules in degrees minus one, zero and one. -/
abbrev tripleFamily (Lm L₀ L₁ : ModuleCat.{u} R) : ℤ → ModuleCat.{u} R
  | Int.ofNat n => pairSequence L₀ L₁ n
  | Int.negSucc n => negOneFamily Lm (Int.negSucc n)

/-- The part of a triple in degree minus one. -/
def tripleToNegOne (Lm L₀ L₁ : ModuleCat.{u} R) : ∀ n : ℤ,
    tripleFamily Lm L₀ L₁ n ⟶ negOneFamily Lm n
  | Int.ofNat _ => 0
  | Int.negSucc 0 => 𝟙 Lm
  | Int.negSucc (_ + 1) => 𝟙 _

/-- The part of a triple in non-negative degrees. -/
def tripleToTail (Lm L₀ L₁ : ModuleCat.{u} R) : ∀ n : ℤ,
    tripleFamily Lm L₀ L₁ n ⟶ connectiveFamily (pairSequence L₀ L₁) n
  | Int.ofNat _ => 𝟙 _
  | Int.negSucc _ => 0

/-- **The triple splits.** -/
theorem bijective_tripleToNegOne_tripleToTail (Lm L₀ L₁ : ModuleCat.{u} R) (n : ℤ) :
    Function.Bijective fun z =>
      ((tripleToNegOne Lm L₀ L₁ n).hom z, (tripleToTail Lm L₀ L₁ n).hom z) := by
  match n with
  | Int.ofNat n =>
    exact ⟨fun a b h => congrArg Prod.snd h,
      fun p => ⟨p.2, Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) rfl⟩⟩
  | Int.negSucc 0 =>
    exact ⟨fun a b h => congrArg Prod.fst h,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩
  | Int.negSucc (n + 1) =>
    exact ⟨fun a b h => congrArg Prod.fst h,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩

/-- Maps of sequences, on the families in non-negative degrees. -/
def connectiveMap {V W : ℕ → ModuleCat.{u} R} (f : ∀ n, V n ⟶ W n) : ∀ n : ℤ,
    connectiveFamily V n ⟶ connectiveFamily W n
  | Int.ofNat n => f n
  | Int.negSucc _ => 𝟙 _

/-- Maps of sequences, on the sequences moved up by one. -/
def prependMap {V W : ℕ → ModuleCat.{u} R} (f : ∀ n, V n ⟶ W n) : ∀ n : ℕ,
    prependFamily V n ⟶ prependFamily W n
  | 0 => 𝟙 _
  | n + 1 => f n

/-- The lowest term of a sequence. -/
def headMap (V : ℕ → ModuleCat.{u} R) : ∀ n : ℕ, V n ⟶ zeroSequence (V 0) n
  | 0 => 𝟙 _
  | _ + 1 => 0

/-- The terms of a sequence above the lowest. -/
def restMap (V : ℕ → ModuleCat.{u} R) : ∀ n : ℕ, V n ⟶ prependFamily (fun i => V (i + 1)) n
  | 0 => 0
  | _ + 1 => 𝟙 _

/-- **A sequence splits into its lowest term and the rest.** -/
theorem bijective_headMap_restMap (V : ℕ → ModuleCat.{u} R) (n : ℕ) :
    Function.Bijective fun z => ((headMap V n).hom z, (restMap V n).hom z) := by
  match n with
  | 0 =>
    exact ⟨fun a b h => congrArg Prod.fst h,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩
  | n + 1 =>
    exact ⟨fun a b h => congrArg Prod.snd h,
      fun p => ⟨p.2, Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) rfl⟩⟩

/-- Splittings of sequences split the families in non-negative degrees. -/
theorem bijective_connectiveMap {U A B : ℕ → ModuleCat.{u} R} (l : ∀ n, U n ⟶ A n)
    (r : ∀ n, U n ⟶ B n) (h : ∀ n, Function.Bijective fun z => ((l n).hom z, (r n).hom z))
    (n : ℤ) :
    Function.Bijective fun z => ((connectiveMap l n).hom z, (connectiveMap r n).hom z) := by
  match n with
  | Int.ofNat n => exact h n
  | Int.negSucc n =>
    exact ⟨fun a b e => congrArg Prod.fst e,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩

/-- Splittings of sequences split the sequences moved up by one. -/
theorem bijective_prependMap {U A B : ℕ → ModuleCat.{u} R} (l : ∀ n, U n ⟶ A n)
    (r : ∀ n, U n ⟶ B n) (h : ∀ n, Function.Bijective fun z => ((l n).hom z, (r n).hom z))
    (n : ℕ) :
    Function.Bijective fun z => ((prependMap l n).hom z, (prependMap r n).hom z) := by
  match n with
  | 0 =>
    exact ⟨fun a b e => congrArg Prod.fst e,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩
  | n + 1 => exact h n

end LanglandsSpectral

end
