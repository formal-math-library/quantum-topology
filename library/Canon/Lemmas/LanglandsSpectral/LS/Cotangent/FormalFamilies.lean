import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalComplexes

/-!
# Families of modules in low degrees

A family in non-negative degrees shifted down by one splits into its term in degree minus one and
the rest; the family shifted up twice shifts down to the family shifted up once.

## Main definitions

* `LanglandsSpectral.connectiveFamily`, `LanglandsSpectral.negOneFamily`,
  `LanglandsSpectral.prependFamily`.
* `LanglandsSpectral.toNegOne`, `LanglandsSpectral.toTail`: the splitting.

## Main results

* `LanglandsSpectral.bijective_toTail_toNegOne`.
* `LanglandsSpectral.formalShift_prependFamily`.
-/

noncomputable section

universe u

open CategoryTheory

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- The family of a sequence of modules in non-negative degrees. -/
abbrev connectiveFamily (V : ℕ → ModuleCat.{u} R) : ℤ → ModuleCat.{u} R
  | Int.ofNat n => V n
  | Int.negSucc _ => ModuleCat.of R PUnit.{u + 1}

/-- The family of one module in degree minus one. -/
abbrev negOneFamily (A : ModuleCat.{u} R) : ℤ → ModuleCat.{u} R
  | Int.ofNat _ => ModuleCat.of R PUnit.{u + 1}
  | Int.negSucc 0 => A
  | Int.negSucc (_ + 1) => ModuleCat.of R PUnit.{u + 1}

/-- The sequence moved up by one. -/
abbrev prependFamily (V : ℕ → ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R PUnit.{u + 1}
  | n + 1 => V n

/-- The part in non-negative degrees of a shifted family. -/
def toTail (V : ℕ → ModuleCat.{u} R) : ∀ n : ℤ,
    formalShift (connectiveFamily V) n ⟶ connectiveFamily (fun i => V (i + 1)) n
  | Int.ofNat n => 𝟙 (V (n + 1))
  | Int.negSucc _ => 0

/-- The part in degree minus one of a shifted family. -/
def toNegOne (V : ℕ → ModuleCat.{u} R) : ∀ n : ℤ,
    formalShift (connectiveFamily V) n ⟶ negOneFamily (V 0) n
  | Int.ofNat _ => 0
  | Int.negSucc 0 => 𝟙 (V 0)
  | Int.negSucc (_ + 1) => 0

/-- **The shifted family splits.** -/
theorem bijective_toTail_toNegOne (V : ℕ → ModuleCat.{u} R) (n : ℤ) :
    Function.Bijective fun z => ((toTail V n).hom z, (toNegOne V n).hom z) := by
  match n with
  | Int.ofNat n =>
    exact ⟨fun a b h => congrArg Prod.fst h,
      fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩
  | Int.negSucc 0 =>
    exact ⟨fun a b h => congrArg Prod.snd h,
      fun p => ⟨p.2, Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _) rfl⟩⟩
  | Int.negSucc (n + 1) =>
    exact ⟨fun a b _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _,
      fun p => ⟨PUnit.unit, Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
        (Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩⟩

/-- **A sequence moved up shifts down to itself.** -/
theorem formalShift_prependFamily (V : ℕ → ModuleCat.{u} R) :
    formalShift (connectiveFamily (prependFamily V)) = connectiveFamily V :=
  funext fun n => match n with
    | Int.ofNat _ => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl

end LanglandsSpectral

end
