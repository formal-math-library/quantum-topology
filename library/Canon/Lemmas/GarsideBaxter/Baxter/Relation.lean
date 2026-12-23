import Canon.GarsideBaxter.GrothendieckRing
import Canon.Lemmas.GarsideBaxter.Baxter.LCharacter
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul

/-!
# Relations in the Grothendieck ring from q-characters

Classes and q-characters send tensor products to products and the q-character is an injective
map of the Grothendieck ring, so an identity between q-characters gives one between classes.

## Main statements

* `GarsideBaxter.Baxter.lCharacterMul_three_term`
* `GarsideBaxter.Baxter.grothendieckMul_three_term`
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lCharacterMul lClass grothendieckGroup grothendieckMul grothendieckClass)

/-- A three-term identity between ℓ-weights gives one between the functions translated by them. -/
theorem lCharacterMul_three_term {I : Type} [Fintype I] {A B Ψ P Ψ₁ N Ψ₂ : I → PowerSeries ℂ}
    (hA : ∀ i, constantCoeff (A i) ≠ 0) (hB : ∀ i, constantCoeff (B i) ≠ 0)
    (hΨ : ∀ i, constantCoeff (Ψ i) ≠ 0) (hP : ∀ i, constantCoeff (P i) ≠ 0)
    (hΨ₁ : ∀ i, constantCoeff (Ψ₁ i) ≠ 0) (hN : ∀ i, constantCoeff (N i) ≠ 0)
    (hΨ₂ : ∀ i, constantCoeff (Ψ₂ i) ≠ 0) (h₁ : A * Ψ = P * Ψ₁) (h₂ : B * Ψ = N * Ψ₂)
    (d : (I → PowerSeries ℂ) → ℤ) :
    lCharacterMul (lClass A + lClass B) (lCharacterMul (lClass Ψ) d) =
      lCharacterMul (lClass P) (lCharacterMul (lClass Ψ₁) d) +
        lCharacterMul (lClass N) (lCharacterMul (lClass Ψ₂) d) := by
  rw [lCharacterMul_lClass_add hA hB, lCharacterMul_lClass_mul hA hΨ,
    lCharacterMul_lClass_mul hB hΨ, lCharacterMul_lClass_mul hP hΨ₁,
    lCharacterMul_lClass_mul hN hΨ₂, h₁, h₂]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An identity `χ(V) χ(L) = χ(P) χ(L₁) + χ(N) χ(L₂)` of q-characters of objects of `O` holds
between their classes. -/
theorem grothendieckMul_three_term (hfin : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q)
    {V L P L₁ N L₂ : ModuleCat.{0} (borel C q)} (hV : QuantumAffine.Borel.IsCategoryO C q V)
    (hL : QuantumAffine.Borel.IsCategoryO C q L) (hP : QuantumAffine.Borel.IsCategoryO C q P)
    (hL₁ : QuantumAffine.Borel.IsCategoryO C q L₁) (hN : QuantumAffine.Borel.IsCategoryO C q N)
    (hL₂ : QuantumAffine.Borel.IsCategoryO C q L₂)
    (h : lCharacterMul (Borel.qCharacter C q V) (Borel.qCharacter C q L) =
      lCharacterMul (Borel.qCharacter C q P) (Borel.qCharacter C q L₁) +
        lCharacterMul (Borel.qCharacter C q N) (Borel.qCharacter C q L₂)) :
    grothendieckMul C q (grothendieckClass C q V) (grothendieckClass C q L) =
      grothendieckMul C q (grothendieckClass C q P) (grothendieckClass C q L₁) +
        grothendieckMul C q (grothendieckClass C q N) (grothendieckClass C q L₂) := by
  obtain ⟨T₀, hT₀⟩ := Borel.exists_tensorProduct hfin hind hq ![V, L]
  obtain ⟨T₁, hT₁⟩ := Borel.exists_tensorProduct hfin hind hq ![P, L₁]
  obtain ⟨T₂, hT₂⟩ := Borel.exists_tensorProduct hfin hind hq ![N, L₂]
  have hO₀ := QChar.isCategoryO_tensorProduct hfin hq hV hL hT₀
  have hO₁ := QChar.isCategoryO_tensorProduct hfin hq hP hL₁ hT₁
  have hO₂ := QChar.isCategoryO_tensorProduct hfin hq hN hL₂ hT₂
  have hmem : ∀ T : ModuleCat.{0} (borel C q), QuantumAffine.Borel.IsCategoryO C q T →
      grothendieckClass C q T ∈ grothendieckGroup C q :=
    fun T hT => AddSubgroup.subset_closure ⟨T, hT, rfl⟩
  have hex := fun M N : ModuleCat.{0} (borel C q) =>
    Borel.exists_tensorProduct hfin hind hq ![M, N]
  rw [← QChar.grothendieckClass_tensorProduct hfin hind hq hex hV hL hT₀,
    ← QChar.grothendieckClass_tensorProduct hfin hind hq hex hP hL₁ hT₁,
    ← QChar.grothendieckClass_tensorProduct hfin hind hq hex hN hL₂ hT₂]
  refine congrArg Subtype.val (QChar.qCharacterHom_injective hfin hind hq
    (a₁ := ⟨_, hmem T₀ hO₀⟩) (a₂ := ⟨_, hmem T₁ hO₁⟩ + ⟨_, hmem T₂ hO₂⟩) (Subtype.ext ?_))
  rw [map_add, AddSubgroup.coe_add, QChar.qCharacterHom_grothendieckClass hfin hind hq hO₀,
    QChar.qCharacterHom_grothendieckClass hfin hind hq hO₁, QChar.qCharacterHom_grothendieckClass
        hfin hind hq hO₂,
    QChar.qCharacter_of_isTensorProduct hfin hind hq hV hL hT₀,
    QChar.qCharacter_of_isTensorProduct hfin hind hq hP hL₁ hT₁,
    QChar.qCharacter_of_isTensorProduct hfin hind hq hN hL₂ hT₂, h]

end GarsideBaxter.Baxter
