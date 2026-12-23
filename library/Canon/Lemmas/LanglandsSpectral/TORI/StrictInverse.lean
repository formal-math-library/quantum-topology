import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Inverses that are strict over the target of an isofibration

An equivalence over a base that commutes strictly with an isofibration to a further space over
the base has an inverse with the same two properties: an inverse over the base commutes with the
isofibration up to a transformation that is constant on the base, and this transformation lifts.

## Main results

* `LanglandsSpectral.exists_strict_isEquivalenceOver`: the inverse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace LanglandsSpectral

variable {A B K S : SSet.{u}} {q : A ⟶ S} {qB : B ⟶ S} {r : B ⟶ K} {s : A ⟶ K} {ρ : K ⟶ S}

/-- **An equivalence over the base, strictly over the target of an isofibration `r`, has an
inverse over the base that is strictly over that target.** -/
theorem exists_strict_isEquivalenceOver [InnerFibration q] (hr : InfinityCat.IsIsofibration r)
    (hqB : InfinityCat.IsIsofibration qB) (hρ : r ≫ ρ = qB) (hρ' : s ≫ ρ = q) {Ψ : B ⟶ A}
    (hΨ : IsEquivalence Ψ) (hs : Ψ ≫ s = r) :
    ∃ Φ : A ⟶ B, Φ ≫ r = s ∧ IsEquivalenceOver q qB Φ ∧
      AreNaturallyEquivalentOver qB (Ψ ≫ Φ) (𝟙 B) := by
  obtain ⟨hB, hA, -⟩ := id hΨ
  have := hqB.2.2.1
  have := hr.2.1
  have hΨq : Ψ ≫ q = qB := by rw [← hρ', reassoc_of% hs, hρ]
  obtain ⟨g, H, L, hg, ⟨H₀, H₁, hH, hHi⟩, L₀, L₁, hL, hLi⟩ :=
    hΨ.exists_inverse_over_isofibration hqB hΨq
  obtain ⟨M, M₀, hMr, hMi⟩ := hr.exists_lift_transformation g (L ≫ s)
    (by rw [← Category.assoc, L₀, Category.assoc, hs]) (hLi.image s)
  have hMq : M ≫ qB = fst A Δ[1] ≫ g ≫ qB := by
    rw [← hρ, reassoc_of% hMr, hρ', hρ, hL, hg]
  have hgΦ : AreNaturallyEquivalentOver qB g (ι₁ ≫ M) :=
    areNaturallyEquivalentOver_of_transformation M M₀ rfl hMq hMi
  have hΦq : (ι₁ ≫ M) ≫ qB = q := by rw [Category.assoc, hMq, ι₁_fst_assoc, hg]
  have hB' : AreNaturallyEquivalentOver qB (Ψ ≫ g) (𝟙 B) :=
    areNaturallyEquivalentOver_of_transformation H H₀ H₁
      (hH.trans (by rw [Category.assoc, hg, hΨq])) hHi
  have hA' : AreNaturallyEquivalentOver q (g ≫ Ψ) (𝟙 A) :=
    areNaturallyEquivalentOver_of_transformation L L₀ L₁
      (hL.trans (by rw [Category.assoc, hΨq, hg])) hLi
  have hBΦ : AreNaturallyEquivalentOver qB (Ψ ≫ ι₁ ≫ M) (𝟙 B) :=
    areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_symm
      (CatTransfer.areNaturallyEquivalentOver_comp_left Ψ hgΦ)) hB'
  refine ⟨ι₁ ≫ M, by rw [Category.assoc, hMr, ← Category.assoc, L₁, Category.id_comp],
    ⟨hΦq, Ψ, hΨq, ?_, hBΦ⟩, hBΦ⟩
  exact areNaturallyEquivalentOver_trans (areNaturallyEquivalentOver_symm hA')
    (CatTransfer.areNaturallyEquivalentOver_comp_right Ψ hΨq hgΦ)

end LanglandsSpectral
