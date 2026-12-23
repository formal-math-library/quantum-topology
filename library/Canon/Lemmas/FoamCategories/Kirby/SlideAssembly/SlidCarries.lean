/-
Cups and caps at the slid component carried to the reversed band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapCases
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedTopCut

/-!
# Generators carried to the band read in the reversed diagrams

A generator other than a dot at a component other than the slid one commutes, up to a unit, with
the passage between the top cuts of a band sum and those of the band read in the reversed
diagrams.  So cups and caps at the slid component are carried by any top cuts.

## Main results

* `FoamCat.BandFrame.hasCarriedCups`, `FoamCat.BandFrame.hasCarriedCaps`: **both are carried**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {r n : ℕ} {u v : List Bool}

/-- An annulus at a component other than that of the band passes between top cuts of the band
and of the band in the reversed diagrams, read at names of the two tuples. -/
theorem eqUpToUnit_carried {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
    {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
    {posZ posW placeZ placeY : ℕ}
    (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
    (M : TangleMarking T) (hi : M.point i = (j₀, posW))
    (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
    (hi' : (M.reverseComponent i).point i = (j₀, posW))
    (hJ' : ∀ c, J = some c → (M.reverseComponent i).point c = (j₀, posZ))
    {c : Fin r} (hc : c ≠ i) {gn : DottedTLGen} (hg : gn ≠ .dot) {b b₁ l : ℕ}
    {τ τ' : Fin r → ℤ} {m m₂ mu mu₂ : Fin r → ℕ} (e : Function.update m i l = mu)
    (e₂ : Function.update m₂ i l = mu₂)
    (hn : b + gn.dom + b₁ = mu c) (hm : b + gn.cod + b₁ = mu₂ c)
    (hd : gn.degree = τ c - τ' c) (ho : ∀ x, x ≠ c → τ x = τ' x ∧ mu x = mu₂ x)
    {a a' a₂ a₂' W W₂ : ℕ} {h : M.IsBandSite m i a (min posZ posW)}
    {h' : (M.reverseComponent i).IsBandSite m i a' (min posZ posW)}
    {h₂ : M.IsBandSite m₂ i a₂ (min posZ posW)}
    {h₂' : (M.reverseComponent i).IsBandSite m₂ i a₂' (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
    {hw' : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i
      (min posZ posW)]? = some W}
    {hw₂ : (M.siteLevel m₂ i)[M.besidePlace i (min posZ posW)]? = some W₂}
    {hw₂' : ((M.reverseComponent i).siteLevel m₂ i)[(M.reverseComponent i).besidePlace i
      (min posZ posW)]? = some W₂}
    {p p' p₂ p₂' s s' s₂ s₂' : ℕ → ℤ} {g g₂ : ℤ} (es : s = p ∧ s' = p')
    (es₂ : s₂ = p₂ ∧ s₂' = p₂')
    (θ : (F.pushedMarking M hi hJ).colourArrow k τ mu ≅ h.bandArrow hw k p p' (l + W) W g)
    (θ' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ mu ≅
      h'.bandArrow hw' k s s' (l + W) W g)
    (θ₂ : (F.pushedMarking M hi hJ).colourArrow k τ' mu₂ ≅
      h₂.bandArrow hw₂ k p₂ p₂' (l + W₂) W₂ g₂)
    (θ₂' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ' mu₂ ≅
      h₂'.bandArrow hw₂' k s₂ s₂' (l + W₂) W₂ g₂)
    (hθ : F.IsTopCut M hi hJ h hw τ l (eqToHom (by rw [e]) ≫ θ.hom))
    (hθ' : F.reverseComponent.IsTopCut (M.reverseComponent i) hi' hJ' h' hw' τ l
      (eqToHom (by rw [e]) ≫ θ'.hom))
    (hθ₂ : F.IsTopCut M hi hJ h₂ hw₂ τ' l (eqToHom (by rw [e₂]) ≫ θ₂.hom))
    (hθ₂' : F.reverseComponent.IsTopCut (M.reverseComponent i) hi' hJ' h₂' hw₂' τ' l
      (eqToHom (by rw [e₂]) ≫ θ₂'.hom))
    {f : (F.pushedMarking M hi hJ).colourArrow k τ mu ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' mu₂}
    {f' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ mu ⟶
      (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ' mu₂}
    (hf : (F.pushedMarking M hi hJ).IsGenMap gn c b τ τ' mu mu₂ f)
    (hf' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').IsGenMap gn c b τ τ'
      mu mu₂ f')
    (eT : h.bandArrow hw k p p' (l + W) W g = h'.bandArrow hw' k s s' (l + W) W g)
    (eT₂ : h₂.bandArrow hw₂ k p₂ p₂' (l + W₂) W₂ g₂ =
      h₂'.bandArrow hw₂' k s₂ s₂' (l + W₂) W₂ g₂) :
    EqUpToUnit k (f ≫ θ₂.hom ≫ eqToHom eT₂ ≫ θ₂'.inv)
      (θ.hom ≫ eqToHom eT ≫ θ'.inv ≫ f') := by
  obtain ⟨rfl, rfl⟩ := es
  obtain ⟨rfl, rfl⟩ := es₂
  subst e e₂
  simp only [eqToHom_refl, Category.id_comp] at hθ hθ' hθ₂ hθ₂'
  exact F.eqUpToUnit_reverseFrame M hi hJ hi' hJ' hc hg hn hm hd ho hθ hθ' hθ₂ hθ₂' hf hf'
    (S := θ₂'.inv) (G := θ'.inv ≫ f') (EqUpToUnit.of_eq (by simp))

variable {T T' : FramedTangle (n + 1) u v} {i : Fin (n + 1)} {J : Option (Fin (n + 1))}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))

variable (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t)
    (i.insertNth N μ) ≅
  TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
  (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
    (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))

include hcut

/-- **Cups at the slid component are carried** by top cuts. -/
theorem hasCarriedCups : F.HasCarriedCups M hi hJ hsite hwidth θ₁ := by
  intro hsiter hwidthr θr hcutr j _ t t₁ ht μ a b hn x m μ₁ f fr hf hfr eT eT₁
  obtain ⟨hn', hm', -, ho⟩ := TangleMarking.genPlace_insertNth (i := i) (t := t)
    DottedTLGen.cup a b hn x m
  subst ht
  exact F.eqUpToUnit_carried M hi hJ ((TangleMarking.point_reverseComponent i M i).trans hi)
    (point_reverse_slid M hJ) (m := i.insertNth 0 μ) (m₂ := i.insertNth 0 μ₁) (l := m)
    (τ := i.insertNth x t₁) (τ' := i.insertNth x t₁) (mu := i.insertNth m μ)
    (mu₂ := i.insertNth m μ₁) (W := cableBase (i.insertNth 0 μ) J)
    (W₂ := cableBase (i.insertNth 0 μ₁) J) (g := 0 - x) (g₂ := 0 - x)
    (Fin.succAbove_ne i j) (by decide) (Fin.update_insertNth _ _ _ _)
    (Fin.update_insertNth _ _ _ _) hn' hm' (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (ho l hl).2⟩)
    (TangleMarking.IsBandSite.ladderShift_reverse M i (i.insertNth 0 t₁))
    (TangleMarking.IsBandSite.ladderShift_reverse M i (i.insertNth 0 t₁))
    (θ₁ t₁ μ x m) (θr t₁ μ x m) (θ₁ t₁ μ₁ x m) (θr t₁ μ₁ x m)
    (hcut t₁ μ x m) (hcutr t₁ μ x m) (hcut t₁ μ₁ x m) (hcutr t₁ μ₁ x m) hf hfr eT eT₁

/-- **Caps at the slid component are carried** by top cuts. -/
theorem hasCarriedCaps : F.HasCarriedCaps M hi hJ hsite hwidth θ₁ := by
  intro hsiter hwidthr θr hcutr j _ t t₁ ht μ a b hn x m μ₁ f fr hf hfr eT eT₁
  obtain ⟨hn', hm', -, ho⟩ := TangleMarking.genPlace_insertNth (i := i) (t := t)
    DottedTLGen.cap a b hn x m
  subst ht
  exact F.eqUpToUnit_carried M hi hJ ((TangleMarking.point_reverseComponent i M i).trans hi)
    (point_reverse_slid M hJ) (m := i.insertNth 0 μ) (m₂ := i.insertNth 0 μ₁) (l := m)
    (τ := i.insertNth x t₁) (τ' := i.insertNth x t₁) (mu := i.insertNth m μ)
    (mu₂ := i.insertNth m μ₁) (W := cableBase (i.insertNth 0 μ) J)
    (W₂ := cableBase (i.insertNth 0 μ₁) J) (g := 0 - x) (g₂ := 0 - x)
    (Fin.succAbove_ne i j) (by decide) (Fin.update_insertNth _ _ _ _)
    (Fin.update_insertNth _ _ _ _) hn' hm' (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (ho l hl).2⟩)
    (TangleMarking.IsBandSite.ladderShift_reverse M i (i.insertNth 0 t₁))
    (TangleMarking.IsBandSite.ladderShift_reverse M i (i.insertNth 0 t₁))
    (θ₁ t₁ μ x m) (θr t₁ μ x m) (θ₁ t₁ μ₁ x m) (θr t₁ μ₁ x m)
    (hcut t₁ μ x m) (hcutr t₁ μ x m) (hcut t₁ μ₁ x m) (hcutr t₁ μ₁ x m) hf hfr eT eT₁

end FoamCat.BandFrame

end
