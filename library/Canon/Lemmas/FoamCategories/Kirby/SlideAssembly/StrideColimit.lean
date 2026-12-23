/-
Colimits of sequences that climb two steps at a time, and maps between them that climb `M` steps.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Slides between sequences of a fixed parity

A slide over `M` parallels takes the stage with `n` strands to the stage with `n + M`.  Let it
commute with the steps `n → n + 2` on the colimits, let a slide back followed by the slide be a
unit multiple of the transition map there, and let each stage factor through a slide back.  Then
the colimit of one parity is isomorphic to that of the parity shifted by `M`.

## Main definitions

* `FoamCat.IsStrideColimit`: the colimit of the stages of one parity.

## Main results

* `FoamCat.IsStrideColimit.exists_iso`: the isomorphism of a slide.
* `FoamCat.IsStrideColimit.exists_smul_eq`: scalars at the stages are one scalar.
-/

open CategoryTheory

namespace FoamCat

variable {E : Type*} [Category E]

/-- `ι` makes `A` the colimit of the stages with the parity of `p` along the steps `U`. -/
structure IsStrideColimit {P : ℕ → E} (U : ∀ n, P n ⟶ P (n + 2)) (p : ℕ) {A : E}
    (ι : ∀ n, n % 2 = p % 2 → (P n ⟶ A)) : Prop where
  /-- The maps from the stages commute with the steps. -/
  w : ∀ n (h : n % 2 = p % 2), U n ≫ ι (n + 2) (by omega) = ι n h
  /-- They are jointly epimorphic. -/
  hom_ext : ∀ {Z : E} {f g : A ⟶ Z}, (∀ n h, ι n h ≫ f = ι n h ≫ g) → f = g
  /-- Compatible maps from the stages come from the colimit. -/
  exists_desc : ∀ {Z : E} (h : ∀ n, n % 2 = p % 2 → (P n ⟶ Z)),
    (∀ n (hn : n % 2 = p % 2), U n ≫ h (n + 2) (by omega) = h n hn) →
      ∃ f : A ⟶ Z, ∀ n hn, ι n hn ≫ f = h n hn

namespace IsStrideColimit

variable {k : Type*} [Field k] [Preadditive E] [Linear k E] {P P' : ℕ → E}
  {U : ∀ n, P n ⟶ P (n + 2)} {U' : ∀ n, P' n ⟶ P' (n + 2)} {p p' : ℕ} {A A' : E}
  {ι : ∀ n, n % 2 = p % 2 → (P n ⟶ A)} {ι' : ∀ n, n % 2 = p' % 2 → (P' n ⟶ A')}
  (c : IsStrideColimit U p ι)

include c

/-- An endomorphism that is a unit multiple of the identity on each stage is invertible. -/
theorem isIso_of_smul (d : A ⟶ A) (h : ∀ n hn, ∃ s : kˣ, ι n hn ≫ d = (s : k) • ι n hn) :
    IsIso d := by
  choose s hs using h
  have hinv : ∀ n (hn : n % 2 = p % 2), U n ≫ (((s (n + 2) (by omega))⁻¹ : kˣ).val •
      ι (n + 2) (by omega)) = ((s n hn)⁻¹ : kˣ).val • ι n hn := fun n hn => by
    have e : (s n hn : k) • ι n hn = (s (n + 2) (by omega) : k) • ι n hn := by
      rw [← hs n hn, ← c.w n hn, Category.assoc, hs, Linear.comp_smul]
    have e' := congrArg
      (fun f => (((s n hn)⁻¹ : kˣ).val * ((s (n + 2) (by omega))⁻¹ : kˣ).val) • f) e
    simp only [smul_smul, mul_assoc, Units.inv_mul, mul_one, mul_right_comm _ _ (s n hn : k),
      one_mul] at e'
    rw [Linear.comp_smul, c.w n hn, e']
  obtain ⟨d', hd'⟩ := c.exists_desc (fun n hn => ((s n hn)⁻¹ : kˣ).val • ι n hn) hinv
  refine ⟨d', c.hom_ext fun n hn => ?_, c.hom_ext fun n hn => ?_⟩
  · rw [reassoc_of% hs n hn, Linear.smul_comp, hd', smul_smul, Units.mul_inv, one_smul,
      Category.comp_id]
  · rw [reassoc_of% hd' n hn, Linear.smul_comp, hs, smul_smul, Units.inv_mul, one_smul,
      Category.comp_id]

/-- Maps from the stages that commute with the steps up to units give a map from the colimit
that is a unit multiple of each of them. -/
theorem exists_desc_smul {Z : E} (h : ∀ n, n % 2 = p % 2 → (P n ⟶ Z))
    (hc : ∀ n (hn : n % 2 = p % 2), ∃ s : kˣ,
      U n ≫ h (n + 2) (by omega) = (s : k) • h n hn) :
    ∃ (f : A ⟶ Z) (u : ℕ → kˣ), ∀ n hn, ι n hn ≫ f = (u n : k) • h n hn := by
  choose s hs using hc
  let C : ℕ → kˣ := fun l => Nat.rec 1 (fun j x => x * (s (p % 2 + 2 * j) (by omega))⁻¹) l
  obtain ⟨f, hf⟩ := c.exists_desc (fun n hn => (C (n / 2)).val • h n hn) fun n hn => by
    have e : s (p % 2 + 2 * (n / 2)) (by omega) = s n hn := by
      congr 1; omega
    have hC : C ((n + 2) / 2) = C (n / 2) * (s n hn)⁻¹ := by
      rw [show (n + 2) / 2 = n / 2 + 1 by omega, ← e]
    rw [Linear.comp_smul, hs, smul_smul, hC, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  exact ⟨f, fun n => C (n / 2), hf⟩

/-- **A slide gives an isomorphism of colimits**: it commutes with the steps, a slide back
commutes with them up to units, a slide back and a slide are unit multiples of the transition
maps, and each stage of the source factors, on the colimit, through a slide back. -/
theorem exists_iso (c' : IsStrideColimit U' p' ι') {M : ℕ} (hM : (p + M) % 2 = p' % 2)
    (fwd : ∀ n, P n ⟶ P' (n + M)) (bwd : ∀ n, P' n ⟶ P (n + M))
    (hfwd : ∀ n (h : n % 2 = p % 2),
      U n ≫ fwd (n + 2) ≫ ι' (n + 2 + M) (by omega) = fwd n ≫ ι' (n + M) (by omega))
    (hbwd : ∀ n (h : n % 2 = p' % 2), ∃ s : kˣ,
      U' n ≫ bwd (n + 2) ≫ ι (n + 2 + M) (by omega) = (s : k) • (bwd n ≫ ι (n + M) (by omega)))
    (hbf : ∀ n (h : n % 2 = p' % 2), ∃ b : kˣ,
      bwd n ≫ fwd (n + M) ≫ ι' (n + M + M) (by omega) = (b : k) • ι' n h)
    (hfac : ∀ n (h : n % 2 = p % 2), ∃ (l : ℕ) (hl : (l + M) % 2 = p % 2) (s : P n ⟶ P' l),
      s ≫ bwd l ≫ ι (l + M) hl = ι n h) :
    ∃ e : A ≅ A', ∀ n hn, ι n hn ≫ e.hom = fwd n ≫ ι' (n + M) (by omega) := by
  obtain ⟨f, hf⟩ := c.exists_desc (fun n hn => fwd n ≫ ι' (n + M) (by omega)) hfwd
  obtain ⟨g, u, hg⟩ := c'.exists_desc_smul (k := k) (fun n hn => bwd n ≫ ι (n + M) (by omega))
    hbwd
  have : IsIso (g ≫ f) := c'.isIso_of_smul (k := k) _ fun n hn => by
    obtain ⟨b, hb⟩ := hbf n hn
    exact ⟨u n * b, by rw [reassoc_of% hg n hn, Linear.smul_comp, Category.assoc, hf, hb,
      smul_smul, Units.val_mul]⟩
  have : Epi g := ⟨fun {Z} x y e => c.hom_ext fun n hn => by
    obtain ⟨l, hl, s, hs⟩ := hfac n hn
    have key : bwd l ≫ ι (l + M) hl = ((u l)⁻¹ : kˣ).val • (ι' l (by omega) ≫ g) := by
      rw [hg, smul_smul, Units.inv_mul, one_smul]
    rw [← hs, key]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, e]⟩
  have : IsSplitMono g :=
    ⟨⟨⟨f ≫ inv (g ≫ f), (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩⟩⟩
  have : IsIso g := isIso_of_epi_of_isSplitMono g
  have : IsIso f := IsIso.of_isIso_comp_left g f
  exact ⟨asIso f, hf⟩

/-- Maps that differ by a unit on each stage differ by one unit. -/
theorem exists_smul_eq {Z : E} (X Y : A ⟶ Z)
    (h : ∀ n hn, ∃ s : kˣ, ι n hn ≫ X = (s : k) • (ι n hn ≫ Y)) :
    ∃ s : kˣ, X = (s : k) • Y := by
  choose s hs using h
  by_cases hY : ∀ n hn, ι n hn ≫ Y = 0
  · exact ⟨1, c.hom_ext fun n hn => by rw [hs, hY, smul_zero, Linear.comp_smul, hY, smul_zero]⟩
  push Not at hY
  obtain ⟨n₀, hn₀, hne⟩ := hY
  refine ⟨s n₀ hn₀, c.hom_ext fun n hn => ?_⟩
  rw [Linear.comp_smul, hs]
  by_cases h0 : ι n hn ≫ Y = 0
  · rw [h0, smul_zero, smul_zero]
  have step : ∀ a (ha : a % 2 = p % 2), ι a ha ≫ Y ≠ 0 →
      ι (a + 2) (by omega) ≫ Y ≠ 0 ∧ s a ha = s (a + 2) (by omega) := fun a ha hne => by
    refine ⟨fun e => hne (by rw [← c.w a ha, Category.assoc, e, Limits.comp_zero]), ?_⟩
    refine Units.ext (smul_left_injective k hne ?_)
    change (s a ha : k) • _ = (s (a + 2) _ : k) • _
    rw [← hs a ha, ← c.w a ha, Category.assoc, hs, Linear.comp_smul, Category.assoc]
  have climb : ∀ (l a b : ℕ) (ha : a % 2 = p % 2) (hb : b % 2 = p % 2), b = a + 2 * l →
      ι a ha ≫ Y ≠ 0 → ι b hb ≫ Y ≠ 0 ∧ s a ha = s b hb := by
    intro l
    induction l with
    | zero => intro a b ha hb e hne; obtain rfl : b = a := e; exact ⟨hne, rfl⟩
    | succ l ih =>
      intro a b ha hb e hne
      obtain ⟨h₁, e₁⟩ := step a ha hne
      obtain ⟨h₂, e₂⟩ := ih (a + 2) b (by omega) hb (by omega) h₁
      exact ⟨h₂, e₁.trans e₂⟩
  rcases le_total n n₀ with hle | hle
  · rw [(climb ((n₀ - n) / 2) n n₀ hn hn₀ (by omega) h0).2]
  · rw [(climb ((n - n₀) / 2) n₀ n hn₀ hn (by omega) hne).2]

end IsStrideColimit

end FoamCat
