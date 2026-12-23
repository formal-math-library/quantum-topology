/-
The morphism with a dot on every strand.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PolFaithful

/-!
# A dot on every strand

An ideal of morphisms of the dotted Temperley–Lieb category that is stable under one more strand on
the left is zero if it contains no multiple of the parallel strands with a dot on each, except zero.

## Main results

* `FurtherNotions.AnnularCob.exists_dottedRow_comp`: these strands factor through a row of dotted caps.
* `FurtherNotions.AnnularCob.eq_zero_of_ideal_of_allDots`: ideals.
-/

noncomputable section

namespace FurtherNotions.AnnularCob

open CategoryTheory PresentedBicategory FoamCat FoamCat.DottedTL

/-- Parallel strands with a dot on each. -/
def allDots (k : Type) [CommRing k] : ∀ n : ℕ, obj k n ⟶ obj k n
  | 0 => 𝟙 _
  | n + 1 => dotAt k 0 n (Nat.zero_le n) ≫ beside (allDots k n)

section

variable {k : Type} [Field k]

/-- A dot on the first strand commutes with a morphism of the others. -/
theorem dotAt_beside {n m : ℕ} (f : obj k n ⟶ obj k m) :
    dotAt k 0 n (Nat.zero_le n) ≫ beside f = beside f ≫ dotAt k 0 m (Nat.zero_le m) := by
  induction f using hom_induction with
  | id n => rw [beside_id, Category.comp_id, Category.id_comp]
  | zero n m => rw [beside_zero, Limits.comp_zero, Limits.zero_comp]
  | add n m f g hf hg => rw [beside_add, Preadditive.comp_add, Preadditive.add_comp, hf, hg]
  | smul n m c f hf => rw [beside_smul, Linear.comp_smul, Linear.smul_comp, hf]
  | gen n n' m g a b hn hn' f hf =>
    rw [beside_comp, Category.assoc, ← hf, beside_gen g a b hn hn' (by omega) (by omega),
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact gen_interchange .dot g a b (by omega) (by show a + 1 = 0 + 1 + a; omega) rfl
      (by show a + 1 = 0 + 1 + a; omega) rfl rfl (by omega) _ _ _ _ _ _ _ _

/-- Two neighbouring dots are a dotted turnback. -/
theorem dotAt_dotAt_succ (n : ℕ) :
    dotAt k 0 (n + 1) (Nat.zero_le _) ≫ dotAt k 1 (n + 1) (by omega) =
      dotAt k 0 (n + 1) (Nat.zero_le _) ≫ capAt k 0 n (Nat.zero_le n) ≫
        cupAt k 0 n (Nat.zero_le n) ≫ dotAt k 0 (n + 1) (Nat.zero_le _) := by
  have h0 : dotAt k 0 (n + 1) (Nat.zero_le _) ≫ dotAt k 0 (n + 1) (Nat.zero_le _) = 0 :=
    dotAt_dotAt_self _ _ _
  have h := congrArg (dotAt k 0 (n + 1) (Nat.zero_le _) ≫ ·)
    (dotAt_add_dotAt (k := k) 0 n (Nat.zero_le n))
  simp only [Preadditive.comp_add] at h
  rw [reassoc_of% h0, Limits.zero_comp] at h
  exact (zero_add _).symm.trans ((congrArg (· + _) h0.symm).trans (h.trans (zero_add _)))

/-- A dot beside one more strand. -/
theorem beside_dotAt (a n : ℕ) (h : a ≤ n) (h' : a + 1 ≤ n + 1) :
    beside (dotAt k a n h) = dotAt k (a + 1) (n + 1) h' := by
  unfold dotAt
  rw [beside_gen .dot a (n - a) _ _ (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega)]
  exact gen_congr rfl (by omega) _ _ _ _

/-- Two new strands with a dot on each. -/
theorem dotAt_beside_dotAt_beside {n m : ℕ} (f : obj k n ⟶ obj k m) :
    dotAt k 0 (n + 1) (Nat.zero_le _) ≫ beside (dotAt k 0 n (Nat.zero_le n) ≫ beside f) =
      dotAt k 0 (n + 1) (Nat.zero_le _) ≫ capAt k 0 n (Nat.zero_le n) ≫ f ≫
        cupAt k 0 m (Nat.zero_le m) ≫ dotAt k 0 (m + 1) (Nat.zero_le _) := by
  have key : ∀ {A B D E : DottedTL k} {x x' : A ⟶ A} {c : A ⟶ B} {u : B ⟶ A} {g : A ⟶ D}
      {f : B ⟶ E} {v : E ⟶ D} {y : D ⟶ D}, x ≫ x' = x ≫ c ≫ u ≫ x → x ≫ g = g ≫ y →
        u ≫ g = f ≫ v → x ≫ x' ≫ g = x ≫ c ≫ f ≫ v ≫ y := fun h1 h2 h3 => by
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
    rw [h2, reassoc_of% h3]
  rw [beside_comp, beside_dotAt 0 n (Nat.zero_le n) (by omega)]
  exact key (dotAt_dotAt_succ n) (dotAt_beside (beside f)) (cupAt_beside f)

/-- Strands with a dot on each factor through a row of dotted caps. -/
theorem exists_dottedRow_comp {n : ℕ} (h : Even n) :
    ∃ g : obj k 0 ⟶ obj k n, dottedRow k n ≫ g = allDots k n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨𝟙 _, Category.comp_id _⟩
  | one => exact absurd h (by decide)
  | more n ih _ =>
    obtain ⟨g, hg⟩ := ih (by simpa [Nat.even_add] using h)
    refine ⟨g ≫ cupAt k 0 n (Nat.zero_le n) ≫ dotAt k 0 (n + 1) (Nat.zero_le _), ?_⟩
    refine Eq.trans ?_ (dotAt_beside_dotAt_beside (allDots k n)).symm
    rw [← hg, dottedRow]
    simp only [Category.assoc]

end

/-- **Ideals.**  A property of morphisms that is stable under compositions and under one more
strand on the left, and that no multiple of the strands with a dot on each has except zero, holds
for the zero morphisms only. -/
theorem eq_zero_of_ideal_of_allDots {k : Type} [Field k] [CharZero k]
    {Z : ∀ {n m : ℕ}, (obj k n ⟶ obj k m) → Prop}
    (hl : ∀ {n m p : ℕ} (f : obj k n ⟶ obj k m) {g : obj k m ⟶ obj k p}, Z g → Z (f ≫ g))
    (hr : ∀ {n m p : ℕ} {f : obj k n ⟶ obj k m} (g : obj k m ⟶ obj k p), Z f → Z (f ≫ g))
    (hb : ∀ {n m : ℕ} {f : obj k n ⟶ obj k m}, Z f → Z (beside f))
    (hdots : ∀ (n : ℕ) (c : k), Z (c • allDots k n) → c = 0) {n m : ℕ}
    {f : obj k n ⟶ obj k m} (hf : Z f) : f = 0 := by
  refine eq_zero_of_ideal hl hr hb (fun n c hc => ?_) hf
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨g, hg⟩ := exists_dottedRow_comp (k := k) h
    have h1 := hr g hc
    rw [Linear.smul_comp, hg] at h1
    rw [hdots n c h1, zero_smul]
  · have h1 : ∀ {n : ℕ}, Odd n → dottedRow k n = 0 := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => exact fun h => absurd h (by decide)
      | one => exact fun _ => rfl
      | more n ih _ =>
        intro h
        rw [dottedRow, ih (by simpa [Nat.odd_add] using h), Limits.comp_zero, Limits.comp_zero]
    rw [h1 h, smul_zero]

end FurtherNotions.AnnularCob
