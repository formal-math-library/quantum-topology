/-
Morphisms between neighbouring terms of Rickard complexes.
-/
import Canon.Lemmas.FoamCategories.Invariance.BlockHom
import Canon.Lemmas.FoamCategories.Invariance.KilledExtremal
import Canon.Lemmas.FoamCategories.Invariance.SingleEntry
import Canon.Lemmas.FoamCategories.Invariance.TwoForms

/-!
# Morphisms between neighbouring terms of Rickard complexes

Over a field two blocks of one colour between a weight and its reflection have, in either order,
no morphisms to the blocks one step further when the shift rises, and at most one up to scalars
when it falls by one step.

* `FoamCat.hom_blocks_eq_zero`, `FoamCat.exists_smul_hom_blocks`.
* `FoamCat.hom_killed_blocks_eq_zero`, `FoamCat.exists_smul_killed_blocks`: modulo killed weights.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory Idempotents KacMoody

noncomputable section

namespace FoamCat

/-- Isomorphisms on both sides keep the vanishing of a space of morphisms. -/
theorem hom_eq_zero_of_iso {D : Type*} [Category D] [Limits.HasZeroMorphisms D] {A A' B B' : D}
    (e : A ≅ A') (e' : B ≅ B') (h : ∀ f : A' ⟶ B', f = 0) (f : A ⟶ B) : f = 0 := by
  simpa using e.hom ≫= h (e.inv ≫ f ≫ e'.hom) =≫ e'.inv

/-- Isomorphisms on both sides keep a space of morphisms of dimension at most one. -/
theorem exists_smul_of_iso {K : Type*} [Field K] {D : Type*} [Category D] [Preadditive D]
    [Linear K D] {A A' B B' : D} (e : A ≅ A') (e' : B ≅ B')
    (h : ∀ f g : A' ⟶ B', f ≠ 0 → ∃ r : K, g = r • f) (f g : A ⟶ B) (hf : f ≠ 0) :
    ∃ r : K, g = r • f := by
  obtain ⟨r, hr⟩ := h (e.inv ≫ f ≫ e'.hom) (e.inv ≫ g ≫ e'.hom) fun h0 =>
    hf (by simpa using e.hom ≫= h0 =≫ e'.inv)
  exact ⟨r, by simpa using e.hom ≫= hr =≫ e'.inv⟩

section Generic

variable {K : Type w} [Field K] {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
  [Grading B] [∀ a b : B, Linear K (a ⟶ b)]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : K) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
  {a b : B} {f g : a ⟶ b} {t t' : ℤ} {e : f ⟶ f} {e' : g ⟶ g}
  {he : e ≫ e = e} {hd : e ∈ Grading.deg f f 0} {he' : e' ≫ e' = e'}
  {hd' : e' ∈ Grading.deg g g 0}

/-- Two morphisms whose entries are multiples of one 2-morphism are proportional. -/
theorem exists_smul_of_singleEntry (φ ψ : Shifted.idemObj f t e he hd ⟶
    Shifted.idemObj g t' e' he' hd') (hφ : φ ≠ 0) {ξ : f ⟶ g} {r s : K}
    (hr : singleEntry φ = r • ξ) (hs : singleEntry ψ = s • ξ) :
    letI := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b)
    ∃ r : K, ψ = r • φ := by
  let _ := completedHomLinear hdeg (Shifted.mk a) (Shifted.mk b)
  have hr0 : r ≠ 0 := fun h0 => hφ (singleEntry_injective
    (by rw [hr, h0, zero_smul, singleEntry_zero]))
  refine ⟨s / r, singleEntry_injective ?_⟩
  show singleEntry ψ = (s / r) • singleEntry φ
  rw [hs, hr, smul_smul, div_mul_cancel₀ _ hr0]

end Generic

/-- A full linear functor keeps a space of morphisms of dimension at most one. -/
theorem exists_smul_of_full {K : Type*} [Field K] {C D : Type*} [Category C] [Preadditive C]
    [Linear K C] [Category D] [Preadditive D] [Linear K D] (G : C ⥤ D) [G.Full] [G.Additive]
    [G.Linear K] {A B : C} (h : ∀ f g : A ⟶ B, f ≠ 0 → ∃ r : K, g = r • f)
    (f g : G.obj A ⟶ G.obj B) (hf : f ≠ 0) : ∃ r : K, g = r • f := by
  obtain ⟨f', rfl⟩ := G.map_surjective f
  obtain ⟨g', rfl⟩ := G.map_surjective g
  obtain ⟨r, rfl⟩ := h f' g' fun h0 => hf (by rw [h0, G.map_zero])
  exact ⟨r, by rw [Functor.map_smul]⟩

/-- A full functor keeps the vanishing of a space of morphisms. -/
theorem hom_eq_zero_of_full {C D : Type*} [Category C] [Preadditive C] [Category D]
    [Preadditive D] (G : C ⥤ D) [G.Full] [G.Additive] {A B : C} (h : ∀ f : A ⟶ B, f = 0)
    (f : G.obj A ⟶ G.obj B) : f = 0 := by
  obtain ⟨f', rfl⟩ := G.map_surjective f
  rw [h f', G.map_zero]

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] {C : QuantumGroup.CartanDatum I}
  {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
  {i : I} {lam : X} {a b a' b' : ℕ}

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The two orders of blocks lead to the same weight. -/
theorem neg_sign_mul (ε : ℤˣ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    ((-ε : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b := by
  rw [Units.val_neg, neg_mul, hab]
  ring

variable {ε ε' : ℤˣ}

/-- Blocks in either order are blocks with the letters `F` on the left. -/
theorem exists_blocksObj_iso_neg (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (x y : ℕ) (hxy : ((-1 : ℤˣ) : ℤ) * h i lam = (y : ℤ) - x),
      (ε = 1 ∧ x = b ∧ y = a ∨ ε = -1 ∧ x = a ∧ y = b) ∧
      Nonempty (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ≅
        blocksObj k α h Q c C hα hQ0 hQ (-1) i lam x y hxy t) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨b, a, neg_sign_mul 1 hab, .inl ⟨rfl, rfl, rfl⟩,
      ⟨blocksSwapIso hab (neg_sign_mul 1 hab) t⟩⟩
  · exact ⟨a, b, hab, .inr ⟨rfl, rfl, rfl⟩, ⟨Iso.refl _⟩⟩

/-- Blocks in either order are blocks with the letters `E` on the left. -/
theorem exists_blocksObj_iso_one (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t : ℤ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (x y : ℕ) (hxy : ((1 : ℤˣ) : ℤ) * h i lam = (y : ℤ) - x),
      (ε = 1 ∧ x = a ∧ y = b ∨ ε = -1 ∧ x = b ∧ y = a) ∧
      Nonempty (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ≅
        blocksObj k α h Q c C hα hQ0 hQ 1 i lam x y hxy t) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨a, b, hab, .inl ⟨rfl, rfl, rfl⟩, ⟨Iso.refl _⟩⟩
  · have hba : ((1 : ℤˣ) : ℤ) * h i lam = (a : ℤ) - b := by simpa using neg_sign_mul (-1) hab
    exact ⟨b, a, hba, .inr ⟨rfl, rfl, rfl⟩, ⟨(blocksSwapIso hba hab t).symm⟩⟩

include hQsymm ht

/-- **No morphisms one step further at a shift too high.** -/
theorem hom_blocks_eq_zero (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hab' : (ε : ℤ) * h i lam = (b' : ℤ) - a') {t t' : ℤ}
    (hs : t - t' < (C.d i : ℤ) * ((a' : ℤ) - a) ^ 2)
    (f : blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam a' b' hab' t') : f = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨x, y, hxy, hx, ⟨e⟩⟩ :=
    exists_blocksObj_iso_neg (c := c) (hα := hα) (hQ0 := hQ0) (hQ := hQ) hab t
  obtain ⟨x', y', hxy', hx', ⟨e'⟩⟩ :=
    exists_blocksObj_iso_one (c := c) (hα := hα) (hQ0 := hQ0) (hQ := hQ) hab' t'
  refine hom_eq_zero_of_iso e e' (fun g => ?_) f
  have hh : h i lam = (x : ℤ) - y := by simp at hxy; omega
  have hh' : h i lam = (y' : ℤ) - x' := by simp at hxy'; omega
  have hp : y + y' = x + x' := by omega
  have hsq : ((x' : ℤ) - y) ^ 2 = ((a' : ℤ) - a) ^ 2 := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hx' with ⟨he, rfl, rfl⟩ | ⟨he, rfl, rfl⟩ <;> simp at he hab hab' <;>
        first
          | rfl
          | (congr 1; omega)
  refine U.hom_divObj_eq_zero k α h Q c C hα hQ0 hQ _ _ lam _ (add_wtDiv_twoBlock α h hxy)
    (add_wtDiv_twoBlock α h hxy') t t' (Grading.VanishBelow.mono (B := U k α h Q c)
      (isLowest_word_FE_EF C hα hQ0 hQ hQsymm ht i hp lam _ (add_wtDiv_twoBlock α h hxy)
        (add_wtDiv_twoBlock α h hxy')).1 ?_) g
  rw [hh, hsq, sub_self, mul_zero, sub_zero]
  simp only [twoBlock, neg_neg] at *
  linarith

/-- **At most one morphism one step further.** -/
theorem exists_smul_hom_blocks (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hab' : (ε : ℤ) * h i lam = (b' : ℤ) - a') {t t' : ℤ}
    (hs : t - t' = (C.d i : ℤ) * ((a' : ℤ) - a) ^ 2)
    (f g : blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam a' b' hab' t') (hf : f ≠ 0) :
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∃ r : k, g = r • f := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  obtain ⟨x, y, hxy, hx, ⟨e⟩⟩ :=
    exists_blocksObj_iso_neg (c := c) (hα := hα) (hQ0 := hQ0) (hQ := hQ) hab t
  obtain ⟨x', y', hxy', hx', ⟨e'⟩⟩ :=
    exists_blocksObj_iso_one (c := c) (hα := hα) (hQ0 := hQ0) (hQ := hQ) hab' t'
  refine exists_smul_of_iso e e' (fun φ ψ hφ => ?_) f g hf
  have hh : h i lam = (x : ℤ) - y := by simp at hxy; omega
  have hh' : h i lam = (y' : ℤ) - x' := by simp at hxy'; omega
  have hp : y + y' = x + x' := by omega
  have hsq : ((x' : ℤ) - y) ^ 2 = ((a' : ℤ) - a) ^ 2 := by
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hx' with ⟨he, rfl, rfl⟩ | ⟨he, rfl, rfl⟩ <;> simp at he hab hab' <;>
        first
          | rfl
          | (congr 1; omega)
  obtain ⟨ξ, hξ⟩ := exists_forall_smul_FE_EF (c := c) (C := C) (hα := hα) (hQ0 := hQ0) (hQ := hQ)
    hQsymm ht
    i hp lam _ (add_wtDiv_twoBlock α h hxy) (add_wtDiv_twoBlock α h hxy') hh t t'
    (by rw [hs, hsq])
  obtain ⟨r, hr⟩ := hξ φ
  obtain ⟨s, hs'⟩ := hξ ψ
  exact exists_smul_of_singleEntry (B := U k α h Q c)
    (fun r _ hx => U.smul_mem_grading_deg C hα hQ0 hQ r hx)
    (he := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _)
    (he' := U.divIdem_comp_self k α h Q c hQ0 _ _ _ _)
    (hd' := U.divIdem_mem_deg k α h Q c C hα hQ0 hQ _ _ _ _) φ ψ hφ hr hs'

/-- No morphisms one step further at a shift too high, modulo killed weights. -/
theorem hom_killed_blocks_eq_zero (bad : Set X) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hab' : (ε : ℤ) * h i lam = (b' : ℤ) - a') {t t' : ℤ}
    (hs : t - t' < (C.d i : ℤ) * ((a' : ℤ) - a) ^ 2) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ f : (killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam
      (lam - h i lam • α i)).obj
        (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t) ⟶
      (killedFunctor bad lam (lam - h i lam • α i)).obj
        (blocksObj k α h Q c C hα hQ0 hQ ε i lam a' b' hab' t'), f = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have : (killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam
    (lam - h i lam • α i)).Full := Quotient.full_functor _
  exact hom_eq_zero_of_full _ (hom_blocks_eq_zero hQsymm ht hab hab' hs)

/-- At most one morphism one step further, modulo killed weights. -/
theorem exists_smul_killed_blocks (bad : Set X) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)
    (hab' : (ε : ℤ) * h i lam = (b' : ℤ) - a') {t t' : ℤ}
    (hs : t - t' = (C.d i : ℤ) * ((a' : ℤ) - a) ^ 2) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    letI := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
      (hQ := hQ) lam (lam - h i lam • α i)
    ∀ f g : (killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam
      (lam - h i lam • α i)).obj
        (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t) ⟶
      (killedFunctor bad lam (lam - h i lam • α i)).obj
        (blocksObj k α h Q c C hα hQ0 hQ ε i lam a' b' hab' t'), f ≠ 0 → ∃ r : k, g = r • f := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let _ := completedLinear (k := k) (h := h) (Q := Q) (c := c) (C := C) (hα := hα) (hQ0 := hQ0)
    (hQ := hQ) lam (lam - h i lam • α i)
  let G := killedFunctor (k := k) (α := α) (h := h) (Q := Q) (c := c) bad lam
    (lam - h i lam • α i)
  have : G.Full := Quotient.full_functor _
  have : G.Linear k := inferInstanceAs (Functor.Linear k (objectQuotientFunctor _))
  exact exists_smul_of_full G fun f g => exists_smul_hom_blocks hQsymm ht hab hab' hs f g

end FoamCat

end
