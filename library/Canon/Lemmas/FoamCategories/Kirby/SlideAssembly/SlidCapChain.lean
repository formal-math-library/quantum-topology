/-
The square of a cap at the slid component from its steps, one saddle back at a time.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapAlgebra

/-!
# A cap at the slid component through the saddles back

The band of `w + 2` caps loses two at a cap of the slid component.  Below the two, maps between
the levels of the two bands and caps at the free parallels pass the saddles back; these caps may
be any maps that are the level cap up to a unit at the straight level.  Above, maps
from a level to the level one lower of the narrow band do, the first being a saddle out, the cap at
the band and the map below, and the last the cap of the functor.  So all the saddles back and the
cap are two dots, the cap at the band, the map below and the saddles back of the narrow band, and
the fingers are natural in the cap.

## Main results

* `FoamCat.BandLevels.exists_backs_merge`: the saddles back through the steps.
* `FoamCat.BandLevels.exists_bwdMap_cap_of_steps`: the fingers are natural.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k]

namespace BandLevels

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {F F' F₁ F₁' : ShiftedDottedTL k ⥤ E} {w W p : ℕ}

/-- **Caps that pass each saddle back pass all of them.** -/
theorem exists_cap_backs (L : BandLevels k E F F' W)
    (G : ∀ (j : ℕ) (t : ℤ) (a b : ℕ) {n m : ℕ}, a + DottedTLGen.cap.dom + b = n →
      a + DottedTLGen.cap.cod + b = m → (L.X j t n ⟶ L.X j t m))
    (hcap : ∀ j < p, ∀ {t s : ℤ} {n n' m m' : ℕ} (a b : ℕ) (ht : t - s = 1)
      (hn₁ : n + 1 = n') (hm₁ : m + 1 = m') (hn : a + DottedTLGen.cap.dom + b = n)
      (hm : a + DottedTLGen.cap.cod + b = m) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
      (hm' : a + 1 + DottedTLGen.cap.cod + b = m'),
      ∃ c : kˣ, L.back j ht hn₁ ≫ G (j + 1) s a b hn hm =
        (c : k) • (G j t (a + 1) b hn' hm' ≫ L.back j ht hm₁)) :
    ∀ (j : ℕ), j ≤ p → ∀ {t s : ℤ} {n n' m m' : ℕ} (a a' b : ℕ) (ht : t - s = j)
      (hn₁ : n + j = n') (hm₁ : m + j = m') (_ : a' = a + j)
      (hn : a + DottedTLGen.cap.dom + b = n)
      (hm : a + DottedTLGen.cap.cod + b = m) (hn' : a' + DottedTLGen.cap.dom + b = n')
      (hm' : a' + DottedTLGen.cap.cod + b = m'),
      ∃ c : kˣ, L.backs j ht hn₁ ≫ G j s a b hn hm =
        (c : k) • (G 0 t a' b hn' hm' ≫ L.backs j ht hm₁)
  | 0, _, t, s, n, n', m, m', a, a', b, ht, hn₁, hm₁, ha, _, _, _, _ => by
    obtain rfl : s = t := by omega
    obtain rfl : n' = n := by omega
    obtain rfl : m' = m := by omega
    obtain rfl : a' = a := by omega
    exact ⟨1, by simp [backs]⟩
  | j + 1, hj, t, s, n, n', m, m', a, a', b, ht, hn₁, hm₁, ha, hn, hm, hn', hm' => by
    obtain ⟨c, hc⟩ := hcap j hj (t := s + 1) (s := s) (n' := n + 1) (m' := m + 1) a b
      (add_sub_cancel_left s 1) rfl rfl hn hm (by omega) (by omega)
    obtain ⟨c', eq⟩ := exists_cap_backs L G hcap j (by omega) (t := t) (s := s + 1) (n := n + 1)
      (m := m + 1) (n' := n') (m' := m') (a + 1) a' b (by push_cast at ht; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hn' hm'
    refine ⟨c * c', ?_⟩
    simp only [backs]
    rw [Category.assoc, hc, Linear.comp_smul, ← Category.assoc, eq, Linear.smul_comp, smul_smul,
      Units.val_mul, Category.assoc]

/-- Maps between the levels of two bands that pass each saddle back pass all of them. -/
theorem exists_backs_transfer (L : BandLevels k E F F' W) (L₁ : BandLevels k E F₁ F₁' w)
    (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ), L.X j t n ⟶ L₁.X j t n)
    (hK : ∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
      ∃ c : kˣ, L.back j ht hn ≫ K (j + 1) s n = (c : k) • (K j t n' ≫ L₁.back j ht hn)) :
    ∀ (j : ℕ), j ≤ p → ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = j) (hn : n + j = n'),
      ∃ c : kˣ, L.backs j ht hn ≫ K j s n = (c : k) • (K 0 t n' ≫ L₁.backs j ht hn)
  | 0, _, t, s, n, n', ht, hn => by
    obtain rfl : s = t := by omega
    obtain rfl : n' = n := by omega
    exact ⟨1, by simp [backs]⟩
  | j + 1, hj, t, s, n, n', ht, hn => by
    obtain ⟨c, hc⟩ := hK j hj (t := s + 1) (s := s) (n := n) (n' := n + 1)
      (add_sub_cancel_left s 1) rfl
    obtain ⟨c', eq⟩ := exists_backs_transfer L L₁ K hK j (by omega) (t := t) (s := s + 1)
      (n := n + 1) (n' := n') (by push_cast at ht; omega) (by omega)
    refine ⟨c * c', ?_⟩
    simp only [backs]
    rw [Category.assoc, hc, Linear.comp_smul, ← Category.assoc, eq, Linear.smul_comp, smul_smul,
      Units.val_mul, Category.assoc]

variable (L : BandLevels k E F F' (w + 2)) (L₁ : BandLevels k E F₁ F₁' w)
  (K : ∀ (j : ℕ) (t : ℤ) (n : ℕ), L.X j t n ⟶ L₁.X j t n)
  (M : ∀ (j : ℕ) {t s : ℤ} {n n' : ℕ}, t - s = 1 → n' + 1 = n → (L.X (j + 1) t n ⟶ L₁.X j s n'))
  (G : ∀ (j : ℕ) (t : ℤ) (a b : ℕ) {n m : ℕ}, a + DottedTLGen.cap.dom + b = n →
    a + DottedTLGen.cap.cod + b = m → (L.X j t n ⟶ L.X j t m))
  (hG : ∀ (t : ℤ) {a b n m : ℕ} (hn : a + DottedTLGen.cap.dom + b = n)
    (hm : a + DottedTLGen.cap.cod + b = m),
    ∃ c : kˣ, G 0 t a b hn hm = (c : k) • L.gen 0 .cap a b hn hm (degree_cap t))
  (hcap : ∀ j < p, ∀ {t s : ℤ} {n n' m m' : ℕ} (a b : ℕ) (ht : t - s = 1)
    (hn₁ : n + 1 = n') (hm₁ : m + 1 = m') (hn : a + DottedTLGen.cap.dom + b = n)
    (hm : a + DottedTLGen.cap.cod + b = m) (hn' : a + 1 + DottedTLGen.cap.dom + b = n')
    (hm' : a + 1 + DottedTLGen.cap.cod + b = m'),
    ∃ c : kˣ, L.back j ht hn₁ ≫ G (j + 1) s a b hn hm =
      (c : k) • (G j t (a + 1) b hn' hm' ≫ L.back j ht hm₁))
  (hK : ∀ j < p, ∀ {t s : ℤ} {n n' : ℕ} (ht : t - s = 1) (hn : n + 1 = n'),
    ∃ c : kˣ, L.back j ht hn ≫ K (j + 1) s n = (c : k) • (K j t n' ≫ L₁.back j ht hn))
  (hMp : ∀ {t s : ℤ} {n n₁ n' b : ℕ} (ht : t - s = 1) (hn : n' + 1 = n) (hn₁ : n + 1 = n₁)
    (h₁ : 0 + DottedTLGen.cap.dom + b = n₁) (h₂ : 0 + DottedTLGen.cap.cod + b = n'),
    ∃ c : kˣ, M p ht hn =
      (c : k) • (L.down p ht hn₁ ≫ G p s 0 b h₁ h₂ ≫ K p s n'))
  (hM : ∀ j, p ≤ j → j < w → ∀ {t t₁ s : ℤ} {n m m' : ℕ} (ht : t - t₁ = 1) (hs : t₁ - s = 1)
    (hn : m + 1 = n) (hm : m' + 1 = m),
    ∃ c : kˣ, L.back (j + 1) ht hn ≫ M (j + 1) hs hm = (c : k) • (M j ht hn ≫ L₁.back j hs hm))

include hG hcap hK hMp hM in
/-- **All the saddles back and the steps** are two dots, the cap at the band, the map below and
the saddles back. -/
theorem exists_backs_merge (hp : p ≤ w) : ∀ (j : ℕ), p ≤ j → j ≤ w →
    ∀ {t t₁ t₂ s : ℤ} {N n n' m b b' : ℕ} (ht : t - t₁ = (j + 1 : ℕ)) (hn : n + (j + 1) = N)
      (hs : t₁ - s = 1) (hn' : n' + 1 = n) (ht₂ : t₂ - s = j) (hm : n' + j = m)
      (hd₁ : p + DottedTLGen.dot.dom + b = N) (hd₂ : p + DottedTLGen.dot.cod + b = N)
      (hd : DottedTLGen.dot.degree = t - t₂) (hc₁ : p + DottedTLGen.cap.dom + b' = N)
      (hc₂ : p + DottedTLGen.cap.cod + b' = m),
    ∃ (c : kˣ) (e : k), L.backs (j + 1) ht hn ≫ M j hs hn' =
      (c : k) • ((L.gen 0 .dot p b hd₁ hd₂ hd + e • L.bandDot 0 p hd) ≫
        L.gen 0 .cap p b' hc₁ hc₂ (degree_cap t₂) ≫ K 0 t₂ m ≫ L₁.backs j ht₂ hm) := by
  intro j
  induction j with
  | zero =>
    intro hj₀ _
    obtain rfl : p = 0 := by omega
    intro t t₁ t₂ s N n n' m b b' ht hn hs hn' ht₂ hm hd₁ hd₂ hd hc₁ hc₂
    obtain rfl : m = n' := by omega
    obtain rfl : s = t₂ := by omega
    obtain rfl : N = n + 1 := by omega
    obtain ⟨c₀, hc₀⟩ := hMp (b := b') hs hn' (n₁ := n + 1) rfl hc₁ hc₂
    obtain ⟨u, hu⟩ := hG s hc₁ hc₂
    obtain rfl : b = n := by simp only [DottedTLGen.dom] at hd₁; omega
    obtain ⟨c, e, he⟩ := L.back_down 0 (by omega) (t := t) (t₁ := t₁) (t₂ := s)
      (by push_cast at ht; omega) hs (n := b) (m := b + 1) rfl hd₁ hd₂ hd
    refine ⟨c₀ * c * u, (c : k)⁻¹ * e, ?_⟩
    rw [L.backs_succ 0 _ _ (t₁ := t) (n₁ := b + 1) (by push_cast at ht; omega) rfl, hc₀, hu]
    simp only [backs, eqToHom_refl, Category.id_comp, Category.comp_id, Linear.comp_smul,
      reassoc_of% he, Preadditive.add_comp, Linear.smul_comp, smul_add, smul_smul, Units.val_mul]
    congr 2 <;> field_simp
  | succ j ih =>
    intro hj₀ hj₁ t t₁ t₂ s N n n' m b b' ht hn hs hn' ht₂ hm hd₁ hd₂ hd hc₁ hc₂
    rcases Nat.lt_or_eq_of_le hj₀ with hlt | rfl
    · obtain ⟨c, hc⟩ := hM j (by omega) (by omega) (t := t₁ + 1) (t₁ := t₁) (s := s)
        (n := n + 1) (add_sub_cancel_left t₁ 1) hs rfl hn'
      obtain ⟨c', e, he⟩ := ih (by omega) (by omega) (t := t) (t₁ := t₁ + 1) (t₂ := t₂)
        (s := t₁) (N := N) (n := n + 1) (n' := n) (m := m) (b := b) (b' := b')
        (by push_cast at ht ⊢; omega) (by omega) (by omega) rfl
        (by push_cast at ht₂ ⊢; omega) (by omega) hd₁ hd₂ hd hc₁ hc₂
      refine ⟨c * c', e, ?_⟩
      rw [L.backs_succ (j + 1) _ _ (t₁ := t₁ + 1) (n₁ := n + 1) (by omega) rfl,
        L₁.backs_succ j _ _ (t₁ := t₁) (n₁ := n) hs hn']
      simp only [Category.assoc, hc, Linear.comp_smul, reassoc_of% he, Linear.smul_comp,
        smul_smul, Units.val_mul]
    · have e₁ := hd₁
      have e₂ := hc₁
      simp only [DottedTLGen.dom] at e₁ e₂
      obtain ⟨c₀, hc₀⟩ := hMp (b := b') hs hn' (n₁ := n + 1) rfl
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      obtain ⟨c, e, he⟩ := L.back_down (j + 1) (by omega) (t := t₁ + 1) (t₁ := t₁) (t₂ := s)
        (add_sub_cancel_left t₁ 1) hs (n := n) (m := n + 1) rfl
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
        (by simp only [DottedTLGen.degree]; omega)
      obtain ⟨u₁, hu₁⟩ := L.gen_backs (j + 1) (by omega) .dot (by simp) 0 (j + 1) b
        (t := t₁ + 1) (s := s) (t' := t) (s' := t₂) (n := n + 1) (m := n + 1) (n' := N) (m' := N)
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
        (by simp only [DottedTLGen.degree]; omega) (by omega) ht₂ (by omega) (by omega)
        (by omega) hd₁ hd₂ hd
      obtain ⟨e', he'⟩ := L.bandDot_backs (j + 1) (by omega) (j + 1) (by omega) (t := t) (s := t₂)
        (t' := t₁ + 1) (s' := s) (n := n + 1) (m := N) (by omega) ht₂ (by omega) hd
        (by simp only [DottedTLGen.degree]; omega)
      obtain ⟨u₄, hu₄⟩ := hG t₂ hc₁ hc₂
      obtain ⟨u₂, hu₂⟩ := L.exists_cap_backs G hcap (j + 1) le_rfl (t := t₂) (s := s) (n := n + 1)
        (n' := N) (m := n') (m' := m) 0 (j + 1) b' ht₂ (by omega) hm (by omega)
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) hc₁ hc₂
      obtain ⟨u₃, hu₃⟩ := L.exists_backs_transfer L₁ K hK (j + 1) le_rfl (t := t₂) (s := s)
        (n := n') (n' := m) ht₂ hm
      obtain rfl : b = n := by omega
      have hd' := (inv_smul_eq_iff₀ (Units.ne_zero u₁)).2 hu₁
      refine ⟨c₀ * c * u₁⁻¹ * u₂ * u₃ * u₄, e * e' * (u₁ : k) * (c : k)⁻¹, ?_⟩
      rw [L.backs_succ (j + 1) _ _ (t₁ := t₁ + 1) (n₁ := b + 1) (by omega) rfl, hc₀]
      simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp, reassoc_of% he,
        Preadditive.add_comp, Preadditive.comp_add, reassoc_of% he', reassoc_of% hd'.symm,
        reassoc_of% hu₂, hu₃, hu₄, smul_add, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]
      congr 2 <;> field_simp

include hG hcap hK hMp hM in
/-- **The fingers are natural in a cap at the slid component** whose steps are known. -/
theorem exists_bwdMap_cap_of_steps [CharZero k] [F₁.Additive] [F₁.Linear k]
    (hmir : L₁.mirror = L.mirror) (τ : F ⟶ F₁) (τ' : F' ⟶ F₁') (hp : p ≤ w)
    (hK₀ : ∀ t n, ∃ c : kˣ, K 0 t n =
      (c : k) • ((L.bot t n).hom ≫ τ'.app (obj k t n) ≫ (L₁.bot t n).inv))
    (htop : ∀ {t s : ℤ} {n N : ℕ} (ht : t - s = 1) (hn : n + 1 = N),
      ∃ c : kˣ, L.back (w + 1) ht hn ≫ (L.top s n).hom ≫ τ.app (obj k s n) =
        (c : k) • (M w ht hn ≫ (L₁.top s n).hom)) (l : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁ h →
      τ'.app (strandPower k l) ≫ L₁.bwdMap l ≫ h (l + w) =
        (c : k) • (L.bwdMap l ≫ τ.app (strandPower k (l + (w + 2))) ≫ h (l + (w + 2))) := by
  refine L.exists_bwdMap_cap L₁ hmir τ τ' (Nat.add_sub_cancel' hp) (fun l => ?_) l
  obtain ⟨c₁, hc₁⟩ := htop (t := -((l + (w + 2) : ℕ) : ℤ) + 1) (N := l + (w + 2) + 1)
    (s := -((l + (w + 2) : ℕ) : ℤ)) (n := l + (w + 2)) (add_sub_cancel_left _ 1) rfl
  obtain ⟨c₂, e, he⟩ := exists_backs_merge L L₁ K M G hG hcap hK hMp hM hp w hp le_rfl (t := -(l : ℤ))
    (t₁ := -((l + (w + 2) : ℕ) : ℤ) + 1) (t₂ := -(l : ℤ) - 2)
    (s := -((l + (w + 2) : ℕ) : ℤ)) (N := l + (w + 2) + (w + 2)) (n := l + (w + 2) + 1)
    (n' := l + (w + 2)) (m := l + 2 * w + 2) (b := l + (w + 2) + (w + 2) - (p + 1))
    (b' := l + w + (w - p) + 2) (by omega) (by omega) (add_sub_cancel_left _ 1) rfl (by omega)
    (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨c₃, hc₃⟩ := hK₀ (-(l : ℤ) - 2) (l + 2 * w + 2)
  refine ⟨c₁ * c₂ * c₃, e, p, p, by omega, Or.inl rfl, ?_⟩
  rw [L.backs_succ (w + 1) _ _ (t₁ := -((l + (w + 2) : ℕ) : ℤ) + 1) (n₁ := l + (w + 2) + 1)
    (add_sub_cancel_left _ 1) rfl]
  simp only [Category.assoc, hc₁, Linear.comp_smul, reassoc_of% he, hc₃, Linear.smul_comp,
    smul_smul, Units.val_mul, mul_assoc]

end BandLevels

end FoamCat

end
