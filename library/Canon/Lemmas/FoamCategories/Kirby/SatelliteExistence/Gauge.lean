import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Potential
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

/-!
# A cocycle on the squares of an upward closed set is a coboundary

Units on the squares in an upward closed set of tuples of multiplicities, one copy for each label,
that satisfy the identity of the cube are made trivial by units on the edges, chosen equal at the
two ends of an edge between labels that continues upwards. The directions are treated one after
another, each by a potential.

## Main results

* `FoamCat.exists_gauge`.
-/

namespace FoamCat

variable {G : Type*} [CommGroup G] {r : ℕ} {T : Type*}

/-- The units `K` on squares changed by the units `γ` on edges. -/
def gaugedSquare (K : Fin r → Fin r → T → (Fin r → ℕ) → G) (γ : Fin r → T → (Fin r → ℕ) → G)
    (a b : Fin r) (τ : T) (s : Fin r → ℕ) : G :=
  K a b τ s * γ a τ s * γ b τ (stepUp s a) * (γ b τ s * γ a τ (stepUp s b))⁻¹

/-- Changing twice is changing by the product. -/
theorem gaugedSquare_mul (K : Fin r → Fin r → T → (Fin r → ℕ) → G)
    (γ δ : Fin r → T → (Fin r → ℕ) → G) (a b : Fin r) (τ : T) (s : Fin r → ℕ) :
    gaugedSquare K (fun i τ s => γ i τ s * δ i τ s) a b τ s =
      gaugedSquare (gaugedSquare K γ) δ a b τ s := by
  apply Additive.ofMul.injective
  simp only [gaugedSquare, ofMul_mul, ofMul_inv]
  abel

/-- **Cocycles on squares are coboundaries**, by edge units that agree along the edges between
labels that continue upwards. -/
theorem exists_gauge (K : Fin r → Fin r → T → (Fin r → ℕ) → G) (U : T → (Fin r → ℕ) → Prop)
    (hU : ∀ τ s i, U τ s → U τ (stepUp s i))
    (hskew : ∀ τ s a b, U τ s → K b a τ s = (K a b τ s)⁻¹)
    (hdiag : ∀ τ s a, U τ s → K a a τ s = 1)
    (hcube : ∀ τ s a b l, U τ s →
      K a b τ s * K a l τ (stepUp s b) * K b l τ s =
        K b l τ (stepUp s a) * K a l τ s * K a b τ (stepUp s l))
    (R : T → T → (Fin r → ℕ) → Prop) (hRU : ∀ τ τ' s, R τ τ' s → U τ s ∧ U τ' s)
    (hR : ∀ τ τ' s, R τ τ' s →
      (∀ i, R τ τ' (stepUp s i)) ∧ ∀ a b, K a b τ s = K a b τ' s) :
    ∃ γ : Fin r → T → (Fin r → ℕ) → G,
      (∀ τ s a b, U τ s →
        K a b τ s * γ a τ s * γ b τ (stepUp s a) = γ b τ s * γ a τ (stepUp s b)) ∧
      ∀ τ τ' s a, R τ τ' s → γ a τ s = γ a τ' s := by
  classical
  suffices h : ∀ S : Finset (Fin r), ∃ γ : Fin r → T → (Fin r → ℕ) → G,
      (∀ τ τ' s a, R τ τ' s → γ a τ s = γ a τ' s) ∧
      ∀ τ s, U τ s → ∀ a ∈ S, ∀ b, gaugedSquare K γ a b τ s = 1 by
    obtain ⟨γ, hγR, hγ⟩ := h Finset.univ
    exact ⟨γ, fun τ s a b hs => mul_inv_eq_one.1 (hγ τ s hs a (Finset.mem_univ a) b), hγR⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ => rfl, fun _ _ _ a ha =>
      absurd ha (Finset.notMem_empty a)⟩
  | insert i S _ ih =>
    obtain ⟨γ, hγR, hγ⟩ := ih
    obtain ⟨L, hLdef⟩ : ∃ L, L = gaugedSquare K γ := ⟨_, rfl⟩
    have skew : ∀ τ s a b, U τ s → L b a τ s = (L a b τ s)⁻¹ := fun τ s a b hs => by
      subst hLdef
      apply Additive.ofMul.injective
      simp only [gaugedSquare, hskew τ s a b hs, ofMul_mul, ofMul_inv]
      abel
    have diag : ∀ τ s a, U τ s → L a a τ s = 1 := fun τ s a hs => by
      subst hLdef
      rw [gaugedSquare, hdiag τ s a hs, one_mul, mul_inv_cancel]
    have cube : ∀ τ s a b l, U τ s →
        L a b τ s * L a l τ (stepUp s b) * L b l τ s =
          L b l τ (stepUp s a) * L a l τ s * L a b τ (stepUp s l) := fun τ s a b l hs => by
      subst hLdef
      apply Additive.ofMul.injective
      have h := congrArg Additive.ofMul (hcube τ s a b l hs)
      simp only [gaugedSquare, ofMul_mul, ofMul_inv, stepUp_comm s l a, stepUp_comm s b a,
        stepUp_comm s l b] at h ⊢
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      abel
    have hL : ∀ τ τ' s a b, R τ τ' s → L a b τ s = L a b τ' s := fun τ τ' s a b h => by
      subst hLdef
      simp only [gaugedSquare, (hR τ τ' s h).2, hγR τ τ' s _ h, hγR τ τ' _ _ ((hR τ τ' s h).1 _)]
    have inv : ∀ τ s d b, U τ s → d ∈ S → L i b τ (stepUp s d) = L i b τ s := by
      intro τ s d b hs hd
      have h := cube τ s d i b hs
      have h1 : ∀ c s', U τ s' → L d c τ s' = 1 := fun c s' hs' => hLdef ▸ hγ τ s' hs' d hd c
      rw [h1 i s hs, h1 b _ (hU τ s i hs), h1 b s hs, h1 i _ (hU τ s b hs), one_mul, one_mul,
        mul_one, mul_one] at h
      exact h.symm
    -- the tuples with the places treated so far varying and the others fixed
    obtain ⟨S', hS'⟩ : ∃ S', S' = insert i S := ⟨_, rfl⟩
    rw [← hS']
    let mix (o s : Fin r → ℕ) : Fin r → ℕ := fun d => if d ∈ S' then s d else o d
    have mix_step : ∀ o s d,
        mix o (stepUp s d) = if d ∈ S' then stepUp (mix o s) d else mix o s := by
      intro o s d
      funext e
      rcases eq_or_ne e d with rfl | he
      · by_cases hd : e ∈ S' <;> simp [mix, hd, stepUp]
      · by_cases hd : d ∈ S' <;> simp [mix, hd, stepUp, he]
    let c (d : Fin r) (τ : T × Fin r × (Fin r → ℕ)) (s : Fin r → ℕ) : G :=
      if d = i ∧ τ.2.1 ∉ S' then (L i τ.2.1 τ.1 (mix τ.2.2 s))⁻¹ else 1
    obtain ⟨f, hf, hfR⟩ := exists_potential c (fun τ s => U τ.1 (mix τ.2.2 s))
      (fun τ s d h => by
        rw [mix_step]
        split_ifs
        exacts [hU _ _ d h, h])
      (fun τ s d e h => by
        have same : ∀ e, e ≠ i → c i τ (stepUp s e) = c i τ s := by
          intro e he
          simp only [c]
          split_ifs
          · rw [mix_step]
            split_ifs with he'
            · rw [inv _ _ e _ h ((Finset.mem_insert.1 (hS' ▸ he')).resolve_left he)]
            · rfl
          · rfl
        have one : ∀ d, d ≠ i → ∀ s, c d τ s = 1 := fun d hd s => if_neg fun h => hd h.1
        rcases eq_or_ne d i with rfl | hd
        · rcases eq_or_ne e d with rfl | he
          · rfl
          · rw [one e he, one e he, same e he, one_mul, mul_one]
        · rcases eq_or_ne e i with rfl | he
          · rw [one d hd, one d hd, same d hd, one_mul, mul_one]
          · rw [one d hd, one d hd, one e he, one e he])
      (fun τ τ' s => τ.2 = τ'.2 ∧ R τ.1 τ'.1 (mix τ.2.2 s))
      (fun τ τ' s ⟨hp, h⟩ d => ⟨⟨hp, by
        rw [mix_step]
        split_ifs
        exacts [(hR _ _ _ h).1 d, h]⟩, by
          simp only [c, ← hp, hL _ _ _ _ _ h]⟩)
    let δ (b : Fin r) (τ : T) (s : Fin r → ℕ) : G :=
      if b ∈ S' then 1
      else f (τ, b, fun d => if d ∈ S' then 0 else s d) (fun d => if d ∈ S' then s d else 0)
    have split : ∀ s, mix (fun d => if d ∈ S' then 0 else s d)
        (fun d => if d ∈ S' then s d else 0) = s := fun s => funext fun d => by
      by_cases hd : d ∈ S' <;> simp [mix, hd]
    have δ_step : ∀ τ s d b, U τ s → d ∈ S' → b ∉ S' →
        δ b τ (stepUp s d) = (if d = i then (L i b τ s)⁻¹ else 1) * δ b τ s := by
      intro τ s d b hs hd hb
      have e₁ : (fun e => if e ∈ S' then (0 : ℕ) else stepUp s d e) =
          fun e => if e ∈ S' then 0 else s e := funext fun e => by
        by_cases he : e ∈ S'
        · simp [he]
        · have : e ≠ d := fun h => he (h ▸ hd)
          simp [he, stepUp, this]
      have e₂ : (fun e => if e ∈ S' then stepUp s d e else 0) =
          stepUp (fun e => if e ∈ S' then s e else 0) d := funext fun e => by
        rcases eq_or_ne e d with rfl | he
        · simp [hd, stepUp]
        · by_cases he' : e ∈ S' <;> simp [he', stepUp, he]
      simp only [δ, if_neg hb, e₁, e₂]
      rw [hf (τ, b, _) _ d (by simpa only [split] using hs)]
      simp only [c, hb, not_false_eq_true, and_true, split]
    refine ⟨fun b τ s => γ b τ s * δ b τ s, fun τ τ' s b h => ?_, fun τ s hs a ha b => ?_⟩
    · have hU' := hRU τ τ' s h
      dsimp only
      rw [hγR τ τ' s b h]
      refine congrArg (_ * ·) ?_
      simp only [δ]
      split_ifs
      · rfl
      · exact (hfR (τ, b, _) (τ', b, _) _ (by simpa only [split] using hU'.1)
          (by simpa only [split] using hU'.2) ⟨rfl, by simpa only [split] using h⟩).symm
    · rw [gaugedSquare_mul, ← hLdef, gaugedSquare]
      have hδ : ∀ s', δ a τ s' = 1 := fun s' => if_pos ha
      rw [hδ, hδ, mul_one, mul_one]
      by_cases hb : b ∈ S'
      · have hδb : ∀ s', δ b τ s' = 1 := fun s' => if_pos hb
        rw [hδb, hδb, mul_one, inv_one, mul_one]
        subst hS'
        rcases Finset.mem_insert.1 ha with rfl | haS
        · rcases Finset.mem_insert.1 hb with rfl | hbS
          · exact diag τ s _ hs
          · rw [skew τ s b _ hs, hLdef, hγ τ s hs b hbS, inv_one]
        · rw [hLdef]; exact hγ τ s hs a haS b
      · rw [δ_step τ s a b hs ha hb]
        split_ifs with hai
        · subst hai
          rw [mul_inv_cancel_left, mul_inv_cancel]
        · have : L a b τ s = 1 := hLdef ▸
            hγ τ s hs a ((Finset.mem_insert.1 (hS' ▸ ha)).resolve_left hai) b
          rw [this, one_mul, one_mul, mul_inv_cancel]

end FoamCat
