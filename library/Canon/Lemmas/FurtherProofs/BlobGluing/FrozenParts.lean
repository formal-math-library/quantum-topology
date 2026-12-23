/-
Exactness of complexes of finite sets from the exactness over frozen parts.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.SetChains
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.LinearCombination

/-!
# Frozen parts

Chains on finite sets with coefficients `V B` that grow when an element is forgotten.  If the sets
have a rank and a type such that forgetting an element lowers the rank or keeps the type, then
cycles modulo the sets of rank zero bound as soon as they do so for each rank and type.

## Main results

* `FurtherProofs.BlobGluing.exists_setDiff_of_rank`
-/

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type*} [CommRing R] {γ : Type*} [LinearOrder γ] {L : Type*} [AddCommGroup L]
  [Module R L] {V : Finset γ → Submodule R L}

/-- **Exactness by rank and type.** -/
theorem exists_setDiff_of_rank {κ : Type*} (hV : ∀ B, ∀ c ∈ B, V B ≤ V (B.erase c))
    (ρ : Finset γ → ℕ) (τ : Finset γ → κ) (m : ℕ)
    (hρ : ∀ B, B.card ≤ m + 1 → V B ≠ ⊥ → ∀ c ∈ B, ρ (B.erase c) ≤ ρ B)
    (hτ : ∀ B, B.card ≤ m + 1 → V B ≠ ⊥ → ∀ c ∈ B, ρ B ≠ 0 → ρ (B.erase c) = ρ B →
      τ (B.erase c) = τ B)
    (hex : ∀ r ≠ 0, ∀ t, ∀ y ∈ chainsOn {B | B.card = m ∧ ρ B = r ∧ τ B = t} V,
      (∀ B, ρ B = r → τ B = t → setDiff R L y B = 0) →
        ∃ w ∈ chainsOn {B | B.card = m + 1 ∧ ρ B = r ∧ τ B = t} V,
          ∀ B, ρ B = r → τ B = t → setDiff R L w B = y B)
    {z : Finset γ →₀ L} (hz : z ∈ chainsOn {B | B.card = m} V)
    (hdz : ∀ B, ρ B ≠ 0 → setDiff R L z B = 0) :
    ∃ w ∈ chainsOn {B | B.card = m + 1} V, ∀ B, ρ B ≠ 0 → setDiff R L w B = z B := by
  classical
  have key : ∀ r, ∀ z ∈ chainsOn {B | B.card = m ∧ ρ B ≤ r} V,
      (∀ B, ρ B ≠ 0 → setDiff R L z B = 0) →
      ∃ w ∈ chainsOn {B | B.card = m + 1} V, ∀ B, ρ B ≠ 0 → setDiff R L w B = z B := by
    intro r
    induction r with
    | zero =>
      intro z hz _
      refine ⟨0, zero_mem _, fun B hB => ?_⟩
      by_contra h
      rw [map_zero] at h
      exact hB (Nat.le_zero.1 (hz B (Ne.symm h)).1.2)
    | succ r ih =>
      intro z hz hdz
      -- the part of rank `r + 1` and type `t`
      let y : κ → Finset γ →₀ L := fun t => z.filter fun B => ρ B = r + 1 ∧ τ B = t
      have ypos : ∀ t B, ρ B = r + 1 ∧ τ B = t → y t B = z B := fun t B h =>
        Finsupp.filter_apply_pos (fun B => ρ B = r + 1 ∧ τ B = t) z h
      have yneg : ∀ t B, ¬(ρ B = r + 1 ∧ τ B = t) → y t B = 0 := fun t B h =>
        Finsupp.filter_apply_neg (fun B => ρ B = r + 1 ∧ τ B = t) z h
      have hy : ∀ t, y t ∈ chainsOn {B | B.card = m ∧ ρ B = r + 1 ∧ τ B = t} V := fun t B hB => by
        by_cases h : ρ B = r + 1 ∧ τ B = t
        · rw [ypos t B h] at hB ⊢
          exact ⟨⟨(hz B hB).1.1, h⟩, (hz B hB).2⟩
        · exact absurd (yneg t B h) hB
      have hdy : ∀ t B, ρ B = r + 1 → τ B = t → setDiff R L (y t) B = 0 := by
        intro t B hB ht
        have hrest : setDiff R L (z - y t) B = 0 := by
          by_contra h
          obtain ⟨B', c, hc, hB', rfl⟩ := exists_erase_of_setDiff_ne_zero h
          have hzB' : z B' ≠ 0 := fun h0 => hB' (by
            rw [Finsupp.sub_apply, h0, zero_sub, neg_eq_zero]
            by_cases h' : ρ B' = r + 1 ∧ τ B' = t
            · rw [ypos t B' h', h0]
            · rw [yneg t B' h'])
          have hVB' : V B' ≠ ⊥ := fun e => hzB' ((Submodule.mem_bot R).1 (e ▸ (hz B' hzB').2))
          have hcard : B'.card ≤ m + 1 := by have := (hz B' hzB').1.1; omega
          have h1 := hρ B' hcard hVB' c hc
          have h2 := (hz B' hzB').1.2
          have h3 : ρ B' = r + 1 := by omega
          have h4 := hτ B' hcard hVB' c hc (by omega) (by omega)
          exact hB' (by rw [Finsupp.sub_apply, ypos t B' ⟨h3, h4 ▸ ht⟩, sub_self])
        rw [map_sub, Finsupp.sub_apply, hdz B (by omega), zero_sub, neg_eq_zero] at hrest
        exact hrest
      choose w hw hdw using fun t => hex (r + 1) (by omega) t (y t) (hy t) (hdy t)
      let T := z.support.image τ
      have hsum : ∑ t ∈ T, w t ∈ chainsOn {B | B.card = m + 1} V :=
        Submodule.sum_mem _ fun t _ B hB => ⟨(hw t B hB).1.1, (hw t B hB).2⟩
      -- the differential of the sum in rank `r + 1`
      have hother : ∀ t B, ρ B ≥ r + 1 → ¬(ρ B = r + 1 ∧ τ B = t) → setDiff R L (w t) B = 0 := by
        intro t B hB hne
        by_contra h
        obtain ⟨B', c, hc, hB', rfl⟩ := exists_erase_of_setDiff_ne_zero h
        obtain ⟨⟨hcard, hr, ht⟩, hVB⟩ := hw t B' hB'
        have hVB' : V B' ≠ ⊥ := fun e => hB' ((Submodule.mem_bot R).1 (e ▸ hVB))
        have h1 := hρ B' hcard.le hVB' c hc
        have h3 : ρ (B'.erase c) = r + 1 := by omega
        exact hne ⟨h3, (hτ B' hcard.le hVB' c hc (by omega) (by omega)).trans ht⟩
      have htop : ∀ B, r + 1 ≤ ρ B → setDiff R L (∑ t ∈ T, w t) B = z B := by
        intro B hB
        rw [map_sum, Finsupp.finsetSum_apply]
        rcases eq_or_lt_of_le hB with hB' | hB'
        · by_cases hT : τ B ∈ T
          · rw [Finset.sum_eq_single_of_mem _ hT fun t _ ht =>
              hother t B hB fun h => ht h.2.symm, hdw _ B hB'.symm rfl,
              ypos _ B ⟨hB'.symm, rfl⟩]
          · rw [Finset.sum_eq_zero fun t ht => hother t B hB fun h => hT (h.2 ▸ ht)]
            by_contra h
            exact hT (Finset.mem_image_of_mem τ (Finsupp.mem_support_iff.2 (Ne.symm h)))
        · rw [Finset.sum_eq_zero fun t _ => hother t B hB fun h => hB'.ne' h.1]
          by_contra h
          have := (hz B (Ne.symm h)).1.2
          omega
      obtain ⟨w', hw', hdw'⟩ := ih (z - setDiff R L (∑ t ∈ T, w t)) (fun B hB => by
          have hd : setDiff R L (∑ t ∈ T, w t) ∈ chainsOn {B | B.card = m} V :=
            setDiff_mem_chainsOn (fun B hB c hc _ => ⟨by
              have : B.card = m + 1 := hB
              show (B.erase c).card = m
              rw [Finset.card_erase_of_mem hc]
              omega, hV B c hc⟩) hsum
          have hmem : z - setDiff R L (∑ t ∈ T, w t) ∈ chainsOn {B | B.card = m} V :=
            sub_mem (fun B hB => ⟨(hz B hB).1.1, (hz B hB).2⟩) hd
          refine ⟨⟨(hmem B hB).1, ?_⟩, (hmem B hB).2⟩
          by_contra h
          exact hB (by rw [Finsupp.sub_apply, htop B (by omega), sub_self])) fun B hB => by
        rw [map_sub, setDiff_setDiff, sub_zero, hdz B hB]
      refine ⟨w' + ∑ t ∈ T, w t, add_mem hw' hsum, fun B hB => ?_⟩
      rw [map_add, Finsupp.add_apply, hdw' B hB, Finsupp.sub_apply, sub_add_cancel]
  exact key (z.support.sup ρ) z (fun B hB => ⟨⟨(hz B hB).1,
    Finset.le_sup (f := ρ) (Finsupp.mem_support_iff.2 hB)⟩, (hz B hB).2⟩) hdz

variable (R) in
/-- Cycles on the `e`-element subsets of `A` with coefficients in `G` bound. -/
def ExactAt (A : Set γ) (G : Finset γ → Submodule R L) (e : ℕ) : Prop :=
  ∀ y ∈ chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e} G, setDiff R L y = 0 →
    ∃ w ∈ chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e + 1} G, setDiff R L w = y

theorem ExactAt.congr {A : Set γ} {G G' : Finset γ → Submodule R L} {e : ℕ}
    (h : ∀ P : Finset γ, (P : Set γ) ⊆ A → G P = G' P) (hG : ExactAt R A G e) :
    ExactAt R A G' e := fun y hy hdy => by
  obtain ⟨w, hw, hdw⟩ := hG y (fun P hP => ⟨(hy P hP).1, h P (hy P hP).1.1 ▸ (hy P hP).2⟩) hdy
  exact ⟨w, fun P hP => ⟨(hw P hP).1, h P (hw P hP).1.1 ▸ (hw P hP).2⟩, hdw⟩

/-- Zero complexes are exact. -/
theorem exactAt_of_eq_bot {A : Set γ} {G : Finset γ → Submodule R L} {e : ℕ}
    (h : ∀ P : Finset γ, (P : Set γ) ⊆ A → G P = ⊥) : ExactAt R A G e := fun y hy _ => by
  refine ⟨0, zero_mem _, ?_⟩
  ext P
  by_contra h0
  rw [map_zero] at h0
  have h1 := (hy P (Ne.symm h0)).2
  rw [h P (hy P (Ne.symm h0)).1.1, Submodule.mem_bot] at h1
  exact h0 h1.symm

section Join

variable (Φ : Finset γ)

/-- The sign of moving the elements of `P` past those of `Φ`. -/
def joinSign (P : Finset γ) : ℤ := ∏ c ∈ P, placeSign c Φ

theorem joinSign_mul_self (P : Finset γ) : joinSign Φ P * joinSign Φ P = 1 := by
  rw [joinSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun c _ => placeSign_mul_self c Φ

/-- The place of an element in a disjoint union. -/
theorem placeSign_union {P : Finset γ} (h : Disjoint Φ P) (c : γ) :
    placeSign c (Φ ∪ P) = placeSign c Φ * placeSign c P := by
  rw [placeSign, placeSign, placeSign, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter h), pow_add]

variable (R L) in
/-- Adding the elements of `Φ` to sets that are disjoint from it. -/
def joinSet : (Finset γ →₀ L) →ₗ[R] (Finset γ →₀ L) :=
  Finsupp.lsum R fun P => joinSign Φ P • Finsupp.lsingle (Φ ∪ P)

theorem joinSet_single (P : Finset γ) (x : L) :
    joinSet R L Φ (Finsupp.single P x) = joinSign Φ P • Finsupp.single (Φ ∪ P) x := by
  rw [joinSet, Finsupp.lsum_single]
  rfl

variable {Φ} {A : Set γ} (hA : ∀ c ∈ A, c ∉ Φ)

include hA in
theorem union_inj {P P' : Finset γ} (hP : ↑P ⊆ A) (hP' : ↑P' ⊆ A) (h : Φ ∪ P = Φ ∪ P') :
    P = P' := by
  have key : ∀ {P P' : Finset γ}, ↑P ⊆ A → Φ ∪ P = Φ ∪ P' → P ⊆ P' := fun hP h c hc =>
    (Finset.mem_union.1 (h ▸ Finset.mem_union_right Φ hc)).resolve_left (hA c (hP hc))
  exact (key hP h).antisymm (key hP' h.symm)

include hA in
/-- The value of a joined chain. -/
theorem joinSet_apply {z : Finset γ →₀ L} (hz : ∀ P, z P ≠ 0 → ↑P ⊆ A) {P : Finset γ}
    (hP : ↑P ⊆ A) : joinSet R L Φ z (Φ ∪ P) = joinSign Φ P • z P := by
  refine map_eq_of_mem_chainsOn (Q := {P : Finset γ | (P : Set γ) ⊆ A}) (V := fun _ => ⊤)
    (f := Finsupp.lapply (Φ ∪ P) ∘ₗ joinSet R L Φ) (g := joinSign Φ P • Finsupp.lapply P)
    (fun P' hP' x _ => ?_) fun P' hP' => ⟨hz P' hP', trivial⟩
  rw [LinearMap.comp_apply, joinSet_single, LinearMap.smul_apply, map_zsmul, Finsupp.lapply_apply,
    Finsupp.lapply_apply]
  rcases eq_or_ne P' P with rfl | hne
  · simp
  · rw [Finsupp.single_eq_of_ne fun h => hne (union_inj hA hP hP' h).symm,
      Finsupp.single_eq_of_ne hne.symm, smul_zero, smul_zero]

include hA in
/-- The value of the differential of a joined chain on the sets that contain `Φ`. -/
theorem setDiff_joinSet_apply {z : Finset γ →₀ L} (hz : ∀ P, z P ≠ 0 → ↑P ⊆ A) {P : Finset γ}
    (hP : ↑P ⊆ A) :
    setDiff R L (joinSet R L Φ z) (Φ ∪ P) = joinSign Φ P • setDiff R L z P := by
  refine map_eq_of_mem_chainsOn (Q := {P : Finset γ | (P : Set γ) ⊆ A}) (V := fun _ => ⊤)
    (f := Finsupp.lapply (Φ ∪ P) ∘ₗ setDiff R L ∘ₗ joinSet R L Φ)
    (g := joinSign Φ P • Finsupp.lapply P ∘ₗ setDiff R L)
    (fun P' hP' x _ => ?_) fun P' hP' => ⟨hz P' hP', trivial⟩
  have hdis : Disjoint Φ P' := Finset.disjoint_right.2 fun c hc => hA c (hP' hc)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, joinSet_single, LinearMap.smul_apply,
    LinearMap.comp_apply, map_zsmul, map_zsmul, setDiff_single, setDiff_single,
    Finset.sum_union hdis, map_add, map_sum, map_sum, map_sum, Finset.sum_eq_zero fun c hc => ?_,
    zero_add, Finset.smul_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hP'c : ((P'.erase c : Finset γ) : Set γ) ⊆ A := fun b hb =>
      hP' (Finset.mem_of_mem_erase hb)
    rw [placeSign_union Φ hdis, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (hA c (hP' hc)), joinSign, ← Finset.mul_prod_erase P' _ hc,
      map_zsmul, map_zsmul, smul_smul, smul_smul, Finsupp.lapply_apply, Finsupp.lapply_apply]
    rcases eq_or_ne (P'.erase c) P with rfl | hne
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, joinSign]
      congr 1
      linear_combination (placeSign c P' * ∏ c ∈ P'.erase c, placeSign c Φ) *
        placeSign_mul_self c Φ
    · rw [Finsupp.single_eq_of_ne fun h => hne (union_inj hA hP hP'c h).symm,
        Finsupp.single_eq_of_ne hne.symm, smul_zero, smul_zero]
  · rw [map_zsmul, Finsupp.lapply_apply, Finsupp.single_eq_of_ne, smul_zero]
    exact fun h => Finset.notMem_erase c (Φ ∪ P') (h ▸ Finset.mem_union_left P hc)

include hA in
/-- Exactness of the free parts gives exactness on the sets that contain `Φ`. -/
theorem exists_setDiff_of_exactAt {e : ℕ} (h : ExactAt R A (fun P => V (Φ ∪ P)) e)
    {y : Finset γ →₀ L}
    (hy : y ∈ chainsOn {B | ∃ P : Finset γ, (P : Set γ) ⊆ A ∧ P.card = e ∧ Φ ∪ P = B} V)
    (hdy : ∀ P : Finset γ, (P : Set γ) ⊆ A → setDiff R L y (Φ ∪ P) = 0) :
    ∃ w ∈ chainsOn {B | ∃ P : Finset γ, (P : Set γ) ⊆ A ∧ P.card = e + 1 ∧ Φ ∪ P = B} V,
      ∀ P : Finset γ, (P : Set γ) ⊆ A → setDiff R L w (Φ ∪ P) = y (Φ ∪ P) := by
  -- the free part of `y`
  let cut : (Finset γ →₀ L) →ₗ[R] (Finset γ →₀ L) :=
    Finsupp.lsum R fun B => joinSign Φ (B \ Φ) • Finsupp.lsingle (B \ Φ)
  have hcut : ∀ (P : Finset γ) (x : L), (P : Set γ) ⊆ A →
      cut (Finsupp.single (Φ ∪ P) x) = joinSign Φ P • Finsupp.single P x := fun P x hP => by
    rw [Finsupp.lsum_single, Finset.union_sdiff_cancel_left
      (Finset.disjoint_right.2 fun c hc => hA c (hP hc))]
    rfl
  have hyc : joinSet R L Φ (cut y) = y := map_eq_of_mem_chainsOn (f := joinSet R L Φ ∘ₗ cut)
    (g := LinearMap.id) (fun B hB x _ => by
      obtain ⟨P, hP, -, rfl⟩ := hB
      rw [LinearMap.comp_apply, hcut P x hP, map_zsmul, joinSet_single, smul_smul,
        joinSign_mul_self, one_smul, LinearMap.id_apply]) hy
  have hmem : cut y ∈ chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e} fun P => V (Φ ∪ P) :=
    map_mem_of_mem_chainsOn (fun B hB x hx => by
      obtain ⟨P, hP, he, rfl⟩ := hB
      rw [hcut P x hP]
      exact zsmul_mem (single_mem_chainsOn (Q := {P | (P : Set γ) ⊆ A ∧ P.card = e})
        (V := fun P => V (Φ ∪ P)) ⟨hP, he⟩ hx) _) hy
  obtain ⟨w, hw, hdw⟩ := h (cut y) hmem (by
    ext P
    by_contra h0
    obtain ⟨P', c, hc, hP', rfl⟩ := exists_erase_of_setDiff_ne_zero h0
    have hP : ((P'.erase c : Finset γ) : Set γ) ⊆ A := fun b hb =>
      (hmem P' hP').1.1 (Finset.mem_of_mem_erase hb)
    have h1 := setDiff_joinSet_apply (R := R) hA (fun P hP => (hmem P hP).1.1) hP
    rw [hyc, hdy _ hP] at h1
    refine h0 ?_
    rw [← one_smul ℤ (setDiff R L (cut y) _), ← joinSign_mul_self Φ (P'.erase c), ← smul_smul, ← h1,
      smul_zero]
    rfl)
  refine ⟨joinSet R L Φ w, map_mem_of_mem_chainsOn (fun P hP x hx => ?_) hw, fun P hP => ?_⟩
  · rw [joinSet_single]
    exact zsmul_mem (single_mem_chainsOn (Q := {B | ∃ P : Finset γ, (P : Set γ) ⊆ A ∧
      P.card = e + 1 ∧ Φ ∪ P = B}) ⟨P, hP.1, hP.2, rfl⟩ hx) _
  · rw [setDiff_joinSet_apply hA (fun P hP => (hw P hP).1.1) hP, hdw,
      ← joinSet_apply (R := R) hA (fun P hP => (hmem P hP).1.1) hP, hyc]

end Join

/-- **Big elements.** Let `Q` be a family of sets, closed under forgetting elements, that contains
the sets without big elements, and that can be tested after forgetting the elements inside a big
one.  If the small elements inside a big one `T` that has no other element inside give exact
complexes, whatever else is present, then cycles modulo `Q` bound modulo `Q`. -/
theorem exists_setDiff_of_inner (hV : ∀ B, ∀ c ∈ B, V B ≤ V (B.erase c)) (inside : γ → γ → Prop)
    [IsStrictOrder γ inside] (big : Set γ) (Q : Set (Finset γ)) (m : ℕ)
    (hQ : ∀ B ∈ Q, ∀ c ∈ B, B.erase c ∈ Q)
    (hsmall : ∀ B : Finset γ, B.card ≤ m → V B ≠ ⊥ → (∀ p ∈ B, p ∉ big) → B ∈ Q)
    (hin : ∀ Φ P : Finset γ, ∀ T ∈ Φ, T ∈ big → (∀ p ∈ P, inside p T) → V (Φ ∪ P) ≠ ⊥ → Φ ∈ Q →
      Φ ∪ P ∈ Q)
    (hex : ∀ Φ : Finset γ, ∀ T ∈ Φ, T ∈ big → Φ ∉ Q → (∀ p ∈ Φ, ¬inside p T) → ∀ e,
      e + Φ.card = m → ExactAt R {p | p ∉ big ∧ inside p T} (fun P => V (Φ ∪ P)) e)
    {z : Finset γ →₀ L} (hz : z ∈ chainsOn {B | B.card = m} V)
    (hdz : ∀ B, B ∉ Q → setDiff R L z B = 0) :
    ∃ w ∈ chainsOn {B | B.card = m + 1} V, ∀ B, B ∉ Q → setDiff R L w B = z B := by
  classical
  -- the elements inside an innermost big element, which depends on the big elements only
  have hleast : ∀ S : Finset γ, ∃ I : Set γ, S.Nonempty →
      ∃ T ∈ S, (∀ p ∈ S, ¬inside p T) ∧ I = {p | inside p T} := fun S => by
    by_cases hS : S.Nonempty
    · obtain ⟨⟨T, hT⟩, -, hmin⟩ := (S.finite_toSet.wellFoundedOn (r := inside)).has_min Set.univ
        ⟨⟨hS.choose, hS.choose_spec⟩, trivial⟩
      exact ⟨{p | inside p T}, fun _ => ⟨T, hT, fun p hp => hmin ⟨p, hp⟩ trivial, rfl⟩⟩
    · exact ⟨∅, fun h => absurd h hS⟩
  choose I hI using hleast
  let S : Finset γ → Finset γ := fun B => B.filter (· ∈ big)
  let τ : Finset γ → Finset γ := fun B => B.filter fun p => p ∈ big ∨ p ∉ I (S B)
  let ρ : Finset γ → ℕ := fun B => if B ∈ Q then 0 else (S B).card * (m + 2) + (τ B).card + 1
  have hρ0 : ∀ B, ρ B ≠ 0 ↔ B ∉ Q := fun B => by
    simp only [ρ]
    split_ifs with h <;> simp [h]
  have hρ1 : ∀ B, B ∉ Q → ρ B = (S B).card * (m + 2) + (τ B).card + 1 := fun B h => if_neg h
  -- forgetting a big element
  have hbig : ∀ B c, c ∈ B → c ∈ big → B.card ≤ m + 1 → B ∉ Q → ρ (B.erase c) < ρ B := by
    intro B c hc hcb hcard hB
    have h1 : (S (B.erase c)).card + 1 = (S B).card := by
      rw [← Finset.card_erase_add_one (s := S B) (Finset.mem_filter.2 ⟨hc, hcb⟩),
        ← Finset.filter_erase]
    have h2 : (τ (B.erase c)).card ≤ m := (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_erase_of_mem hc]; omega)
    by_cases hB' : B.erase c ∈ Q
    · rw [hρ1 B hB, show ρ (B.erase c) = 0 from if_pos hB']
      omega
    · rw [hρ1 B hB, hρ1 _ hB', ← h1, add_mul]
      omega
  -- forgetting a small element
  have hsm : ∀ B c, c ∈ B → c ∉ big → S (B.erase c) = S B ∧ τ (B.erase c) = (τ B).erase c := by
    intro B c hc hcb
    have h1 : S (B.erase c) = S B := by
      simp only [S]
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem fun h => hcb (Finset.mem_filter.1 h).2]
    exact ⟨h1, by simp only [τ]; rw [h1, Finset.filter_erase]⟩
  have hQsub : ∀ B ∈ Q, ∀ B' ⊆ B, B' ∈ Q := fun B hB B' hB' => by
    induction B using Finset.strongInduction with
    | H B ih =>
      rcases hB'.eq_or_ssubset with rfl | hlt
      · exact hB
      · obtain ⟨c, hc, hc'⟩ := Finset.exists_of_ssubset hlt
        exact ih _ (Finset.erase_ssubset hc) (hQ B hB c hc)
          (Finset.subset_erase.2 ⟨hB', hc'⟩)
  refine (exists_setDiff_of_rank hV ρ τ m (fun B hcard _ c hc => ?_) (fun B hcard _ c hc h0 h => ?_)
    (fun r hr t y hy hdy => ?_) hz fun B hB => hdz B ((hρ0 B).1 hB)).imp fun w hw =>
      ⟨hw.1, fun B hB => hw.2 B ((hρ0 B).2 hB)⟩
  · by_cases hB : B ∈ Q
    · rw [show ρ (B.erase c) = 0 from if_pos (hQ B hB c hc)]
      exact Nat.zero_le _
    by_cases hcb : c ∈ big
    · exact (hbig B c hc hcb hcard hB).le
    by_cases hB' : B.erase c ∈ Q
    · rw [show ρ (B.erase c) = 0 from if_pos hB']
      exact Nat.zero_le _
    · rw [hρ1 B hB, hρ1 _ hB', (hsm B c hc hcb).1, (hsm B c hc hcb).2]
      have := Finset.card_erase_le (s := τ B) (a := c)
      omega
  · have hB := (hρ0 B).1 h0
    have hB' := (hρ0 (B.erase c)).1 (by omega)
    have hcb : c ∉ big := fun hcb => (hbig B c hc hcb hcard hB).ne h
    rw [hρ1 B hB, hρ1 _ hB', (hsm B c hc hcb).1, (hsm B c hc hcb).2] at h
    rw [(hsm B c hc hcb).2]
    by_contra hne
    have hcτ : c ∈ τ B := by
      by_contra h'
      exact hne (Finset.erase_eq_of_notMem h')
    have := Finset.card_erase_add_one hcτ
    omega
  · by_cases hy0 : y = 0
    · exact ⟨0, zero_mem _, fun B _ _ => by simp [hy0]⟩
    obtain ⟨B₀, hB₀⟩ : ∃ B₀, y B₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hy0 (Finsupp.ext h)
    obtain ⟨⟨hcard₀, hr₀, ht₀⟩, hVB₀⟩ := hy B₀ hB₀
    have hV₀ : V B₀ ≠ ⊥ := fun h => hB₀ ((Submodule.mem_bot R).1 (h ▸ hVB₀))
    have hQ₀ : B₀ ∉ Q := (hρ0 B₀).1 (hr₀ ▸ hr)
    have hS₀ : (S B₀).Nonempty := by
      by_contra h
      exact hQ₀ (hsmall B₀ hcard₀.le hV₀ fun p hp hpb => h ⟨p, Finset.mem_filter.2 ⟨hp, hpb⟩⟩)
    obtain ⟨T, hT, hmin, hIT⟩ := hI _ hS₀
    obtain ⟨hTB₀, hTb⟩ := Finset.mem_filter.1 hT
    let A : Set γ := {p | p ∉ big ∧ inside p T}
    -- the sets of type `t` are the unions of `t` and small elements inside `T`
    have hSτ : ∀ B, S (τ B) = S B := fun B => by
      simp only [S, τ]
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
    have hSt : S t = S B₀ := ht₀ ▸ hSτ B₀
    have hTt : T ∈ t := ht₀ ▸ Finset.mem_filter.2 ⟨hTB₀, Or.inl hTb⟩
    have hA : ∀ c ∈ A, c ∉ t := fun c hc h => by
      rw [← ht₀] at h
      exact (Finset.mem_filter.1 h).2.elim hc.1 fun h => h (hIT ▸ hc.2)
    have hsplit : ∀ B, τ B = t → t ⊆ B ∧ ((B \ t : Finset γ) : Set γ) ⊆ A := fun B hB => by
      refine ⟨hB ▸ Finset.filter_subset _ _, fun c hc => ?_⟩
      obtain ⟨hcB, hct⟩ := Finset.mem_sdiff.1 hc
      rw [← hB, Finset.mem_filter, not_and, not_or, not_not, ← hSτ B, hB, hSt, hIT] at hct
      exact hct hcB
    have hjoin : ∀ P : Finset γ, (P : Set γ) ⊆ A → τ (t ∪ P) = t := fun P hP => by
      have h1 : S (t ∪ P) = S B₀ := by
        rw [← hSt]
        simp only [S]
        rw [Finset.filter_union, Finset.filter_false_of_mem fun c hc => (hP hc).1,
          Finset.union_empty]
      simp only [τ]
      rw [h1, Finset.filter_union, Finset.filter_false_of_mem (s := P) fun c hc => ?_,
        Finset.union_empty, Finset.filter_true_of_mem fun c hc => ?_]
      · rw [← ht₀] at hc
        exact (Finset.mem_filter.1 hc).2
      · rw [not_or, not_not, hIT]
        exact hP hc
    have htQ : t ∉ Q := fun h => hQ₀ (by
      have h1 := hsplit B₀ ht₀
      rw [← Finset.union_sdiff_of_subset h1.1] at hV₀ ⊢
      exact hin t _ T hTt hTb (fun p hp => (h1.2 hp).2) hV₀ h)
    have hjoinρ : ∀ P : Finset γ, (P : Set γ) ⊆ A → ρ (t ∪ P) = r := fun P hP => by
      rw [hρ1 _ fun h => htQ (hQsub _ h _ Finset.subset_union_left), ← hr₀, hρ1 _ hQ₀, hjoin P hP,
        ht₀, ← hSτ (t ∪ P), hjoin P hP, hSt]
    have hcard : ∀ P : Finset γ, (P : Set γ) ⊆ A → (t ∪ P).card = t.card + P.card := fun P hP =>
      Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun c hc => hA c (hP hc))
    have hle : t.card ≤ m := hcard₀ ▸ Finset.card_le_card (hsplit B₀ ht₀).1
    have hmint : ∀ p ∈ t, ¬inside p T := fun p hp hpT => by
      rw [← ht₀] at hp
      rcases (Finset.mem_filter.1 hp).2 with h | h
      · exact hmin p (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp).1, h⟩) hpT
      · exact h (hIT ▸ hpT)
    have hy' : y ∈ chainsOn {B | ∃ P : Finset γ, (P : Set γ) ⊆ A ∧ P.card = m - t.card ∧
        t ∪ P = B} V := fun B hB => by
      obtain ⟨⟨hc, -, ht⟩, hVB⟩ := hy B hB
      have h1 := hsplit B ht
      exact ⟨⟨B \ t, h1.2, by rw [Finset.card_sdiff_of_subset h1.1, hc],
        Finset.union_sdiff_of_subset h1.1⟩, hVB⟩
    obtain ⟨w, hw, hdw⟩ := exists_setDiff_of_exactAt hA
      (hex t T hTt hTb htQ hmint (m - t.card) (by omega)) hy'
      fun P hP => hdy _ (hjoinρ P hP) (hjoin P hP)
    refine ⟨w, fun B hB => ?_, fun B _ hB => ?_⟩
    · obtain ⟨⟨P, hP, hPc, rfl⟩, hVB⟩ := hw B hB
      exact ⟨⟨by rw [hcard P hP]; omega, hjoinρ P hP, hjoin P hP⟩, hVB⟩
    · have h1 := hsplit B hB
      have h2 := hdw _ h1.2
      rwa [Finset.union_sdiff_of_subset h1.1] at h2

end FurtherProofs.BlobGluing

end
