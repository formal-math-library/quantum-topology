/-
Chains of naturality squares and their restriction to the two copies of each label.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CyclicLevels

/-!
# Chains of naturality squares

A curve of a twisted surgery triangle reaches its final position by finitely many moves, each
with a naturality square whose maps are bijective on hat homology.  The composite square has the
same properties, and relations that each map carries, such as shifts of labels or degrees, hold
for the composite.

The second map at the final position may count into every copy.  When that at the first position
counts, in the multiplicities of the identities, only into copies allowed for the label and the
maps keep labels and copies, both the final map and the homotopy may be restricted to those.  With
the copy of the label from one bound on and that of the label moved by the step below another,
the final map becomes split and its parts vanish beyond the bounds.

## Main results

* `KnotFloer.SurgeryFormula.isHatBijective_convolve`: bijections on hat homology compose.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.exists_chain_rel`: the square of a chain.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.exists_restrict`, `exists_split`: the restriction
  to allowed copies, and to two of them within bounds.
-/

noncomputable section

open FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Maps that commute with the differentials at multiplicity zero and are bijective on hat
homology compose to one. -/
theorem isHatBijective_convolve {G G' G'' : Type*} [Finite G] [Finite G'] [Finite G'']
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {c'' : G'' → G'' → ℤ → ZMod 2}
    {g : G → G' → ℤ → ZMod 2} {g' : G' → G'' → ℤ → ZMod 2}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) (hg : ∀ x y n, n < 0 → g x y n = 0)
    (hg' : ∀ x y n, n < 0 → g' x y n = 0)
    (comm : ∀ x y, convolve c g x y 0 = convolve g c' x y 0)
    (comm' : ∀ x y, convolve c' g' x y 0 = convolve g' c'' x y 0)
    (bij : IsHatBijective c c' g) (bij' : IsHatBijective c' c'' g') :
    IsHatBijective c c'' (convolve g g') := by
  have h : IsEquivUpTo 0 c c' g := ⟨hg, fun x y n hn => by
    rcases lt_or_eq_of_le hn with h | rfl
    · rw [convolve_of_neg _ _ _ _ (by simpa using h), convolve_of_neg _ _ _ _ (by simpa using h)]
    · exact (comm x y).symm, bij⟩
  have h' : IsEquivUpTo 0 c' c'' g' := ⟨hg', fun x y n hn => by
    rcases lt_or_eq_of_le hn with h | rfl
    · rw [convolve_of_neg _ _ _ _ (by simpa using h), convolve_of_neg _ _ _ _ (by simpa using h)]
    · exact (comm' x y).symm, bij'⟩
  exact (h.comp h' hc hc' hc'').isHatBijective

namespace IsNaturalitySquare

section Chain

variable {G Q : ℕ → Type*}
  [∀ i, Finite (G i)] [∀ i, Finite (Q i)] {D : Set ℤ}
  {c : ∀ i, G i → G i → ℤ → ZMod 2} {d : ∀ i, Q i → Q i → ℤ → ZMod 2}
  {f : ∀ i, G i → Q i → ℤ → ZMod 2} {g : ∀ i, G i → G (i + 1) → ℤ → ZMod 2}
  {k : ∀ i, Q i → Q (i + 1) → ℤ → ZMod 2} {H : ∀ i, G i → Q (i + 1) → ℤ → ZMod 2}

/-- A count of a composite that is not zero is a count of each factor at some step. -/
private theorem exists_of_convolve {X Y Z : Type*} {f : X → Y → ℤ → ZMod 2}
    {f' : Y → Z → ℤ → ZMod 2} {x : X} {z : Z} {n : ℤ} (h : convolve f f' x z n ≠ 0) :
    ∃ y j, f x y j ≠ 0 ∧ f' y z (n - j) ≠ 0 := by
  obtain ⟨y, hy⟩ := not_forall.1 fun hc => h (finsum_eq_zero_of_forall_eq_zero hc)
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact ⟨y, j, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩

/-- **The square of a chain.**  A chain of squares with maps bijective on hat homology has a
composite square with such maps, and relations to the first position that the counts carry along
the chain hold for its counts. -/
theorem exists_chain_rel (h0 : (0 : ℤ) ∈ D) (hD : ∀ n ∈ D, ∀ j, 0 ≤ j → j ≤ n → j ∈ D) {p : ℕ}
    (hp : 0 < p)
    (S : ∀ i < p, IsNaturalitySquare D (c i) (d i) (f i) (c (i + 1)) (d (i + 1)) (f (i + 1))
      (g i) (k i) (H i))
    (hg : ∀ i < p, IsHatBijective (c i) (c (i + 1)) (g i))
    (hk : ∀ i < p, IsHatBijective (d i) (d (i + 1)) (k i))
    {R : ∀ i, G 0 → G i → ℤ → Prop} {T : ∀ i, Q 0 → Q i → ℤ → Prop}
    (hR₀ : ∀ x, R 0 x x 0) (hT₀ : ∀ x, T 0 x x 0)
    (hR : ∀ i < p, ∀ x z j y l, R i x z j → g i z y l ≠ 0 → R (i + 1) x y (j + l))
    (hT : ∀ i < p, ∀ x z j y l, T i x z j → k i z y l ≠ 0 → T (i + 1) x y (j + l)) :
    ∃ g' k' H', IsNaturalitySquare D (c 0) (d 0) (f 0) (c p) (d p) (f p) g' k' H' ∧
      IsHatBijective (c 0) (c p) g' ∧ IsHatBijective (d 0) (d p) k' ∧
      (∀ x y n, g' x y n ≠ 0 → R p x y n) ∧ ∀ x y n, k' x y n ≠ 0 → T p x y n := by
  induction p with
  | zero => exact absurd hp (lt_irrefl 0)
  | succ p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp'
    · exact ⟨g 0, k 0, H 0, S 0 hp, hg 0 hp, hk 0 hp,
        fun x y n hn => zero_add n ▸ hR 0 hp x x 0 y n (hR₀ x) hn,
        fun x y n hn => zero_add n ▸ hT 0 hp x x 0 y n (hT₀ x) hn⟩
    obtain ⟨g', k', H', S', hg', hk', hgl', hkl'⟩ := ih hp' (fun i hi => S i (by omega))
      (fun i hi => hg i (by omega)) (fun i hi => hk i (by omega))
      (fun i hi => hR i (by omega)) fun i hi => hT i (by omega)
    have Sp := S p (Nat.lt_succ_self p)
    refine ⟨_, _, _, S'.comp Sp hD, ?_, ?_, fun x y n hn => ?_, fun x y n hn => ?_⟩
    · refine isHatBijective_convolve (fun x y n hn => ?_) (fun x y n hn => ?_)
        (fun x y n hn => ?_) (fun x y n hn => S'.neg_square (.inl x) (.inl y) n hn)
        (fun x y n hn => Sp.neg_square (.inl x) (.inl y) n hn)
        (fun x y => S'.comm_left x y 0 h0) (fun x y => Sp.comm_left x y 0 h0) hg'
        (hg p (Nat.lt_succ_self p))
      · simpa [coneCoeff] using S'.neg_source (.inl x) (.inl y) n hn
      · simpa [coneCoeff] using S'.neg_target (.inl x) (.inl y) n hn
      · simpa [coneCoeff] using Sp.neg_target (.inl x) (.inl y) n hn
    · exact isHatBijective_convolve (fun x y n hn => S'.neg_source (.inr x) (.inr y) n hn)
        (fun x y n hn => S'.neg_target (.inr x) (.inr y) n hn)
        (fun x y n hn => Sp.neg_target (.inr x) (.inr y) n hn)
        (fun x y n hn => S'.neg_square (.inr x) (.inr y) n hn)
        (fun x y n hn => Sp.neg_square (.inr x) (.inr y) n hn)
        (fun x y => S'.comm_right x y 0 h0) (fun x y => Sp.comm_right x y 0 h0) hk'
        (hk p (Nat.lt_succ_self p))
    · obtain ⟨z, j, hz, hy⟩ := exists_of_convolve hn
      simpa only [add_sub_cancel] using hR p (Nat.lt_succ_self p) x z j y _ (hgl' x z j hz) hy
    · obtain ⟨z, j, hz, hy⟩ := exists_of_convolve hn
      simpa only [add_sub_cancel] using hT p (Nat.lt_succ_self p) x z j y _ (hkl' x z j hz) hy

end Chain

section Split

variable {X XQ G₂ G₀ : Type*} {m : ℕ} {step : ℤ}

/-- The counts read on the copy of the label from `M` on and on that of the label moved by the step
below `N`, split. -/
theorem splitCoeff_read (hstep : (step : ZMod m) ≠ 0) (lab : G₂ → ℤ) (M N : ℤ)
    (f : G₂ → G₀ × ZMod m → ℤ → ZMod 2) (x : G₂) (q : G₀ × ZMod m) (j : ℤ) :
    splitCoeff lab (fun x y j => if M ≤ lab x then f x (y, ((lab x : ℤ) : ZMod m)) j else 0)
        (fun x y j => if lab x < N then f x (y, ((lab x + step : ℤ) : ZMod m)) j else 0) m step
        x q j =
      if q.2 = (lab x : ZMod m) ∧ M ≤ lab x ∨ q.2 = (lab x : ZMod m) + step ∧ lab x < N
        then f x q j else 0 := by
  obtain ⟨y, t⟩ := q
  simp only [splitCoeff, Int.cast_add]
  by_cases h : t = (lab x : ZMod m)
  · subst h
    rw [if_pos rfl, if_neg fun e => hstep (left_eq_add.1 e), add_zero]
    refine if_congr ⟨fun hM => Or.inl ⟨rfl, hM⟩, ?_⟩ rfl rfl
    rintro (⟨-, hM⟩ | ⟨e, -⟩)
    exacts [hM, absurd (left_eq_add.1 e) hstep]
  · rw [if_neg h, zero_add]
    by_cases h' : t = (lab x : ZMod m) + step
    · rw [if_pos h', h']
      refine if_congr ⟨fun hN => Or.inr ⟨rfl, hN⟩, ?_⟩ rfl rfl
      rintro (⟨e, -⟩ | ⟨-, hN⟩)
      exacts [absurd (h'.trans e) h, hN]
    · rw [if_neg h', if_neg (by tauto)]

variable {D : Set ℤ} {c : X → X → ℤ → ZMod 2} {d : XQ → XQ → ℤ → ZMod 2}
  {f : X → XQ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2}
  {f' : G₂ → G₀ × ZMod m → ℤ → ZMod 2} {gm : X → G₂ → ℤ → ZMod 2}
  {km : XQ → G₀ × ZMod m → ℤ → ZMod 2} {Hs : X → G₀ × ZMod m → ℤ → ZMod 2}
  {A : Type*} {lab : X → A} {lab' : G₂ → A} {copy : XQ → ZMod m}

open scoped Classical in
/-- **The restriction to allowed copies.**  If the source map counts only into copies allowed for
the label and the maps keep labels and copies, the target map may be replaced by its part into
the allowed copies. -/
theorem exists_restrict (S : IsNaturalitySquare D c d f c₂ (copiesCoeff c₀ m) f' gm km Hs)
    (hD : ∀ n ∈ D, ∀ j, 0 ≤ j → j ≤ n → j ∈ D) (allowed : A → ZMod m → Prop)
    (hc : ∀ x y, ∀ j ∈ D, c x y j ≠ 0 → lab y = lab x)
    (hc₂ : ∀ x y, ∀ j ∈ D, c₂ x y j ≠ 0 → lab' y = lab' x)
    (hgm : ∀ x y, ∀ j ∈ D, gm x y j ≠ 0 → lab' y = lab x)
    (hkm : ∀ q p, ∀ j ∈ D, km q p j ≠ 0 → p.2 = copy q)
    (hf : ∀ x q, ∀ j ∈ D, f x q j ≠ 0 → allowed (lab x) (copy q)) :
    ∃ Hs', IsNaturalitySquare D c d f c₂ (copiesCoeff c₀ m)
      (fun x q j => if allowed (lab' x) q.2 then f' x q j else 0) gm km Hs' := by
  let f₁ : G₂ → G₀ × ZMod m → ℤ → ZMod 2 :=
    fun x q j => if allowed (lab' x) q.2 then f' x q j else 0
  let H₁ : X → G₀ × ZMod m → ℤ → ZMod 2 :=
    fun x q j => if allowed (lab x) q.2 then Hs x q j else 0
  have mem : ∀ {n}, n ∈ D → ∀ {i}, i ∈ Finset.Icc 0 n → i ∈ D ∧ n - i ∈ D := fun hn _ hi => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hi
    exact ⟨hD _ hn _ h₁ h₂, hD _ hn _ (by omega) (by omega)⟩
  have hcopies : ∀ p q i, copiesCoeff c₀ m p q i ≠ 0 → p.2 = q.2 :=
    fun p q i h => by_contra fun e => h (if_neg e)
  refine ⟨H₁, S.neg_source, ?_, ?_, S.comm_source, fun x q n hn => ?_, S.comm_left, S.comm_right,
    fun x q n hn => ?_⟩
  · rintro (x | x) (q | q) n hn
    · exact S.neg_target (.inl x) (.inl q) n hn
    · simp only [coneCoeff]
      split_ifs
      exacts [S.neg_target (.inl x) (.inr q) n hn, rfl]
    · rfl
    · exact S.neg_target (.inr x) (.inr q) n hn
  · rintro (x | x) (q | q) n hn
    · exact S.neg_square (.inl x) (.inl q) n hn
    · simp only [squareCoeff, H₁]
      split_ifs
      exacts [S.neg_square (.inl x) (.inr q) n hn, rfl]
    · rfl
    · exact S.neg_square (.inr x) (.inr q) n hn
  · -- the differentials keep the labels and the copies
    have l : ∀ z, ∀ i ∈ Finset.Icc 0 n, c₂ x z i * f₁ z q (n - i) =
        if allowed (lab' x) q.2 then c₂ x z i * f' z q (n - i) else 0 := fun z i hi => by
      rcases eq_or_ne (c₂ x z i) 0 with h | h
      · simp [h]
      · simp only [f₁, hc₂ x z i (mem hn hi).1 h, mul_ite, mul_zero]
    have r' : ∀ z, ∀ i ∈ Finset.Icc 0 n, f₁ x z i * copiesCoeff c₀ m z q (n - i) =
        if allowed (lab' x) q.2 then f' x z i * copiesCoeff c₀ m z q (n - i) else 0 :=
      fun z i _ => by
        rcases eq_or_ne (copiesCoeff c₀ m z q (n - i)) 0 with h | h
        · simp [h]
        · simp only [f₁, hcopies z q _ h, ite_mul, zero_mul]
    have := S.comm_target x q n hn
    by_cases ha : allowed (lab' x) q.2
    · simp only [if_pos ha] at l r'
      simp only [convolve] at this ⊢
      rw [finsum_congr fun z => Finset.sum_congr rfl (l z),
        finsum_congr fun z => Finset.sum_congr rfl (r' z)]
      exact this
    · simp only [if_neg ha] at l r'
      simp only [convolve]
      rw [finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero (l z),
        finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero (r' z)]
  · -- so do the maps up to the shift
    have t₁ : ∀ z, ∀ i ∈ Finset.Icc 0 n, gm x z i * f₁ z q (n - i) =
        if allowed (lab x) q.2 then gm x z i * f' z q (n - i) else 0 := fun z i hi => by
      rcases eq_or_ne (gm x z i) 0 with h | h
      · simp [h]
      · simp only [f₁, hgm x z i (mem hn hi).1 h, mul_ite, mul_zero]
    have t₂ : ∀ z, ∀ i ∈ Finset.Icc 0 n, f x z i * km z q (n - i) ≠ 0 →
        allowed (lab x) q.2 := fun z i hi h => by
      rw [hkm z q _ (mem hn hi).2 (right_ne_zero_of_mul h)]
      exact hf x z i (mem hn hi).1 (left_ne_zero_of_mul h)
    have t₃ : ∀ z, ∀ i ∈ Finset.Icc 0 n, c x z i * H₁ z q (n - i) =
        if allowed (lab x) q.2 then c x z i * Hs z q (n - i) else 0 := fun z i hi => by
      rcases eq_or_ne (c x z i) 0 with h | h
      · simp [h]
      · simp only [H₁, hc x z i (mem hn hi).1 h, mul_ite, mul_zero]
    have t₄ : ∀ z, ∀ i ∈ Finset.Icc 0 n, H₁ x z i * copiesCoeff c₀ m z q (n - i) =
        if allowed (lab x) q.2 then Hs x z i * copiesCoeff c₀ m z q (n - i) else 0 :=
      fun z i _ => by
        rcases eq_or_ne (copiesCoeff c₀ m z q (n - i)) 0 with h | h
        · simp [h]
        · simp only [H₁, hcopies z q _ h, ite_mul, zero_mul]
    have := S.null x q n hn
    by_cases ha : allowed (lab x) q.2
    · simp only [if_pos ha] at t₁ t₃ t₄
      simp only [convolve] at this ⊢
      rw [finsum_congr fun z => Finset.sum_congr rfl (t₁ z),
        finsum_congr fun z => Finset.sum_congr rfl (t₃ z),
        finsum_congr fun z => Finset.sum_congr rfl (t₄ z)]
      exact this
    · simp only [if_neg ha] at t₁ t₃ t₄
      simp only [convolve]
      rw [finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero (t₁ z),
        finsum_eq_zero_of_forall_eq_zero fun z =>
          Finset.sum_eq_zero fun i hi => by_contra (ha ∘ t₂ z i hi),
        finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero (t₃ z),
        finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero (t₄ z)]

/-- **The restriction to two copies.**  If the source map counts only into the copy of the label
from `M` on and into that of the label moved by the step below `N`, and the maps keep the labels
and copies, the target map may be replaced by its part there, which is split with no part `v` left
of `M` and no part `h` from `N` on. -/
theorem exists_split {lab : X → ℤ} {lab' : G₂ → ℤ}
    (S : IsNaturalitySquare D c d f c₂ (copiesCoeff c₀ m) f' gm km Hs)
    (hD : ∀ n ∈ D, ∀ j, 0 ≤ j → j ≤ n → j ∈ D) (hstep : (step : ZMod m) ≠ 0) {M N : ℤ}
    (hc : ∀ x y, ∀ j ∈ D, c x y j ≠ 0 → lab y = lab x)
    (hc₂ : ∀ x y, ∀ j ∈ D, c₂ x y j ≠ 0 → lab' y = lab' x)
    (hgm : ∀ x y, ∀ j ∈ D, gm x y j ≠ 0 → lab' y = lab x)
    (hkm : ∀ q p, ∀ j ∈ D, km q p j ≠ 0 → p.2 = copy q)
    (hf : ∀ x q, ∀ j ∈ D, f x q j ≠ 0 →
      copy q = lab x ∧ M ≤ lab x ∨ copy q = (lab x : ZMod m) + step ∧ lab x < N) :
    ∃ Hs', IsNaturalitySquare D c d f c₂ (copiesCoeff c₀ m)
      (splitCoeff lab'
        (fun x y j => if M ≤ lab' x then f' x (y, ((lab' x : ℤ) : ZMod m)) j else 0)
        (fun x y j => if lab' x < N then f' x (y, ((lab' x + step : ℤ) : ZMod m)) j else 0)
        m step) gm km Hs' := by
  classical
  rw [funext₃ (splitCoeff_read hstep lab' M N f')]
  convert S.exists_restrict hD
    (fun (l : ℤ) t => t = (l : ZMod m) ∧ M ≤ l ∨ t = (l : ZMod m) + step ∧ l < N) hc hc₂ hgm
    hkm hf

end Split

end IsNaturalitySquare

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
