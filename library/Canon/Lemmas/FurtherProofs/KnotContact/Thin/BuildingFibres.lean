/-
The fibre classes of buildings over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.WordClass

/-!
# Fibre classes of buildings over a thin knot

Turns and fibre spheres add up over the discs of a building of the quadric over a thin knot.  At
most one of these discs makes half a turn, so the building has as many fibre spheres as a disc with
the same turns.

## Main results

* `KnotContact.IsBuildingWord.sum_mem`: sums over the discs of a building.
* `KnotContact.Thin.IsTame.eventually_building_fibreClass`: the fibre classes of a building.
-/

open Filter Set
open Multiplicative (ofAdd toAdd)
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

section Buildings

variable {X : Type} {G : Type*} [AddCommGroup G] (φ : (ℤ × ℤ) × ℤ →+ G) (χ : X → G)

/-- The sum of the values of the classes and letters of a word. -/
private def wordSum : ChordWord X × Multiplicative ℤ →* Multiplicative G :=
  (Monoid.Coprod.lift (AddMonoidHom.toMultiplicative (φ.comp (.inl _ _)))
    (FreeMonoid.lift fun x => ofAdd (χ x))).coprod
      (AddMonoidHom.toMultiplicative (φ.comp (.inr _ _)))

private theorem toAdd_wordSum_letter (x : X) : toAdd (wordSum φ χ (chordLetter x, 1)) = χ x := by
  rw [wordSum, MonoidHom.coprod_apply, map_one, mul_one, chordLetter,
    Monoid.Coprod.lift_apply_inr, FreeMonoid.lift_eval_of, toAdd_ofAdd]

private theorem toAdd_wordSum_arcWord {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ)
    (v : Fin k → ChordWord X × Multiplicative ℤ) :
    toAdd (wordSum φ χ (arcWord (wordClass X) A v)) =
      ∑ j, φ ((A j 0, A j 1), A j 2) + ∑ i, toAdd (wordSum φ χ (v i)) := by
  have h (n : Fin 3 → ℤ) :
      wordSum φ χ (wordClass X (ofAdd n)) = ofAdd (φ ((n 0, n 1), n 2)) := by
    have h : (wordClass X (ofAdd n)).1 = Monoid.Coprod.inl (ofAdd (n 0, n 1)) := rfl
    rw [wordSum, MonoidHom.coprod_apply, h, Monoid.Coprod.lift_apply_inl]
    exact congrArg ofAdd ((map_add φ _ _).symm.trans
      (congrArg φ (Prod.ext (add_zero _) (zero_add _))))
  rw [arcWord, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_mul, toAdd_prod,
    Fin.sum_univ_succ]
  simp only [Function.comp_apply, map_mul, h, toAdd_mul, toAdd_ofAdd, Finset.sum_add_distrib]
  abel

variable {φ χ}

/-- **What adds up over a building.**  Give values in `G` to classes and letters.  If a submonoid
contains the sum of the values of each disc, less that of the chord at infinity, then it does so for
each building. -/
theorem IsBuildingWord.sum_mem {M : AddSubmonoid G}
    {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    (disc : ∀ c k e A, discs c k e A →
      ∑ j, φ ((A j 0, A j 1), A j 2) + ∑ i, χ (e i) - χ c ∈ M)
    {c : X} {k : ℕ} {e : Fin k → X} {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c
      (arcWord (wordClass X) A fun i => (chordLetter (e i), 1))) :
    ∑ j, φ ((A j 0, A j 1), A j 2) + ∑ i, χ (e i) - χ c ∈ M := by
  have key : ∀ c w, IsBuildingWord (wordClass X) (fun x => (chordLetter x, 1)) discs c w →
      toAdd (wordSum φ χ w) - χ c ∈ M := by
    intro c w hw
    induction hw with
    | letter c => simp [toAdd_wordSum_letter]
    | @disc c k e A v mem word ih =>
      convert add_mem (disc c k e A mem) (_root_.sum_mem fun i (_ : i ∈ Finset.univ) => ih i)
        using 1
      rw [toAdd_wordSum_arcWord, Finset.sum_sub_distrib]
      abel
  simpa only [toAdd_wordSum_arcWord, toAdd_wordSum_letter] using key c _ h

end Buildings

namespace Thin

open Compactness (Chord stripCylinder)

/-- The elements with a number that are zero if it is zero, and in `H` if it is one. -/
private def counted {G : Type*} [AddCommGroup G] (H : Set G) : AddSubmonoid (ℤ × G) where
  carrier := {g | 0 ≤ g.1 ∧ (g.1 = 0 → g.2 = 0) ∧ (g.1 = 1 → g.2 ∈ H)}
  zero_mem' := ⟨le_rfl, fun _ => rfl, fun h => absurd h zero_ne_one⟩
  add_mem' := by
    rintro ⟨m, g⟩ ⟨n, g'⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    refine ⟨add_nonneg h1 h4, fun h => ?_, fun h => ?_⟩ <;> dsimp only [Prod.mk_add_mk] at h ⊢
    · rw [h2 (by omega), h5 (by omega), add_zero]
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1 := by omega
      · rw [h5 rfl, add_zero]
        exact h3 rfl
      · rw [h2 rfl, zero_add]
        exact h6 rfl

variable {n m : ℕ}

/-- Numbers that differ by whole turns, and by less than one, are equal. -/
private theorem eq_of_turns {x y : ℝ} {N : ℤ} (h : x = y + N * (2 * Real.pi))
    (h' : |x - y| < 2 * Real.pi) : x = y := by
  rw [h, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_left Real.two_pi_pos] at h'
  obtain rfl : N = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h')
  simpa using h

/-- Chords of a thin knot are short, with `N = 0`, or long, with `N = 1`.  Up to full turns and a
small number `ψ`, the angle of the covector goes back by `N` half turns along them. -/
private theorem eventually_growth (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : Chord (conormalCone K)) (f : S.FramedChord), f.IsOver (stripCylinder (c, false)) →
      ∃ (N : ℕ) (ψ : ℝ), N ≤ 1 ∧ c.length ∈ Ico (2 * N : ℝ) (2 * N + 1) ∧ |ψ| ≤ N / 4 ∧
        ∃ q : ℤ, Θ f.left - Θ f.right = ψ - N * Real.pi + q * (2 * Real.pi) := by
  filter_upwards [IsSteep.eventually_ends hm C (show (0 : ℝ) < 1 / 8 by norm_num)]
    with ε h1 ρ r z h K p i₀ hK S Θ hΘ c f hf
  obtain ⟨-, -, ⟨h2, -, q, hq⟩ | ⟨h2, -, η, hη, ⟨q, hq⟩, q', hq'⟩⟩ :=
    h1 h.toIsSteep K p i₀ hK S Θ hΘ c f hf
  · exact ⟨0, 0, zero_le_one, by simpa using ⟨c.length_pos.le, h2⟩, by simp, q, by simp [hq]⟩
  · refine ⟨1, 2 * η, le_rfl, by norm_num [h2.1, h2.2], ?_, q - q', ?_⟩
    · rw [abs_mul, abs_two]
      push_cast
      linarith
    · push_cast
      linarith

/-- **The fibre classes of buildings over a thin knot.**  They are those of a disc: half turns back
round the axis and up with the covector have one fibre sphere, all others none. -/
theorem IsTame.eventually_building_fibreClass (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (κ : ℤ) (γ : ℝ × ℝ → ℝ), S.IsFibreAngle κ γ →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsExact ∧ (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) → 2 * Real.pi * ∑ j, (A j 2 : ℝ) =
        2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ - ∑ i, (F (e i)).turn γ) ∧
      (1 ≤ c.length → (∀ i, (e i).length < 1) → ∀ σ δ : ℤˣ,
        |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 → ∑ j, n * (t j 0 - s j 0) = σ * Real.pi →
        2 * Real.pi * ∑ j, (A j 2 : ℝ) = 2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ -
          ∑ i, (F (e i)).turn γ + if σ = -1 ∧ δ = 1 then 2 * Real.pi else 0) := by
  filter_upwards [IsTame.eventually_exists_chords hm C, eventually_growth hm C,
    IsSteep.eventually_turns hm C hk hk₀ h1, IsSteep.eventually_fibreClass hm C hk hk₀ h1]
    with ε h2 h3 h4 h5 ρ r z h K p i₀ hK S Θ hΘ hΘ' κ γ hγ F hF c k e A hw s t hs ht
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  choose N ψ hN hN' hψ q hq using fun x => h3 h K p i₀ hK S Θ hΘ' x (F x) (hF x).2
  -- the values that are added up
  let φ₀ : (ℤ × ℤ) × ℤ →+ ℤ × ℝ × ℝ × ℝ := AddMonoidHom.mk' (fun a => (0, φ a.1,
    n * (2 * Real.pi * a.1.1), 2 * Real.pi * a.2 - 2 * Real.pi * κ * a.1.1)) fun x y => by
      refine Prod.ext rfl (Prod.ext (map_add φ _ _) (Prod.ext ?_ ?_)) <;> simp <;> ring
  let χ : Chord (conormalCone K) → ℤ × ℝ × ℝ × ℝ := fun x => (-N x,
    Θ (F x).left - Θ (F x).right - ψ x, n * (F x).left 0 - n * (F x).right 0, (F x).turn γ)
  have hsum {c : Chord (conormalCone K)} {k : ℕ} {e : Fin k → Chord (conormalCone K)}
      {A : Fin (k + 1) → Fin 3 → ℤ} {s t : Fin (k + 1) → Fin 3 → ℝ}
      (hs : s = Fin.cons (F c).left (fun i => (F (e i)).right))
      (ht : t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right :
        Fin (k + 1) → Fin 3 → ℝ) j + turns (A j))) :
      (∃ M : ℤ, ∑ j, (Θ (t j) - Θ (s j)) - ∑ i, ψ (e i) + ψ c =
        (N c - (∑ i, N (e i) : ℕ) : ℤ) * Real.pi + M * (2 * Real.pi)) ∧
      ∑ j, φ₀ ((A j 0, A j 1), A j 2) + ∑ i, χ (e i) - χ c = ((N c - (∑ i, N (e i) : ℕ) : ℤ),
        ∑ j, (Θ (t j) - Θ (s j)) - ∑ i, ψ (e i) + ψ c, ∑ j, n * (t j 0 - s j 0),
        2 * Real.pi * ∑ j, (A j 2 : ℝ) -
          (2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ - ∑ i, (F (e i)).turn γ)) := by
    refine (and_iff_right_of_imp fun h6 => ?_).2 ?_
    · choose M hM using hφ'
      refine ⟨∑ j, M (A j 0, A j 1) + ∑ i, q (e i) - q c, ?_⟩
      refine (congrArg (fun g => g.2.1) h6).symm.trans ?_
      simp only [φ₀, χ, Prod.snd_sub, Prod.snd_add, Prod.snd_sum, Prod.fst_sub, Prod.fst_add,
        Prod.fst_sum, AddMonoidHom.mk'_apply, hq, hM]
      push_cast
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    subst hs ht
    simp only [φ₀, χ, AddMonoidHom.mk'_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_sum, Prod.fst_sub, Prod.fst_add, Prod.fst_sum]
    · simp
      ring
    · simp only [hφ, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc (fun j => Θ _), Fin.sum_univ_succ (fun j => Θ _)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]
      ring
    · simp only [Pi.add_apply, turns, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      rw [Fin.sum_univ_castSucc (fun j => n * (Fin.snoc _ _ : Fin (k + 1) → Fin 3 → ℝ) j 0),
        Fin.sum_univ_succ (fun j => n * (Fin.cons _ _ : Fin (k + 1) → Fin 3 → ℝ) j 0)]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]
      ring
    · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
  -- long chords
  have hshort (x : Chord (conormalCone K)) : x.length < 1 ↔ N x = 0 := by
    refine ⟨fun hx => ?_, fun hx => by simpa [hx] using (hN' x).2⟩
    have h6 : (2 * N x : ℝ) < 1 := (hN' x).1.trans_lt hx
    have h6 : 2 * N x < 1 := by exact_mod_cast h6
    omega
  have hcount (c : Chord (conormalCone K)) {k : ℕ} (e : Fin k → Chord (conormalCone K)) :
      (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) ↔ N c = 0 ∨ ∑ i, N (e i) ≠ 0 := by
    simp [← not_lt, hshort]
  have hsmall {c : Chord (conormalCone K)} {k : ℕ} {e : Fin k → Chord (conormalCone K)}
      (h : ∑ i, N (e i) ≤ N c) : |∑ i, ψ (e i) - ψ c| ≤ 1 / 2 := by
    have h6 : ∑ i, (N (e i) : ℝ) ≤ N c := by exact_mod_cast h
    have h7 : (N c : ℝ) ≤ 1 := by exact_mod_cast hN c
    calc |∑ i, ψ (e i) - ψ c| ≤ ∑ i, (N (e i) / 4 : ℝ) + N c / 4 :=
          (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => hψ _)) (hψ c))
      _ ≤ 1 / 2 := by
        rw [← Finset.sum_div]
        linarith
  have hpi := Real.pi_gt_three
  -- one disc, and then each building
  have key := hw.sum_mem (φ := φ₀) (χ := χ) (M := counted {g | ∃ σ δ : ℤˣ, g =
      (δ * Real.pi, σ * Real.pi, if σ = -1 ∧ δ = 1 then 2 * Real.pi else 0)})
    fun c k e A ⟨x, u, hu, hu'⟩ => by
      obtain ⟨h6, h7⟩ :=
        h4 h.toIsSteep K p i₀ hK S Θ hΘ hΘ' F (fun c => (hF c).2) c k e x u A hu hu' _ _ rfl rfl
      obtain ⟨h8, h9⟩ :=
        h5 h.toIsSteep K p i₀ hK S Θ hΘ hΘ' κ γ hγ F hF c k e x u A hu hu' _ _ rfl rfl
      obtain ⟨⟨M, hM⟩, h10⟩ := hsum (A := A) (c := c) (e := e) rfl rfl
      rw [h10]
      have h10 : ∑ i, N (e i) ≤ N c := by
        have h11 : 2 * ∑ i, (N (e i) : ℝ) < 2 * N c + 1 := by
          rw [Finset.mul_sum]
          exact ((Finset.sum_le_sum fun i _ => (hN' (e i)).1).trans
            (hu.sum_length_le (h2 h (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) K ⟨i₀, hK⟩).1 hk
              hk₀)).trans_lt (hN' c).2
        have h11 : 2 * ∑ i, N (e i) < 2 * N c + 1 := by exact_mod_cast h11
        omega
      have h11 := abs_le.1 (hsmall h10)
      have h12 := hN c
      have h13 := hcount c e
      refine ⟨by dsimp only; omega, fun h14 => ?_, fun h14 => ?_⟩ <;> dsimp only at h14 ⊢
      · obtain ⟨h15, h16, -, h17⟩ := h6 (h13.2 (by omega))
        rw [h14, Int.cast_zero, zero_mul] at hM
        rw [h16, sub_eq_zero.2 (h8 h17), eq_of_turns hM (by
          rw [abs_lt] at h15 ⊢
          constructor <;> linarith [h15.1, h15.2])]
        rfl
      · obtain ⟨h15, h16⟩ : 1 ≤ c.length ∧ ∀ i, (e i).length < 1 := by
          simpa using mt h13.1 (by omega)
        obtain ⟨σ, δ, h17, h18, -, h19⟩ := h7 h15 h16
        obtain ⟨M', hM'⟩ : ∃ M' : ℤ, δ * Real.pi = Real.pi + M' * (2 * Real.pi) := by
          obtain rfl | rfl := Int.units_eq_one_or δ
          · exact ⟨0, by simp⟩
          · exact ⟨-1, by simp; ring⟩
        refine ⟨σ, δ, ?_⟩
        rw [h18, sub_eq_iff_eq_add'.2 (h9 σ δ h18 h19)]
        congr 1
        refine eq_of_turns (N := M - M') ?_ ?_
        · rw [hM, hM', h14]
          push_cast
          ring
        · rw [abs_lt] at h17 ⊢
          constructor <;> linarith [h17.1, h17.2]
  rw [(hsum hs ht).2] at key
  obtain ⟨h6, h7, h8⟩ := key
  dsimp only at h6 h7 h8
  have h9 := hN c
  have h10 := hcount c e
  refine ⟨fun h11 => ?_, fun hc he σ δ h11 h12 => ?_⟩
  · rw [h10] at h11
    exact sub_eq_zero.1 (congrArg (fun g => g.2.2) (h7 (by omega)))
  · have h13 := mt h10.2 (by simpa using ⟨hc, he⟩)
    obtain ⟨σ', δ', h14⟩ := h8 (by omega)
    simp only [Prod.mk.injEq] at h14
    obtain ⟨h14, h15, h16⟩ := h14
    obtain rfl : σ' = σ := by
      rw [h12] at h15
      exact Units.ext (by exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero h15).symm)
    obtain rfl : δ' = δ := by
      by_contra h17
      have h18 := hsmall (c := c) (e := e) (by omega)
      rw [Int.units_ne_iff_eq_neg.1 h17] at h14
      rw [abs_lt] at h11
      rw [abs_le] at h18
      obtain rfl | rfl := Int.units_eq_one_or δ <;> simp at h11 h14 <;>
        linarith [h11.1, h11.2, h18.1, h18.2]
    exact sub_eq_iff_eq_add'.1 h16

end Thin

end KnotContact
