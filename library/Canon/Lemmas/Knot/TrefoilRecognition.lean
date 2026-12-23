/-
Recognising the left trefoil by its projection.
-/
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.PositiveDiagrams

/-!
# A projection of the left trefoil

A knot whose vertical projection has three crossings, met in the order `0, 1, …, 5` with `m` over
`m + 3` for even `m` and all three negative, has the code of the standard trefoil diagram, so it is
isotopic to the left trefoil.

## Main results

* `Knot.Link.isotopicB_leftTrefoil_of_projection`.
-/

open scoped Manifold ContDiff
open Real Set Diagram Diagram.Example

noncomputable section

namespace Knot.Link

/-- A knot with three alternate negative crossings in the order of the trefoil's is a left
trefoil. -/
theorem isotopicB_leftTrefoil_of_projection
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (θ : ℕ → ℝ)
    (hmono : ∀ a b : ℕ, a < b → b < 6 → θ a < θ b) (hspan : θ 5 < θ 0 + 2 * π)
    (hreg : ∀ t, deriv (fun s => vertProj (L 0 s)) t ≠ 0)
    (hdouble : ∀ s t : ℝ, vertProj (L 0 s) = vertProj (L 0 t) →
      (¬ ∃ k : ℤ, s - t = k * (2 * π)) → ∃ a : ℕ, a < 6 ∧ ∃ b : ℕ, b < 6 ∧
        ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) ∧ (∃ k : ℤ, s - θ a = k * (2 * π)) ∧
          ∃ k : ℤ, t - θ b = k * (2 * π))
    (hpair : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) → Even b →
      vertProj (L 0 (θ a)) = vertProj (L 0 (θ b)) ∧ L 0 (θ a) 2 < L 0 (θ b) 2 ∧
        0 < planeDet (deriv (fun s => vertProj (L 0 s)) (θ a))
          (deriv (fun s => vertProj (L 0 s)) (θ b))) :
    L.IsotopicB leftTrefoil := by
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => vertProj (L 0 s) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun i => by
    have := contDiff_euclidean.1 (L.contDiff 0)
    fin_cases i <;> simp [hf, vertProj, this]
  have hfp : Function.Periodic f (2 * π) := fun s => by simp [hf, L.periodic 0 s]
  have hfE : ∀ s t : ℝ, (∃ k : ℤ, s - t = k * (2 * π)) →
      f s = f t ∧ deriv f s = deriv f t ∧ L 0 s 2 = L 0 t 2 := by
    rintro s t ⟨k, hk⟩
    have hs : s = t + k * (2 * π) := by linarith
    refine ⟨by rw [hs, hfp.int_mul k t], ?_, by rw [hs, (L.periodic 0).int_mul k t]⟩
    conv_rhs =>
      rw [show f = fun y => f (y + k * (2 * π)) from funext fun y => (hfp.int_mul k y).symm]
    rw [deriv_comp_add_const, hs]
  have hle : ∀ a b : ℕ, a ≤ b → b < 6 → θ a ≤ θ b := fun a b h hb =>
    (eq_or_lt_of_le h).elim (fun e => e ▸ le_rfl) fun h => (hmono a b h hb).le
  have huniq : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → (∃ k : ℤ, θ a - θ b = k * (2 * π)) → a = b := by
    rintro a ha b hb ⟨k, hk⟩
    have h1 := hle 0 a (Nat.zero_le _) ha
    have h2 := hle a 5 (by omega) (by norm_num)
    have h3 := hle 0 b (Nat.zero_le _) hb
    have h4 := hle b 5 (by omega) (by norm_num)
    have a' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [pi_pos])
    have b' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [pi_pos])
    obtain rfl : k = 0 := by omega
    rcases lt_trichotomy a b with h | h | h
    · linarith [hmono a b h hb, show θ a - θ b = 0 by simpa using hk]
    · exact h
    · linarith [hmono b a h ha, show θ a - θ b = 0 by simpa using hk]
  have hpair' : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) →
      f (θ a) = f (θ b) := by
    intro a ha b hb h
    rcases Nat.even_or_odd b with e | e
    · exact (hpair a ha b hb h e).1
    · exact ((hpair b hb a ha (by omega) (Nat.even_iff.2 (by rw [Nat.odd_iff] at e; omega))).1).symm
  have hnot : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) →
      ¬ Diagram.SameParam (0 : Fin 1) 0 (θ a) (θ b) := fun a ha b hb h h' => by
    have := huniq a ha b hb h'.2
    omega
  have hE : ∀ {i j : Fin 1} {s t : ℝ}, ¬ Diagram.SameParam i j s t →
      ¬ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun h hk => h ⟨Subsingleton.elim _ _, hk⟩
  have hdet : ∀ a : ℕ, a < 6 → ∀ b : ℕ, b < 6 → ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) →
      planeDet (deriv f (θ a)) (deriv f (θ b)) ≠ 0 := fun a ha b hb h => by
    rcases Nat.even_or_odd b with e | e
    · exact (hpair a ha b hb h e).2.2.ne'
    · have := (hpair b hb a ha (by omega) (Nat.even_iff.2 (by rw [Nat.odd_iff] at e; omega))).2.2
      simp only [planeDet] at this ⊢
      intro h0
      linarith
  let D : PlaneDiagram 1 :=
    { toFun := fun _ => f
      contDiff' := fun _ => hfs
      periodic' := fun _ => hfp
      deriv_ne_zero' := fun _ => hreg
      transversal' := fun i j s t h hne => by
        obtain ⟨a, ha, b, hb, hab, hsa, htb⟩ := hdouble s t h (hE hne)
        refine linearIndependent_of_planeDet_ne_zero ?_
        rw [(hfE _ _ hsa).2.1, (hfE _ _ htb).2.1]
        exact hdet a ha b hb hab
      no_triple' := fun i j l s t u h h' => by
        by_cases hst : Diagram.SameParam i j s t
        · exact Or.inl hst
        by_cases htu : Diagram.SameParam j l t u
        · exact Or.inr (Or.inl htu)
        refine Or.inr (Or.inr ⟨Subsingleton.elim _ _, ?_⟩)
        obtain ⟨a, ha, b, hb, hab, ⟨k₁, hsa⟩, k₂, htb⟩ := hdouble s t h (hE hst)
        obtain ⟨b', hb', c, hc, hbc, ⟨k₃, htb'⟩, k₄, huc⟩ := hdouble t u h' (hE htu)
        obtain rfl := huniq b hb b' hb' ⟨k₃ - k₂, by push_cast; linarith⟩
        obtain rfl : a = c := by omega
        exact ⟨k₁ - k₄, by push_cast; linarith⟩
      IsOver := fun _ s => ∃ m : ℕ, m < 6 ∧ Even m ∧ ∃ k : ℤ, s - θ m = k * (2 * π)
      isOver_periodic' := fun _ t => by
        refine exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨k, hk⟩
          exact ⟨k - 1, by push_cast; linarith⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by push_cast; linarith⟩
      isOver_crossing' := fun i s => by
        rintro ⟨m, hm, -, k, hk⟩
        obtain ⟨b, hb, hmb⟩ : ∃ b : ℕ, b < 6 ∧ ((m : ℤ) - b = 3 ∨ (m : ℤ) - b = -3) :=
          ⟨(m + 3) % 6, by omega, by omega⟩
        refine ⟨i, θ b, (hfE s (θ m) ⟨k, hk⟩).1.trans (hpair' m hm b hb hmb), ?_⟩
        rintro ⟨-, k', hk'⟩
        exact hnot m hm b hb hmb ⟨rfl, k' - k, by push_cast; linarith⟩
      isOver_xor' := fun i j s t h hne => by
        obtain ⟨a, ha, b, hb, hab, ⟨k₁, hsa⟩, k₂, htb⟩ := hdouble s t h (hE hne)
        constructor
        · rintro ⟨m, hm, he, k, hk⟩ ⟨m', hm', he', k', hk'⟩
          obtain rfl := huniq a ha m hm ⟨k - k₁, by push_cast; linarith⟩
          obtain rfl := huniq b hb m' hm' ⟨k' - k₂, by push_cast; linarith⟩
          rw [Nat.even_iff] at he he'
          omega
        · intro h'
          refine ⟨a, ha, ?_, k₁, hsa⟩
          have hb' : ¬ Even b := fun e => h' ⟨b, hb, e, k₂, htb⟩
          rw [Nat.even_iff] at hb' ⊢
          omega }
  have hover : ∀ (i : Fin 1) (m : ℕ), m < 6 → (D.IsOver i (θ m) ↔ Even m) := fun i m hm => by
    refine ⟨fun ⟨m', hm', he, hk⟩ => huniq m hm m' hm' hk ▸ he, fun he => ⟨m, hm, he, 0, by simp⟩⟩
  have hcross : ∀ (i : Fin 1) (s : ℝ), D i s ∈ D.crossings ↔
      ∃ m : ℕ, m < 6 ∧ ∃ k : ℤ, s - θ m = k * (2 * π) := fun i s => by
    constructor
    · rintro ⟨i', j', u, v, h1, h2, hne⟩
      obtain ⟨a, ha, b, hb, hab, hua, k, hvb⟩ := hdouble u v (h1.trans h2.symm) (hE hne)
      by_cases hsu : ∃ l : ℤ, s - u = l * (2 * π)
      · obtain ⟨l, hl⟩ := hsu
        obtain ⟨l', hl'⟩ := hua
        exact ⟨a, ha, l + l', by push_cast; linarith⟩
      · obtain ⟨a', ha', -, -, -, hsa', -⟩ := hdouble s u h1.symm hsu
        exact ⟨a', ha', hsa'⟩
    · rintro ⟨m, hm, hk⟩
      obtain ⟨b, hb, hmb⟩ : ∃ b : ℕ, b < 6 ∧ ((m : ℤ) - b = 3 ∨ (m : ℤ) - b = -3) :=
        ⟨(m + 3) % 6, by omega, by omega⟩
      exact ⟨0, 0, θ m, θ b, (hfE s (θ m) hk).1.symm,
        (hpair' m hm b hb hmb).symm.trans (hfE s (θ m) hk).1.symm, hnot m hm b hb hmb⟩
  have hslot := trefoilSlot_lt
  have hgap : ∀ m : ℕ, m < 6 → ∀ m' : ℕ, m' < 6 → ((m' : ℤ) - m - 1 = 0 ∨ (m' : ℤ) - m - 1 = -6) →
      ∃ δ > 0, Diagram.SameParam (0 : Fin 1) 0 (θ m') (θ m + δ) ∧
        ∀ x ∈ Ioo 0 δ, D 0 (θ m + x) ∉ D.crossings := by
    intro m hm m' hm' hnext
    rcases hnext with h | h
    · obtain rfl : m' = m + 1 := by omega
      refine ⟨θ (m + 1) - θ m, sub_pos.2 (hmono _ _ (by omega) hm'), ⟨rfl, 0, by simp⟩,
        fun x hx hmem => ?_⟩
      obtain ⟨j, hj, k, hk⟩ := (hcross 0 _).1 hmem
      have h1 := hle 0 m (Nat.zero_le _) hm
      have h2 := hle 0 j (Nat.zero_le _) hj
      have h3 := hle j 5 (by omega) (by norm_num)
      have h4 := hle (m + 1) 5 (by omega) (by norm_num)
      have a' : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < k by nlinarith [pi_pos, hx.1, hx.2])
      have b' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [pi_pos, hx.1, hx.2])
      obtain rfl : k = 0 := by omega
      simp at hk
      rcases le_or_gt j m with hjm | hjm
      · linarith [hle j m hjm hm, hx.1]
      · linarith [hle (m + 1) j hjm hj, hx.2]
    · obtain rfl : m' = 0 := by omega
      obtain rfl : m = 5 := by omega
      refine ⟨θ 0 + 2 * π - θ 5, by linarith, ⟨rfl, -1, by push_cast; ring⟩, fun x hx hmem => ?_⟩
      obtain ⟨j, hj, k, hk⟩ := (hcross 0 _).1 hmem
      have h1 := hle 0 j (Nat.zero_le _) hj
      have h2 := hle j 5 (by omega) (by norm_num)
      have a' : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [pi_pos, hx.1])
      have b' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [pi_pos, hx.2])
      omega
  have hP : (trefoilCode true).Presents (trefoilCodeOrientation true) D := by
    refine ⟨fun _ => 0, fun d => θ (trefoilSlot d),
      fun d => ⟨rfl, congrArg θ (trefoilSlot_opp d)⟩,
      fun c => ⟨hpair' _ (hslot _) _ (hslot _) (trefoilSlot_zero_one c).1,
        hnot _ (hslot _) _ (hslot _) (trefoilSlot_zero_one c).1⟩,
      fun c => ⟨fun _ => (hover 0 _ (hslot _)).2 (trefoilSlot_zero_one c).2, fun _ => rfl⟩,
      fun c => ⟨fun _ => (hpair _ (hslot _) _ (hslot _) (trefoilSlot_zero_one c).1
        (trefoilSlot_zero_one c).2).2.2, fun _ => rfl⟩,
      ⟨fun c _ => (hcross 0 _).2 ⟨trefoilSlot (c, 0), hslot _, 0,
        by rw [Int.cast_zero, zero_mul]; exact sub_self _⟩,
        fun c _ c' _ h => ?_, fun p hp => ?_⟩,
      fun d hd => hgap _ (hslot _) _ (hslot _) (trefoilSlot_edge d hd), ?_⟩
    · by_contra hne
      have hne' : trefoilSlot (c, 0) ≠ trefoilSlot (c', 0) := by
        intro e
        have e1 := trefoilSlot_zero c
        have e2 := trefoilSlot_zero c'
        exact hne (Fin.ext (by omega))
      obtain ⟨a, ha, b, hb, hab, ⟨k₁, h1⟩, k₂, h2⟩ :=
        hdouble _ _ h (fun hk => hne' (huniq _ (hslot _) _ (hslot _) hk))
      have e1 := huniq _ (hslot (c, 0)) a ha ⟨k₁, h1⟩
      have e2 := huniq _ (hslot (c', 0)) b hb ⟨k₂, h2⟩
      have := trefoilSlot_zero c
      have := trefoilSlot_zero c'
      omega
    · obtain ⟨i, j, u, v, h1, h2, hne⟩ := hp
      obtain ⟨a, ha, b, hb, hab, hua, hvb⟩ := hdouble u v (h1.trans h2.symm) (hE hne)
      have hpa : p = f (θ a) := h1.symm.trans (hfE _ _ hua).1
      obtain ⟨c, hc⟩ : ∃ c : Fin 3, trefoilSlot (c, 0) = a ∨ trefoilSlot (c, 0) = b := by
        rcases Nat.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · refine ⟨⟨b / 2, by omega⟩, Or.inr ?_⟩
          have e := trefoilSlot_zero ⟨b / 2, by omega⟩
          simp only at e
          omega
        · refine ⟨⟨q, by omega⟩, Or.inl ?_⟩
          have e := trefoilSlot_zero ⟨q, by omega⟩
          simp only at e
          omega
      refine ⟨c, mem_univ _, ?_⟩
      show f (θ (trefoilSlot (c, 0))) = p
      rcases hc with e | e <;> rw [e, hpa]
      exact (hpair' a ha b hb hab).symm
    · have : IsEmpty {i : Fin 1 // ∀ t, D i t ∉ D.crossings} :=
        ⟨fun ⟨i, hi⟩ => hi _ ((hcross i (θ 0)).2 ⟨0, by norm_num, 0, by simp⟩)⟩
      exact Nat.card_of_isEmpty.symm
  have hproj : D.IsProjectionOf L := by
    refine ⟨fun i t => by rw [Subsingleton.elim i 0], fun i j s t h hne => ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    obtain ⟨a, ha, b, hb, hab, ⟨k₁, hsa⟩, k₂, htb⟩ := hdouble s t h (hE hne)
    rw [(hfE s _ ⟨k₁, hsa⟩).2.2, (hfE t _ ⟨k₂, htb⟩).2.2]
    constructor
    · rintro ⟨m, hm, he, k, hk⟩
      obtain rfl := huniq a ha m hm ⟨k - k₁, by push_cast; linarith⟩
      exact (hpair b hb a ha (by omega) he).2.1
    · intro hlt
      refine ⟨a, ha, ?_, k₁, hsa⟩
      by_contra he
      have := (hpair a ha b hb hab (by rw [Nat.even_iff] at he ⊢; omega)).2.1
      linarith
  exact equivalent_iff_isotopic.1 (Diagram.PD.IsDiagramOf.equivalent
    ⟨D, hP, L, Knot.Link.IsotopicB.refl L, hproj⟩ PD.isDiagramOf_trefoilCode_leftTrefoil)

end Knot.Link
