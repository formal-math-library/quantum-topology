/-
Closed curves cut into arcs, and the pairing of the arcs.
-/
import Canon.Lemmas.Analysis.GaussLinking.Cone
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Closed curves cut into arcs

A finite family of parameter intervals cuts closed curves of period `1` when additive functions
of intervals sum over it to their sums over the periods. The pairing of the arcs is then the sum
of the Gauss linking integrals. Two disjoint passages on such curves, with the intervals between
them and whole periods of the other curves, form a cutting.

## Main definitions

* `Homfly.Writhe.IsCutting comp lo hi`: the intervals cut the curves.
* `Homfly.Writhe.IsClamped φ`: a change of parameter of the unit interval fixing its ends.

## Main results

* `Homfly.Writhe.pairing_cutting`: the pairing of the arcs of a cutting.
* `Homfly.Writhe.pairing_comp_clamped`: changes of parameter of the arcs.
* `Homfly.Writhe.exists_cutting`: the cutting at two passages.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function GaussLinking

/-- The intervals `[lo k, hi k]` on the curves `comp k` cut the `n` closed curves of period `1`:
interval functions that are additive and of period `1` sum over them to their sums over the
periods. -/
structure IsCutting {κ : Type*} [Fintype κ] {n : ℕ} (comp : κ → Fin n) (lo hi : κ → ℝ) :
    Prop where
  /-- Additive periodic interval functions sum over the pieces to their sums over the periods. -/
  sum_eq : ∀ G : Fin n → ℝ → ℝ → ℝ, (∀ i x y z, G i x y + G i y z = G i x z) →
    (∀ i x y, G i (x + 1) (y + 1) = G i x y) → ∑ k, G (comp k) (lo k) (hi k) = ∑ i, G i 0 1

/-- The arc of a curve over an interval, parametrised affinely by the unit interval. -/
def piece (P : ℝ → ℝ × ℝ × ℝ) (lo hi : ℝ) (v : ℝ) : ℝ × ℝ × ℝ :=
  P (lo + (hi - lo) * v)

/-- **The pairing of the arcs of cuttings** of two families of disjoint closed curves is the sum
of their Gauss linking integrals. -/
theorem pairing_cutting {κ κ' : Type*} [Fintype κ] [Fintype κ'] {n n' : ℕ}
    {P : Fin n → ℝ → ℝ × ℝ × ℝ} {Q : Fin n' → ℝ → ℝ × ℝ × ℝ} (hP : ∀ i, ContDiff ℝ 1 (P i))
    (hQ : ∀ j, ContDiff ℝ 1 (Q j)) (hpP : ∀ i, Periodic (P i) 1) (hpQ : ∀ j, Periodic (Q j) 1)
    (hne : ∀ i j s t, P i s ≠ Q j t) {comp : κ → Fin n} {lo hi : κ → ℝ}
    (hc : IsCutting comp lo hi) {comp' : κ' → Fin n'} {lo' hi' : κ' → ℝ}
    (hc' : IsCutting comp' lo' hi') :
    pairing (fun k => piece (P (comp k)) (lo k) (hi k))
        (fun l => piece (Q (comp' l)) (lo' l) (hi' l)) =
      ∑ i, ∑ j, gaussLinking 1 (P i) (Q j) := by
  set K : Fin n → Fin n' → ℝ → ℝ → ℝ := fun i j u v =>
    gaussIntegrand (deriv (P i) u) (deriv (Q j) v) (P i u - Q j v) with hK
  have hKc : ∀ i j, Continuous (Function.uncurry (K i j)) := fun i j =>
    continuous_gaussIntegrand_of_contDiff (hP i) (hQ j) (hne i j)
  have hin : ∀ i j x y, Continuous fun u => ∫ v in x..y, K i j u v := fun i j x y =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hKc i j) x y
  have hKu : ∀ i j u, Continuous (K i j u) := fun i j u =>
    (hKc i j).comp (Continuous.prodMk_right u)
  have hdP : ∀ i, Periodic (deriv (P i)) 1 := fun i x => by
    rw [← deriv_comp_add_const (f := P i) 1 x, show (fun y => P i (y + 1)) = P i from funext (hpP i)]
  have hdQ : ∀ j, Periodic (deriv (Q j)) 1 := fun j x => by
    rw [← deriv_comp_add_const (f := Q j) 1 x, show (fun y => Q j (y + 1)) = Q j from funext (hpQ j)]
  have inner : ∀ i (x y : ℝ),
      ∑ l, ∫ u in x..y, ∫ v in lo' l..hi' l, K i (comp' l) u v =
        ∑ j, ∫ u in x..y, ∫ v in (0 : ℝ)..1, K i j u v := by
    intro i x y
    refine hc'.sum_eq (fun j p q => ∫ u in x..y, ∫ v in p..q, K i j u v) (fun j p q r => ?_)
      (fun j p q => intervalIntegral.integral_congr fun u _ => ?_)
    · rw [← intervalIntegral.integral_add ((hin i j p q).intervalIntegrable x y)
        ((hin i j q r).intervalIntegrable x y)]
      exact intervalIntegral.integral_congr fun u _ =>
        intervalIntegral.integral_add_adjacent_intervals ((hKu i j u).intervalIntegrable p q)
          ((hKu i j u).intervalIntegrable q r)
    · show ∫ v in (p + 1)..(q + 1), K i j u v = ∫ v in p..q, K i j u v
      rw [← intervalIntegral.integral_comp_add_right]
      simp [hK, hpQ j _, hdQ j _]
  have outer := hc.sum_eq (fun i x y => ∑ j, ∫ u in x..y, ∫ v in (0 : ℝ)..1, K i j u v)
    (fun i p q r => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_add_adjacent_intervals
        ((hin i j 0 1).intervalIntegrable p q) ((hin i j 0 1).intervalIntegrable q r))
    (fun i p q => Finset.sum_congr rfl fun j _ => by
      rw [← intervalIntegral.integral_comp_add_right]
      simp [hK, hpP i _, hdP i _])
  calc _ = ∑ k, ∑ l, ∫ u in lo k..hi k, ∫ v in lo' l..hi' l, K (comp k) (comp' l) u v :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          arcPairing_comp_add_mul _ _ _ _ _ _
    _ = ∑ k, ∑ j, ∫ u in lo k..hi k, ∫ v in (0 : ℝ)..1, K (comp k) j u v :=
        Finset.sum_congr rfl fun k _ => inner _ _ _
    _ = _ := outer

/-- A change of parameter of the unit interval which fixes its ends. -/
structure IsClamped (φ : ℝ → ℝ) : Prop where
  /-- It is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 φ
  /-- It maps the unit interval to itself. -/
  mapsTo : MapsTo φ (Icc 0 1) (Icc 0 1)
  /-- It fixes `0`. -/
  zero : φ 0 = 0
  /-- It fixes `1`. -/
  one : φ 1 = 1

/-- The identity is such a change of parameter. -/
theorem isClamped_id : IsClamped fun v => v :=
  ⟨contDiff_id, fun _ h => h, rfl, rfl⟩

/-- The smooth step is such a change of parameter. -/
theorem isClamped_smoothTransition : IsClamped Real.smoothTransition :=
  ⟨Real.smoothTransition.contDiff, fun v _ =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩,
    Real.smoothTransition.zero, Real.smoothTransition.one⟩

/-- The pairing does not see changes of parameter of the arcs. -/
theorem pairing_comp_clamped {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ → ℝ × ℝ × ℝ}
    {b : κ → ℝ → ℝ × ℝ × ℝ} (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hne : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, a i u ≠ b k v) {φ : ι → ℝ → ℝ}
    {ψ : κ → ℝ → ℝ} (hφ : ∀ i, IsClamped (φ i)) (hψ : ∀ k, IsClamped (ψ k)) :
    pairing (fun i u => a i (φ i u)) (fun k v => b k (ψ k v)) = pairing a b :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    arcPairing_comp (ha i) (hb k) (hne i k) (hφ i).contDiff (hψ k).contDiff (hφ i).mapsTo
      (hψ k).mapsTo (hφ i).zero (hφ i).one (hψ k).zero (hψ k).one

/-- A renumbered cutting is a cutting. -/
theorem IsCutting.comp_equiv {κ κ' : Type*} [Fintype κ] [Fintype κ'] {n : ℕ}
    {comp : κ → Fin n} {lo hi : κ → ℝ} (h : IsCutting comp lo hi) (e : κ' ≃ κ) :
    IsCutting (fun k => comp (e k)) (fun k => lo (e k)) (fun k => hi (e k)) :=
  ⟨fun G hadd hper => (e.sum_comp fun k => G (comp k) (lo k) (hi k)).trans (h.sum_eq G hadd hper)⟩

/-- **The cutting at two passages.** Two parameter intervals shorter than a period, disjoint
modulo `1` where they lie on one curve, are followed by intervals up to the next passage; these
cover their curves and, with whole periods of the other curves, form a cutting. -/
theorem exists_cutting {n : ℕ} (idx : Fin 2 → Fin n) (a b : Fin 2 → ℝ) (hab : ∀ r, a r < b r)
    (hlt : ∀ r, b r < a r + 1)
    (hdis : ∀ r r', r ≠ r' → idx r = idx r' → ∀ s ∈ Icc (a r) (b r), ∀ s' ∈ Icc (a r') (b r'),
      ∀ k : ℤ, s - s' ≠ k) :
    ∃ (π : Equiv.Perm (Fin 2)) (nxt : Fin 2 → ℝ), (∀ r, b r < nxt r) ∧
      (∀ r, idx (π r) = idx r) ∧ (∀ r, ∃ k : ℤ, nxt r = a (π r) + k) ∧
      (∀ r, ∀ u ∈ Ioo (b r) (nxt r), ∀ r', idx r' = idx r → ∀ k : ℤ,
        u + k ∉ Icc (a r') (b r')) ∧
      (∀ r, ∀ u : ℝ, ∃ r', idx r' = idx r ∧ ∃ k : ℤ, u + k ∈ Icc (a r') (nxt r')) ∧
      ∀ o : {i // ∀ r, idx r ≠ i} → ℝ,
        IsCutting (Sum.elim Subtype.val (Sum.elim idx idx)) (Sum.elim o (Sum.elim b a))
          (Sum.elim (fun i => o i + 1) (Sum.elim nxt b)) := by
  classical
  -- additive periodic interval functions
  have hfull : ∀ (G : Fin n → ℝ → ℝ → ℝ), (∀ i x y z, G i x y + G i y z = G i x z) →
      (∀ i x y, G i (x + 1) (y + 1) = G i x y) → ∀ i x, G i x (x + 1) = G i 0 1 := by
    intro G hadd hper i x
    have h1 := hadd i x 0 (x + 1)
    have h2 := hadd i 0 1 (x + 1)
    have h3 := hper i 0 x
    rw [zero_add] at h3
    have h4 := hadd i x 0 x
    have h5 := hadd i x x x
    linarith
  have hsplit : ∀ (g : Fin n → ℝ),
      ∑ i : {i // ∀ r, idx r ≠ i}, g i.1 =
        ∑ i, g i - ∑ i ∈ ({idx 0, idx 1} : Finset (Fin n)), g i := by
    intro g
    rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => ∀ r, idx r ≠ i) g]
    congr 1
    · exact (Finset.sum_subtype _ (by simp) g).symm
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [Fin.forall_fin_two, eq_comm]
      tauto
  -- integers between the bounds
  have hint : ∀ k : ℤ, (k : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ k := fun k => by
    rcases le_or_gt k 0 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hcover1 : ∀ (x y u : ℝ), y = x + 1 → ∃ k : ℤ, u + k ∈ Icc x y := fun x y u e =>
    ⟨-⌊u - x⌋, by push_cast; linarith [Int.floor_le (u - x)],
      by push_cast; linarith [Int.lt_floor_add_one (u - x)]⟩
  by_cases heq : idx 0 = idx 1
  · -- both passages on one curve
    have hnz : ∀ k : ℤ, a 1 - a 0 ≠ k := fun k h =>
      hdis 1 0 (by decide) heq.symm _ ⟨le_rfl, (hab 1).le⟩ _ ⟨le_rfl, (hab 0).le⟩ k h
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a 0 < a 1 + m ∧ a 1 + m < a 0 + 1 := by
      refine ⟨-⌊a 1 - a 0⌋, ?_, by push_cast; linarith [Int.lt_floor_add_one (a 1 - a 0)]⟩
      rcases (Int.floor_le (a 1 - a 0)).eq_or_lt with h | h
      · exact absurd h.symm (hnz _)
      · push_cast; linarith
    have h0 : b 0 < a 1 + m := by
      by_contra hc
      exact hdis 1 0 (by decide) heq.symm _ ⟨le_rfl, (hab 1).le⟩ _
        ⟨hm.1.le, not_lt.1 hc⟩ (-m) (by push_cast; ring)
    have h1 : b 1 + m < a 0 + 1 := by
      by_contra hc
      exact hdis 1 0 (by decide) heq.symm (a 0 + 1 - m) ⟨by linarith [hm.2],
        by linarith [not_lt.1 hc]⟩ _ ⟨le_rfl, (hab 0).le⟩ (1 - m) (by push_cast; ring)
    have ha0 := hab 0
    have ha1 := hab 1
    refine ⟨Equiv.swap 0 1, ![a 1 + m, a 0 + 1 - m], ?_, ?_, ?_, ?_, ?_, fun o => ⟨?_⟩⟩
    · simpa [Fin.forall_fin_two] using And.intro h0 (show b 1 < a 0 + 1 - m by linarith)
    · simp [Fin.forall_fin_two, heq]
    · exact Fin.forall_fin_two.2 ⟨⟨m, by simp⟩, ⟨1 - m, by simp; ring⟩⟩
    · refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu <;>
        refine Fin.forall_fin_two.2 ⟨fun _ k hk => ?_, fun _ k hk => ?_⟩
      · rcases hint k with h | h
        · rcases hint (k + 1) with h' | h'
          · push_cast at h'; linarith [hk.1, hk.2, hu.1, hu.2, hm.2]
          · push_cast at h'; linarith [hk.1, hk.2, hu.1, hu.2]
        · linarith [hk.2, hu.1]
      · rcases hint (k + m) with h | h
        · push_cast at h; linarith [hk.1, hu.2]
        · push_cast at h; linarith [hk.2, hu.1, hm.1, hlt 1]
      · rcases hint (k - m + 1) with h | h
        · push_cast at h; linarith [hk.1, hu.2]
        · push_cast at h; linarith [hk.2, hu.1]
      · rcases hint k with h | h
        · rcases hint (k + 1) with h' | h'
          · push_cast at h'; linarith [hk.1, hu.2]
          · push_cast at h'; linarith [hk.2, hu.1]
        · linarith [hk.2, hu.1]
    · refine Fin.forall_fin_two.2 ⟨fun u => ?_, fun u => ?_⟩ <;>
      · obtain ⟨k, hk⟩ := hcover1 (a 0) (a 0 + 1) u rfl
        rcases le_or_gt (u + k) (a 1 + m) with h | h
        · exact ⟨0, by simp [heq], k, hk.1, by simpa using h⟩
        · exact ⟨1, by simp [heq], k - m, by push_cast; linarith,
            by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; linarith [hk.2]⟩
    · intro G hadd hper
      have hperk : ∀ i x y (k : ℤ), G i (x + k) (y + k) = G i x y := fun i x y k => by
        have : Periodic (fun t => G i (x + t) (y + t)) 1 := fun t => by
          simp only [← add_assoc, hper]
        simpa using this.int_mul k 0
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [hfull G hadd hper, hsplit fun i => G i 0 1]
      rw [show ({idx 0, idx 1} : Finset (Fin n)) = {idx 0} by simp [heq], Finset.sum_singleton,
        ← heq]
      have e1 := hadd (idx 0) (a 0) (b 0) (a 1 + m)
      have e2 := hperk (idx 0) (a 1) (b 1) m
      have e3 := hperk (idx 0) (b 1) (a 0 + 1 - m) m
      rw [sub_add_cancel] at e3
      have e4 := hadd (idx 0) (a 1 + m) (b 1 + m) (a 0 + 1)
      have e5 := hadd (idx 0) (a 0) (a 1 + m) (a 0 + 1)
      have e6 := hfull G hadd hper (idx 0) (a 0)
      linarith
  · -- the passages on two curves
    refine ⟨Equiv.refl _, fun r => a r + 1, fun r => hlt r, fun r => rfl,
      fun r => ⟨1, by simp⟩, fun r u hu r' hr k hk => ?_, fun r u => ?_, fun o => ⟨?_⟩⟩
    · have : r' = r := by
        rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨r', rfl⟩ with rfl | rfl <;>
          first | rfl | exact absurd hr heq | exact absurd hr.symm heq
      subst this
      rcases hint k with h | h
      · rcases hint (k + 1) with h' | h'
        · push_cast at h'; linarith [hk.1, hu.2]
        · push_cast at h'; linarith [hk.2, hu.1]
      · linarith [hk.2, hu.1, hab r']
    · obtain ⟨k, hk⟩ := hcover1 (a r) (a r + 1) u rfl
      exact ⟨r, rfl, k, hk⟩
    · intro G hadd hper
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
      simp only [hfull G hadd hper, hsplit fun i => G i 0 1, Finset.sum_pair heq]
      have e1 := hadd (idx 0) (a 0) (b 0) (a 0 + 1)
      have e2 := hadd (idx 1) (a 1) (b 1) (a 1 + 1)
      have e3 := hfull G hadd hper (idx 0) (a 0)
      have e4 := hfull G hadd hper (idx 1) (a 1)
      linarith

end Homfly.Writhe
