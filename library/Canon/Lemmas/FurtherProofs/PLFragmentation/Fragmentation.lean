/-
A piecewise linear family of homeomorphisms is reached from the identity in finitely many steps with
small support.
-/
import Canon.Lemmas.FurtherProofs.PLFragmentation.Families
import Canon.Lemmas.FurtherProofs.PLFragmentation.Simplex

/-!
# Fragmentation of piecewise linear families of homeomorphisms

Let `Φ` be a piecewise linear family over a simplex of homeomorphisms of a compact space `X`, and
let `c` be the contraction of the simplex to a vertex `v`.  For a function `s : X → [0, 1]` put
`Φ ^ s (q, x) = Φ (c (s x, q), x)`; so `Φ ^ 1 = Φ`, and `Φ ^ 0` is constant.  The theorem of this
file (`PLFamily.exists_steps`) says that there are piecewise linear functions
`0 = s₀ ≤ s₁ ≤ … ≤ s_m = 1` on `X` such that `sᵢ` and `sᵢ₊₁` differ only on one member of a given
open cover and each `Φ ^ sᵢ` is again a family of homeomorphisms.  The functions serve for finitely
many families at once, and the simplex is not subdivided.

For functions `0 = t₀ ≤ t₁ ≤ … ≤ tₙ = 1` on the space, each of which differs from the next on
one member of the cover, and for a large number `N` the steps are `(i + tⱼ) / N`.
-/

open Set Filter Topology

namespace PLFamily

section Bumps

variable {Q X V W : Type*} [TopologicalSpace Q] [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {κ : Q → W} {ι : X → V}

/-- Fragmentation along functions `u 0, …, u (n - 1)` with values at most `1`, one of which is `1`
at each point: a step changes the parameter only where one of these functions is not `0`. -/
theorem exists_steps_of_bumps {A : Type*} [Finite A] (Φ : A → families κ ι) {ρ : ℝ × Q → Q}
    (hρ : Continuous ρ) (hρs : IsSelection (Prod.map (id : ℝ → ℝ) κ) fun p => κ (ρ p)) {n : ℕ}
    {u : ℕ → X → ℝ} (hu : ∀ j, Continuous (u j)) (hus : ∀ j, IsSelection ι (u j))
    (hu₁ : ∀ j x, u j x ≤ 1) (hun : ∀ x, ∃ j < n, u j x = 1) :
    ∃ (m : ℕ) (s : ℕ → X → ℝ), (∀ i, Continuous (s i)) ∧ (∀ i, IsSelection ι (s i)) ∧
      (∀ x, s 0 x = 0) ∧ (∀ x, s m x = 1) ∧ (∀ x, Monotone fun i => s i x) ∧
      (∀ i < m, ∃ j < n, ∀ x, u j x = 0 → s (i + 1) x = s i x) ∧
      ∀ i a, ∃ Ψ : families κ ι, ∀ q x, Ψ.1 (q, x) = (q, ((Φ a).1 (ρ (s i x, q), x)).2) := by
  classical
  let t : ℕ → X → ℝ := fun j => j.rec (fun _ => 0) fun j t x => max (t x) (u j x)
  have ht0 : ∀ x, t 0 x = 0 := fun _ => rfl
  have htS : ∀ j x, t (j + 1) x = max (t j x) (u j x) := fun _ _ => rfl
  have htc : ∀ j, Continuous (t j) := fun j => by
    induction j with
    | zero => exact continuous_const
    | succ j ih => exact ih.max (hu j)
  have hts : ∀ j, IsSelection ι (t j) := fun j => by
    induction j with
    | zero => exact isSelection_const ι (0 : ℝ)
    | succ j ih => exact ih.max (hus j)
  have htn : ∀ j x, 0 ≤ t j x := fun j x => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (le_max_left _ _)
  have ht1 : ∀ j x, t j x ≤ 1 := fun j x => by
    induction j with
    | zero => exact zero_le_one
    | succ j ih => exact max_le ih (hu₁ j x)
  have htu : ∀ m j x, j < m → u j x ≤ t m x := fun m j x hjm => by
    induction m with
    | zero => exact absurd hjm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjm with h | rfl
      · exact (ih h).trans (le_max_left _ _)
      · exact le_max_right _ _
  have htn1 : ∀ x, t n x = 1 := fun x => by
    obtain ⟨j, hj, hjx⟩ := hun x
    exact le_antisymm (ht1 n x) (hjx ▸ htu n j x hj)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty X := ⟨fun x => absurd (hun x).choose_spec.1 (Nat.not_lt_zero _)⟩
    exact ⟨0, fun _ _ => 0, fun _ => continuous_const, fun _ => isSelection_const ι 0,
      fun _ => rfl, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ a => ⟨Φ a, fun _ x => isEmptyElim x⟩⟩
  choose L hL using fun a j => exists_reparametrization (Φ a) hρ hρs (htc j) (hts j)
  obtain ⟨M, hM⟩ := (Set.toFinite (range fun p : A × Fin n => L p.1 p.2)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0)
  have hN0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hLN : ∀ a i, L a (i % n) < N := fun a i =>
    ((hM ⟨(a, ⟨i % n, Nat.mod_lt i hn⟩), rfl⟩).trans (le_max_left _ _)).trans_lt hN
  let s : ℕ → X → ℝ := fun i x => ((i / n : ℕ) + t (i % n) x) / N
  have hs : ∀ a b x, b ≤ n → s (a * n + b) x = (a + t b x) / N := fun a b x hb => by
    rcases hb.lt_or_eq with hb | rfl
    · change (((a * n + b) / n : ℕ) + t ((a * n + b) % n) x) / N = _
      rw [Nat.mul_add_mod_of_lt hb, Nat.add_div_of_dvd_right (Dvd.intro_left a rfl),
        Nat.mul_div_cancel _ hn, Nat.div_eq_of_lt hb, add_zero]
    · change (((a * b + b) / b : ℕ) + t ((a * b + b) % b) x) / N = _
      rw [← Nat.succ_mul, Nat.mul_mod_left, Nat.mul_div_cancel _ hn, ht0, htn1, add_zero,
        Nat.cast_succ]
  have hsi : ∀ i x, s i x = ((i / n : ℕ) + t (i % n) x) / N := fun _ _ => rfl
  have hsS : ∀ i x, s (i + 1) x = ((i / n : ℕ) + t (i % n + 1) x) / N := fun i x => by
    rw [← hs _ _ x (Nat.succ_le_of_lt (Nat.mod_lt i hn)), Nat.succ_eq_add_one, ← add_assoc,
      Nat.div_add_mod']
  refine ⟨N * n, s, fun i => ?_, fun i => ?_, fun x => ?_, fun x => ?_,
    fun x => monotone_nat_of_le_succ fun i => ?_, fun i _ => ⟨i % n, Nat.mod_lt i hn,
    fun x hx => ?_⟩, fun i a => hL a (i % n) N (hLN a i) (i / n : ℕ)⟩
  · exact (continuous_const.add (htc _)).div_const _
  · exact ((hts (i % n)).affine_comp ((N : ℝ)⁻¹ • (AffineMap.const ℝ ℝ ((i / n : ℕ) : ℝ) +
      AffineMap.id ℝ ℝ))).congr fun x => by simp [hsi, div_eq_inv_mul, mul_add]
  · simp [hsi, ht0]
  · have h := hs N 0 x (Nat.zero_le n)
    rwa [add_zero, ht0, add_zero, div_self hN0.ne'] at h
  · rw [hsS, hsi]
    gcongr
    exact le_max_left _ _
  · rw [hsS, hsi, htS, hx, max_eq_left (htn _ x)]

end Bumps

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : X → V} {J : Type*} [Fintype J] [DecidableEq J]

/-- **Fragmentation of piecewise linear families of homeomorphisms.**  Let `X` be a compact subset
of a finite-dimensional space with an open cover `U`, and let `Φ a` be finitely many piecewise
linear families, over a simplex, of homeomorphisms of `X`.  Then there are piecewise linear
functions `0 = s 0 ≤ s 1 ≤ … ≤ s m = 1` on `X` such that `s i` and `s (i + 1)` agree outside
one member of the cover and the maps `x ↦ Φ a (c (s i x, q), x)`, for the contraction `c` of
the simplex to its vertex `v`, form a piecewise linear family of homeomorphisms for all `i`
and `a`. -/
theorem exists_steps (hι : IsEmbedding ι) {C : Type*} {U : C → Set X} (hU : ∀ c, IsOpen (U c))
    (hcov : ∀ x, ∃ c, x ∈ U c) (v : J) {A : Type*} [Finite A]
    (Φ : A → families (Subtype.val : stdSimplex ℝ J → J → ℝ) ι) :
    ∃ (m : ℕ) (s : ℕ → X → ℝ), (∀ i, Continuous (s i)) ∧ (∀ i, IsSelection ι (s i)) ∧
      (∀ x, s 0 x = 0) ∧ (∀ x, s m x = 1) ∧ (∀ x, Monotone fun i => s i x) ∧
      (∀ i < m, ∃ c, ∀ x ∉ U c, s (i + 1) x = s i x) ∧
      ∀ i a, ∃ Ψ : families (Subtype.val : stdSimplex ℝ J → J → ℝ) ι, ∀ q x,
        Ψ.1 (q, x) = (q, ((Φ a).1 (contraction v (s i x, q), x)).2) := by
  classical
  choose c hc using hcov
  have hnhds : ∀ x, ∃ O ∈ 𝓝 (ι x), ι ⁻¹' O ⊆ U (c x) := fun x => by
    have h := (hU (c x)).mem_nhds (hc x)
    rwa [hι.nhds_eq_comap, mem_comap] at h
  choose O hO hOU using hnhds
  choose w hwc hws hw₁ hw hw₀ using fun x => exists_bump (hO x)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | w x (ι y) = 1})
    fun x => hι.continuous.continuousAt.eventually (hw x)
  let u : ℕ → X → ℝ := fun j => if h : j < t.card then fun y => w (t.equivFin.symm ⟨j, h⟩) (ι y)
    else fun _ => 0
  have hu : ∀ j (h : j < t.card) y, u j y = w (t.equivFin.symm ⟨j, h⟩) (ι y) :=
    fun j h y => congrFun (dif_pos h) y
  have hu0 : ∀ j, ¬j < t.card → u j = fun _ => 0 := fun j h => dif_neg h
  have key := exists_steps_of_bumps Φ (continuous_contraction v) (isSelection_contraction v)
    (n := t.card) (u := u) (fun j => ?_) (fun j => ?_) (fun j x => ?_) (fun x => ?_)
  · obtain ⟨m, s, hs, hss, hs0, hsm, hsmono, hstep, hsΦ⟩ := key
    refine ⟨m, s, hs, hss, hs0, hsm, hsmono, fun i hi => ?_, hsΦ⟩
    obtain ⟨j, hj, hjs⟩ := hstep i hi
    refine ⟨c (t.equivFin.symm ⟨j, hj⟩), fun x hx => hjs x ?_⟩
    rw [hu j hj]
    exact hw₀ _ _ fun h => hx (hOU _ h)
  · by_cases h : j < t.card
    · rw [funext (hu j h)]
      exact (hwc _).comp hι.continuous
    · rw [hu0 j h]
      exact continuous_const
  · by_cases h : j < t.card
    · rw [funext (hu j h)]
      exact (hws _).comp (f := ι) (isSelection_affine ι (AffineMap.id ℝ V))
    · rw [hu0 j h]
      exact isSelection_const ι 0
  · by_cases h : j < t.card
    · rw [hu j h]
      exact hw₁ _ _
    · rw [hu0 j h]
      exact zero_le_one
  · have hx : x ∈ ⋃ y ∈ t, {z | w y (ι z) = 1} := ht ▸ mem_univ x
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.1 hx
    refine ⟨t.equivFin ⟨y, hy⟩, (t.equivFin ⟨y, hy⟩).2, ?_⟩
    rw [hu _ (t.equivFin ⟨y, hy⟩).2]
    simpa using hyx

end PLFamily
