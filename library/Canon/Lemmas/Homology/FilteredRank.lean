/-
Ranks of a perturbed differential whose associated graded homology leaves no room for higher
differentials.
-/
import Canon.Lemmas.Homology.EulerPoincare

/-!
# A perturbed differential without higher differentials

Let `X` be a finite set of generators, each with a height and a degree, `d` a differential that
raises the height by one and keeps the degree, and `d'` one that raises the height by one and
differs from `d` by terms that raise the degree by multiples of `4`.  Chains of height `k` in the
degrees `n, n + 4, n + 8, …` form a filtration, whose graded pieces carry the homology of `d`.

If, for a height `k`, every cycle of `d` of height `k` is either a boundary or has nothing to hit
in height `k + 1` above it, the rank of `d'` in height `k` is the sum of the ranks of `d` in the
graded pieces: the spectral sequence of the filtration has no differential leaving height `k`
(`FilteredRank.finrank_map_eq_sum`).  When this holds in the heights `i - 1` and `i + 1`, the
difference of the ranks of the `d'`-homology in the heights `i` and `i + 1` is the sum over the
degrees of the same difference for `d` (`FilteredRank.finrank_sub_eq_sum`).
-/

namespace FilteredRank

open Module EulerPoincare

variable {K : Type*} [Field K] {X : Type*}

/-- The functions on `X` supported on the points with property `P`. -/
def supported (K : Type*) [Field K] (P : X → Prop) : Submodule K (X → K) where
  carrier := {f | ∀ x, f x ≠ 0 → P x}
  add_mem' := by
    intro f g hf hg x hx
    by_cases h : f x = 0
    · exact hg x (by simpa [h] using hx)
    · exact hf x h
  zero_mem' := fun x hx => absurd rfl hx
  smul_mem' := fun r f hf x hx => hf x fun h => hx (by simp [h])

variable (ht q : X → ℤ)

/-- The chains of height `k` and degree `n`. -/
abbrev piece (K : Type*) [Field K] (k n : ℤ) : Submodule K (X → K) :=
  supported K fun x => ht x = k ∧ q x = n

/-- The chains of height `k` in the degrees `n, n + 4, n + 8, …`. -/
abbrev upper (K : Type*) [Field K] (k n : ℤ) : Submodule K (X → K) :=
  supported K fun x => ht x = k ∧ ∃ t : ℕ, q x = n + 4 * t

/-- The part of a chain in the degree `n`. -/
def lead (K : Type*) [Field K] (n : ℤ) : (X → K) →ₗ[K] (X → K) where
  toFun f x := if q x = n then f x else 0
  map_add' f g := by
    funext x
    by_cases h : q x = n <;> simp [h]
  map_smul' r f := by
    funext x
    by_cases h : q x = n <;> simp [h]

/-- The leading part of a chain at the degree `n`. -/
theorem lead_apply (n : ℤ) (f : X → K) (x : X) : lead q K n f x = if q x = n then f x else 0 :=
  rfl

/-- The graded piece lies in the filtered piece. -/
theorem piece_le_upper (k n : ℤ) : piece ht q K k n ≤ upper ht q K k n :=
  fun _ hf x hx => ⟨(hf x hx).1, 0, by simp [(hf x hx).2]⟩

/-- The filtration is decreasing. -/
theorem upper_succ_le (k n : ℤ) : upper ht q K k (n + 4) ≤ upper ht q K k n := by
  intro f hf x hx
  obtain ⟨h1, t, h2⟩ := hf x hx
  exact ⟨h1, t + 1, by push_cast; omega⟩

/-- The leading part of a filtered chain lies in the graded piece. -/
theorem lead_mem_piece {k n : ℤ} {f : X → K} (hf : f ∈ upper ht q K k n) :
    lead q K n f ∈ piece ht q K k n := by
  intro x hx
  rw [lead_apply] at hx
  by_cases h : q x = n
  · rw [if_pos h] at hx
    exact ⟨(hf x hx).1, h⟩
  · exact absurd (if_neg h) hx

/-- A graded chain is its own leading part. -/
theorem lead_of_mem_piece {k n : ℤ} {f : X → K} (hf : f ∈ piece ht q K k n) :
    lead q K n f = f := by
  funext x
  rw [lead_apply]
  by_cases h : q x = n
  · rw [if_pos h]
  · rw [if_neg h]
    by_contra h0
    exact h (hf x (Ne.symm h0)).2

/-- A filtered chain without leading part lies one step higher in the filtration. -/
theorem mem_upper_succ {k n : ℤ} {f : X → K} (hf : f ∈ upper ht q K k n)
    (h0 : lead q K n f = 0) : f ∈ upper ht q K k (n + 4) := by
  intro x hx
  obtain ⟨h1, t, h2⟩ := hf x hx
  rcases t with _ | t
  · have hq : q x = n := by simpa using h2
    have := congrFun h0 x
    rw [lead_apply, if_pos hq] at this
    exact absurd this hx
  · exact ⟨h1, t, by push_cast at h2; omega⟩

/-- The next step of the filtration has no leading part. -/
theorem lead_eq_zero_of_mem {k n : ℤ} {f : X → K} (hf : f ∈ upper ht q K k (n + 4)) :
    lead q K n f = 0 := by
  funext x
  rw [lead_apply]
  by_cases h : q x = n
  · rw [if_pos h]
    by_contra h0
    obtain ⟨-, t, ht'⟩ := hf x h0
    omega
  · rw [if_neg h]
    rfl

/-- The filtration ends above the largest degree. -/
theorem upper_eq_bot {k n M : ℤ} (hM : ∀ x, q x ≤ M) (hn : M < n) : upper ht q K k n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext x
  by_contra h0
  obtain ⟨-, t, ht'⟩ := hf x h0
  have := hM x
  omega

variable [Fintype X]

/-- The two differentials: `d` keeps the degree, `d'` keeps the filtration and agrees with `d` on
the leading parts, and `d'` squares to zero. -/
structure IsPerturbation (d d' : (X → K) →ₗ[K] (X → K)) : Prop where
  /-- `d` raises the height by one and keeps the degree. -/
  map_piece : ∀ k n, ∀ f ∈ piece ht q K k n, d f ∈ piece ht q K (k + 1) n
  /-- `d'` raises the height by one and keeps the filtration. -/
  map_upper : ∀ k n, ∀ f ∈ upper ht q K k n, d' f ∈ upper ht q K (k + 1) n
  /-- The leading part of `d'` is `d`. -/
  lead_map : ∀ k n, ∀ f ∈ upper ht q K k n, lead q K n (d' f) = d (lead q K n f)
  /-- `d` squares to zero. -/
  sq : ∀ f, d (d f) = 0
  /-- `d'` squares to zero. -/
  sq' : ∀ f, d' (d' f) = 0

variable {ht q} {d d' : (X → K) →ₗ[K] (X → K)}

/-- Exactness of `d` at height `k` and degree `n`. -/
def Exact (ht q : X → ℤ) (d : (X → K) →ₗ[K] (X → K)) (k n : ℤ) : Prop :=
  ∀ z ∈ piece ht q K k n, d z = 0 → ∃ u ∈ piece ht q K (k - 1) n, d u = z

omit [Fintype X] in
/-- If `d` is exact in height `k + 1` in all degrees from `n` on, every `d'`-cycle of the filtered
piece there is the boundary of a filtered chain. -/
theorem exists_map_eq (hp : IsPerturbation ht q d d') {M : ℤ} (hM : ∀ x, q x ≤ M) :
    ∀ (m : ℕ) (k n : ℤ), M < n + 4 * m → (∀ t : ℕ, Exact ht q d (k + 1) (n + 4 * t)) →
      ∀ x ∈ upper ht q K (k + 1) n, d' x = 0 → ∃ w ∈ upper ht q K k n, d' w = x := by
  intro m
  induction m with
  | zero =>
    intro k n hn _ x hx _
    rw [upper_eq_bot ht q hM (by simpa using hn), Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
  | succ m ih =>
    intro k n hn hex x hx hdx
    have h0 : d (lead q K n x) = 0 := by rw [← hp.lead_map _ _ x hx, hdx, map_zero]
    obtain ⟨u, hu, hu'⟩ := hex 0 (lead q K n x) (by simpa using lead_mem_piece ht q hx) h0
    have hu1 : u ∈ upper ht q K k n := by
      simpa using piece_le_upper ht q _ _ hu
    have hlead : lead q K n (x - d' u) = 0 := by
      rw [map_sub, hp.lead_map _ _ u hu1,
        lead_of_mem_piece ht q (k := k) (f := u) (by simpa using hu), hu', sub_self]
    obtain ⟨w, hw, hw'⟩ := ih k (n + 4) (by push_cast at hn; omega)
      (fun t => by
        have := hex (t + 1)
        rwa [show n + 4 * ((t + 1 : ℕ) : ℤ) = n + 4 + 4 * (t : ℤ) by push_cast; ring] at this)
      (x - d' u) (mem_upper_succ ht q (sub_mem hx (hp.map_upper _ _ u hu1)) hlead)
      (by rw [map_sub, hdx, hp.sq', sub_zero])
    exact ⟨w + u, add_mem (upper_succ_le ht q _ _ hw) hu1, by rw [map_add, hw', sub_add_cancel]⟩

omit [Fintype X] in
/-- The leading parts of the filtered `d'`-cycles are all the `d`-cycles, when these are boundaries
or have nothing to hit above them. -/
theorem exists_cycle_lead_eq (hp : IsPerturbation ht q d d') {M : ℤ} (hM : ∀ x, q x ≤ M) {k n : ℤ}
    (h : Exact ht q d k n ∨ ∀ t : ℕ, Exact ht q d (k + 1) (n + 4 + 4 * t))
    {z : X → K} (hz : z ∈ piece ht q K k n) (hdz : d z = 0) :
    ∃ f ∈ upper ht q K k n, d' f = 0 ∧ lead q K n f = z := by
  rcases h with h | h
  · obtain ⟨u, hu, hu'⟩ := h z hz hdz
    have hu1 := piece_le_upper ht q _ _ hu
    refine ⟨d' u, by simpa using hp.map_upper _ _ u hu1, hp.sq' u, ?_⟩
    rw [hp.lead_map _ _ u hu1, lead_of_mem_piece ht q hu, hu']
  · have hz1 := piece_le_upper ht q _ _ hz
    have hup : d' z ∈ upper ht q K (k + 1) (n + 4) := by
      refine mem_upper_succ ht q (hp.map_upper _ _ z hz1) ?_
      rw [hp.lead_map _ _ z hz1, lead_of_mem_piece ht q hz, hdz]
    obtain ⟨w, hw, hw'⟩ := exists_map_eq hp hM (M - (n + 4) + 1).toNat k (n + 4) (by omega) h
      (d' z) hup (hp.sq' z)
    exact ⟨z - w, sub_mem hz1 (upper_succ_le ht q _ _ hw), by rw [map_sub, hw', sub_self],
      by rw [map_sub, lead_of_mem_piece ht q hz, lead_eq_zero_of_mem ht q hw, sub_zero]⟩

/-- A submodule whose leading parts fill `W` and whose part without leading part is `V'` has the
rank of `W` plus that of `V'`. -/
theorem finrank_eq_of_lead (n : ℤ) (V V' W : Submodule K (X → K))
    (h1 : ∀ f ∈ V, lead q K n f ∈ W) (h2 : ∀ z ∈ W, ∃ f ∈ V, lead q K n f = z)
    (h3 : ∀ f, f ∈ V' ↔ f ∈ V ∧ lead q K n f = 0) :
    finrank K V = finrank K W + finrank K V' := by
  let φ : V →ₗ[K] W := (lead q K n).restrict h1
  have hsurj : Function.Surjective φ := fun z => by
    obtain ⟨f, hf, hf'⟩ := h2 z z.2
    exact ⟨⟨f, hf⟩, Subtype.ext hf'⟩
  have hker : finrank K (LinearMap.ker φ) = finrank K V' := by
    refine LinearEquiv.finrank_eq
      { toFun := fun f => ⟨f.1.1, (h3 _).2 ⟨f.1.2, congrArg Subtype.val f.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨⟨f.1, ((h3 _).1 f.2).1⟩, Subtype.ext ((h3 _).1 f.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker] at this
  omega

/-- The filtered chains split into a graded piece and the next step. -/
theorem finrank_upper_succ (k n : ℤ) :
    finrank K (upper ht q K k n) =
      finrank K (piece ht q K k n) + finrank K (upper ht q K k (n + 4)) :=
  finrank_eq_of_lead n _ _ _ (fun _ hf => lead_mem_piece ht q hf)
    (fun z hz => ⟨z, piece_le_upper ht q _ _ hz, lead_of_mem_piece ht q hz⟩)
    (fun _ => ⟨fun hf => ⟨upper_succ_le ht q _ _ hf, lead_eq_zero_of_mem ht q hf⟩,
      fun hf => mem_upper_succ ht q hf.1 hf.2⟩)

/-- One step of the filtration adds the rank of `d` on the graded piece to the rank of `d'`. -/
theorem finrank_map_upper_succ (hp : IsPerturbation ht q d d') {M : ℤ} (hM : ∀ x, q x ≤ M)
    {k n : ℤ} (h : Exact ht q d k n ∨ ∀ t : ℕ, Exact ht q d (k + 1) (n + 4 + 4 * t)) :
    finrank K ((upper ht q K k n).map d') =
      finrank K ((piece ht q K k n).map d) + finrank K ((upper ht q K k (n + 4)).map d') := by
  have h1 := finrank_cycles_add_finrank_map d' (upper ht q K k n)
  have h2 := finrank_cycles_add_finrank_map d (piece ht q K k n)
  have h3 := finrank_cycles_add_finrank_map d' (upper ht q K k (n + 4))
  have h4 := finrank_upper_succ (K := K) (ht := ht) (q := q) k n
  have h5 : finrank K (cycles d' (upper ht q K k n)) =
      finrank K (cycles d (piece ht q K k n)) + finrank K (cycles d' (upper ht q K k (n + 4))) :=
    finrank_eq_of_lead n _ _ _
      (fun f hf => ⟨by
        show d (lead q K n f) = 0
        rw [← hp.lead_map _ _ f hf.2, LinearMap.mem_ker.1 hf.1, map_zero],
        lead_mem_piece ht q hf.2⟩)
      (fun z hz => by
        obtain ⟨f, hf, hdf, hlf⟩ := exists_cycle_lead_eq hp hM h hz.2 (LinearMap.mem_ker.1 hz.1)
        exact ⟨f, ⟨hdf, hf⟩, hlf⟩)
      (fun f => ⟨fun hf => ⟨⟨hf.1, upper_succ_le ht q _ _ hf.2⟩, lead_eq_zero_of_mem ht q hf.2⟩,
        fun hf => ⟨hf.1.1, mem_upper_succ ht q hf.1.2 hf.2⟩⟩)
  omega

/-- **No higher differential.**  If `d` is, degree by degree, exact in height `k` or exact above in
height `k + 1`, the rank of `d'` in height `k` is the sum of the ranks of `d`. -/
theorem finrank_map_eq_sum (hp : IsPerturbation ht q d d') {M : ℤ} (hM : ∀ x, q x ≤ M) :
    ∀ (T : ℕ) (k n : ℤ), M < n + 4 * T →
      (∀ t : ℕ, Exact ht q d k (n + 4 * t) ∨
        ∀ s : ℕ, Exact ht q d (k + 1) (n + 4 * t + 4 + 4 * s)) →
      finrank K ((upper ht q K k n).map d') =
        ∑ t ∈ Finset.range T, finrank K ((piece ht q K k (n + 4 * t)).map d) := by
  intro T
  induction T with
  | zero =>
    intro k n hn _
    rw [upper_eq_bot ht q hM (by simpa using hn), Submodule.map_bot, finrank_bot,
      Finset.range_zero, Finset.sum_empty]
  | succ T ih =>
    intro k n hn h
    have h0 := h 0
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    rw [finrank_map_upper_succ hp hM h0, ih k (n + 4) (by push_cast at hn; omega) (fun t => by
        have := h (t + 1)
        rwa [show n + 4 * ((t + 1 : ℕ) : ℤ) = n + 4 + 4 * (t : ℤ) by push_cast; ring] at this),
      Finset.sum_range_succ' _ T, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show n + 4 * ((t + 1 : ℕ) : ℤ) = n + 4 + 4 * (t : ℤ) by push_cast; ring]
    · rw [Nat.cast_zero, mul_zero, add_zero]

/-- The filtered chains have the rank of their graded pieces together. -/
theorem finrank_upper_eq_sum {M : ℤ} (hM : ∀ x, q x ≤ M) :
    ∀ (T : ℕ) (k n : ℤ), M < n + 4 * T →
      finrank K (upper ht q K k n) =
        ∑ t ∈ Finset.range T, finrank K (piece ht q K k (n + 4 * t)) := by
  intro T
  induction T with
  | zero =>
    intro k n hn
    rw [upper_eq_bot ht q hM (by simpa using hn), finrank_bot, Finset.range_zero, Finset.sum_empty]
  | succ T ih =>
    intro k n hn
    rw [finrank_upper_succ, ih k (n + 4) (by push_cast at hn; omega), Finset.sum_range_succ' _ T,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show n + 4 * ((t + 1 : ℕ) : ℤ) = n + 4 + 4 * (t : ℤ) by push_cast; ring]
    · rw [Nat.cast_zero, mul_zero, add_zero]

/-- **The difference of the ranks in two consecutive heights.**  If `d'` has no higher differential
leaving the heights `i - 1` and `i + 1`, the rank of its filtered homology in height `i` less that
in height `i + 1` is the sum over the degrees of the same difference for `d`. -/
theorem finrank_sub_eq_sum (hp : IsPerturbation ht q d d') {M : ℤ} (hM : ∀ x, q x ≤ M)
    {T : ℕ} {i n : ℤ} (hT : M < n + 4 * T)
    (hlo : ∀ t : ℕ, Exact ht q d (i - 1) (n + 4 * t) ∨
      ∀ s : ℕ, Exact ht q d i (n + 4 * t + 4 + 4 * s))
    (hhi : ∀ t : ℕ, Exact ht q d (i + 1) (n + 4 * t) ∨
      ∀ s : ℕ, Exact ht q d (i + 1 + 1) (n + 4 * t + 4 + 4 * s)) :
    (finrank K (cycles d' (upper ht q K i n) ⧸
        boundaries d' (upper ht q K i n) (upper ht q K (i - 1) n)) : ℤ) -
      finrank K (cycles d' (upper ht q K (i + 1) n) ⧸
        boundaries d' (upper ht q K (i + 1) n) (upper ht q K i n)) =
      ∑ t ∈ Finset.range T,
        ((finrank K (cycles d (piece ht q K i (n + 4 * t)) ⧸
            boundaries d (piece ht q K i (n + 4 * t)) (piece ht q K (i - 1) (n + 4 * t))) : ℤ) -
          finrank K (cycles d (piece ht q K (i + 1) (n + 4 * t)) ⧸
            boundaries d (piece ht q K (i + 1) (n + 4 * t)) (piece ht q K i (n + 4 * t)))) := by
  have e1 : ∀ k, i - 1 = k → ∀ x ∈ upper ht q K k n, d' x ∈ upper ht q K i n := by
    rintro _ rfl x hx
    simpa using hp.map_upper _ _ x hx
  have e2 : ∀ t : ℕ, ∀ x ∈ piece ht q K (i - 1) (n + 4 * t),
      d x ∈ piece ht q K i (n + 4 * t) := fun t x hx => by
    simpa using hp.map_piece _ _ x hx
  rw [finrank_subquotient d' _ _ (fun x _ => hp.sq' x) (e1 _ rfl),
    finrank_subquotient d' _ _ (fun x _ => hp.sq' x) (hp.map_upper i n),
    finrank_upper_eq_sum hM T i n hT, finrank_upper_eq_sum hM T (i + 1) n hT,
    finrank_map_eq_sum hp hM T (i - 1) n hT (by simpa using hlo),
    finrank_map_eq_sum hp hM T (i + 1) n hT hhi]
  simp only [fun t : ℕ => finrank_subquotient d _ _ (fun x _ => hp.sq x) (e2 t),
    fun t : ℕ => finrank_subquotient d _ _ (fun x _ => hp.sq x) (hp.map_piece i (n + 4 * t))]
  push_cast
  simp only [Finset.sum_sub_distrib]
  ring

end FilteredRank
