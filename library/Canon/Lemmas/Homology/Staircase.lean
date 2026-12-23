/-
Staircase lemmas for a module with a bounded grading and anticommuting differentials that lower
and raise the degree.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Staircase lemmas

Let `M` be a module graded by the degrees `0, …, m`, the grading being given by its projections
`pr c`, and let `D₁`, `D₂` be endomorphisms of `M` with `D₁ D₁ = 0`, `D₂ D₂ = 0` and
`D₁ D₂ = -D₂ D₁`, where `D₁` lowers the degree by one and `D₂` raises it by one.  Suppose that
the homology of `D₁` with the differential induced by `D₂` vanishes below the top degree `m`:
an element `x` of degree `c < m` with `D₁ x = 0` and `D₂ x` in the range of `D₁` is of the form
`D₂ w + D₁ u` with `D₁ w = 0`.  Then the components of low degree of a cycle can be removed one
after the other, by the two inductions of this file.

* `LinearMap.IsBoundedGrading pr m`: the `pr c` are the projections of a grading by `0, …, m`.
* `LinearMap.IsBoundedGrading.exists_forall_pr_sub_eq_zero`: if `(D₁ + D₂) x` vanishes in the
  degrees `≤ k`, then `x` differs by an element `(D₁ + D₂) v` from an element that vanishes in
  the degrees `< k`.
* `LinearMap.IsBoundedGrading.exists_sub_mem_range`: with a third differential `D₀` of degree
  zero that anticommutes with `D₁` and `D₂`: an element `r` of degree `< m` with `D₁ r = 0` and
  `(D₂ + D₀) r` in the range of `D₁` is `(D₂ + D₀) g` up to the range of `D₁`, with `D₁ g = 0`.
* `Submodule.nonempty_quotient_equiv_of_map`: a linear map that maps cycles to cycles and
  boundaries to boundaries, reflects boundaries and reaches every cycle up to a boundary,
  identifies two subquotients.

Each statement carries submodules (`T`, `T'`, `S`, `S'`) that are stable under the projections:
the pieces of a further grading in which all the elements are found.
-/

namespace Submodule

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Let `φ : V → W` be a linear map that maps the submodule `Z₁` into `Z₂` and the elements of
`B₁` in `Z₁` into `B₂`.  If an element of `Z₁` whose image lies in `B₂` lies in `B₁`, and every
element of `Z₂` is the image of an element of `Z₁` up to an element of `B₂`, then the quotients
`Z₁ / (B₁ ∩ Z₁)` and `Z₂ / (B₂ ∩ Z₂)` are isomorphic. -/
theorem nonempty_quotient_equiv_of_map (Z₁ B₁ : Submodule R V) (Z₂ B₂ : Submodule R W)
    (φ : V →ₗ[R] W) (hZ : ∀ z ∈ Z₁, φ z ∈ Z₂) (hB : ∀ z ∈ Z₁, z ∈ B₁ → φ z ∈ B₂)
    (hinj : ∀ z ∈ Z₁, φ z ∈ B₂ → z ∈ B₁) (hsurj : ∀ y ∈ Z₂, ∃ z ∈ Z₁, y - φ z ∈ B₂) :
    Nonempty ((↥Z₁ ⧸ B₁.submoduleOf Z₁) ≃ₗ[R] (↥Z₂ ⧸ B₂.submoduleOf Z₂)) := by
  have hle : B₁.submoduleOf Z₁ ≤ (B₂.submoduleOf Z₂).comap (φ.restrict hZ) := fun z hz =>
    hB z z.2 hz
  refine ⟨LinearEquiv.ofBijective (mapQ _ _ (φ.restrict hZ) hle) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, mapQ_apply, Quotient.mk_eq_zero] at hx
    rw [mem_bot, Quotient.mk_eq_zero]
    exact hinj z z.2 hx
  · intro y
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ y
    obtain ⟨z, hz, hyz⟩ := hsurj y y.2
    refine ⟨Quotient.mk ⟨z, hz⟩, ?_⟩
    rw [mapQ_apply, eq_comm, ← sub_eq_zero, ← Quotient.mk_sub, Quotient.mk_eq_zero]
    exact hyz

end Submodule

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The endomorphisms `pr c` of the module `M` are the projections of a grading of `M` by the
degrees `0, …, m`: they are orthogonal idempotents and every element is the sum of its
components of the degrees `0, …, m`. -/
structure IsBoundedGrading (pr : ℕ → M →ₗ[R] M) (m : ℕ) : Prop where
  /-- The projections are orthogonal idempotents. -/
  pr_pr : ∀ c c' x, pr c (pr c' x) = if c = c' then pr c x else 0
  /-- Every element is the sum of its components. -/
  sum_pr : ∀ x, ∑ c ∈ Finset.range (m + 1), pr c x = x

namespace IsBoundedGrading

variable {pr : ℕ → M →ₗ[R] M} {m : ℕ}

/-- Projections onto two different degrees compose to zero. -/
theorem pr_of_ne (hpr : IsBoundedGrading pr m) {c c' : ℕ} (h : c ≠ c') (x : M) :
    pr c (pr c' x) = 0 := by
  rw [hpr.pr_pr, if_neg h]

/-- Each projection is idempotent. -/
theorem pr_self (hpr : IsBoundedGrading pr m) (c : ℕ) (x : M) : pr c (pr c x) = pr c x := by
  rw [hpr.pr_pr, if_pos rfl]

/-- An element whose components all vanish is zero. -/
theorem eq_zero_of_forall_pr (hpr : IsBoundedGrading pr m) {x : M} (h : ∀ c ≤ m, pr c x = 0) :
    x = 0 := by
  rw [← hpr.sum_pr x]
  exact Finset.sum_eq_zero fun c hc => h c (by rw [Finset.mem_range] at hc; omega)

/-- The image of an endomorphism that raises the degree has no component of degree zero. -/
theorem pr_zero_map (hpr : IsBoundedGrading pr m) {f : M →ₗ[R] M}
    (hf : ∀ c x, f (pr c x) = pr (c + 1) (f x)) (x : M) : pr 0 (f x) = 0 := by
  conv_lhs => rw [← hpr.sum_pr x]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hf, hpr.pr_of_ne (Nat.succ_ne_zero c).symm]

/-- An endomorphism that raises the degree maps an element without components of degree less
than `k` to an element without components of degree at most `k`. -/
theorem pr_map_eq_zero (hpr : IsBoundedGrading pr m) {f : M →ₗ[R] M}
    (hf : ∀ c x, f (pr c x) = pr (c + 1) (f x)) {k : ℕ} {x : M} (hx : ∀ c < k, pr c x = 0)
    {c : ℕ} (hc : c ≤ k) : pr c (f x) = 0 := by
  rcases c with _ | c
  · exact hpr.pr_zero_map hf x
  · rw [← hf, hx c (Nat.lt_of_succ_le hc), map_zero]

/-- The component of degree `k` of `D₂ w`, for an endomorphism `D₂` that raises the degree, is
`D₂ w'` for an element `w'` of degree `k - 1`, which `D₁` kills if it kills `w` and lowers the
degree, and which lies in every submodule stable under the projections that contains `w`. -/
theorem exists_pr_map_eq (hpr : IsBoundedGrading pr m) {D₁ D₂ : M →ₗ[R] M}
    (h₁ : ∀ c x, D₁ (pr (c + 1) x) = pr c (D₁ x)) (h₁₀ : ∀ x, D₁ (pr 0 x) = 0)
    (h₂ : ∀ c x, D₂ (pr c x) = pr (c + 1) (D₂ x)) {S : Submodule R M}
    (hS : ∀ c, ∀ x ∈ S, pr c x ∈ S) (k : ℕ) {w : M} (hw : w ∈ S) (hw₁ : D₁ w = 0) :
    ∃ w' ∈ S, D₁ w' = 0 ∧ pr k (D₂ w) = D₂ w' ∧ ∀ c, c + 1 ≠ k → pr c w' = 0 := by
  rcases k with _ | k
  · exact ⟨0, S.zero_mem, map_zero _, by rw [hpr.pr_zero_map h₂, map_zero], fun c _ => map_zero _⟩
  · refine ⟨pr k w, hS k w hw, ?_, (h₂ k w).symm, fun c hc => hpr.pr_of_ne (by omega) w⟩
    rcases k with _ | k
    · exact h₁₀ w
    · rw [h₁, hw₁, map_zero]

/-- **Removing the components of low degree of a cycle.**  Let `D₁` lower and `D₂` raise the
degree, with `D₁ D₁ = 0`, `D₂ D₂ = 0`, `D₁ D₂ = -D₂ D₁`, and let `T`, `T'` be submodules stable
under the projections such that `D₁` and `D₂` map `T'` into `T`.  Suppose that every `x` in `T`
of degree `c < m` with `D₁ x = 0` and `D₂ x` in the range of `D₁` is `D₂ w + D₁ u` with `w`, `u`
in `T'` and `D₁ w = 0`.  If `x` lies in `T` and `(D₁ + D₂) x` has no component of degree at
most `k`, where `k ≤ m`, then some `v` in `T'` makes `x - (D₁ + D₂) v` free of components of
degree less than `k`. -/
theorem exists_forall_pr_sub_eq_zero (hpr : IsBoundedGrading pr m) {D₁ D₂ : M →ₗ[R] M}
    (h₁ : ∀ c x, D₁ (pr (c + 1) x) = pr c (D₁ x)) (h₁₀ : ∀ x, D₁ (pr 0 x) = 0)
    (h₂ : ∀ c x, D₂ (pr c x) = pr (c + 1) (D₂ x))
    (h₁₁ : ∀ x, D₁ (D₁ x) = 0) (h₂₂ : ∀ x, D₂ (D₂ x) = 0) (h₁₂ : ∀ x, D₁ (D₂ x) = -D₂ (D₁ x))
    {T T' : Submodule R M} (hT : ∀ c, ∀ x ∈ T, pr c x ∈ T) (hT' : ∀ c, ∀ x ∈ T', pr c x ∈ T')
    (hD₁ : ∀ x ∈ T', D₁ x ∈ T) (hD₂ : ∀ x ∈ T', D₂ x ∈ T)
    (hex : ∀ c < m, ∀ x ∈ T, pr c x = x → D₁ x = 0 → D₂ x ∈ LinearMap.range D₁ →
      ∃ w ∈ T', ∃ u ∈ T', D₁ w = 0 ∧ x = D₂ w + D₁ u)
    {k : ℕ} (hk : k ≤ m) {x : M} (hx : x ∈ T) (hDx : ∀ c ≤ k, pr c (D₁ x + D₂ x) = 0) :
    ∃ v ∈ T', ∀ c < k, pr c (x - (D₁ v + D₂ v)) = 0 := by
  induction k with
  | zero => exact ⟨0, T'.zero_mem, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
  | succ k ih =>
    obtain ⟨v, hv, hvk⟩ := ih (Nat.le_of_succ_le hk) fun c hc => hDx c (Nat.le_succ_of_le hc)
    set x' := x - (D₁ v + D₂ v) with hx'
    have hx'T : x' ∈ T := T.sub_mem hx (T.add_mem (hD₁ v hv) (hD₂ v hv))
    -- `(D₁ + D₂) x' = (D₁ + D₂) x`
    have hDx' : D₁ x' + D₂ x' = D₁ x + D₂ x := by
      rw [hx']
      simp only [map_sub, map_add, h₁₁, h₂₂, h₁₂]
      abel
    have hy₁ : D₁ (pr k x') = 0 := by
      rcases k with _ | j
      · exact h₁₀ x'
      · have h := hDx j (Nat.le_succ_of_le (Nat.le_succ _))
        rw [← hDx', map_add, hpr.pr_map_eq_zero h₂ hvk (Nat.le_succ _), add_zero] at h
        rw [h₁, h]
    have hy₂ : D₂ (pr k x') ∈ LinearMap.range D₁ := by
      have h := hDx (k + 1) le_rfl
      rw [← hDx', map_add, ← h₁, ← h₂] at h
      exact ⟨-pr (k + 2) x', by rw [map_neg, neg_eq_iff_add_eq_zero]; exact h⟩
    obtain ⟨w, hw, u, hu, hw₁, hy⟩ := hex k (Nat.lt_of_succ_le hk) (pr k x') (hT k x' hx'T)
      (hpr.pr_self k x') hy₁ hy₂
    obtain ⟨w', hw', hw'₁, hw'₂, -⟩ := hpr.exists_pr_map_eq h₁ h₁₀ h₂ hT' k hw hw₁
    have hy' : pr k x' = D₂ w' + D₁ (pr (k + 1) u) := by
      rw [← hw'₂, h₁, ← map_add, ← hy, hpr.pr_self]
    have hu' : ∀ c < k + 1, pr c (pr (k + 1) u) = 0 := fun c hc => hpr.pr_of_ne hc.ne u
    refine ⟨v + w' + pr (k + 1) u, T'.add_mem (T'.add_mem hv hw') (hT' _ u hu), fun c hc => ?_⟩
    have hsplit : x - (D₁ (v + w' + pr (k + 1) u) + D₂ (v + w' + pr (k + 1) u)) =
        x' - pr k x' - D₂ (pr (k + 1) u) := by
      rw [hy', hx']
      simp only [map_add, hw'₁]
      abel
    rw [hsplit, map_sub, map_sub, hpr.pr_map_eq_zero h₂ hu' hc.le, sub_zero]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · rw [hvk c hc, hpr.pr_of_ne hc.ne, sub_zero]
    · rw [hpr.pr_self, sub_self]

/-- **Removing the components of an element that is a cycle up to the range of `D₁`.**  Let
`D₁` lower the degree, `D₂` raise it and `D₀` preserve it, the three anticommuting in pairs,
with `D₁ D₁ = 0`, `D₂ D₂ = 0`, `D₀ D₀ = 0`, and let `S`, `S'` be submodules stable under the
projections such that `D₀` maps `S` into `S'`.  Suppose that every `x` in `S'` of degree
`c < m` with `D₁ x = 0` and `D₂ x` in the range of `D₁` is `D₂ w + D₁ u` with `w` in `S` and
`D₁ w = 0`.  If `r` lies in `S'`, has no component of degree at least `k`, where `k ≤ m`, and
`D₁ r = 0` while `(D₂ + D₀) r` lies in the range of `D₁`, then `r - (D₂ + D₀) g` lies in the
range of `D₁` for some `g` in `S` with `D₁ g = 0` all of whose components have degree at most
`k - 2`. -/
theorem exists_sub_mem_range (hpr : IsBoundedGrading pr m) {D₁ D₂ D₀ : M →ₗ[R] M}
    (h₁ : ∀ c x, D₁ (pr (c + 1) x) = pr c (D₁ x)) (h₁₀ : ∀ x, D₁ (pr 0 x) = 0)
    (h₂ : ∀ c x, D₂ (pr c x) = pr (c + 1) (D₂ x)) (h₀ : ∀ c x, D₀ (pr c x) = pr c (D₀ x))
    (h₁₁ : ∀ x, D₁ (D₁ x) = 0) (h₂₂ : ∀ x, D₂ (D₂ x) = 0) (h₀₀ : ∀ x, D₀ (D₀ x) = 0)
    (h₁₂ : ∀ x, D₁ (D₂ x) = -D₂ (D₁ x)) (h₁₀' : ∀ x, D₁ (D₀ x) = -D₀ (D₁ x))
    (h₂₀ : ∀ x, D₂ (D₀ x) = -D₀ (D₂ x))
    {S S' : Submodule R M} (hS : ∀ c, ∀ x ∈ S, pr c x ∈ S) (hS' : ∀ c, ∀ x ∈ S', pr c x ∈ S')
    (hD₀ : ∀ x ∈ S, D₀ x ∈ S')
    (hex : ∀ c < m, ∀ x ∈ S', pr c x = x → D₁ x = 0 → D₂ x ∈ LinearMap.range D₁ →
      ∃ w ∈ S, ∃ u, D₁ w = 0 ∧ x = D₂ w + D₁ u)
    {k : ℕ} (hk : k ≤ m) {r : M} (hr : r ∈ S') (hr₁ : D₁ r = 0)
    (hr₂ : D₂ r + D₀ r ∈ LinearMap.range D₁) (hrk : ∀ c, k ≤ c → pr c r = 0) :
    ∃ g ∈ S, D₁ g = 0 ∧ (∀ c, k ≤ c + 1 → pr c g = 0) ∧
      r - (D₂ g + D₀ g) ∈ LinearMap.range D₁ := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := hpr.eq_zero_of_forall_pr fun c _ => hrk c (Nat.zero_le c)
    exact ⟨0, S.zero_mem, map_zero _, fun c _ => map_zero _, by
      rw [hr0, map_zero, map_zero, add_zero, sub_zero]; exact zero_mem _⟩
  | succ k ih =>
    have hy₁ : D₁ (pr k r) = 0 := by
      rcases k with _ | j
      · exact h₁₀ r
      · rw [h₁, hr₁, map_zero]
    have hy₂ : D₂ (pr k r) ∈ LinearMap.range D₁ := by
      obtain ⟨v, hv⟩ := hr₂
      refine ⟨pr (k + 2) v, ?_⟩
      rw [h₁, hv, map_add, ← h₂, ← h₀, hrk (k + 1) le_rfl, map_zero, add_zero]
    obtain ⟨w, hw, u, hw₁, hy⟩ := hex k (Nat.lt_of_succ_le hk) (pr k r) (hS' k r hr)
        (hpr.pr_self k r) hy₁ hy₂
    obtain ⟨w', hw', hw'₁, hw'₂, hw'k⟩ := hpr.exists_pr_map_eq h₁ h₁₀ h₂ hS k hw hw₁
    have hy' : pr k r = D₂ w' + D₁ (pr (k + 1) u) := by
      rw [← hw'₂, h₁, ← map_add, ← hy, hpr.pr_self]
    set r' := r - (D₂ w' + D₀ w') - D₁ (pr (k + 1) u) with hr'
    have hr'eq : r' = r - pr k r - D₀ w' := by rw [hr', hy']; abel
    have hr'S : r' ∈ S' := by
      rw [hr'eq]
      exact S'.sub_mem (S'.sub_mem hr (hS' k r hr)) (hD₀ w' hw')
    have hr'₁ : D₁ r' = 0 := by
      rw [hr']
      simp only [map_sub, map_add, h₁₁, h₁₂, h₁₀', hr₁, hw'₁, map_zero]
      abel
    have hr'₂ : D₂ r' + D₀ r' ∈ LinearMap.range D₁ := by
      obtain ⟨v, hv⟩ := hr₂
      refine ⟨v + (D₂ (pr (k + 1) u) + D₀ (pr (k + 1) u)), ?_⟩
      rw [hr']
      simp only [map_sub, map_add, h₂₂, h₀₀, h₁₂, h₁₀', h₂₀, hv]
      abel
    have hr'k : ∀ c, k ≤ c → pr c r' = 0 := by
      intro c hc
      rw [hr'eq, map_sub, map_sub, ← h₀, hw'k c ((Nat.lt_succ_of_le hc).ne'), map_zero, sub_zero]
      rcases Nat.eq_or_lt_of_le hc with rfl | hc
      · rw [hpr.pr_self, sub_self]
      · rw [hrk c (Nat.succ_le_of_lt hc), hpr.pr_of_ne hc.ne', sub_zero]
    obtain ⟨g, hg, hg₁, hgk, hgr⟩ := ih (Nat.le_of_succ_le hk) hr'S hr'₁ hr'₂ hr'k
    refine ⟨g + w', S.add_mem hg hw', by rw [map_add, hg₁, hw'₁, add_zero], fun c hc => ?_, ?_⟩
    · rw [map_add, hgk c (Nat.le_of_succ_le hc), hw'k c ((Nat.lt_of_succ_le hc).ne'), add_zero]
    · have : r - (D₂ (g + w') + D₀ (g + w')) =
          r' - (D₂ g + D₀ g) + D₁ (pr (k + 1) u) := by
        rw [hr']
        simp only [map_add]
        abel
      rw [this]
      exact Submodule.add_mem _ hgr ⟨_, rfl⟩

end IsBoundedGrading

end LinearMap
