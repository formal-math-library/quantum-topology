/-
A graded complex with non-negative powers of `U` that is acyclic modulo `U` is acyclic at `U = 1`.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Gauge
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra

/-!
# Acyclicity modulo `U` at a second base point

Let a complex on finitely many generators lower a grading by one, and let moving the base point
add `s x - s y` to the multiplicity of each count from `x` to `y`, no count becoming negative.
Then the degree `M - 2 s` filters the complex at `U = 1` and the leading part is the complex
modulo `U` at the new base point.  If that is exact, so is the complex at `U = 1`.

This is the form of Nakayama's lemma in `U` that the graded setting allows: no power series are
needed, the filtration is finite.

## Main results

* `FloerTheory.TorsionNonvanishing.isExact_of_leading`: a finite filtered differential with exact
  leading part is exact.
* `FloerTheory.TorsionNonvanishing.isExact_foldedMatrix`: exact modulo `U` at the second base
  point implies exact at `U = 1`.
-/

open FloerTheory.InfinityTriangle FloerAnalysis.GradedTower Matrix

namespace FloerTheory.TorsionNonvanishing

/-- **Exact leading part.**  A square-zero matrix that lowers `M` by at most one, whose part
of degree exactly minus one is `D₀`, is exact when `D₀` is. -/
theorem isExact_of_leading {R G : Type*} [CommRing R] [Fintype G] {D D₀ : Matrix G G R}
    {M : G → ℤ} (hle : ∀ x y, D y x ≠ 0 → M x - 1 ≤ M y)
    (heq : ∀ x y, M y = M x - 1 → D y x = D₀ y x)
    (h₀ : ∀ x y, D₀ y x ≠ 0 → M y = M x - 1) (hD : D * D = 0)
    (hex : IsExact D₀) : IsExact D := by
  classical
  intro v hv
  obtain ⟨a, ha⟩ := (Set.finite_range M).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range M).bddAbove
  suffices key : ∀ (d : ℕ) (k : ℤ), b < k + d → ∀ v : G → R, (∀ x, M x < k → v x = 0) →
      D *ᵥ v = 0 → ∃ w, D *ᵥ w = v by
    refine key (b + 1 - a).toNat a (by omega) v (fun x hx => ?_) hv
    have := ha ⟨x, rfl⟩
    omega
  intro d
  induction d with
  | zero =>
    intro k hk v hlow _
    have h : v = 0 := funext fun x => hlow x <| by
      have := hb ⟨x, rfl⟩
      omega
    exact ⟨0, by rw [mulVec_zero, h]⟩
  | succ d ih =>
    intro k hk v hlow hv
    -- the part of degree `k` is a cycle of the leading part
    let top : G → R := fun x => if M x = k then v x else 0
    have htop : D₀ *ᵥ top = 0 := funext fun y => by
      by_cases hy : M y = k - 1
      · refine Eq.trans ?_ (congrFun hv y)
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases lt_trichotomy (M x) k with hx | hx | hx
        · simp [top, hx.ne, hlow x hx]
        · simp [top, hx, heq x y (by omega)]
        · have h : D y x = 0 := by_contra fun h => by have := hle x y h; omega
          simp [top, hx.ne', h]
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : M x = k
        · have h : D₀ y x = 0 := by_contra fun h => by have := h₀ x y h; omega
          simp [h]
        · simp [top, hx]
    obtain ⟨u, hu⟩ := hex top htop
    -- it suffices to use the part of the preimage in degree `k + 1`
    let u' : G → R := fun x => if M x = k + 1 then u x else 0
    have hu' : ∀ y, M y ≤ k → (D *ᵥ u') y = top y := fun y hy => by
      by_cases hyk : M y = k
      · refine Eq.trans ?_ (congrFun hu y)
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : M x = k + 1
        · simp [u', hx, heq x y (by omega)]
        · have h : D₀ y x = 0 := by_contra fun h => by have := h₀ x y h; omega
          simp [u', hx, h]
      · rw [show top y = 0 from if_neg hyk]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : M x = k + 1
        · have h : D y x = 0 := by_contra fun h => by have := hle x y h; omega
          simp [h]
        · simp [u', hx]
    obtain ⟨w, hw⟩ := ih (k + 1) (by omega) (v - D *ᵥ u') (fun x hx => by
      rw [Pi.sub_apply, hu' x (by omega)]
      by_cases hxk : M x = k
      · simp [top, hxk]
      · simp [top, hxk, hlow x (by omega)])
      (by rw [mulVec_sub, mulVec_mulVec, hD, zero_mulVec, hv, sub_zero])
    exact ⟨w + u', by rw [mulVec_add, hw, sub_add_cancel]⟩

variable {K G I J : Type*} [Field K]

/-- **Nakayama in `U`.**  Let a count graded at the first base point have no negative
multiplicity at a second one, where it is larger by `s x - s y`.  If it is exact modulo `U` at
the second base point then it is exact at `U = 1`. -/
theorem isExact_foldedMatrix [Fintype G] {c : G → G → ℤ → K} {M : G → ℤ}
    (H : IsGradedBy c M) (s : G → ℤ) (hT : ∀ x y n, c x y n ≠ 0 → 0 ≤ n + s x - s y)
    (hsq : foldedMatrix c * foldedMatrix c = 0)
    (hhat : IsExact (Matrix.of fun y x => c x y (s y - s x))) : IsExact (foldedMatrix c) := by
  refine isExact_of_leading (M := fun x => M x - 2 * s x) (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => ?_) hsq hhat
  · obtain ⟨n, hn⟩ : ∃ n, c x y n ≠ 0 := by
      by_contra h'
      push Not at h'
      exact h (by simp [foldedMatrix, h'])
    have := H.degree_eq x y n hn
    have := hT x y n hn
    omega
  · exact finsum_eq_single _ _ fun n hn => by_contra fun h' => hn <| by
      have := H.degree_eq x y n h'
      omega
  · have := H.degree_eq x y _ h
    omega

end FloerTheory.TorsionNonvanishing
