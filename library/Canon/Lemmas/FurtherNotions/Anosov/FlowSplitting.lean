/-
Singular value gaps along a flow and contracted splittings of a flat bundle.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.WordLength
import Canon.Lemmas.FurtherNotions.Anosov.FlatBundle
import Canon.Lemmas.FurtherNotions.Anosov.LineSplitting
import Canon.Lemmas.FurtherNotions.Anosov.SplittingGap

/-!
# Gaps along a flow and contracted splittings

Let a group act on a space with a cocompact flow.  The singular values of a homomorphism to
`PGL_m(ℝ)` separate exponentially along the flow exactly when the flat bundle splits into continuous
parallel lines and the flow contracts the quotients of the lengths in an earlier and a later line
exponentially.

## Main results

* `FurtherNotions.Anosov.CocompactFlow.exists_splitting`: from gaps to a contracted splitting.
* `FurtherNotions.Anosov.CocompactFlow.exists_ratio_le`: the converse.
-/

open Matrix FockGoncharov GarsideBaxter.Anosov
open scoped MatrixGroups

namespace FurtherNotions.Anosov

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} {ρ : Γ →* RealPGL m}

open scoped Matrix.Norms.L2Operator in
/-- The quotient of two singular values does not depend on the lift. -/
theorem ratio_le_of_mk_eq {A B : GL (Fin m) ℝ} (h : (A : RealPGL m) = (B : RealPGL m)) {p : ℕ}
    (hp : p < m) : ratio A p ≤ ratio B p := by
  obtain ⟨s, hs, hA⟩ := exists_smul_eq_of_mk_eq h
  have key : ∀ (r : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) k,
      singularValue (r • M) k ≤ |r| * singularValue M k := fun r M k => by
    have h1 := singularValue_mul_le' M (r • 1) k
    rw [Matrix.smul_mul, one_mul] at h1
    have : Nonempty (Fin m) := ⟨⟨p, hp⟩⟩
    rwa [norm_smul, norm_one, mul_one] at h1
  have h1 : singularValue B.val p ≤ |s|⁻¹ * singularValue A.val p := by
    have := key s⁻¹ A.val p
    rwa [hA, smul_smul, inv_mul_cancel₀ hs, one_smul, ← hA, abs_inv] at this
  rw [ratio, ratio, div_le_div_iff₀ (singularValue_pos A hp) (singularValue_pos B hp)]
  have h2 : singularValue A.val (p + 1) ≤ |s| * singularValue B.val (p + 1) := by
    rw [hA]
    exact key s B.val _
  have h3 : 0 ≤ singularValue B.val (p + 1) := (toEuclideanLin B.val).singularValues_nonneg _
  calc singularValue A.val (p + 1) * singularValue B.val p
      ≤ |s| * singularValue B.val (p + 1) * (|s|⁻¹ * singularValue A.val p) :=
        mul_le_mul h2 h1 (singularValue_pos B hp).le (by positivity)
    _ = singularValue B.val (p + 1) * singularValue A.val p := by
        field_simp

namespace CocompactFlow

variable (F : CocompactFlow Γ X)

theorem toCodedFlow_rev {D : GappedFlow (liftGroup ρ) X m} (hD : D.toCodedFlow = F.bundle ρ) :
    D.rev.toCodedFlow = F.rev.bundle ρ := by
  show CodedFlow.mk D.toCodedFlow.toCocompactFlow.rev D.toCodedFlow.mat = _
  rw [hD]
  rfl

open scoped Matrix.Norms.L2Operator in
/-- The projections to the first left singular vectors of the lifts of the elements that follow a
flow line within a compact set converge exponentially fast to the limits. -/
theorem exists_norm_limProj_sub_le {D : GappedFlow (liftGroup ρ) X m}
    (hD : D.toCodedFlow = F.bundle ρ) {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∀ x ∈ K, ∀ t, 0 ≤ t → ∀ γ, (F.hol γ).symm (F.flow t x) ∈ L →
      ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ γ →
        ‖D.limProj p x - topProj A p‖ ≤ C * Real.exp (-D.rate * t) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_norm_limProj_sub_le_of_isCompact hK hL
  refine ⟨C + (C + C), by positivity, fun p x hx t ht γ hγ A hA => ?_⟩
  obtain ⟨B, hB⟩ := exists_mem_liftGroup ρ γ
  obtain ⟨h1, h2⟩ := hC p x hx t ht ⟨(γ, B), hB⟩ (by rw [hD]; exact hγ)
  have hBmat : D.mat ⟨(γ, B), hB⟩ = B := by rw [hD]; rfl
  rw [hBmat] at h1 h2
  have hE := Real.exp_pos (-D.rate * t)
  have h3 : ‖topProj A p - topProj B p‖ ≤ (C + C) * Real.exp (-D.rate * t) := by
    rcases p with _ | p
    · rw [topProj_zero, topProj_zero, sub_self, norm_zero]
      positivity
    by_cases hp : p + 1 < m
    swap
    · rw [topProj_of_le _ (by omega), topProj_of_le _ (by omega), sub_self, norm_zero]
      positivity
    obtain ⟨s, hs, hAB⟩ := exists_smul_eq_of_mk_eq (hA.trans hB.1.symm)
    have h4 := norm_topProj_sub_topProj_le B (B⁻¹ * A) (p := p) (by omega)
    have : Nonempty (Fin m) := ⟨⟨p, by omega⟩⟩
    have e1 : (B⁻¹ * A).val = s • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [Units.val_mul, hAB, Matrix.mul_smul, Units.inv_mul]
    have e2 : (B⁻¹ * A)⁻¹.val = s⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [← Units.mul_right_inj (B⁻¹ * A), Units.mul_inv, e1, Matrix.smul_mul, one_mul, smul_smul,
        mul_inv_cancel₀ hs, one_smul]
    rw [e1, e2, norm_smul, norm_smul, norm_one, mul_one, mul_one, ← norm_mul, mul_inv_cancel₀ hs,
      norm_one, one_mul, mul_inv_cancel_left] at h4
    refine h4.trans ?_
    rw [add_mul]
    exact add_le_add (h2 p hp) ((ratio_le_of_mk_eq (hA.trans hB.1.symm) (by omega)).trans (h2 p hp))
  calc _ = ‖(D.limProj p x - topProj B p) - (topProj A p - topProj B p)‖ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ C * Real.exp (-D.rate * t) + (C + C) * Real.exp (-D.rate * t) :=
        (norm_sub_le _ _).trans (add_le_add h1 h3)
    _ = _ := by ring

/-- The lines of the splitting are carried to each other by every lift of `ρ`. -/
theorem line_hol_of_mk_eq {D : GappedFlow (liftGroup ρ) X m} (hD : D.toCodedFlow = F.bundle ρ)
    (i : Fin m) {γ : Γ} {A : GL (Fin m) ℝ} (hA : (A : RealPGL m) = ρ γ) (x : X) :
    D.line i (F.hol γ x) = A.val * D.line i x * A⁻¹.val := by
  obtain ⟨B, hB⟩ := exists_mem_liftGroup ρ γ
  obtain ⟨s, -, hs⟩ := exists_smul_eq_of_mk_eq (hA.trans hB.1.symm)
  have h1 : D.line i (F.hol γ x) = B.val * D.line i x * B⁻¹.val := by
    have h1 := D.line_hol i ⟨(γ, B), hB⟩ x
    rw [hD] at h1
    exact h1
  rw [h1, Units.eq_mul_inv_iff_mul_eq, hs, Matrix.mul_smul, Matrix.smul_mul,
    Units.inv_mul_cancel_right]

/-- **From gaps to a splitting.**  When the singular values of a homomorphism to `PGL_m(ℝ)` separate
exponentially along the flow, the flat bundle splits into lines that the flow preserves, and the
flow contracts the quotients of the lengths in an earlier and a later line exponentially. -/
theorem exists_splitting [RegularSpace X] [LocallyCompactSpace X] {c C : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ γ, F.flow t x ∈ F.tile γ → ∀ A : GL (Fin m) ℝ,
      (A : RealPGL m) = ρ γ → ∀ p, p + 1 < m → ratio A p ≤ C * Real.exp (-c * t)) :
    ∃ (P : Fin m → X → Matrix (Fin m) (Fin m) ℝ) (Q : X → Matrix (Fin m) (Fin m) ℝ) (C' : ℝ),
      (∀ i, Continuous (P i)) ∧ (∀ x i j, P i x * P j x = if i = j then P i x else 0) ∧
      (∀ x, ∑ i, P i x = 1) ∧ (∀ i x, (P i x).trace = 1) ∧
      (∀ i t x, P i (F.flow t x) = P i x) ∧
      (∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ x,
        P i (F.hol γ x) = A.val * P i x * A⁻¹.val) ∧
      Continuous Q ∧ (∀ x, (Q x).PosDef) ∧
      (∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ x,
        A.valᵀ * Q (F.hol γ x) * A.val = Q x) ∧
      ∀ x t, 0 ≤ t → ∀ i j, i < j → ∀ v w : Fin m → ℝ, P i x *ᵥ v = v → P j x *ᵥ w = w →
        (v ⬝ᵥ Q (F.flow t x) *ᵥ v) * (w ⬝ᵥ Q x *ᵥ w) ≤
          C' * Real.exp (-c * t) * ((v ⬝ᵥ Q x *ᵥ v) * (w ⬝ᵥ Q (F.flow t x) *ᵥ w)) := by
  obtain ⟨D, hD, hr⟩ := F.exists_gappedFlow ρ hc h
  obtain ⟨Q, hQc, hQp, hQ⟩ := D.exists_form
  obtain ⟨C', hC'⟩ := D.exists_contraction hQc hQp hQ
  rw [hr] at hC'
  have hflow : D.flow = F.flow := by rw [hD]; rfl
  rw [hflow] at hC'
  rw [hD] at hQ
  exact ⟨D.line, Q, C', D.continuous_line, fun x i j => D.line_mul_line i j x, D.sum_line,
    D.trace_line, fun i t x => by rw [← hflow, D.line_flow],
    fun i γ A hA x => F.line_hol_of_mk_eq hD i hA x, hQc, hQp,
    fun γ A hA hA' x => hQ ⟨(γ, A), hA, hA'⟩ x, hC'⟩

/-- The word length is at most linear in the time between two translates of the core. -/
theorem exists_wordLength_le {S : Set Γ} (hgen : Subgroup.closure S = ⊤) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ F.core, ∀ t γ, 0 ≤ t → F.flow t x ∈ F.tile γ →
      (wordLength S γ : ℝ) ≤ a * (t + 1) := by
  set Δ := (F.finite_setOf_flow_mem 1).toFinset
  have hmem : ∀ x ∈ F.core, ∀ t, 0 ≤ t → t ≤ 1 → ∀ γ, F.flow t x ∈ F.tile γ → γ ∈ Δ :=
    fun x hx t ht ht' γ hγ => (Set.Finite.mem_toFinset _).2 ⟨x, hx, t, ⟨ht, ht'⟩, hγ⟩
  have hlist : ∀ n : ℕ, ∀ x ∈ F.core, ∀ t : ℝ, 0 ≤ t → t ≤ n + 1 → ∀ γ, F.flow t x ∈ F.tile γ →
      ∃ l : List Γ, (∀ y ∈ l, y ∈ Δ) ∧ l.prod = γ ∧ l.length ≤ n + 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx t ht ht' γ hγ
      exact ⟨[γ], by simpa using hmem x hx t ht (by simpa using ht') γ hγ, by simp, by simp⟩
    | succ n ih =>
      intro x hx t ht ht' γ hγ
      by_cases h1 : t ≤ 1
      · exact ⟨[γ], by simpa using hmem x hx t ht h1 γ hγ, by simp, by simp⟩
      obtain ⟨δ, hδ⟩ := F.exists_mem_tile (F.flow 1 x)
      obtain ⟨l, hl, hp, hlen⟩ := ih _ hδ (t - 1) (by linarith)
        (by push_cast at ht'; linarith) (δ⁻¹ * γ) (by
          rwa [← F.symm_flow, F.symm_mem_tile, ← F.flow.map_add, sub_add_cancel])
      refine ⟨δ :: l, ?_, by rw [List.prod_cons, hp, mul_inv_cancel_left], by simpa using hlen⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [hmem x hx 1 zero_le_one le_rfl _ hδ, hl y hy]
  obtain ⟨L, hL⟩ := exists_wordLength_prod_le hgen Δ
  refine ⟨L, L.cast_nonneg, fun x hx t γ ht hγ => ?_⟩
  obtain ⟨l, hl, rfl, hlen⟩ := hlist ⌊t⌋₊ x hx t ht (Nat.lt_floor_add_one t).le γ hγ
  have h1 : (wordLength S l.prod : ℝ) ≤ L * l.length := by exact_mod_cast hL l hl
  have h2 : (l.length : ℝ) ≤ ⌊t⌋₊ + 1 := by exact_mod_cast hlen
  have h3 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have h4 : (0 : ℝ) ≤ L := L.cast_nonneg
  nlinarith

/-- **From a splitting to gaps.**  If the flat bundle splits into lines that the flow preserves, and
for some metric the flow contracts the quotients of the lengths in each line and in the next one
exponentially, then the singular values separate exponentially along the flow. -/
theorem exists_ratio_le {P : Fin m → X → Matrix (Fin m) (Fin m) ℝ}
    (hPc : ∀ i, Continuous (P i)) (hP : ∀ x i j, P i x * P j x = if i = j then P i x else 0)
    (hsum : ∀ x, ∑ i, P i x = 1) (htr : ∀ i x, (P i x).trace = 1)
    (hflow : ∀ i t x, P i (F.flow t x) = P i x)
    (hhol : ∀ i γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ x,
      P i (F.hol γ x) = A.val * P i x * A⁻¹.val)
    {N : X → (Fin m → ℝ) → ℝ} (hNc : Continuous fun q : X × (Fin m → ℝ) => N q.1 q.2)
    (hN0 : ∀ x v, v ≠ 0 → 0 < N x v) (hNs : ∀ x (r : ℝ) v, N x (r • v) = |r| * N x v)
    (hN : ∀ γ (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → |A.val.det| = 1 → ∀ x v,
      N (F.hol γ x) (A.val *ᵥ v) = N x v) {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ x t, 0 ≤ t → ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w : Fin m → ℝ, P i x *ᵥ v = v →
      P j x *ᵥ w = w → N (F.flow t x) v * N x w ≤
        C * Real.exp (-c * t) * (N x v * N (F.flow t x) w)) :
    ∃ C', ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ γ, F.flow t x ∈ F.tile γ → ∀ A : GL (Fin m) ℝ,
      (A : RealPGL m) = ρ γ → ∀ p, p + 1 < m → ratio A p ≤ C' * Real.exp (-c * t) := by
  obtain ⟨C', hC'⟩ := (F.bundle ρ).exists_ratio_le_of_split hPc hP hsum htr hflow
    (fun i γ x => hhol i γ.1.1 γ.1.2 γ.2.1 x) hNc hN0 hNs
    (fun γ x v => hN γ.1.1 γ.1.2 γ.2.1 γ.2.2 x v) hc h
  refine ⟨C', fun x hx t ht γ hγ A hA p hp => ?_⟩
  obtain ⟨B, hB⟩ := exists_mem_liftGroup ρ γ
  exact (ratio_le_of_mk_eq (hA.trans hB.1.symm) (by omega)).trans
    (hC' x hx t ht ⟨(γ, B), hB⟩ hγ p hp)

end CocompactFlow

end FurtherNotions.Anosov
