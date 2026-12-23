/-
Bundles of positive slopes act nilpotently.
-/
import Canon.Lemmas.FurtherNotions.Semistable.Vanishing

/-!
# Bundles of positive slopes act nilpotently

A vector bundle on a curve has a quotient of least slope, whose subbundles have no larger slope. So
a bundle of endomorphisms whose quotients have positive slopes acts nilpotently.

## Main results

* `FurtherNotions.Semistable.exists_minimal_quotient`
* `FurtherNotions.Semistable.exists_iterate_eq_bot`
-/

open AlgebraicSet CurveField Module

universe u

namespace FurtherNotions.Semistable

section Minimal

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
  {L : Place k K → Submodule k V}

/-- **The quotient of least slope.** -/
theorem exists_minimal_quotient (hL : IsLatticeFamily L) [Nontrivial V] :
    ∃ (W : Submodule K V) (μ : ℚ), W ≠ ⊤ ∧
      (∀ W' : Submodule K V, μ * finrank K (V ⧸ W') ≤ bundleDegree (CurveField.quotient L W')) ∧
      ∀ X : Submodule K (V ⧸ W),
        (bundleDegree (restrict (CurveField.quotient L W) X) : ℚ) ≤ μ * finrank K X := by
  let d (W : Submodule K V) : ℤ := bundleDegree (CurveField.quotient L W)
  let r (W : Submodule K V) : ℕ := finrank K (V ⧸ W)
  let n := finrank K V
  have hr (W : Submodule K V) (hW : W ≠ ⊤) : 0 < r W :=
    have := Submodule.Quotient.nontrivial_iff.2 hW
    finrank_pos
  have hrn (W : Submodule K V) : r W ≤ n := W.finrank_quotient_le
  have hdiv (W : Submodule K V) (hW : W ≠ ⊤) : ((n.factorial / r W : ℕ) : ℚ) = n.factorial / r W :=
    Nat.cast_div (Nat.dvd_factorial (hr W hW) (hrn W)) (Nat.cast_ne_zero.2 (hr W hW).ne')
  obtain ⟨C, hC⟩ := exists_forall_bundleDegree_restrict_le hL
  have hd (W : Submodule K V) : -(|bundleDegree L - C|) ≤ d W := by
    have h1 := bundleDegree_restrict_add_quotient hL W
    have h2 := hC W
    have h3 := neg_abs_le (bundleDegree L - C)
    simp only [d]
    omega
  obtain ⟨_, ⟨W, hW, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z ↦ ∃ W : Submodule K V, W ≠ ⊤ ∧ d W * (n.factorial / r W : ℕ) = z)
    ⟨-(|bundleDegree L - C|) * n.factorial, by
      rintro _ ⟨W, hW, rfl⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd W) (Nat.cast_nonneg _))
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (mod_cast Nat.div_le_self _ _) (abs_nonneg _)⟩
    ⟨_, ⊥, bot_ne_top, rfl⟩
  have hn : (0 : ℚ) < n.factorial := Nat.cast_pos.2 n.factorial_pos
  have h1 (W' : Submodule K V) : (d W / r W : ℚ) * r W' ≤ d W' := by
    rcases eq_or_ne W' ⊤ with rfl | hW'
    · have h2 : r ⊤ = 0 := by
        have : Subsingleton (V ⧸ (⊤ : Submodule K V)) := Submodule.Quotient.subsingleton_iff.2 rfl
        exact finrank_zero_of_subsingleton
      have h3 : d ⊤ = 0 := by
        have h := bundleDegree_restrict_add_quotient hL ⊤
        rw [bundleDegree_restrict_top hL] at h
        simp only [d]
        omega
      simp [h2, h3]
    have h2 : (d W : ℚ) * (n.factorial / r W) ≤ d W' * (n.factorial / r W') := by
      rw [← hdiv W hW, ← hdiv W' hW']
      simpa only [Int.cast_mul, Int.cast_natCast] using
        (Int.cast_le (R := ℚ)).2 (hmin _ ⟨W', hW', rfl⟩)
    rw [← le_div_iff₀ (Nat.cast_pos.2 (hr W' hW'))]
    refine le_of_mul_le_mul_right ?_ hn
    linarith [mul_div_assoc (d W : ℚ) n.factorial (r W), mul_div_assoc (d W' : ℚ) n.factorial (r W'),
      div_mul_eq_mul_div (d W : ℚ) (r W) n.factorial,
      div_mul_eq_mul_div (d W' : ℚ) (r W') n.factorial]
  have h9 : (d W / r W : ℚ) * r W = d W := div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hr W hW).ne')
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, (d W / r W : ℚ) = μ := ⟨_, rfl⟩
  rw [hμ] at h9
  simp only [hμ] at h1
  refine ⟨W, μ, hW, h1, fun X ↦ ?_⟩
  have h2 := h1 (X.comap W.mkQ)
  have h3 := bundleDegree_restrict_quotient hL (W := W) X
  have h4 := finrank_comap_mkQ W X
  have h5 := bundleDegree_restrict_add_quotient hL (X.comap W.mkQ)
  have h6 := bundleDegree_restrict_add_quotient hL W
  have h7 := (X.comap W.mkQ).finrank_quotient_add_finrank
  have h8 := W.finrank_quotient_add_finrank
  have h10 : r W = r (X.comap W.mkQ) + finrank K X := by
    simp only [r]
    omega
  rw [h10, Nat.cast_add, mul_add] at h9
  qify at h3 h5 h6
  linarith

end Minimal

section Action

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  [CharZero k] {N V : Type u} [AddCommGroup N] [Module k N] [Module K N] [IsScalarTower k K N]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K N]
  [FiniteDimensional K V] {M : Place k K → Submodule k N} {L : Place k K → Submodule k V}

/-- A bundle of endomorphisms with quotients of positive slopes does not map a stable subbundle onto
itself. -/
theorem exists_lt_of_slopes (hM : IsLatticeFamily M) (hL : IsLatticeFamily L)
    {β : N →ₗ[K] V →ₗ[K] V} (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L x, β a v ∈ L x) {α : ℚ} (hα : 0 < α)
    (hN : ∀ W : Submodule K N, α * finrank K (N ⧸ W) ≤ bundleDegree (CurveField.quotient M W))
    {S : Submodule K V} (hS : S ≠ ⊥) (hstab : ∀ a, ∀ v ∈ S, β a v ∈ S) :
    Submodule.map₂ β ⊤ S < S := by
  have := Submodule.nontrivial_iff_ne_bot.2 hS
  obtain ⟨W, μ, hW, h1, h2⟩ := exists_minimal_quotient (hL.restrict S)
  let γ : N →ₗ[K] S →ₗ[K] S ⧸ W := LinearMap.mk₂ K (fun a v ↦ W.mkQ ⟨β a v, hstab a v v.2⟩)
    (fun a b v ↦ (congrArg W.mkQ (Subtype.ext (by simp))).trans (map_add W.mkQ _ _))
    (fun c a v ↦ (congrArg W.mkQ (Subtype.ext (by simp))).trans (map_smul W.mkQ c _))
    (fun a v w ↦ (congrArg W.mkQ (Subtype.ext (by simp))).trans (map_add W.mkQ _ _))
    fun c a v ↦ (congrArg W.mkQ (Subtype.ext (by simp))).trans (map_smul W.mkQ c _)
  have hγ : γ = 0 := eq_zero_of_slopes hM (hL.restrict S) ((hL.restrict S).quotient W)
    (fun x a ha v hv ↦ ⟨⟨β a v, hstab a v v.2⟩, hβ x a ha v hv, rfl⟩) hN h1 h2 (by linarith)
  have h3 : Submodule.map₂ β ⊤ S ≤ W.map S.subtype := Submodule.map₂_le.2 fun a _ v hv ↦
    ⟨⟨β a v, hstab a v hv⟩, (Submodule.Quotient.mk_eq_zero W).1
      (LinearMap.congr_fun (LinearMap.congr_fun hγ a) (⟨v, hv⟩ : S)), rfl⟩
  refine lt_of_le_of_lt h3 (lt_of_le_of_ne (S.map_subtype_le W) fun h ↦ hW ?_)
  exact Submodule.map_injective_of_injective S.subtype_injective
    (h.trans S.map_subtype_top.symm)

/-- **A bundle of endomorphisms whose quotients have positive slopes acts nilpotently.** -/
theorem exists_iterate_eq_bot (hM : IsLatticeFamily M) (hL : IsLatticeFamily L)
    {β : N →ₗ[K] V →ₗ[K] V} (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L x, β a v ∈ L x) {α : ℚ} (hα : 0 < α)
    (hN : ∀ W : Submodule K N, α * finrank K (N ⧸ W) ≤ bundleDegree (CurveField.quotient M W)) :
    ∃ m, (Submodule.map₂ β ⊤)^[m] ⊤ = ⊥ := by
  have hmono : Monotone (Submodule.map₂ β ⊤) := fun _ _ h ↦ Submodule.map₂_le_map₂_right h
  have hanti := hmono.antitone_iterate_of_map_le (x := ⊤) le_top
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := K) (M := V)
    ⟨fun m ↦ OrderDual.toDual ((Submodule.map₂ β ⊤)^[m] ⊤), fun _ _ h ↦ hanti h⟩
  have h : (Submodule.map₂ β ⊤)^[m] ⊤ = Submodule.map₂ β ⊤ ((Submodule.map₂ β ⊤)^[m] ⊤) :=
    (hm (m + 1) m.le_succ).trans (Function.iterate_succ_apply' _ _ _)
  refine ⟨m, by_contra fun h0 ↦ ?_⟩
  exact (exists_lt_of_slopes hM hL hβ hα hN h0 fun a v hv ↦
    h ▸ Submodule.apply_mem_map₂ β Submodule.mem_top hv).ne h.symm

end Action

end FurtherNotions.Semistable
