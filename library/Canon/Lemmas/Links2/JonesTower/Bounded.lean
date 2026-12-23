import Canon.Lemmas.Links2.GNS.FiniteDimensional
import Canon.Subfactor.JonesTower

/-!
# Bounded left multiplications on the union of a Jones tower

The trace of a Jones tower is positive on the union of its levels, and left multiplications by
elements of the union are bounded for it: the elements for which they are form a subalgebra, which
contains the first two levels and the Jones projections.
-/

open scoped ComplexOrder InnerProductSpace

namespace Published2.JonesTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- Left multiplication by `a` is bounded on the subalgebra `U` for the functional `φ`. -/
def IsBounded (φ : B →ₗ[ℂ] ℂ) (U : StarSubalgebra ℂ B) (a : B) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ U, φ (star (a * b) * (a * b)) ≤ C * φ (star b * b)

variable {φ : B →ₗ[ℂ] ℂ} {U : StarSubalgebra ℂ B} {a b : B}

theorem IsBounded.mul (ha : IsBounded φ U a) (hb : IsBounded φ U b) (hU : b ∈ U) :
    IsBounded φ U (a * b) := by
  obtain ⟨C, hC, h⟩ := ha
  obtain ⟨D, hD, h'⟩ := hb
  refine ⟨C * D, mul_nonneg hC hD, fun c hc => ?_⟩
  rw [mul_assoc, Complex.ofReal_mul, mul_assoc]
  exact (h _ (mul_mem hU hc)).trans (mul_le_mul_of_nonneg_left (h' c hc) (Complex.zero_le_real.2 hC))

theorem IsBounded.add (hφ : ∀ x ∈ U, 0 ≤ φ (star x * x)) (ha : IsBounded φ U a) (haU : a ∈ U)
    (hb : IsBounded φ U b) (hbU : b ∈ U) : IsBounded φ U (a + b) := by
  obtain ⟨C, hC, h⟩ := ha
  obtain ⟨D, hD, h'⟩ := hb
  refine ⟨2 * (C + D), by positivity, fun c hc => ?_⟩
  have h₁ := hφ _ (mul_mem (sub_mem haU hbU) hc)
  have h₃ : φ (star ((a + b) * c) * ((a + b) * c)) = 2 * (φ (star (a * c) * (a * c)) +
      φ (star (b * c) * (b * c))) - φ (star ((a - b) * c) * ((a - b) * c)) := by
    simp only [add_mul, sub_mul, star_add, star_sub, mul_add, mul_sub, map_add, map_sub]
    ring
  rw [h₃]
  refine (sub_le_self _ h₁).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add (h c hc) (h' c hc)) (zero_le_two (α := ℂ))
  refine h₂.trans_eq ?_
  push_cast
  ring

theorem isBounded_of_add_eq (hφ : ∀ x ∈ U, 0 ≤ φ (star x * x)) {c : ℝ} {d : B} (hd : d ∈ U)
    (h : star a * a + star d * d = (c : ℂ) • 1) : IsBounded φ U a := by
  refine ⟨|c|, abs_nonneg c, fun b hb => ?_⟩
  have h₁ := hφ _ (mul_mem hd hb)
  rw [← eq_sub_iff_add_eq] at h
  rw [star_mul, mul_assoc, ← mul_assoc (star _) _ b] at h₁ ⊢
  rw [h, sub_mul, mul_sub, map_sub, smul_one_mul, mul_smul_comm, map_smul, smul_eq_mul]
  refine (sub_le_self _ h₁).trans (mul_le_mul_of_nonneg_right ?_ (hφ b hb))
  exact Complex.real_le_real.2 (le_abs_self c)

section Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- Every element of the union lies in a level above the first. -/
theorem mem_iSup_iff (h : Subfactor.IsJonesTower N M T e tr) {x : B} :
    x ∈ ⨆ k, T k ↔ ∃ k, x ∈ T (k + 1) := by
  have hT : Monotone T := monotone_nat_of_le_succ h.2.2.2.2.1
  rw [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hT.directed_le, Set.mem_iUnion]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hT k.le_succ hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩

/-- The trace is positive on the union. -/
theorem nonneg (h : Subfactor.IsJonesTower N M T e tr) {x : B} (hx : x ∈ ⨆ k, T k) :
    0 ≤ tr (star x * x) := by
  obtain ⟨k, hx⟩ := (mem_iSup_iff h).1 hx
  obtain ⟨K, _, _, _, π, Ω, -, htr, -⟩ := h.2.2.2.2.2.2.2.1 k
  obtain ⟨y, rfl⟩ : ∃ y : StarAlgebra.adjoin ℂ ((T (k + 1) : Set B) ∪ {e (k + 1)}), (y : B) = x :=
    ⟨⟨x, StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)⟩, rfl⟩
  have h := htr (star y * y) (mul_mem (star_mem hx) hx)
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    MulMemClass.coe_mul, StarMemClass.coe_star] at h
  exact (Complex.zero_le_real.2 (sq_nonneg _)).trans_eq h

/-- The Jones projections are projections. -/
theorem isStarProjection (h : Subfactor.IsJonesTower N M T e tr) (k : ℕ) :
    IsStarProjection (e (k + 1)) := by
  obtain ⟨K, _, _, _, π, Ω, hπ, -, -, p, hp, hpe, -⟩ := h.2.2.2.2.2.2.2.1 k
  rw [← hpe]
  refine ⟨congrArg Subtype.val (hπ ?_ : p * p = p), congrArg Subtype.val (hπ ?_ : star p = p)⟩
  · rw [map_mul, hp.1]
  · rw [map_star, hp.2]

/-- The trace takes the value one at the unit. -/
theorem tr_one (h : Subfactor.IsJonesTower N M T e tr) : tr 1 = 1 := by
  obtain ⟨-, ⟨-, -, τ, hτ⟩, -, -, -, -, -, -, -, ι, -, hι⟩ := h
  have := hι τ hτ 1
  rw [map_one] at this
  exact this.trans hτ.2.1

/-- Left multiplications by elements of the union are bounded for the trace. -/
theorem isBounded (h : Subfactor.IsJonesTower N M T e tr) (k : ℕ) {a : B} (ha : a ∈ T (k + 1)) :
    IsBounded tr (⨆ k, T k) a := by
  have hT (k : ℕ) : T k ≤ ⨆ k, T k := le_iSup T k
  have hp : ∀ x ∈ ⨆ k, T k, 0 ≤ tr (star x * x) := fun x hx => nonneg h hx
  induction k generalizing a with
  | zero =>
    obtain ⟨-, -, -, -, -, -, -, -, -, ι, -, -⟩ := h
    have : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
      change IsClosed (M : Set (H →L[ℂ] H))
      rw [← M.centralizer_centralizer]
      exact Set.isClosed_centralizer _
    obtain ⟨d, hd⟩ :=
      FiniteDimensionalStarAlgebra.exists_add_eq_norm_sq_smul_one (ι.symm ⟨a, ha⟩)
    have hd := congrArg ι hd
    rw [map_add, map_mul, map_mul, map_star, map_star, map_smul, map_one, ι.apply_symm_apply] at hd
    exact isBounded_of_add_eq hp (hT 1 (ι d).2) (congrArg Subtype.val hd)
  | succ k ih =>
    have hpe := isStarProjection h k
    have hU := hT (k + 2)
    rw [← h.2.2.2.2.2.2.2.2.1 k] at ha hU
    have he : e (k + 1) ∈ ⨆ k, T k := hU (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))
    have he' : IsBounded tr (⨆ k, T k) (e (k + 1)) := by
      refine isBounded_of_add_eq hp (c := 1) (sub_mem (one_mem _) he) ?_
      rw [hpe.2.star_eq, hpe.1.eq, hpe.one_sub.2.star_eq, hpe.one_sub.1.eq]
      simp
    have key : ∀ x ∈ Algebra.adjoin ℂ (((T (k + 1) : Set B) ∪ {e (k + 1)}) ∪
        star ((T (k + 1) : Set B) ∪ {e (k + 1)})),
        IsBounded tr (⨆ k, T k) x ∧ x ∈ ⨆ k, T k := fun x hx => by
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        have hx : x ∈ T (k + 1) ∨ x = e (k + 1) := by
          rcases hx with hx | hx | hx
          · exact hx
          · exact Or.inl (star_mem_iff.1 hx)
          · exact Or.inr (star_injective (hx.trans hpe.2.star_eq.symm))
        rcases hx with hx | rfl
        · exact ⟨ih hx, hT _ hx⟩
        · exact ⟨he', he⟩
      | algebraMap r =>
        refine ⟨⟨‖r‖ ^ 2, by positivity, fun b _ => ?_⟩, (⨆ k, T k).algebraMap_mem r⟩
        rw [Algebra.algebraMap_eq_smul_one, smul_one_mul, star_smul, smul_mul_smul_comm, map_smul,
          smul_eq_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      | add x y _ _ hx hy => exact ⟨hx.1.add hp hx.2 hy.1 hy.2, add_mem hx.2 hy.2⟩
      | mul x y _ _ hx hy => exact ⟨hx.1.mul hy.1 hy.2, mul_mem hx.2 hy.2⟩
    exact (key a ha).1

end Tower

end Published2.JonesTower
