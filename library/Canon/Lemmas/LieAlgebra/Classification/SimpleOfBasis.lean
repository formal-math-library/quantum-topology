/-
A Lie algebra with a basis, a non-degenerate invariant form and an indecomposable matrix is
simple.
-/
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# A simplicity criterion for Lie algebras with a basis

Let `L` be a finite-dimensional Lie algebra over a field of characteristic zero with a basis `b`
in the sense of `LieAlgebra.Basis` (generators `h i`, `e i`, `f i` and an integer matrix `A`),
whose Cartan subalgebra acts triangularizably. If `L` carries a non-degenerate invariant bilinear
form and the matrix `A` is indecomposable, then `L` is simple
(`LieAlgebra.Basis.isSimple_of_nondegenerate`). For the classical matrix Lie algebras the form is
the trace form, so that the isomorphism theorem `LieAlgebra.Basis.equivOfReindex` applies to them
without a separate proof of their simplicity.

The proof: root spaces of weights `α`, `β` with `α + β ≠ 0` are orthogonal for an invariant form
(`LieAlgebra.apply_eq_zero_of_mem_rootSpace_of_add_ne_zero`); an ideal is the sum of its weight
components, so a non-zero ideal contains a non-zero element of the Cartan subalgebra
(`LieAlgebra.Basis.exists_mem_cartan_ne_zero_of_ne_bot`); such an element is not killed by some
simple root (`LieAlgebra.Basis.exists_baseSupp_apply_ne_zero`), which puts some `e i` in the
ideal, and indecomposability spreads this to all the generators.
-/

namespace LieAlgebra

open LieModule Module Set

section Orthogonal

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (Φ : LinearMap.BilinForm K L)

/-- Generalised eigenvectors, with eigenvalues `a` and `c` such that `a + c ≠ 0`, of an
endomorphism that is skew for a bilinear form are orthogonal. -/
lemma apply_eq_zero_of_pow_sub_smul_apply_eq_zero (T : Module.End K L)
    (hT : ∀ u v, Φ (T u) v = -Φ u (T v)) {a c : K} (hac : a + c ≠ 0) {k m : ℕ} {x y : L}
    (hx : ((T - a • (1 : Module.End K L)) ^ k) x = 0)
    (hy : ((T - c • (1 : Module.End K L)) ^ m) y = 0) : Φ x y = 0 := by
  induction hn : k + m generalizing k m x y with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans_eq hn)
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hx0 : x = 0 := by simpa using hx
      simp [hx0]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hy0 : y = 0 := by simpa using hy
      simp [hy0]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : Φ ((T - a • (1 : Module.End K L)) x) y = 0 :=
      ih (by rw [← Module.End.mul_apply, ← pow_succ]; exact hx) hy (by omega)
    have h2 : Φ x ((T - c • (1 : Module.End K L)) y) = 0 :=
      ih hx (by rw [← Module.End.mul_apply, ← pow_succ]; exact hy) (Nat.succ.inj hn)
    have h3 : (a + c) * Φ x y = -Φ ((T - a • (1 : Module.End K L)) x) y -
        Φ x ((T - c • (1 : Module.End K L)) y) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smul, hT, smul_eq_mul]
      ring
    rw [h1, h2] at h3
    simpa [hac] using h3

/-- A non-zero vector of a subspace stable under `T` that is killed by a power of `T - a` gives
a non-zero eigenvector of `T` in the subspace, with eigenvalue `a`. -/
lemma exists_eigenvector_of_pow_sub_smul_apply_eq_zero (T : Module.End K L) (N : Submodule K L)
    (hN : ∀ v ∈ N, T v ∈ N) (a : K) {k : ℕ} {x : L} (hxN : x ∈ N) (hx0 : x ≠ 0)
    (hx : ((T - a • (1 : Module.End K L)) ^ k) x = 0) : ∃ v ∈ N, v ≠ 0 ∧ T v = a • v := by
  induction k generalizing x with
  | zero => exact absurd (by simpa using hx) hx0
  | succ k ih =>
    by_cases h0 : (T - a • (1 : Module.End K L)) x = 0
    · exact ⟨x, hxN, hx0, by simpa [sub_eq_zero] using h0⟩
    · refine ih (x := (T - a • (1 : Module.End K L)) x) ?_ h0 ?_
      · simpa using N.sub_mem (hN x hxN) (N.smul_mem a hxN)
      · rw [← Module.End.mul_apply, ← pow_succ]; exact hx

end Orthogonal

section Invariant

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}
  [LieRing.IsNilpotent H] {Φ : LinearMap.BilinForm K L}

/-- For an invariant bilinear form, the root spaces of `α` and `β` are orthogonal when
`α + β ≠ 0`. -/
lemma apply_eq_zero_of_mem_rootSpace_of_add_ne_zero (hinv : Φ.lieInvariant L) {α β : H → K}
    {x y : L} (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) (hαβ : α + β ≠ 0) :
    Φ x y = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : H, α h + β h ≠ 0 := by
    by_contra! hcon
    exact hαβ (funext hcon)
  obtain ⟨k, hk⟩ := (mem_genWeightSpace L α x).mp hx h
  obtain ⟨m, hm⟩ := (mem_genWeightSpace L β y).mp hy h
  exact apply_eq_zero_of_pow_sub_smul_apply_eq_zero Φ (toEnd K H L h)
    (fun u v => hinv (h : L) u v) hh hk hm

end Invariant

namespace Basis

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H) [IsTriangularizable K H L]
  {Φ : LinearMap.BilinForm K L}

include b in
/-- In a Lie algebra with a basis and a non-degenerate invariant bilinear form, every non-zero
ideal contains a non-zero element of the Cartan subalgebra. -/
theorem exists_mem_cartan_ne_zero_of_ne_bot (hΦ : Φ.Nondegenerate) (hinv : Φ.lieInvariant L)
    {I : LieIdeal K L} (hI : I ≠ ⊥) : ∃ x ∈ I, x ∈ H ∧ x ≠ 0 := by
  have hcartan : H.IsCartanSubalgebra := b.isCartanSubalgebra
  by_contra! hcon
  -- no weight component of `I` for a non-zero weight
  have key : ∀ α : Weight K H L, α.IsNonZero → ∀ x ∈ I, x ∈ rootSpace H α → x = 0 := by
    intro α hα x hxI hxα
    by_contra hx0
    obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, α h₀ ≠ 0 := by
      by_contra! hcon'
      exact hα (funext hcon')
    obtain ⟨k, hk⟩ := (mem_genWeightSpace L α x).mp hxα h₀
    obtain ⟨v, hvN, hv0, hv⟩ := exists_eigenvector_of_pow_sub_smul_apply_eq_zero
      (toEnd K H L h₀) (I.toSubmodule ⊓ (rootSpace H α).toSubmodule)
      (fun v hv => ⟨lie_mem_right K L I (h₀ : L) v hv.1, (rootSpace H α).lie_mem hv.2⟩)
      (α h₀) ⟨hxI, hxα⟩ hx0 hk
    obtain ⟨y, hy, hvy⟩ : ∃ y ∈ rootSpace H (-α : H → K), Φ v y ≠ 0 := by
      by_contra! hcon'
      refine hv0 (hΦ.1 v fun y => ?_)
      have hy : y ∈ ⨆ χ : Weight K H L, genWeightSpace L χ := by
        simp [iSup_genWeightSpace_eq_top' K H L]
      induction hy using LieSubmodule.iSup_induction' with
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | mem χ y hy =>
        by_cases hχ : (χ : H → K) = -α
        · exact hcon' y (hχ ▸ hy)
        · refine apply_eq_zero_of_mem_rootSpace_of_add_ne_zero hinv hvN.2 hy fun h0 => hχ ?_
          exact (neg_eq_of_add_eq_zero_right h0).symm
    have hzI : ⁅v, y⁆ ∈ I := lie_mem_left K L I v y hvN.1
    have hzH : ⁅v, y⁆ ∈ H := by
      have h1 : ⁅v, y⁆ ∈ rootSpace H ((α : H → K) + -α) :=
        lie_mem_genWeightSpace_of_mem_genWeightSpace hvN.2 hy
      rwa [add_neg_cancel, rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at h1
    have hz0 := hcon _ hzI hzH
    have h2 : α h₀ * Φ v y = Φ (h₀ : L) ⁅v, y⁆ := by
      have h3 : Φ ⁅v, (h₀ : L)⁆ y = -Φ (h₀ : L) ⁅v, y⁆ := hinv v (h₀ : L) y
      have h4 : ⁅(h₀ : L), v⁆ = α h₀ • v := hv
      have h5 : ⁅v, (h₀ : L)⁆ = -(α h₀ • v) := by rw [← lie_skew, h4]
      rw [h5, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        neg_inj] at h3
      exact h3
    rw [hz0, map_zero] at h2
    exact mul_ne_zero hh₀ hvy h2
  apply hI
  have hdec := lieIdeal_eq_inf_cartan_sup_biSup_inf_rootSpace H I
  have h1 : LieSubmodule.restr I H ⊓ H.toLieSubmodule = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]
    rintro x ⟨hxI, hxH⟩
    exact hcon x hxI hxH
  have h2 : ∀ α : Weight K H L, α.IsNonZero → LieSubmodule.restr I H ⊓ rootSpace H α = ⊥ := by
    intro α hα
    rw [LieSubmodule.eq_bot_iff]
    rintro x ⟨hxI, hxα⟩
    exact key α hα x hxI hxα
  rw [h1, bot_sup_eq] at hdec
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hx' : x ∈ LieSubmodule.restr I H := hx
  rw [hdec] at hx'
  clear hx
  induction hx' using LieSubmodule.iSup_induction' with
  | zero => rfl
  | add y z _ _ hy hz => rw [hy, hz, add_zero]
  | mem α y hy =>
    by_cases hα : α.IsNonZero
    · rw [iSup_pos hα, h2 α hα, LieSubmodule.mem_bot] at hy
      exact hy
    · rw [iSup_neg hα, LieSubmodule.mem_bot] at hy
      exact hy

omit [IsTriangularizable K H L] in
/-- A non-zero element of the Cartan subalgebra of a basis is not killed by all the simple
roots. -/
lemma exists_baseSupp_apply_ne_zero {x : H} (hx : x ≠ 0) : ∃ i, b.baseSupp i x ≠ 0 := by
  by_contra! hcon
  apply hx
  rw [← Module.forall_dual_apply_eq_zero_iff K x]
  let B₀ : Module.Basis ι K H :=
    (Module.Basis.span b.linInd).map (LinearEquiv.ofEq _ _ b.coe_cartan_eq_span).symm
  have hcard : Fintype.card ι = finrank K (Dual K H) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis B₀]
  have hspan : Submodule.span K (range b.baseSupp) = ⊤ :=
    b.linearIndependent_baseSupp.span_eq_top_of_card_eq_finrank' hcard
  intro φ
  have hφ : φ ∈ Submodule.span K (range b.baseSupp) := hspan ▸ Submodule.mem_top
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨i, rfl⟩ := hψ
    exact hcon i
  | zero => simp
  | add ψ χ _ _ hψ hχ => rw [LinearMap.add_apply, hψ, hχ, add_zero]
  | smul c ψ _ hψ => rw [LinearMap.smul_apply, hψ, smul_zero]

/-- A finite-dimensional Lie algebra with a basis whose matrix is indecomposable and with a
non-degenerate invariant bilinear form is simple. -/
theorem isSimple_of_nondegenerate [Nonempty ι] (hΦ : Φ.Nondegenerate) (hinv : Φ.lieInvariant L)
    (hconn : ∀ (p : ι → Prop) (i j : ι), p i → (∀ i j, p i → b.A j i ≠ 0 → p j) → p j) :
    IsSimple K L where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    refine Or.inr ?_
    obtain ⟨x, hxI, hxH, hx0⟩ := b.exists_mem_cartan_ne_zero_of_ne_bot hΦ hinv hI
    obtain ⟨i₀, hi₀⟩ := b.exists_baseSupp_apply_ne_zero (x := ⟨x, hxH⟩)
      (by simpa [Subtype.ext_iff] using hx0)
    have hsmul : ∀ {c : K} {v : L}, c ≠ 0 → c • v ∈ I → v ∈ I := by
      intro c v hc hv
      have := I.smul_mem c⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have he₀ : b.e i₀ ∈ I := by
      refine hsmul hi₀ ?_
      rw [b.baseSupp_apply_smul_e i₀ ⟨x, hxH⟩]
      exact lie_mem_left K L I x (b.e i₀) hxI
    have hh : ∀ i, b.e i ∈ I → b.h i ∈ I := by
      intro i hi
      rw [← (b.sl2 i).lie_e_f]
      exact lie_mem_left K L I _ _ hi
    have he : ∀ j, b.e j ∈ I := by
      intro j
      refine hconn (fun i => b.e i ∈ I) i₀ j he₀ fun i j hi hA => ?_
      have h1 : ⁅b.h i, b.e j⁆ ∈ I := lie_mem_left K L I _ _ (hh i hi)
      rw [b.lie_h_e j i, ← Int.cast_smul_eq_zsmul K] at h1
      exact hsmul (by exact_mod_cast hA) h1
    have hf : ∀ j, b.f j ∈ I := by
      intro j
      have h1 : ⁅b.h j, b.f j⁆ ∈ I := lie_mem_left K L I _ _ (hh j (he j))
      rw [(b.sl2 j).lie_h_f_nsmul, neg_mem_iff, ← Nat.cast_smul_eq_nsmul K] at h1
      exact hsmul (by norm_num) h1
    rw [eq_top_iff]
    rintro y -
    have hy : y ∈ LieSubalgebra.lieSpan K L (range b.e ∪ range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top y
    have hle : LieSubalgebra.lieSpan K L (range b.e ∪ range b.f) ≤ I.toLieSubalgebra := by
      rw [LieSubalgebra.lieSpan_le]
      rintro - (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact he j
      · exact hf j
    exact hle hy
  non_abelian hab := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : ⁅b.h i, b.e i⁆ = 0 := trivial_lie_zero L L _ _
    rw [(b.sl2 i).lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul K] at h1
    exact (b.sl2 i).e_ne_zero ((smul_eq_zero.mp h1).resolve_left (by norm_num))

end Basis

end LieAlgebra
