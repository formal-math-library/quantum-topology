/-
Framings of an invertible linear map with as many equations as unknowns.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Framings of an invertible linear map

An invertible linear map `D` is framed by the border without unknowns and equations.  A border
`(ψ, Q, M)` with `k` unknowns and `k` equations is a framing of `D` exactly when the square matrix
`M - Q D⁻¹ ψ` is invertible, and the sign of its determinant compares the two.

## Main results

* `SingularInstanton.isFraming_iff_of_bijOn`: the framings.
* `SingularInstanton.relSign_of_bijOn`: their relative signs to the empty border.
* `SingularInstanton.transportSign_constant`: transport along a constant family.
* `SingularInstanton.isFraming_matrix_iff`, `SingularInstanton.relSign_matrix`,
  `SingularInstanton.transportSign_matrix_iff`: the case of zero spaces.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A map that is linear on a subspace carries linear combinations there to such. -/
theorem map_sum_smul_of_isLinearMap (hD : IsLinearMap ℝ fun u : U0 => D u) {k : ℕ} {g : Fin k → U}
    (hg : ∀ j, g j ∈ U0) (p : Fin k → ℝ) : D (∑ j, p j • g j) = ∑ j, p j • D (g j) := by
  have h : (IsLinearMap.mk' _ hD) (∑ j, p j • (⟨g j, hg j⟩ : U0)) = ∑ j, p j • D (g j) := by
    simp only [map_sum, map_smul, IsLinearMap.mk'_apply]
  refine Eq.trans ?_ h
  rw [IsLinearMap.mk'_apply]
  congr 1
  simp

section Bijective

variable (hD : IsLinearMap ℝ fun u : U0 => D u) (hb : Set.BijOn D U0 T0) {k : ℕ}
  {ψ : Fin k → T} {Q : U → Fin k → ℝ} {M : Matrix (Fin k) (Fin k) ℝ} {g : Fin k → U}
  (hg : ∀ j, g j ∈ U0) (hψ : ∀ j, D (g j) = ψ j) (hQ : ∀ i, (fun u => Q u i) ∈ Q0)
  (hQl : IsLinearMap ℝ fun u : U0 => Q u)
include hD hb hg hψ hQ hQl

/-- A border with as many equations as unknowns is a framing of an invertible map `D` when the
matrix `M - Q D⁻¹ ψ` is invertible. -/
theorem isFraming_iff_of_bijOn : Border.IsFraming (⟨k, k, ψ, Q, M⟩ : Border U T) D U0 T0 Q0 ↔
      (M - Matrix.of fun i j => Q (g j) i).det ≠ 0 := by
  set N := M - Matrix.of fun i j => Q (g j) i with hN
  have hsum : ∀ p : Fin k → ℝ, ∑ j, p j • g j ∈ U0 := fun p =>
    U0.sum_mem fun j _ => U0.smul_mem _ (hg j)
  have hDs : ∀ p : Fin k → ℝ, D (∑ j, p j • g j) = ∑ j, p j • ψ j := fun p => by
    simp only [map_sum_smul_of_isLinearMap hD hg, hψ]
  have hQs : ∀ p : Fin k → ℝ, Q (∑ j, p j • g j) = (M - N).mulVec p := fun p => by
    rw [map_sum_smul_of_isLinearMap hQl hg, hN, sub_sub_cancel]
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hsub : ∀ u ∈ U0, ∀ p : Fin k → ℝ, D (u - ∑ j, p j • g j) = D u - ∑ j, p j • ψ j ∧
      Q (u - ∑ j, p j • g j) = Q u - (M - N).mulVec p := fun u hu p => by
    have h1 := (IsLinearMap.mk' _ hD).map_sub ⟨u, hu⟩ ⟨_, hsum p⟩
    have h2 := (IsLinearMap.mk' _ hQl).map_sub ⟨u, hu⟩ ⟨_, hsum p⟩
    exact ⟨h1.trans (by rw [IsLinearMap.mk'_apply, IsLinearMap.mk'_apply, hDs]),
      h2.trans (by rw [IsLinearMap.mk'_apply, IsLinearMap.mk'_apply, hQs])⟩
  have hext : ∀ u ∈ U0, ∀ p : Fin k → ℝ, ∀ f y,
      Border.extend D ψ Q M (u - ∑ j, p j • g j, p) = (f, y) ↔ D u = f ∧ Q u + N.mulVec p = y := by
    intro u hu p f y
    rw [Border.extend, (hsub u hu p).1, (hsub u hu p).2, Prod.mk.injEq, sub_add_cancel,
      Matrix.sub_mulVec]
    refine and_congr_right fun _ => ?_
    rw [show Q u - (M.mulVec p - N.mulVec p) + M.mulVec p = Q u + N.mulVec p by abel]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h
    refine Matrix.mulVec_surjective_iff_isUnit.1 fun y => ?_
    obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := h.2.2.2.2 0 T0.zero_mem y
    have hu' : u + ∑ j, p j • g j ∈ U0 := U0.add_mem hu (hsum p)
    have h1 := (hext _ hu' p 0 y).1 (by rwa [add_sub_cancel_right])
    have h2 : u + ∑ j, p j • g j = 0 := hb.injOn hu' U0.zero_mem (h1.1.trans (hD.map_zero).symm)
    have h3 : Q (u + ∑ j, p j • g j) = 0 := by rw [h2]; exact hQl.map_zero
    exact ⟨p, by rw [← h1.2, h3, zero_add]⟩
  · intro h
    refine ⟨fun j => Set.mem_of_eq_of_mem (hψ j).symm (hb.mapsTo (hg j)), hQ,
      fun u hu v hv => hQl.map_add ⟨u, hu⟩ ⟨v, hv⟩, fun c u hu => hQl.map_smul c ⟨u, hu⟩,
      fun f hf y => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hb.surjOn hf
    obtain ⟨p, hp⟩ := Matrix.mulVec_surjective_iff_isUnit.2 h (y - Q u)
    refine ⟨(u - ∑ j, p j • g j, p), ⟨U0.sub_mem hu (hsum p),
      (hext u hu p _ y).2 ⟨rfl, by rw [hp, add_sub_cancel]⟩⟩, fun ⟨v, q⟩ ⟨hv, hx⟩ => ?_⟩
    have hv' : v + ∑ j, q j • g j ∈ U0 := U0.add_mem hv (hsum q)
    have h1 := (hext _ hv' q _ y).1 (by rwa [add_sub_cancel_right])
    have h2 : v + ∑ j, q j • g j = u := hb.injOn hv' hu h1.1
    have h3 : q = p := by
      refine Matrix.mulVec_injective_iff_isUnit.2 h ?_
      rw [hp, ← h1.2, h2, add_sub_cancel_left]
    exact Prod.ext (by simp [← h2, h3]) h3

/-- Its relative sign to the border without unknowns and equations is the sign of the determinant of
`M - Q D⁻¹ ψ`. -/
theorem relSign_of_bijOn {e : Border U T} (he : e.IsFraming D U0 T0 Q0) (he0 : e.m = 0 ∧ e.n = 0) :
    relSign D (U0 : Set U) T0 Q0 ⟨k, k, ψ, Q, M⟩ e =
      (SignType.sign (M - Matrix.of fun i j => Q (g j) i).det : ℤ) := by
  by_cases h : (M - Matrix.of fun i j => Q (g j) i).det = 0
  · have h1 : ¬Border.IsFraming (⟨k, k, ψ, Q, M⟩ : Border U T) D U0 T0 Q0 := fun h2 =>
      (isFraming_iff_of_bijOn hD hb hg hψ hQ hQl).1 h2 h
    rw [h, sign_zero]
    exact if_neg fun h2 => h1 h2.1
  have hf := (isFraming_iff_of_bijOn hD hb hg hψ hQ hQl).2 h
  have hm : k = e.m + k := by omega
  have hn : k = e.n + k := by omega
  rw [relSign_eq hD hf he (μ := k) (ν := k) (a := 0) (b := k) rfl rfl hm hn]
  have he' := he.isUniquelySolvable_pad k (μ := k) (ν := k) hm hn
  have e1 : Border.padψ (⟨k, k, ψ, Q, M⟩ : Border U T) k = ψ := funext fun j => dif_pos j.2
  have e2 : Border.padQ (⟨k, k, ψ, Q, M⟩ : Border U T) k = Q :=
    funext fun u => funext fun i => dif_pos i.2
  have e3 : Border.padM (⟨k, k, ψ, Q, M⟩ : Border U T) k k = M := by
    ext i j
    exact (dif_pos i.2).trans (dif_pos j.2)
  have e4 : e.padψ k = 0 := funext fun j => dif_neg (by omega)
  have e5 : e.padQ k = 0 := funext fun u => funext fun i => dif_neg (by omega)
  have e6 : e.padM k k = 1 := by
    ext i j
    simp [Border.padM, he0.1, he0.2, Matrix.one_apply, Fin.ext_iff]
  rw [e4, e5, e6] at he'
  rw [e1, e2, e3, e4, e5, e6]
  have key : Border.compMatrix D (U0 : Set U) ψ 0 Q 0 M 1 =
      Matrix.fromBlocks 1 1 (Matrix.of fun i j => Q (g j) i) M := by
    have hψ' : ∀ j, ψ j ∈ T0 := fun j => hψ j ▸ hb.mapsTo (hg j)
    have h0 : D 0 = 0 := hD.map_zero
    have hQ0 : Q 0 = 0 := hQl.map_zero
    have h1 : ∀ j, Border.solve D (U0 : Set U) (0 : Fin k → T) 0 1 (ψ j, (0 : Fin k → ℝ)) =
        (g j, 0) := fun j => Border.solve_eq (he'.existsUnique _ (hψ' j) _)
      ⟨hg j, by simp [Border.extend, hψ]⟩
    have h2 : ∀ i, Border.solve D (U0 : Set U) (0 : Fin k → T) 0 1 (0, Pi.single i (1 : ℝ)) =
        (0, Pi.single i 1) := fun i => Border.solve_eq (he'.existsUnique _ T0.zero_mem _)
      ⟨U0.zero_mem, by simp only [Border.extend, h0, Matrix.one_mulVec]; simp⟩
    ext (l | l) (j | i)
    · simp [Border.compMatrix, h1, Matrix.one_apply]
    · simp [Border.compMatrix, h2, Matrix.one_apply, Pi.single_apply]
    · simp [Border.compMatrix, h1]
    · simp [Border.compMatrix, h2, hQ0, Matrix.one_apply]
  rw [key, Matrix.det_fromBlocks_one₁₁, Matrix.mul_one]

end Bijective

/-- Along a constant family the sign of transport is the relative sign. -/
theorem transportSign_constant (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) :
    TransportSign (fun _ => D) (U0 : Set U) T0 Q0 f g (relSign D (U0 : Set U) T0 Q0 f g) :=
  ⟨fun _ _ => IsLinearOn.of_isLinearMap hD, 0, ![0, 1], fun _ => f, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ _ _ => hf, fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩,
    by simp [relSign_self hf U0.zero_mem T0.zero_mem (hD.map_zero : D 0 = 0)]⟩

section ZeroSpaces

variable {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)

/-- Between zero spaces a square matrix is a framing when it is invertible. -/
theorem isFraming_matrix_iff : Border.IsFraming (⟨k, k, 0, 0, M⟩ : Border U T) (fun _ => 0) {0} {0}
    {fun _ => 0} ↔ M.det ≠ 0 := by
  have h := isFraming_iff_of_bijOn (D := fun _ : U => (0 : T)) (U0 := ⊥) (T0 := ⊥)
    (Q0 := {fun _ => 0}) (ψ := 0) (Q := 0) (M := M) (g := 0)
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
    (by simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  rwa [show (Matrix.of fun i j => (0 : U → Fin k → ℝ) ((0 : Fin k → U) j) i) = 0 from rfl,
    sub_zero] at h

/-- Its relative sign to the border without unknowns and equations is that of the determinant. -/
theorem relSign_matrix : relSign (fun _ : U => (0 : T)) {0} {0} {fun _ => 0} ⟨k, k, 0, 0, M⟩
    ⟨0, 0, 0, 0, 0⟩ = (SignType.sign M.det : ℤ) := by
  have h := relSign_of_bijOn (D := fun _ : U => (0 : T)) (U0 := ⊥) (T0 := ⊥)
    (Q0 := {fun _ => 0}) (ψ := 0) (Q := 0) (M := M) (g := 0)
    ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
    (by simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn]) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
    ((isFraming_matrix_iff (U := U) (T := T) (0 : Matrix (Fin 0) (Fin 0) ℝ)).2 (by simp)) ⟨rfl, rfl⟩
  rwa [show (Matrix.of fun i j => (0 : U → Fin k → ℝ) ((0 : Fin k → U) j) i) = 0 from rfl,
    sub_zero] at h

/-- Transport along the only family carries it to the border without unknowns and equations with
this sign and no other, if the sign is not zero. -/
theorem transportSign_matrix_iff {s : ℤ} (hs : s ≠ 0) :
    TransportSign (fun _ _ => (0 : T)) {(0 : U)} {0} {fun _ => 0} ⟨k, k, 0, 0, M⟩ ⟨0, 0, 0, 0, 0⟩ s
      ↔ (SignType.sign M.det : ℤ) = s := by
  by_cases h : M.det = 0
  · rw [h, sign_zero]
    refine ⟨fun h1 => absurd (TransportSign.eq_zero_left (U0 := ⊥) (T0 := ⊥) h1
      fun h2 => (isFraming_matrix_iff M).1 h2 h) hs, fun h1 => absurd h1.symm hs⟩
  · have h1 := transportSign_constant (D := fun _ : U => (0 : T)) (U0 := ⊥) (T0 := ⊥)
      ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩ (g := ⟨0, 0, 0, 0, 0⟩)
      ((isFraming_matrix_iff M).2 h)
    have h2 := relSign_matrix (U := U) (T := T) M
    refine ⟨fun h3 => h2.symm.trans (h1.eq_sign h3), ?_⟩
    rintro rfl
    exact h2 ▸ h1

end ZeroSpaces

end SingularInstanton
