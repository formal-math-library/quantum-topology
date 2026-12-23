/-
Negligible combinations of lists of slices.
-/
import Canon.Lemmas.GJS.Trace

/-!
# Negligible combinations

A combination of lists of slices from `p` points to `q` points is negligible when its product
with every combination back has trace zero.  Negligible combinations are stable under products
with typed combinations on either side, adjoints, moves to the right and added strings; the
difference of two isotopic lists is negligible, as is a list with a loop minus `δ` times the
list without it, and every combination of tangles with image zero.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

section Words

variable {L : ℕ → Type u}

/-- A linear map that sends the lists of slices from `p` points to `q` points into a submodule
sends every typed combination from `p` points to `q` points into it. -/
private theorem map_mem_of_mem_hom {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : V L →ₗ[ℂ] M) (N : Submodule ℂ M) {p q : ℕ}
    (hf : ∀ w : List (Slice L), Valid false p w q → f (WordCalc.wd w) ∈ N) {a : V L}
    (ha : a ∈ Hom p q) : f a ∈ N := by
  have h : Hom (L := L) p q ≤ N.comap f := by
    unfold Hom
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hf w hw
  exact h ha

/-- A cap on the right of all `q` points leads to `q + 2` points. -/
private theorem valid_cap_right (s : Bool) (q : ℕ) : Valid (L := L) s q [Slice.cap q] (q + 2) :=
  ⟨Nat.le_refl q, rfl⟩

/-- A cup on the last two of `p + 2` points leads to `p` points. -/
private theorem valid_cup_right (s : Bool) (p : ℕ) : Valid (L := L) s (p + 2) [Slice.cup p] p :=
  ⟨Nat.le_refl (p + 2), rfl⟩

/-- A cap on the right of a list of slices may be moved from below the list to above it. -/
theorem isotopic_cap_append {p q : ℕ} {w : List (Slice L)} (hw : Valid false p w q) :
    IsotopicB false p (q + 2) (Slice.cap p :: w) (w ++ [Slice.cap q]) := by
  have hv : Valid false p ([] ++ (w ++ [Slice.cap 0].map (Slice.shift q)) ++ []) (q + 2) := by
    rw [List.nil_append, List.append_nil]
    exact hw.append (valid_cap_right false q)
  have h := IsotopicB.block_up_list w hw [Slice.cap 0] [] [] hv
  rw [List.nil_append, List.append_nil, List.nil_append, List.append_nil] at h
  exact h.symm

end Words

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] in
/-- A negligible combination is typed. -/
theorem Null.mem_hom {p q : ℕ} {u : V L} (hu : u ∈ Null Φ p q) : u ∈ Hom p q :=
  hu.1

/-- The product of a negligible combination with a typed combination on the right is
negligible. -/
theorem Null.mul_right (_h : Std Φ δ) {p q r : ℕ} {u c : V L} (hu : u ∈ Null Φ p q)
    (hc : c ∈ Hom q r) : u * c ∈ Null Φ p r := by
  refine ⟨mul_mem_hom hu.1 hc, fun b hb => ?_⟩
  rw [mul_assoc]
  exact hu.2 _ (mul_mem_hom hc hb)

/-- The product of a negligible combination with a typed combination on the left is
negligible. -/
theorem Null.mul_left (h : Std Φ δ) {p q r : ℕ} {u a : V L} (ha : a ∈ Hom r p)
    (hu : u ∈ Null Φ p q) : a * u ∈ Null Φ r q := by
  refine ⟨mul_mem_hom ha hu.1, fun b hb => ?_⟩
  have h1 := tauL_mul_comm h ha (mul_mem_hom hu.1 hb)
  rw [mul_assoc u b a, hu.2 _ (mul_mem_hom hb ha), mul_zero] at h1
  rw [mul_assoc]
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h.delta_ne_zero)

/-- The trace of the product of a negligible combination with its adjoint, or with the adjoint
of any typed combination, is zero. -/
theorem Null.tauL_mul_starL (h : Std Φ δ) {p q : ℕ} {u a : V L} (hu : u ∈ Null Φ p q)
    (ha : a ∈ Hom p q) : tauL Φ (u * starL a) = 0 ∧ tauL Φ (a * starL u) = 0 := by
  have h1 : tauL Φ (u * starL a) = 0 := hu.2 _ (starL_mem_hom ha)
  refine ⟨h1, ?_⟩
  have h2 := tauL_starL h (u * starL a)
  rw [starL_mul, starL_starL, h1, map_zero] at h2
  exact h2

/-- The difference of two isotopic lists of slices is negligible. -/
theorem null_of_isotopic (h : Std Φ δ) {p q : ℕ} {w w' : List (Slice L)}
    (hw : IsotopicB false p q w w') (hv : Valid false p w q) :
    (WordCalc.wd w - WordCalc.wd w' : V L) ∈ Null Φ p q := by
  refine ⟨Submodule.sub_mem _ (wd_mem_hom hv) (wd_mem_hom ((IsotopicB.valid_iff hw).1 hv)),
    fun b hb => ?_⟩
  have key := map_mem_of_mem_hom
    ((tauL Φ).comp (LinearMap.mulLeft ℂ (WordCalc.wd w - WordCalc.wd w' : V L))) ⊥
    (fun x hx => ?_) hb
  · exact (Submodule.mem_bot ℂ).1 key
  · rw [Submodule.mem_bot, LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul,
      ← WordCalc.wd_append, ← WordCalc.wd_append, map_sub, tauL_wd, tauL_wd,
      tau_isotopic h (hw.append_right hx) (hv.append hx), sub_self]

/-- A cap on the right may be moved through a typed combination, up to a negligible
combination. -/
theorem cap_mul_sub_mul_cap_mem_null (h : Std Φ δ) {p q : ℕ} {a : V L} (ha : a ∈ Hom p q) :
    (WordCalc.wd [Slice.cap p] * a - a * WordCalc.wd [Slice.cap q] : V L) ∈
      Null Φ p (q + 2) := by
  have key := map_mem_of_mem_hom
    (LinearMap.mulLeft ℂ (WordCalc.wd [Slice.cap p] : V L) -
      LinearMap.mulRight ℂ (WordCalc.wd [Slice.cap q] : V L)) (Null Φ p (q + 2))
    (fun w hw => ?_) ha
  · exact key
  · rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← WordCalc.wd_append, ← WordCalc.wd_append]
    have hi := isotopic_cap_append hw
    exact null_of_isotopic h hi ((IsotopicB.valid_iff hi).2 (hw.append (valid_cap_right false q)))

/-- A negligible combination stays negligible with one more string on the right. -/
theorem Null.succ (h : Std Φ δ) {p q : ℕ} {u : V L} (hu : u ∈ Null Φ p q) :
    u ∈ Null Φ (p + 1) (q + 1) := by
  refine ⟨hom_le_succ p q hu.1, fun b hb => ?_⟩
  have hub : u * b ∈ Hom (p + 1) (p + 1) := mul_mem_hom (hom_le_succ p q hu.1) hb
  have h1 := tauL_closeRight h hub
  have hbk : b * WordCalc.wd [Slice.cup p] ∈ Hom (q + 2) p :=
    mul_mem_hom (hom_le_succ _ _ hb) (wd_mem_hom (valid_cup_right false p))
  have h2 := (cap_mul_sub_mul_cap_mem_null h hu.1).2 _ hbk
  have h3 := hu.2 _ (mul_mem_hom (wd_mem_hom (valid_cap_right false q)) hbk)
  have e : WordCalc.wd [Slice.cap p] * (u * b) * WordCalc.wd [Slice.cup p] =
      (WordCalc.wd [Slice.cap p] * u - u * WordCalc.wd [Slice.cap q]) *
          (b * WordCalc.wd [Slice.cup p]) +
        u * (WordCalc.wd [Slice.cap q] * (b * WordCalc.wd [Slice.cup p])) := by
    noncomm_ring
  rw [e, map_add, h2, h3, add_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left h.delta_ne_zero

/-- A negligible combination stays negligible with more strings on the right. -/
theorem Null.add (h : Std Φ δ) {p q : ℕ} {u : V L} (hu : u ∈ Null Φ p q) (r : ℕ) :
    u ∈ Null Φ (p + r) (q + r) := by
  induction r with
  | zero => exact hu
  | succ r ih => exact Null.succ h ih

/-- A list of slices with a closed loop, minus `δ` times the list without the loop, is
negligible. -/
theorem null_loop (h : Std Φ δ) {p q i : ℕ} {u w : List (Slice L)}
    (hv : Valid false p (u ++ [Slice.cap i, Slice.cup i] ++ w) q) :
    (WordCalc.wd (u ++ [Slice.cap i, Slice.cup i] ++ w) - (δ : ℂ) • WordCalc.wd (u ++ w) : V L)
      ∈ Null Φ p q := by
  have hv' : Valid false p (u ++ w) q := by
    have hc := hv.context (l' := []) fun c c' hl => by
      obtain ⟨-, -, h3⟩ := hl
      have h3' : c - 0 + 2 - 2 + 0 = c' := h3
      show c = c'
      omega
    rwa [List.append_nil] at hc
  refine ⟨Submodule.sub_mem _ (wd_mem_hom hv) (Submodule.smul_mem _ _ (wd_mem_hom hv')),
    fun b hb => ?_⟩
  have key := map_mem_of_mem_hom
    ((tauL Φ).comp (LinearMap.mulLeft ℂ
      (WordCalc.wd (u ++ [Slice.cap i, Slice.cup i] ++ w) - (δ : ℂ) • WordCalc.wd (u ++ w) :
        V L))) ⊥ (fun x hx => ?_) hb
  · exact (Submodule.mem_bot ℂ).1 key
  · have hX : Valid false p (u ++ [Slice.cap i, Slice.cup i] ++ (w ++ x)) p := by
      rw [← List.append_assoc]
      exact hv.append hx
    have hY : Valid false p (u ++ (w ++ x)) p := by
      rw [← List.append_assoc]
      exact hv'.append hx
    have e1 : tauL Φ (WordCalc.wd (u ++ [Slice.cap i, Slice.cup i] ++ (w ++ x))) =
        Φ.trace p ((δ : ℂ) • ev Φ p (u ++ (w ++ x))) := by
      rw [tauL_wd, tau_of_valid h hX, ev_loop Φ h hX]
    have e2 : tauL Φ ((δ : ℂ) • WordCalc.wd (u ++ (w ++ x))) =
        Φ.trace p ((δ : ℂ) • ev Φ p (u ++ (w ++ x))) := by
      rw [tauL_of_mem h (Submodule.smul_mem _ _ (wd_mem_hom hY)), map_smul, evL_wd]
    rw [Submodule.mem_bot, LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul,
      smul_mul_assoc, ← WordCalc.wd_append, ← WordCalc.wd_append, map_sub,
      List.append_assoc _ w x, List.append_assoc u w x, e1, e2, sub_self]

/-- A combination of tangles on `q` strings with image zero is negligible. -/
theorem null_of_evL_eq_zero (h : Std Φ δ) {q : ℕ} {z : V L} (hz : z ∈ Hom q q)
    (h0 : evL Φ q z = 0) : z ∈ Null Φ q q := by
  refine ⟨hz, fun b hb => ?_⟩
  have h1 := tauL_of_mem h (Submodule.zero_mem (Hom (L := L) q q))
  rw [map_zero, map_zero] at h1
  rw [tauL_of_mem h (mul_mem_hom hz hb), evL_mul Φ hz hb, h0, zero_mul, ← h1]

/-- A negligible combination of tangles on `q` strings has image zero. -/
theorem evL_eq_zero_of_null (h : Std Φ δ) {q : ℕ} {z : V L} (hz : z ∈ Null Φ q q) :
    evL Φ q z = 0 :=
  evL_eq_zero_of_tauL h hz.1 (hz.2 _ (starL_mem_hom hz.1))

end PlanarAlgebraB.GJS
