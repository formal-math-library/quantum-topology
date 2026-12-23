/-
Rules for the trace of formal combinations of lists of slices.
-/
import Canon.Lemmas.GJS.Eval
import Canon.Lemmas.GJS.WordBasics
import Canon.Lemmas.PlanarAlgebra.TracePositive
import Canon.Lemmas.VonNeumann.FiniteDimBound

/-!
# The trace of formal combinations of lists of slices

In a spherical C*-planar algebra with loop parameter `δ > 0` the trace of formal combinations of
lists of slices is the normalised trace of their images, is cyclic up to powers of `δ` for
combinations between different numbers of points, positive and faithful, compatible with
adjoints, and does not change when a combination is moved an even number of strings to the
right; strings closed around the right may be closed around the left.
-/

open scoped ComplexConjugate ComplexOrder

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

/-! ### Induction principles -/

/-- Induction on typed combinations of lists of slices: a property of the lists between `p` and
`q` points that is stable under linear combinations holds for all of `Hom p q`. -/
theorem hom_induction {p q : ℕ} {C : V L → Prop} {a : V L} (ha : a ∈ Hom p q)
    (hw : ∀ w : List (Slice L), Valid false p w q → C (WordCalc.wd w)) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (c : ℂ) x, C x → C (c • x)) : C a := by
  refine Submodule.span_induction (p := fun x _ => C x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun c x _ => hsmul c x) ha
  rintro _ ⟨w, hv, rfl⟩
  exact hw w hv

/-- Induction on formal combinations of lists of slices: a property of the multiples of lists
that is stable under sums holds for all combinations. -/
theorem combination_induction {C : V L → Prop} (a : V L)
    (hw : ∀ (c : ℂ) (w : List (Slice L)), C (c • WordCalc.wd w)) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) : C a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single m c =>
    have e : (MonoidAlgebra.single m c : V L) = c • WordCalc.wd (FreeMonoid.toList m) := by
      rw [WordCalc.wd, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [e]
    exact hw c _

/-- A list of slices changes the number of points by an even number. -/
theorem mod_two_of_valid {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    a % 2 = b % 2 := by
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    rw [e]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have e := ih hw
    rcases g with ⟨i, (_ | _) | x⟩
    · have hg' : i + 2 ≤ a := hg
      have e' : (a - 2 + 0) % 2 = b % 2 := e
      omega
    · have e' : (a - 0 + 2) % 2 = b % 2 := e
      omega
    · have hg' : i + x.1 ≤ a := hg.1
      have e' : (a - x.1 + x.1) % 2 = b % 2 := e
      omega

/-- The region on the left of an even number of strings has the shading of the far left
region. -/
theorem shade_false_of_even {d : ℕ} (hd : Even d) : shade false d = false := by
  obtain ⟨m, rfl⟩ := hd
  have := shade_add_double false 0 m
  rwa [Nat.zero_add] at this

/-- Nested caps at the far left, in the two notations. -/
theorem capsN_zero (d : ℕ) : (capsN 0 d : List (Slice L)) = nestCaps d :=
  List.map_congr_left fun j _ => by rw [Nat.zero_add]

/-- Nested cups at the far left, in the two notations. -/
theorem cupsN_zero (d : ℕ) : (cupsN 0 d : List (Slice L)) = nestCups d :=
  List.map_congr_left fun j _ => by rw [Nat.zero_add]

/-- The first string of a tangle closed around the left behind a new first string, as a list of
slices, is valid. -/
theorem valid_capLeft {k : ℕ} {w : List (Slice L)} (hw : Valid false (k + 1) w (k + 1)) :
    Valid false (k + 1) (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) (k + 1) :=
  ⟨Nat.le_add_left 1 k, (valid_shift_two hw).append ⟨Nat.le_add_left 3 k, rfl⟩⟩

/-- The trace of a formal combination is the combination of the traces. -/
theorem tauL_wd (Φ : Presentation ℂ L P incl) (w : List (Slice L)) :
    tauL Φ (WordCalc.wd w) = tau Φ w :=
  ofWords_wd _ _

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The loop parameter is not zero. -/
theorem Std.delta_ne_zero (h : Std Φ δ) : (δ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr h.pos.ne'

/-- The normalised trace of the image of a tangle does not change when strings are added on its
right. -/
theorem trace_ev_add (h : Std Φ δ) {p : ℕ} {w : List (Slice L)} (hw : Valid false p w p)
    (r : ℕ) : Φ.trace (p + r) (ev Φ (p + r) w) = Φ.trace p (ev Φ p w) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, ev_succ Φ (hw.add_right r),
      Presentation.IsSpherical.trace_incl h.spherical h.cstar.1, ih]

/-- The trace of a list of slices is the normalised trace of its image on any number of
strings on which it is a tangle. -/
theorem tau_of_valid (h : Std Φ δ) {p : ℕ} {w : List (Slice L)} (hw : Valid false p w p) :
    tau Φ w = Φ.trace p (ev Φ p w) := by
  classical
  have hex : ∃ p, Valid false p w p := ⟨p, hw⟩
  have hle := Nat.find_min' hex hw
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have key := trace_ev_add h (Nat.find_spec hex) r
  rw [← hr] at key
  rw [tau, dif_pos hex]
  exact key.symm

/-- The trace of a combination of tangles on `p` strings is the normalised trace of its
image. -/
theorem tauL_of_mem (h : Std Φ δ) {p : ℕ} {a : V L} (ha : a ∈ Hom p p) :
    tauL Φ a = Φ.trace p (evL Φ p a) := by
  have hΦ := h.cstar.1
  refine hom_induction (C := fun a => tauL Φ a = Φ.trace p (evL Φ p a)) ha (fun w hw => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_)
  · rw [tauL_wd, evL_wd, tau_of_valid h hw]
  · have e := Presentation.IsPlanar.trace_smul hΦ p 0 (0 : P p)
    rw [zero_smul, zero_mul] at e
    rw [map_zero, map_zero, e]
  · rw [map_add, map_add, Presentation.IsPlanar.trace_add hΦ, hx, hy]
  · rw [map_smul, map_smul, Presentation.IsPlanar.trace_smul hΦ, hx, smul_eq_mul]

/-- Isotopic tangles have the same trace. -/
theorem tau_isotopic (h : Std Φ δ) {p : ℕ} {w w' : List (Slice L)}
    (hw : IsotopicB false p p w w') (hv : Valid false p w p) : tau Φ w = tau Φ w' := by
  rw [tau_of_valid h hv, tau_of_valid h ((IsotopicB.valid_iff hw).1 hv), ev_isotopic Φ hw]

/-- The trace of a tangle on `p + 1` strings with its last string closed around the right is
`δ` times its trace. -/
theorem tau_closeRight (h : Std Φ δ) {p : ℕ} {w : List (Slice L)}
    (hw : Valid false (p + 1) w (p + 1)) :
    tau Φ (Slice.cap p :: (w ++ [Slice.cup p])) = (δ : ℂ) * tau Φ w := by
  have hc : Valid false p (Slice.cap p :: (w ++ [Slice.cup p])) p :=
    ⟨Nat.le_refl p, (hw.add_right 1).append ⟨Nat.le_refl (p + 2), rfl⟩⟩
  have e : TangleB.closure (p + 1) (TangleB.ofWord w hw) =
      TangleB.closure p (TangleB.ofWord _ hc) := rfl
  rw [tau_of_valid h hc, tau_of_valid h hw, ev_of_valid Φ hc, ev_of_valid Φ hw,
    Presentation.trace_toFun, Presentation.trace_toFun, h.loop]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rw [e, pow_succ, ← mul_assoc, ← mul_assoc, mul_comm (δ : ℂ), mul_assoc ((δ : ℂ)⁻¹ ^ p),
    mul_inv_cancel₀ h.delta_ne_zero, mul_one]

/-- The trace of a combination of tangles on `p + 1` strings with the last string closed
around the right is `δ` times its trace. -/
theorem tauL_closeRight (h : Std Φ δ) {p : ℕ} {a : V L} (ha : a ∈ Hom (p + 1) (p + 1)) :
    tauL Φ (WordCalc.wd [Slice.cap p] * a * WordCalc.wd [Slice.cup p]) = (δ : ℂ) * tauL Φ a := by
  refine hom_induction (C := fun a => tauL Φ (WordCalc.wd [Slice.cap p] * a *
    WordCalc.wd [Slice.cup p]) = (δ : ℂ) * tauL Φ a) ha (fun w hw => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_)
  · rw [← WordCalc.wd_append, ← WordCalc.wd_append, tauL_wd, tauL_wd]
    exact tau_closeRight h hw
  · rw [mul_zero, zero_mul, map_zero, mul_zero]
  · rw [mul_add, add_mul, map_add, map_add, hx, hy, mul_add]
  · rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

/-- The trace of the unit is `1`. -/
theorem tauL_one (h : Std Φ δ) : tauL Φ (1 : V L) = 1 := by
  have e : (1 : V L) = WordCalc.wd [] := rfl
  rw [e, tauL_wd, tau_of_valid h (show Valid false 0 ([] : List (Slice L)) 0 from rfl), ev_nil,
    Presentation.IsSpherical.trace_one h.spherical h.cstar.1]

/-- The trace of two lists of slices one above the other, in the two orders. -/
theorem tau_append_comm (h : Std Φ δ) {p q : ℕ} {w w' : List (Slice L)}
    (hw : Valid false p w q) (hw' : Valid false q w' p) :
    (δ : ℂ) ^ p * tau Φ (w ++ w') = (δ : ℂ) ^ q * tau Φ (w' ++ w) := by
  have e : TangleB.closure p (TangleB.ofWord (w ++ w') (hw.append hw')) =
      TangleB.closure q (TangleB.ofWord (w' ++ w) (hw'.append hw)) :=
    TangleB.closure_comp_comm (TangleB.ofWord w hw) (TangleB.ofWord w' hw')
  rw [tau_of_valid h (hw.append hw'), tau_of_valid h (hw'.append hw),
    ev_of_valid Φ (hw.append hw'), ev_of_valid Φ (hw'.append hw), Presentation.trace_toFun,
    Presentation.trace_toFun, h.loop]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rw [e, ← mul_assoc, ← mul_assoc, inv_pow, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero p h.delta_ne_zero),
    mul_inv_cancel₀ (pow_ne_zero q h.delta_ne_zero)]

/-- The trace is cyclic, up to powers of the loop parameter. -/
theorem tauL_mul_comm (h : Std Φ δ) {p q : ℕ} {a b : V L} (ha : a ∈ Hom p q)
    (hb : b ∈ Hom q p) : (δ : ℂ) ^ p * tauL Φ (a * b) = (δ : ℂ) ^ q * tauL Φ (b * a) := by
  refine hom_induction (C := fun a => (δ : ℂ) ^ p * tauL Φ (a * b) =
    (δ : ℂ) ^ q * tauL Φ (b * a)) ha (fun w hw => ?_) ?_ (fun x y hx hy => ?_)
    (fun c x hx => ?_)
  · refine hom_induction (C := fun b => (δ : ℂ) ^ p * tauL Φ (WordCalc.wd w * b) =
      (δ : ℂ) ^ q * tauL Φ (b * WordCalc.wd w)) hb (fun w' hw' => ?_) ?_ (fun x y hx hy => ?_)
      (fun c x hx => ?_)
    · rw [← WordCalc.wd_append, ← WordCalc.wd_append, tauL_wd, tauL_wd]
      exact tau_append_comm h hw hw'
    · rw [mul_zero, zero_mul]
      simp only [map_zero, mul_zero]
    · rw [mul_add, add_mul, map_add, map_add, mul_add, mul_add, hx, hy]
    · rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_left_comm, hx, mul_left_comm]
  · rw [mul_zero, zero_mul]
    simp only [map_zero, mul_zero]
  · rw [add_mul, mul_add, map_add, map_add, mul_add, mul_add, hx, hy]
  · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm, hx, mul_left_comm]

/-- The trace of the reflected list of slices is the conjugate of the trace. -/
theorem tau_starWord (h : Std Φ δ) (w : List (Slice L)) :
    tau Φ (starWord w) = conj (tau Φ w) := by
  by_cases hex : ∃ p, Valid false p w p
  · obtain ⟨p, hp⟩ := hex
    rw [tau_of_valid h hp, tau_of_valid h hp.star, ev_starWord Φ h,
      Presentation.IsCStar.trace_star h.cstar]
  · have hex' : ¬ ∃ p, Valid false p (starWord w) p := by
      rintro ⟨p, hp⟩
      have hp' := hp.star
      rw [starWord_involutive] at hp'
      exact hex ⟨p, hp'⟩
    rw [tau, tau, dif_neg hex, dif_neg hex', map_zero]

/-- The trace of the adjoint is the conjugate of the trace. -/
theorem tauL_starL (h : Std Φ δ) (a : V L) : tauL Φ (starL a) = conj (tauL Φ a) := by
  refine combination_induction (C := fun a => tauL Φ (starL a) = conj (tauL Φ a)) a
    (fun c w => ?_) ?_ (fun x y hx hy => ?_)
  · rw [starL_smul, starL_wd, map_smul, map_smul, tauL_wd, tauL_wd, tau_starWord h, smul_eq_mul,
      smul_eq_mul, map_mul]
  · rw [starL_zero, map_zero, map_zero]
  · rw [starL_add, map_add, map_add, hx, hy, map_add]

/-- The image of nested closed loops at the far left is a power of the loop parameter. -/
theorem evL_nestCaps_mul_nestCups (h : Std Φ δ) (p m : ℕ) :
    evL Φ p (WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m)) = (δ : ℂ) ^ m • 1 := by
  rw [← WordCalc.wd_append, evL_wd,
    ev_of_valid Φ ((valid_nestCaps false p m).append (valid_nestCups false p m)),
    Presentation.IsSpherical.toFun_nestCaps_nestCups h.spherical h.cstar.1, h.loop]

/-- The trace is positive on the combinations of tangles on `q` strings. -/
theorem tauL_mul_starL_nonneg_square (h : Std Φ δ) {q : ℕ} {b : V L} (hb : b ∈ Hom q q) :
    0 ≤ tauL Φ (b * starL b) := by
  rw [tauL_of_mem h (mul_mem_hom hb (starL_mem_hom hb)), evL_mul Φ hb (starL_mem_hom hb),
    evL_starL Φ h]
  obtain ⟨r, hr, e⟩ := Presentation.IsCStar.trace_star_mul_self h.cstar q
    (star (evL Φ q b))
  rw [star_star] at e
  rw [e]
  exact Complex.zero_le_real.mpr hr

/-- The trace is positive. -/
theorem tauL_mul_starL_nonneg (h : Std Φ δ) {p q : ℕ} {a : V L} (ha : a ∈ Hom p q) :
    0 ≤ tauL Φ (a * starL a) := by
  have hδ := h.delta_ne_zero
  have hΦ := h.cstar.1
  by_cases hpar : p % 2 = q % 2
  · rcases Nat.le_total p q with hpq | hqp
    · obtain ⟨m, rfl⟩ : ∃ m, q = p + (m + m) := ⟨(q - p) / 2, by omega⟩
      -- close the additional strings of the lower edge with nested cups
      have hC : (WordCalc.wd (nestCups m) : V L) ∈ Hom (p + (m + m)) p :=
        wd_mem_hom (valid_nestCups false p m)
      have hC' : (WordCalc.wd (nestCaps m) : V L) ∈ Hom p (p + (m + m)) :=
        wd_mem_hom (valid_nestCaps false p m)
      have hsa := starL_mem_hom ha
      have hsq := tauL_mul_starL_nonneg_square h (mul_mem_hom hC ha)
      have e1 : WordCalc.wd (nestCups m) * a * starL (WordCalc.wd (nestCups m) * a) =
          WordCalc.wd (nestCups m) * (a * starL a * WordCalc.wd (nestCaps m)) := by
        rw [starL_mul, starL_wd, starWord_nestCups]
        simp only [mul_assoc]
      have hX : a * starL a * WordCalc.wd (nestCaps m) ∈ Hom p (p + (m + m)) :=
        mul_mem_hom (mul_mem_hom ha hsa) hC'
      have cyc := tauL_mul_comm h hC hX
      have e2 : tauL Φ (a * starL a * WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m)) =
          (δ : ℂ) ^ m * tauL Φ (a * starL a) := by
        rw [mul_assoc, tauL_of_mem h (mul_mem_hom (mul_mem_hom ha hsa) (mul_mem_hom hC' hC)),
          evL_mul Φ (mul_mem_hom ha hsa) (mul_mem_hom hC' hC), evL_nestCaps_mul_nestCups h,
          mul_smul_comm, mul_one, Presentation.IsPlanar.trace_smul hΦ,
          ← tauL_of_mem h (mul_mem_hom ha hsa)]
      rw [e1] at hsq
      rw [e2] at cyc
      have key : tauL Φ (a * starL a) = ((δ ^ (p + (m + m)) / (δ ^ p * δ ^ m) : ℝ) : ℂ) *
          tauL Φ (WordCalc.wd (nestCups m) * (a * starL a * WordCalc.wd (nestCaps m))) := by
        push_cast
        rw [div_mul_eq_mul_div, cyc, ← mul_assoc,
          mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero p hδ) (pow_ne_zero m hδ))]
      rw [key]
      exact mul_nonneg (Complex.zero_le_real.mpr (by have := h.pos; positivity)) hsq
    · obtain ⟨m, rfl⟩ : ∃ m, p = q + (m + m) := ⟨(p - q) / 2, by omega⟩
      -- open additional strings at the lower edge with nested caps
      have hC : (WordCalc.wd (nestCups m) : V L) ∈ Hom (q + (m + m)) q :=
        wd_mem_hom (valid_nestCups false q m)
      have hC' : (WordCalc.wd (nestCaps m) : V L) ∈ Hom q (q + (m + m)) :=
        wd_mem_hom (valid_nestCaps false q m)
      have hsa := starL_mem_hom ha
      have hsq := tauL_mul_starL_nonneg_square h (mul_mem_hom ha hC')
      have e1 : a * WordCalc.wd (nestCaps m) * starL (a * WordCalc.wd (nestCaps m)) =
          a * (WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m) * starL a) := by
        rw [starL_mul, starL_wd, starWord_nestCaps]
        simp only [mul_assoc]
      have hLs : WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m) * starL a ∈
          Hom q (q + (m + m)) := mul_mem_hom (mul_mem_hom hC' hC) hsa
      have cyc1 := tauL_mul_comm h ha hLs
      have e2 : tauL Φ (WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m) * starL a * a) =
          (δ : ℂ) ^ m * tauL Φ (starL a * a) := by
        rw [mul_assoc, tauL_of_mem h (mul_mem_hom (mul_mem_hom hC' hC) (mul_mem_hom hsa ha)),
          evL_mul Φ (mul_mem_hom hC' hC) (mul_mem_hom hsa ha), evL_nestCaps_mul_nestCups h,
          smul_mul_assoc, one_mul, Presentation.IsPlanar.trace_smul hΦ,
          ← tauL_of_mem h (mul_mem_hom hsa ha)]
      have cyc2 := tauL_mul_comm h hsa ha
      rw [e1] at hsq
      rw [e2, mul_left_comm, cyc2] at cyc1
      have key : tauL Φ (a * starL a) = ((δ ^ m)⁻¹ : ℝ) *
          tauL Φ (a * (WordCalc.wd (nestCaps m) * WordCalc.wd (nestCups m) * starL a)) := by
        have h1 := mul_left_cancel₀ (pow_ne_zero (q + (m + m)) hδ)
          (cyc1.trans (mul_left_comm _ _ _))
        push_cast
        rw [h1, inv_mul_cancel_left₀ (pow_ne_zero m hδ)]
      rw [key]
      exact mul_nonneg (Complex.zero_le_real.mpr (by have := h.pos; positivity)) hsq
  · have e : a = 0 := hom_induction (C := fun a => a = 0) ha
      (fun w hw => absurd (mod_two_of_valid hw) hpar) rfl
      (fun x y hx hy => by rw [hx, hy, add_zero]) (fun c x hx => by rw [hx, smul_zero])
    rw [e, zero_mul, map_zero]

/-- The trace is faithful on the levels: a combination of tangles on `p` strings whose product
with its adjoint has trace zero has image zero. -/
theorem evL_eq_zero_of_tauL (h : Std Φ δ) {p : ℕ} {a : V L} (ha : a ∈ Hom p p)
    (h0 : tauL Φ (a * starL a) = 0) : evL Φ p a = 0 := by
  rw [tauL_of_mem h (mul_mem_hom ha (starL_mem_hom ha)), evL_mul Φ ha (starL_mem_hom ha),
    evL_starL Φ h] at h0
  have e := Presentation.IsCStar.eq_zero_of_trace_star_mul_self h.cstar p
    (star (evL Φ p a)) (by rw [star_star]; exact h0)
  exact star_eq_zero.mp e

/-- Strings closed around the right may be closed around the left: the trace of a combination
of tangles on `d + p` strings, `d` even, with its first `d` strings closed around the left. -/
theorem tauL_leftClose (h : Std Φ δ) {d p : ℕ} (hd : Even d) {T : V L}
    (hT : T ∈ Hom (d + p) (d + p)) :
    tauL Φ (WordCalc.wd (capsN 0 d) * shiftL d T * WordCalc.wd (cupsN 0 d)) =
      (δ : ℂ) ^ d * tauL Φ T := by
  have hsd := shade_false_of_even hd
  have hδ := h.delta_ne_zero
  refine hom_induction (C := fun T => tauL Φ (WordCalc.wd (capsN 0 d) * shiftL d T *
    WordCalc.wd (cupsN 0 d)) = (δ : ℂ) ^ d * tauL Φ T) hT (fun w hw => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_)
  · have hW' : Valid (shade false d) p (nestCaps d ++ (w.map (Slice.shift d) ++ nestCups d)) p :=
      (valid_nestCaps _ p d).append (((hw.shift_left d).cast (by omega) (by omega)).append
        (valid_nestCups _ p d))
    have hW : Valid false p (nestCaps d ++ (w.map (Slice.shift d) ++ nestCups d)) p := by
      rw [hsd] at hW'
      exact hW'
    have mixed := Presentation.IsSpherical.partitionFunction_closure_nestCaps h.spherical d p
      false w hw hW'
    have e := Φ.partitionFunction_closure_ofWord_congr hsd rfl rfl hW' hW
    rw [capsN_zero, cupsN_zero, shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append,
      List.append_assoc, tauL_wd, tauL_wd, tau_of_valid h hW, tau_of_valid h hw,
      ev_of_valid Φ hW, ev_of_valid Φ hw, Presentation.trace_toFun, Presentation.trace_toFun,
      h.loop]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at mixed e ⊢
    rw [mixed, e, ← mul_assoc, pow_add, ← mul_assoc, inv_pow, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero d hδ), one_mul]
  · simp only [map_zero, mul_zero, zero_mul]
  · rw [map_add, mul_add, add_mul, map_add, map_add, hx, hy, mul_add]
  · rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

/-- The trace does not change when a combination of tangles is moved an even number of strings
to the right. -/
theorem tauL_shiftL (h : Std Φ δ) {d p : ℕ} (hd : Even d) {a : V L} (ha : a ∈ Hom p p) :
    tauL Φ (shiftL d a) = tauL Φ a := by
  have hsd := shade_false_of_even hd
  refine hom_induction (C := fun a => tauL Φ (shiftL d a) = tauL Φ a) ha (fun t ht => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_)
  · have ht' : Valid false (d + p) (t.map (Slice.shift d)) (d + p) :=
      valid_map_shift hsd le_rfl ht
    rw [shiftL_wd, tauL_wd, tauL_wd, tau_of_valid h ht', tau_of_valid h ht, ev_of_valid Φ ht',
      ev_of_valid Φ ht]
    exact Presentation.IsSpherical.trace_toFun_map_shift h.spherical h.cstar.1 hsd ht ht'
  · rw [map_zero]
  · rw [map_add, map_add, map_add, hx, hy]
  · rw [map_smul, map_smul, map_smul, hx]

/-- The trace of a tangle on `k + 1` strings through the closure of its first two strings
around the left, one more string being added on its right. -/
theorem tau_leftClose_two (h : Std Φ δ) {k : ℕ} {w : List (Slice L)}
    (hw : Valid false (k + 1) w (k + 1)) :
    tau Φ (nestCaps 2 ++ (w.map (Slice.shift 2) ++ nestCups 2)) = (δ : ℂ) ^ 2 * tau Φ w := by
  have hw' : Valid false (2 + k) w (2 + k) := (hw.add_right 1).cast (by omega) (by omega)
  have e := tauL_leftClose h (d := 2) (p := k) ⟨1, rfl⟩ (wd_mem_hom hw')
  rwa [capsN_zero, cupsN_zero, shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append,
    List.append_assoc, tauL_wd, tauL_wd] at e

/-- The closure of the first string around the left behind a new first string preserves the
trace against tangles of the same form, on lists of slices. -/
theorem tau_capLeft_append_capLeft (h : Std Φ δ) {k : ℕ} {a b : List (Slice L)}
    (ha : Valid false (k + 1) a (k + 1)) (hb : Valid false (k + 1) b (k + 1)) :
    tau Φ (Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++
        Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1])) =
      (δ : ℂ) * tau Φ (Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++ a) := by
  have hδ := h.delta_ne_zero
  have hΦ := h.cstar.1
  have hCa := valid_capLeft ha
  have hCb := valid_capLeft hb
  have hW1 := hCb.append hCa
  have hW2 := hCb.append ha
  have s1 := tau_leftClose_two h hW1
  have s2 := tau_leftClose_two h hW2
  have hc2 : (nestCaps 2 : List (Slice L)) = [Slice.cap 0, Slice.cap 1] := rfl
  have hu2 : (nestCups 2 : List (Slice L)) = [Slice.cup 1, Slice.cup 0] := rfl
  have hsh : shade false 2 = false := rfl
  have hY1 : Valid false k (nestCaps 2 ++ ((Slice.cap 1 :: (b.map (Slice.shift 2) ++
      [Slice.cup 1]) ++ Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1])).map
        (Slice.shift 2) ++ nestCups 2)) k :=
    (valid_nestCaps false k 2).append ((valid_map_shift hsh (by omega) hW1).append
      (valid_nestCups false k 2))
  have hY2 : Valid false k (nestCaps 2 ++ ((Slice.cap 1 :: (b.map (Slice.shift 2) ++
      [Slice.cup 1]) ++ a).map (Slice.shift 2) ++ nestCups 2)) k :=
    (valid_nestCaps false k 2).append ((valid_map_shift hsh (by omega) hW2).append
      (valid_nestCups false k 2))
  -- the two closed tangles, with the loop of the first made visible
  have e₁ : nestCaps 2 ++ ((Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++
      Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1])).map (Slice.shift 2) ++
        nestCups 2) =
      [Slice.cap 0] ++ (([Slice.cap 0] : List (Slice L)).map (Slice.shift 1) ++
        (Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0]) ++
          Slice.cap 0 :: (a.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 3)) ++
        [Slice.cup 1, Slice.cup 0] := by
    rw [hc2, hu2]
    simp only [List.map_cons, List.map_append, List.map_nil, map_shift_map_shift,
      Slice.shift_cap, Slice.shift_cup, List.append_assoc, List.cons_append, List.nil_append]
  have h₁ := IsotopicB.interchange [Slice.cap 0]
    (show Valid (L := L) false 0 [Slice.cap 0] 2 from ⟨Nat.le_refl 0, rfl⟩)
    (Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0]) ++
      Slice.cap 0 :: (a.map (Slice.shift 1) ++ [Slice.cup 0])) 1 3 1 rfl rfl
    [Slice.cap 0] [Slice.cup 1, Slice.cup 0] (e₁ ▸ hY1)
  have e₂ : [Slice.cap 0] ++ ((Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0]) ++
        Slice.cap 0 :: (a.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 1) ++
        ([Slice.cap 0] : List (Slice L)).map (Slice.shift 1)) ++ [Slice.cup 1, Slice.cup 0] =
      (Slice.cap 0 :: (Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++
        Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1]))) ++
        [Slice.cap 1, Slice.cup 1] ++ [Slice.cup 0] := by
    simp only [List.map_cons, List.map_append, List.map_nil, map_shift_map_shift,
      Slice.shift_cap, Slice.shift_cup, List.append_assoc, List.cons_append, List.nil_append]
  rw [e₂] at h₁
  have e₃ : nestCaps 2 ++ ((Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++ a).map
      (Slice.shift 2) ++ nestCups 2) =
      [Slice.cap 0] ++ (([Slice.cap 0] : List (Slice L)).map (Slice.shift 1) ++
        (Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 3)) ++
        (a.map (Slice.shift 2) ++ [Slice.cup 1, Slice.cup 0]) := by
    rw [hc2, hu2]
    simp only [List.map_cons, List.map_append, List.map_nil, map_shift_map_shift,
      Slice.shift_cap, Slice.shift_cup, List.append_assoc, List.cons_append, List.nil_append]
  have h₂ := IsotopicB.interchange [Slice.cap 0]
    (show Valid (L := L) false 0 [Slice.cap 0] 2 from ⟨Nat.le_refl 0, rfl⟩)
    (Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0])) 1 3 1 rfl rfl
    [Slice.cap 0] (a.map (Slice.shift 2) ++ [Slice.cup 1, Slice.cup 0]) (e₃ ▸ hY2)
  have e₄ : [Slice.cap 0] ++ ((Slice.cap 0 :: (b.map (Slice.shift 1) ++ [Slice.cup 0])).map
        (Slice.shift 1) ++ ([Slice.cap 0] : List (Slice L)).map (Slice.shift 1)) ++
        (a.map (Slice.shift 2) ++ [Slice.cup 1, Slice.cup 0]) =
      (Slice.cap 0 :: (Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++
        Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1]))) ++ [Slice.cup 0] := by
    simp only [List.map_cons, List.map_append, List.map_nil, map_shift_map_shift,
      Slice.shift_cap, Slice.shift_cup, List.append_assoc, List.cons_append, List.nil_append]
  rw [e₄] at h₂
  have hv1 := (IsotopicB.valid_iff h₁).1 (e₁ ▸ hY1)
  have hv2 := (IsotopicB.valid_iff h₂).1 (e₃ ▸ hY2)
  have k1 : tau Φ (nestCaps 2 ++ ((Slice.cap 1 :: (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++
      Slice.cap 1 :: (a.map (Slice.shift 2) ++ [Slice.cup 1])).map (Slice.shift 2) ++
        nestCups 2)) = (δ : ℂ) * tau Φ (nestCaps 2 ++ ((Slice.cap 1 ::
          (b.map (Slice.shift 2) ++ [Slice.cup 1]) ++ a).map (Slice.shift 2) ++ nestCups 2)) := by
    rw [tau_of_valid h hY1, tau_of_valid h hY2, e₁, ev_isotopic Φ h₁, ev_loop Φ h hv1, e₃,
      ev_isotopic Φ h₂, Presentation.IsPlanar.trace_smul hΦ]
  rw [k1, s2] at s1
  have hδ2 : (δ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  exact mul_left_cancel₀ hδ2 (s1.symm.trans (mul_left_comm _ _ _))

/-- The closure of the first string around the left behind a new first string preserves the
trace against combinations of the same form: `δ⁻¹` times it is the expectation onto the
combinations whose first string is straight. -/
theorem tauL_capLeft (h : Std Φ δ) {k : ℕ} {a b : V L} (ha : a ∈ Hom (k + 1) (k + 1))
    (hb : b ∈ Hom (k + 1) (k + 1)) :
    tauL Φ (WordCalc.wd [Slice.cap 1] * shiftL 2 b * WordCalc.wd [Slice.cup 1] *
        (WordCalc.wd [Slice.cap 1] * shiftL 2 a * WordCalc.wd [Slice.cup 1])) =
      (δ : ℂ) * tauL Φ (WordCalc.wd [Slice.cap 1] * shiftL 2 b * WordCalc.wd [Slice.cup 1] *
        a) := by
  refine hom_induction (C := fun b => tauL Φ (WordCalc.wd [Slice.cap 1] * shiftL 2 b *
    WordCalc.wd [Slice.cup 1] * (WordCalc.wd [Slice.cap 1] * shiftL 2 a *
      WordCalc.wd [Slice.cup 1])) = (δ : ℂ) * tauL Φ (WordCalc.wd [Slice.cap 1] * shiftL 2 b *
        WordCalc.wd [Slice.cup 1] * a)) hb (fun w hw => ?_) ?_ (fun x y hx hy => ?_)
    (fun c x hx => ?_)
  · refine hom_induction (C := fun a => tauL Φ (WordCalc.wd [Slice.cap 1] *
      shiftL 2 (WordCalc.wd w) * WordCalc.wd [Slice.cup 1] * (WordCalc.wd [Slice.cap 1] *
        shiftL 2 a * WordCalc.wd [Slice.cup 1])) = (δ : ℂ) * tauL Φ (WordCalc.wd [Slice.cap 1] *
          shiftL 2 (WordCalc.wd w) * WordCalc.wd [Slice.cup 1] * a)) ha (fun w' hw' => ?_) ?_
      (fun x y hx hy => ?_) (fun c x hx => ?_)
    · simp only [shiftL_wd, ← WordCalc.wd_append, tauL_wd]
      exact tau_capLeft_append_capLeft h hw' hw
    · simp only [map_zero, mul_zero, zero_mul]
    · simp only [map_add, mul_add, add_mul, hx, hy]
    · simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx, smul_eq_mul]
      ring
  · simp only [map_zero, mul_zero, zero_mul]
  · simp only [map_add, mul_add, add_mul, hx, hy]
  · simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx, smul_eq_mul]
    ring

/-- A closed network on the right of `k` straight strings has a scalar image. -/
theorem exists_ev_map_shift_eq_smul_one (h : Std Φ δ) {k : ℕ} {n : List (Slice L)}
    (hn : Valid (shade false k) 0 n 0) : ∃ c : ℂ, ev Φ k (n.map (Slice.shift k)) = c • 1 := by
  have hv : Valid false k ([] ++ n.map (Slice.shift k) ++ []) k := by
    have := hn.shift (s := false) (i := k) 0
    rw [List.nil_append, List.append_nil]
    exact this
  have e := Presentation.IsPlanar.toFun_ofWord_network h.cstar.1 (k := k) (c := k) (i := k) rfl
    (u := []) (v := []) rfl rfl le_rfl hn hv
  have hv' : Valid false k (n.map (Slice.shift k)) k := by
    rw [List.nil_append, List.append_nil] at hv
    exact hv
  refine ⟨Φ.partitionFunction (shade false k) (MonoidAlgebra.of ℂ _ (TangleB.ofWord n hn)), ?_⟩
  rw [ev_of_valid Φ hv']
  refine Eq.trans ?_ (e.trans (congrArg _ (Φ.toFun_of_one k)))
  exact congrArg (fun T => Φ.toFun k (MonoidAlgebra.of ℂ _ T))
    (TangleB.ofWord_congr (by rw [List.nil_append, List.append_nil]) _ _)

/-- Every element of a level is bounded: for a combination `b` of tangles on `q` strings there
are a number `C ≥ 0` and a combination `c` with `C - b⋆ b = c⋆ c` in the `q`-th level. -/
theorem exists_bound_hom (h : Std Φ δ) {q : ℕ} {b : V L} (hb : b ∈ Hom q q) :
    ∃ (C : ℝ) (c : V L), 0 ≤ C ∧ c ∈ Hom q q ∧
      evL Φ q ((C : ℂ) • (1 : V L) - starL b * b) = evL Φ q (starL c * c) := by
  have hΦ := h.cstar.1
  have : Module.Finite ℂ (P q) := h.cstar.2.1 q
  obtain ⟨C, c', hC, e⟩ := exists_smul_one_sub_star_mul_self_eq
    (Presentation.IsPlanar.traceLinear hΦ q)
    (fun a => by
      obtain ⟨r, hr, e⟩ := Presentation.IsCStar.trace_star_mul_self h.cstar q a
      rw [Presentation.IsPlanar.traceLinear_apply, e]
      exact Complex.zero_le_real.mpr hr)
    (fun a ha => Presentation.IsCStar.eq_zero_of_trace_star_mul_self h.cstar q a ha)
    (evL Φ q b)
  obtain ⟨c, hc, rfl⟩ := exists_mem_hom_evL_eq Φ q c'
  refine ⟨C, c, hC, hc, ?_⟩
  have e1 : evL Φ q (1 : V L) = 1 := by
    have e' : (1 : V L) = WordCalc.wd [] := rfl
    rw [e', evL_wd, ev_nil]
  rw [map_sub, map_smul, e1, evL_mul Φ (starL_mem_hom hb) hb, evL_mul Φ (starL_mem_hom hc) hc,
    evL_starL Φ h, evL_starL Φ h]
  exact e

/-- The loop parameter is at least `1`. -/
theorem one_le_delta (h : Std Φ δ) : 1 ≤ δ := by
  have hΦ := h.cstar.1
  have hδ := h.delta_ne_zero
  -- the tangle `E`: a cup above a cap on two strings
  have hE : Valid (L := L) false 2 [Slice.cup 0, Slice.cap 0] 2 := valid_cup_cap false le_rfl
  -- its trace is `δ⁻¹`
  have hcl : Valid (L := L) false 1 [Slice.cap 1, Slice.cup 0, Slice.cap 0, Slice.cup 1] 1 :=
    ⟨Nat.le_refl 1, (hE.add_right 1).append ⟨Nat.le_refl 3, rfl⟩⟩
  have t1 : tau Φ ([Slice.cap 1, Slice.cup 0, Slice.cap 0, Slice.cup 1] : List (Slice L)) =
      (δ : ℂ) * tau Φ ([Slice.cup 0, Slice.cap 0] : List (Slice L)) := tau_closeRight h hE
  have i1 : IsotopicB (L := L) false 1 1
      ([] ++ [Slice.cap 1, Slice.cup 0] ++ [Slice.cap 0, Slice.cup 1])
      ([] ++ [Slice.cap 0, Slice.cup 1]) := IsotopicB.of_snake ⟨0, Or.inr rfl⟩ hcl
  have hcl2 : Valid (L := L) false 1 ([] ++ [Slice.cap 0, Slice.cup 1] ++ []) 1 :=
    (IsotopicB.valid_iff i1).1 hcl
  have i2 : IsotopicB (L := L) false 1 1 ([] ++ [Slice.cap 0, Slice.cup 1] ++ []) ([] ++ []) :=
    IsotopicB.of_snake ⟨0, Or.inl rfl⟩ hcl2
  have t2 : tau Φ ([Slice.cap 1, Slice.cup 0, Slice.cap 0, Slice.cup 1] : List (Slice L)) = 1 :=
    (tau_isotopic h i1 hcl).trans ((tau_isotopic h i2 hcl2).trans
      ((tauL_wd Φ []).symm.trans (tauL_one h)))
  have tE : Φ.trace 2 (ev Φ 2 [Slice.cup 0, Slice.cap 0]) = (δ : ℂ)⁻¹ := by
    rw [← tau_of_valid h hE]
    rw [t2] at t1
    exact eq_inv_of_mul_eq_one_right t1.symm
  -- `E * E = δ E` and `E` is self-adjoint
  have hEE : ev Φ 2 ([Slice.cup 0, Slice.cap 0] : List (Slice L)) *
      ev Φ 2 [Slice.cup 0, Slice.cap 0] = (δ : ℂ) • ev Φ 2 [Slice.cup 0, Slice.cap 0] := by
    rw [← ev_append Φ hE hE]
    exact ev_loop Φ h (u := [Slice.cup 0]) (w := [Slice.cap 0]) (hE.append hE)
  have hEs : star (ev Φ 2 ([Slice.cup 0, Slice.cap 0] : List (Slice L))) =
      ev Φ 2 [Slice.cup 0, Slice.cap 0] := (ev_starWord Φ h 2 _).symm
  -- the complement of the projection `δ⁻¹ E` has non-negative trace
  obtain ⟨r, hr, e⟩ := Presentation.IsCStar.trace_star_mul_self h.cstar 2
    (1 - (δ : ℂ)⁻¹ • ev Φ 2 ([Slice.cup 0, Slice.cap 0] : List (Slice L)))
  have hcc : star ((δ : ℂ)⁻¹) = (δ : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hxx : ((δ : ℂ)⁻¹ • ev Φ 2 ([Slice.cup 0, Slice.cap 0] : List (Slice L))) *
      ((δ : ℂ)⁻¹ • ev Φ 2 [Slice.cup 0, Slice.cap 0]) =
      (δ : ℂ)⁻¹ • ev Φ 2 [Slice.cup 0, Slice.cap 0] := by
    rw [smul_mul_smul_comm, hEE, smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
  have e1 : star (1 - (δ : ℂ)⁻¹ • ev Φ 2 ([Slice.cup 0, Slice.cap 0] : List (Slice L))) *
      (1 - (δ : ℂ)⁻¹ • ev Φ 2 [Slice.cup 0, Slice.cap 0]) =
      1 + (-(δ : ℂ)⁻¹) • ev Φ 2 [Slice.cup 0, Slice.cap 0] := by
    rw [star_sub, star_one, star_smul, hcc, hEs]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hxx, sub_self, sub_zero]
    rw [neg_smul, sub_eq_add_neg]
  rw [e1, Presentation.IsPlanar.trace_add hΦ, Presentation.IsPlanar.trace_smul hΦ, tE,
    Presentation.IsSpherical.trace_one h.spherical hΦ] at e
  have e' : (1 : ℂ) + -(δ : ℂ)⁻¹ * (δ : ℂ)⁻¹ = ((r : ℝ) : ℂ) := e
  have e2 : ((r : ℝ) : ℂ) = ((1 - δ⁻¹ * δ⁻¹ : ℝ) : ℂ) := by
    rw [← e']
    push_cast
    ring
  have e3 : r = 1 - δ⁻¹ * δ⁻¹ := Complex.ofReal_injective e2
  have h1 : δ⁻¹ * δ⁻¹ ≤ 1 := by linarith
  have h2 : δ⁻¹ ≤ 1 := by
    by_contra hcon
    have h3 : 1 < δ⁻¹ := not_le.mp hcon
    nlinarith
  exact (inv_le_one₀ h.pos).mp h2

end PlanarAlgebraB.GJS
