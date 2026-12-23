/-
The conjugacy class of the closed braid of a word.
-/
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Links2.ClosedGeometricBraid.Curve
import Canon.Published2.ClosedGeometricBraid
import Canon.Published3.Braid.ClosedBraid

/-!
# The conjugacy class of the closed braid of a word

A loop of configurations `r`, `z` of the open half-plane, with the radius `r` and the height `z`, is
a closed braid in the solid torus with the strands `z + i log r`.  For the closed braid of a word
this is in the conjugacy class of the braid of the word, and every closed braid is a deformation of
one of these.

## Main results

* `Published2.ClosedGeometricBraid.Represents.of_deformation`: a deformation through closed braids
  does not change the conjugacy class.
* `Published2.ClosedGeometricBraid.Represents.iff_isConj`: the braids of a closed braid form one
  conjugacy class.
* `Published2.ClosedGeometricBraid.represents_strandPos`: the closed braid of a word.
* `Published2.ClosedGeometricBraid.exists_word`: every closed braid is, up to a deformation and the
  numbering of its strands, the closed braid of a word, and in the conjugacy class of this word.
-/

open Function UnorderedConfigurationSpace MulOpposite
open Braid (IsConfLoop ConfHomotopic strandPerm)
open Braid.ClosedBraid (strandPos isConfLoop_strandPos strandPos_of_mem_Icc)
open Checks.GeometricBraid
open scoped unitInterval

noncomputable section

namespace Published2.ClosedGeometricBraid

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- **A deformation through closed braids** does not change the conjugacy class. -/
theorem Represents.of_deformation {Y : I → Fin n → ℝ → ℂ}
    (hc : ∀ a, Continuous fun p : I × ℝ => Y p.1 a p.2)
    (hinj : ∀ u θ, Injective fun a => Y u a θ)
    (hπ : ∀ u a θ, Y u a (θ + 2 * Real.pi) = Y u (π a) θ) {β : Braid.BraidGroup n}
    (h : Represents (Y 0) β) : Represents (Y 1) β := by
  obtain ⟨γ₀, γ₁, hγ, h0, h1⟩ := exists_homotopic_curves hc hinj hπ
  obtain ⟨e, γ, he, hr, hγY⟩ := h
  obtain rfl : γ = γ₀ := curve_ext fun θ => by
    obtain ⟨_, h⟩ := hγY θ
    rw [h, h0]
  exact ⟨e, γ₁, he, hr.of_homotopic hγ, fun θ => ⟨hinj 1 θ, h1 θ⟩⟩

/-- The conjugacy class does not depend on the numbering of the strands. -/
theorem Represents.comp_equiv {Y : Fin n → ℝ → ℂ} {β : Braid.BraidGroup n} (h : Represents Y β)
    (f : Fin n ≃ Fin n) : Represents (fun a => Y (f a)) β := by
  obtain ⟨e, γ, he, hr, hγ⟩ := h
  refine ⟨e, γ, he, hr, fun θ => ?_⟩
  obtain ⟨hi, h⟩ := hγ θ
  exact ⟨hi.comp f.injective, h.trans (mk_eq_mk_iff.2 ⟨f, rfl⟩)⟩

/-- A loop of configurations `r`, `z` of the half-plane, drawn in the plane with the coordinates `g
u r` and `z` for injective functions `g u`, is deformed when `u` runs from `0` to `1`. -/
theorem Represents.of_injOn {r z : Fin n → ℝ → ℝ} (h : IsConfLoop π r z) {g : I → ℝ → ℝ}
    (hg : ∀ u, Set.InjOn (g u) (Set.Ioi 0))
    (hc : ContinuousOn (fun p : I × ℝ => g p.1 p.2) (Set.univ ×ˢ Set.Ioi 0))
    {β : Braid.BraidGroup n}
    (h0 : Represents (fun a θ => (g 0 (r a θ) : ℂ) + z a θ * Complex.I) β) :
    Represents (fun a θ => (g 1 (r a θ) : ℂ) + z a θ * Complex.I) β := by
  refine Represents.of_deformation (π := π)
    (Y := fun u a θ => (g u (r a θ) : ℂ) + z a θ * Complex.I) (fun a => ?_) (fun u θ a b hab => ?_)
    (fun u a θ => by simp only [h.shift_r, h.shift_z]) h0
  · have h1 : Continuous fun p : I × ℝ => g p.1 (r a p.2) :=
      hc.comp_continuous (continuous_fst.prodMk ((h.contDiff_r a).continuous.comp continuous_snd))
        fun p => ⟨trivial, h.pos a p.2⟩
    have h2 : Continuous fun p : I × ℝ => z a p.2 := (h.contDiff_z a).continuous.comp continuous_snd
    exact (Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  · have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact h.inj θ a b (hg u (h.pos a θ) (h.pos b θ) hre) him

/-- A closed braid may be turned about the core of the solid torus. -/
theorem Represents.const_mul {Y : Fin n → ℝ → ℂ} (hc : ∀ a, Continuous (Y a))
    (hπ : ∀ a θ, Y a (θ + 2 * Real.pi) = Y (π a) θ) (φ : ℝ) {β : Braid.BraidGroup n}
    (h : Represents Y β) : Represents (fun a θ => Complex.exp (φ * Complex.I) * Y a θ) β := by
  have hinj : ∀ θ, Injective fun a => Y a θ := fun θ => by
    obtain ⟨_, _, _, _, h⟩ := h
    exact (h θ).1
  have key := Represents.of_deformation (π := π)
    (Y := fun u a θ => Complex.exp ((u : ℝ) * φ * Complex.I) * Y a θ) (β := β)
    (fun a => ?_) (fun u θ a b hab => hinj θ (mul_left_cancel₀ (Complex.exp_ne_zero _) hab))
    (fun u a θ => by simp only [hπ]) (by simpa using h)
  · simpa using key
  · have := hc a
    fun_prop

/-- The points `n + 1 - r + i z` of the closed braid of a word are in the conjugacy class of the
word. -/
theorem represents_strandPos_aux (w : List (Fin (n - 1) × Bool)) :
    Represents (fun a θ => (((n : ℝ) + 1 - (strandPos w a θ).1 : ℝ) : ℂ) +
      (strandPos w a θ).2 * Complex.I) (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have h := isConfLoop_strandPos w
  have hinj : ∀ θ, Injective fun a => (((n : ℝ) + 1 - (strandPos w a θ).1 : ℝ) : ℂ) +
      (strandPos w a θ).2 * Complex.I := fun θ a b hab => by
    have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact h.inj θ a b (by linarith) him
  have hc : ∀ a, Continuous fun θ => (((n : ℝ) + 1 - (strandPos w a θ).1 : ℝ) : ℂ) +
      (strandPos w a θ).2 * Complex.I := fun a => by
    have h1 : Continuous fun θ => (strandPos w a θ).1 := (h.contDiff_r a).continuous
    have h2 : Continuous fun θ => (strandPos w a θ).2 := (h.contDiff_z a).continuous
    fun_prop
  obtain ⟨γ, -, -, hγ, -⟩ := exists_homotopic_curves (π := strandPerm w)
    (Y := fun _ a θ => (((n : ℝ) + 1 - (strandPos w a θ).1 : ℝ) : ℂ) +
      (strandPos w a θ).2 * Complex.I) (fun a => (hc a).comp continuous_snd) (fun _ => hinj)
    fun _ a θ => by
      rw [show (strandPos w a (θ + 2 * Real.pi)).1 = _ from h.shift_r a θ,
        show (strandPos w a (θ + 2 * Real.pi)).2 = _ from h.shift_z a θ]
  obtain ⟨e, he, hw⟩ := exists_isHalfTwistIso n
  refine ⟨e, γ, he, ?_, fun θ => ⟨hinj θ, hγ θ⟩⟩
  rw [hw w, unop_op]
  refine FundamentalGroup.representsLoop_fromPath _ γ fun t => ?_
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hγ]
  refine congrArg mk (Subtype.ext (funext fun a => ?_))
  show (((n : ℝ) + 1 - (strandPos w a (2 * Real.pi * t)).1 : ℝ) : ℂ) +
    (strandPos w a (2 * Real.pi * t)).2 * Complex.I = place (Braid.strand w a (w.length * t))
  rw [strandPos_of_mem_Icc w a (by have := t.2.1; positivity)
    (mul_le_of_le_one_right hpi.le t.2.2), mul_div_cancel_left₀ _ hpi.ne']
  refine Complex.ext ?_ ?_ <;> simp [Braid.ClosedBraid.pagePos, place]
  ring

/-- **The closed braid of a word**, with the strands `z + i log r`, is in the conjugacy class of the
braid of the word. -/
theorem represents_strandPos (w : List (Fin (n - 1) × Bool)) :
    Represents (fun a θ => ((strandPos w a θ).2 : ℂ) + Real.log (strandPos w a θ).1 * Complex.I)
      (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have h := isConfLoop_strandPos w
  have h1 : Represents (fun a θ => ((-Real.log (strandPos w a θ).1 : ℝ) : ℂ) +
      (strandPos w a θ).2 * Complex.I) (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
    have key := Represents.of_injOn h
      (g := fun u r => (1 - (u : ℝ)) * ((n : ℝ) + 1 - r) + u * -Real.log r) (fun u => ?_) ?_
      (β := Braid.BraidGroup.mk n (FreeGroup.mk w)) (by simpa using represents_strandPos_aux w)
    · simpa using key
    · refine StrictAntiOn.injOn fun r hr s hs hrs => ?_
      have hlog := Real.log_lt_log hr hrs
      rcases eq_or_lt_of_le u.2.1 with hu | hu
      · simp only [← hu]
        linarith
      · have h2 := mul_lt_mul_of_pos_left hlog hu
        have h3 := mul_le_mul_of_nonneg_left hrs.le (sub_nonneg.2 u.2.2)
        linarith
    · refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop) (ContinuousOn.neg ?_))
      exact continuousOn_snd.log fun p hp => (Set.mem_Ioi.1 hp.2).ne'
  have h2 := Represents.const_mul (π := strandPerm w) (fun a => ?_) (fun a θ => ?_)
    (-(Real.pi / 2)) h1
  · convert h2 using 3 with a θ
    have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_mul_I]
      simp
    rw [hexp]
    push_cast
    linear_combination ((strandPos w a θ).2 : ℂ) * Complex.I_sq
  · have h3 : Continuous fun θ => Real.log (strandPos w a θ).1 :=
      (h.contDiff_r a).continuous.log fun θ => (h.pos a θ).ne'
    have h4 : Continuous fun θ => (strandPos w a θ).2 := (h.contDiff_z a).continuous
    fun_prop
  · rw [show (strandPos w a (θ + 2 * Real.pi)).1 = _ from h.shift_r a θ,
      show (strandPos w a (θ + 2 * Real.pi)).2 = _ from h.shift_z a θ]

/-- **The braids of a closed braid** form one conjugacy class. -/
theorem Represents.iff_isConj {Y : Fin n → ℝ → ℂ} {β β' : Braid.BraidGroup n} (h : Represents Y β) :
    Represents Y β' ↔ IsConj β β' := by
  obtain ⟨e, γ, he, hr, hγ⟩ := h
  rw [isConj_iff_isConj_unop e, ← hr.iff_isConj]
  constructor
  · rintro ⟨e', γ', he', hr', hγ'⟩
    obtain rfl := eq_of_isHalfTwistIso he he'
    obtain rfl : γ = γ' := curve_ext fun θ => by
      obtain ⟨_, h⟩ := hγ θ
      obtain ⟨_, h'⟩ := hγ' θ
      rw [h, h']
    exact hr'
  · exact fun hr' => ⟨e, γ, he, hr', hγ⟩

/-- **Every closed braid** can be deformed, after a renumbering of its strands, into the closed
braid of a word, and it is in the conjugacy class of the braid of this word. -/
theorem exists_word (B : Published3.ClosedBraid n) :
    ∃ (f : Fin n ≃ Fin n) (w : List (Fin (n - 1) × Bool)),
      (f.symm.trans B.perm).trans f = strandPerm w ∧
      ConfHomotopic (strandPerm w) (fun b θ => Real.exp (B.strand (f.symm b) θ).im)
        (fun b θ => (B.strand (f.symm b) θ).re) (fun k θ => (strandPos w k θ).1)
        (fun k θ => (strandPos w k θ).2) ∧
      Represents B.strand (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have hc : IsConfLoop B.perm (fun a θ => Real.exp (B.strand a θ).im)
      (fun a θ => (B.strand a θ).re) :=
    { contDiff_r := fun a => (Complex.imCLM.contDiff.comp (B.contDiff_strand a)).exp
      contDiff_z := fun a => Complex.reCLM.contDiff.comp (B.contDiff_strand a)
      pos := fun _ _ => Real.exp_pos _
      inj := fun θ a b hr hz => B.injective_strand θ (Complex.ext hz (Real.exp_injective hr))
      shift_r := fun a θ => by rw [B.strand_add_two_pi]
      shift_z := fun a θ => by rw [B.strand_add_two_pi] }
  obtain ⟨f, w, hw, hh⟩ := Braid.ClosedBraid.exists_confHomotopic_strandPos hc
  refine ⟨f, w, hw, hh, ?_⟩
  obtain ⟨R, Z, hR, hZ, hRZ, hR0, hZ0, hR1, hZ1⟩ := hh
  have hu : ∀ u : I, 1 - (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 u.2.2, sub_le_self _ u.2.1⟩
  have key := Represents.of_deformation (π := strandPerm w)
    (Y := fun u a θ => (Z (1 - (u : ℝ)) a θ : ℂ) + Real.log (R (1 - (u : ℝ)) a θ) * Complex.I)
    (β := Braid.BraidGroup.mk n (FreeGroup.mk w)) (fun a => ?_) (fun u θ a b hab => ?_)
    (fun u a θ => by simp only [(hRZ _ (hu u)).shift_r, (hRZ _ (hu u)).shift_z]) ?_
  · have h1 := key.comp_equiv f
    simp only [Set.Icc.coe_one, sub_self, hR0, hZ0, Equiv.symm_apply_apply, Real.log_exp] at h1
    simpa only [Complex.re_add_im] using h1
  · have hs : Continuous fun p : I × ℝ => (1 - (p.1 : ℝ), p.2) := by fun_prop
    have h1 : Continuous fun p : I × ℝ => Z (1 - (p.1 : ℝ)) a p.2 := (hZ a).continuous.comp hs
    have h2 : Continuous fun p : I × ℝ => Real.log (R (1 - (p.1 : ℝ)) a p.2) :=
      ((hR a).continuous.comp hs).log fun p => ((hRZ _ (hu p.1)).pos a p.2).ne'
    fun_prop
  · have hre := congrArg Complex.re hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    exact (hRZ _ (hu u)).inj θ a b
      (Real.log_injOn_pos ((hRZ _ (hu u)).pos a θ) ((hRZ _ (hu u)).pos b θ) him) hre
  · simpa only [Set.Icc.coe_zero, sub_zero, hR1, hZ1] using represents_strandPos w

end Published2.ClosedGeometricBraid
