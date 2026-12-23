import Canon.Lemmas.Braid.ClosedBraid.PathLoop

/-!
# Closed braids with a depth profile, and changes of the page

The closed braid of a word runs through the geometric braid of the word once in every turn around
the axis, the depth in the braid being proportional to the angle. This file replaces the
proportional depth by an arbitrary profile, a smooth function of the angle of one turn that is at
most `0` before the turn and at least the length of the word after it, and shows that the loops of
configurations of all profiles are homotopic. It also shows that an affine change of the
coordinates of the page, joined to the identity by a segment of invertible maps, gives a homotopic
loop.

## Main definitions

* `Kontsevich.Plat.profileStrand w D k θ`: the point of the picture plane of the strand that
  starts in the slot `k`, at the angle `θ`, when the depth in the braid follows the profile `D`
  in every turn.

## Main results

* `Kontsevich.Plat.contDiff_monodromyExtend_param`: the extension by monodromy of a family that
  depends smoothly on a parameter is smooth in the parameter and the angle.
* `Kontsevich.Plat.isConfLoop_profile`: the loop of configurations of a profile.
* `Kontsevich.Plat.confHomotopic_profile`: the loops of two profiles are homotopic.
* `Kontsevich.Plat.confHomotopic_strandPos_profile`: the loop of the closed braid of a word is
  homotopic to the loop of any profile.
* `Kontsevich.Plat.confHomotopic_affine`: an affine change of the page.
-/

open scoped ContDiff

open Braid

noncomputable section

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-- The extension by monodromy of a family of functions that depends smoothly on a parameter,
whose members are constant before the angle `0` and after the angle `2π`, with values that do not
depend on the parameter and fit under the monodromy, is smooth in the parameter and the angle
together. -/
theorem contDiff_monodromyExtend_param {A : Type*} {π : Equiv.Perm A} {g : ℝ → A → ℝ → ℝ}
    (hg : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 a p.2) (i : A → ℝ)
    (h0 : ∀ u a, ∀ θ ≤ 0, g u a θ = i a) (h1 : ∀ u a θ, 2 * Real.pi ≤ θ → g u a θ = i (π a))
    (a : A) : ContDiff ℝ ∞ fun p : ℝ × ℝ => monodromyExtend π (g p.1) a p.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, θ₀⟩
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨hk1, hk2⟩ := (turns_eq_iff (θ := θ₀) (k := turns θ₀)).1 rfl
  set k := turns θ₀ with hk
  have hmem : {p : ℝ × ℝ | p.2 ∈ Set.Ioo (((k : ℝ) - 1) * (2 * Real.pi))
      ((k + 1) * (2 * Real.pi))} ∈ nhds (u₀, θ₀) :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) hk2)
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      g p.1 ((π ^ (k - 1)) a) (p.2 - (k - 1) * (2 * Real.pi)) +
        g p.1 ((π ^ k) a) (p.2 - k * (2 * Real.pi)) - i ((π ^ k) a) :=
    (((hg _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add
      ((hg _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))).sub contDiff_const
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with p hp
  exact monodromyExtend_eq_of_mem_Ioo i (h0 p.1) (h1 p.1) a k hp

/-! ### The strands of a closed braid with a depth profile -/

/-- The point `x + y i` of the picture plane of the strand that starts in the slot `k`, at the
angle `θ`, when the geometric braid of the word `w` is performed once in every turn around the
axis and the depth in the braid, at the angle `s` of a turn, is `D s`. After each full turn the
strand goes on from the slot in which it arrived. -/
def profileStrand (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  strand w ((strandPerm w ^ turns θ) k) (D (θ - turns θ * (2 * Real.pi)))

/-- After a full turn a strand goes on as the strand of the slot in which it has arrived. -/
theorem profileStrand_add_two_pi (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (k : Fin n)
    (θ : ℝ) : profileStrand w D k (θ + 2 * Real.pi) = profileStrand w D (strandPerm w k) θ := by
  unfold profileStrand
  rw [turns_add_two_pi, zpow_add_one, Equiv.Perm.mul_apply]
  congr 2
  push_cast
  ring

/-- At every angle distinct strands are at distinct points. -/
theorem profileStrand_injective (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (θ : ℝ) :
    Function.Injective fun k => profileStrand w D k θ := fun _ _ h =>
  (strandPerm w ^ turns θ).injective (strand_injective w _ h)

/-- In the turn number `j` the strand from the slot `k` is the strand of the geometric braid from
the slot in which it starts this turn, at the depth given by the profile. -/
theorem profileStrand_of_mem_Ico (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (k : Fin n) (j : ℤ)
    {θ : ℝ} (h0 : j * (2 * Real.pi) ≤ θ) (h1 : θ < (j + 1) * (2 * Real.pi)) :
    profileStrand w D k θ = strand w ((strandPerm w ^ j) k) (D (θ - j * (2 * Real.pi))) := by
  unfold profileStrand
  rw [turns_eq_iff.2 ⟨h0, h1⟩]

/-- The real part of a point of a strand lies between `0` and `n - 1`. -/
theorem profileStrand_re_mem (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (k : Fin n) (θ : ℝ) :
    0 ≤ (profileStrand w D k θ).re ∧ (profileStrand w D k θ).re ≤ (n : ℝ) - 1 :=
  strand_re_mem w _ _

/-- The imaginary part of a point of a strand lies between `-1 / 2` and `1 / 2`. -/
theorem profileStrand_abs_im_le (w : List (Fin (n - 1) × Bool)) (D : ℝ → ℝ) (k : Fin n)
    (θ : ℝ) : |(profileStrand w D k θ).im| ≤ 1 / 2 :=
  strand_abs_im_le w _ _

section Profile

variable (w : List (Fin (n - 1) × Bool)) {D D' : ℝ → ℝ}

/-- **The loop of configurations of a depth profile.** If the profile `D` is smooth, at most `0`
before the turn and at least the length of the word after it, the strands at the distance
`n - x` from the axis and at the height `-y`, where `x + y i` is the point of
`profileStrand w D`, form a loop of configurations whose monodromy is the permutation of the
strands of the word. -/
theorem isConfLoop_profile (hD : ContDiff ℝ ∞ D) (h0 : ∀ s ≤ 0, D s ≤ 0)
    (h1 : ∀ s, 2 * Real.pi ≤ s → (w.length : ℝ) ≤ D s) :
    IsConfLoop (strandPerm w) (fun k θ => (n : ℝ) - (profileStrand w D k θ).re)
      (fun k θ => -(profileStrand w D k θ).im) where
  contDiff_r k := by
    refine contDiff_monodromyExtend (π := strandPerm w)
      (g := fun a s => (n : ℝ) - (strand w a (D s)).re) (fun a => ?_)
      (fun a => (n : ℝ) - (a.val : ℝ)) (fun a s hs => ?_) (fun a s hs => ?_) k
    · exact contDiff_const.sub (Complex.reCLM.contDiff.comp ((contDiff_strand w a).comp hD))
    · rw [strand_of_nonpos w a (h0 s hs), Complex.natCast_re]
    · rw [strand_of_length_le w a (h1 s hs), Complex.natCast_re]
  contDiff_z k := by
    refine contDiff_monodromyExtend (π := strandPerm w)
      (g := fun a s => -(strand w a (D s)).im) (fun a => ?_)
      (fun _ => (0 : ℝ)) (fun a s hs => ?_) (fun a s hs => ?_) k
    · exact (Complex.imCLM.contDiff.comp ((contDiff_strand w a).comp hD)).neg
    · rw [strand_of_nonpos w a (h0 s hs), Complex.natCast_im, neg_zero]
    · rw [strand_of_length_le w a (h1 s hs), Complex.natCast_im, neg_zero]
  pos k θ := by
    have := (profileStrand_re_mem w D k θ).2
    linarith
  inj θ a b hr hz := by
    refine profileStrand_injective w D θ (Complex.ext ?_ ?_)
    · simpa using hr
    · simpa using hz
  shift_r k θ := by rw [profileStrand_add_two_pi]
  shift_z k θ := by rw [profileStrand_add_two_pi]

/-- **The profile does not matter.** The loops of configurations of two depth profiles are
homotopic: the segment between the profiles consists of profiles. -/
theorem confHomotopic_profile (hD : ContDiff ℝ ∞ D) (h0 : ∀ s ≤ 0, D s ≤ 0)
    (h1 : ∀ s, 2 * Real.pi ≤ s → (w.length : ℝ) ≤ D s) (hD' : ContDiff ℝ ∞ D')
    (h0' : ∀ s ≤ 0, D' s ≤ 0) (h1' : ∀ s, 2 * Real.pi ≤ s → (w.length : ℝ) ≤ D' s) :
    ConfHomotopic (strandPerm w) (fun k θ => (n : ℝ) - (profileStrand w D k θ).re)
      (fun k θ => -(profileStrand w D k θ).im)
      (fun k θ => (n : ℝ) - (profileStrand w D' k θ).re)
      (fun k θ => -(profileStrand w D' k θ).im) := by
  -- the profiles of the segment, the time being slowed down so that it stays in `[0, 1]`
  set E : ℝ → ℝ → ℝ := fun u s => D s + Real.smoothTransition u * (D' s - D s) with hE
  have hEs : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 :=
    (hD.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hD'.comp contDiff_snd).sub (hD.comp contDiff_snd)))
  have hE0 : ∀ u, ∀ s ≤ 0, E u s ≤ 0 := by
    intro u s hs
    have ha := Real.smoothTransition.nonneg u
    have hb := Real.smoothTransition.le_one u
    have hc := h0 s hs
    have hd := h0' s hs
    simp only [hE]
    nlinarith
  have hE1 : ∀ u s, 2 * Real.pi ≤ s → (w.length : ℝ) ≤ E u s := by
    intro u s hs
    have ha := Real.smoothTransition.nonneg u
    have hb := Real.smoothTransition.le_one u
    have hc := h1 s hs
    have hd := h1' s hs
    simp only [hE]
    nlinarith
  have hEu : ∀ u, ContDiff ℝ ∞ (E u) := fun u =>
    hEs.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun u k θ => (n : ℝ) - (profileStrand w (E u) k θ).re,
    fun u k θ => -(profileStrand w (E u) k θ).im, fun k => ?_, fun k => ?_,
    fun u _ => isConfLoop_profile w (hEu u) (hE0 u) (hE1 u), ?_, ?_, ?_, ?_⟩
  · refine contDiff_monodromyExtend_param
      (g := fun u a s => (n : ℝ) - (strand w a (E u s)).re) (fun a => ?_)
      (fun a => (n : ℝ) - (a.val : ℝ)) (fun u a s hs => ?_) (fun u a s hs => ?_) k
    · exact contDiff_const.sub (Complex.reCLM.contDiff.comp ((contDiff_strand w a).comp hEs))
    · rw [strand_of_nonpos w a (hE0 u s hs), Complex.natCast_re]
    · rw [strand_of_length_le w a (hE1 u s hs), Complex.natCast_re]
  · refine contDiff_monodromyExtend_param
      (g := fun u a s => -(strand w a (E u s)).im) (fun a => ?_)
      (fun _ => (0 : ℝ)) (fun u a s hs => ?_) (fun u a s hs => ?_) k
    · exact (Complex.imCLM.contDiff.comp ((contDiff_strand w a).comp hEs)).neg
    · rw [strand_of_nonpos w a (hE0 u s hs), Complex.natCast_im, neg_zero]
    · rw [strand_of_length_le w a (hE1 u s hs), Complex.natCast_im, neg_zero]
  · have : E 0 = D := by
      funext s
      simp [hE, Real.smoothTransition.zero]
    simp only [this]
  · have : E 0 = D := by
      funext s
      simp [hE, Real.smoothTransition.zero]
    simp only [this]
  · have : E 1 = D' := by
      funext s
      simp [hE, Real.smoothTransition.one]
    simp only [this]
  · have : E 1 = D' := by
      funext s
      simp [hE, Real.smoothTransition.one]
    simp only [this]

/-- **The loop of a closed braid is homotopic to the loop of any depth profile.** -/
theorem confHomotopic_strandPos_profile (hD : ContDiff ℝ ∞ D) (h0 : ∀ s ≤ 0, D s ≤ 0)
    (h1 : ∀ s, 2 * Real.pi ≤ s → (w.length : ℝ) ≤ D s) :
    ConfHomotopic (strandPerm w) (fun k θ => (ClosedBraid.strandPos w k θ).1)
      (fun k θ => (ClosedBraid.strandPos w k θ).2)
      (fun k θ => (n : ℝ) - (profileStrand w D k θ).re)
      (fun k θ => -(profileStrand w D k θ).im) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hΛ : (w.length : ℝ) ≤ (w.length : ℝ) + 1 := by linarith
  have hΛ0 : (0 : ℝ) < (w.length : ℝ) + 1 := by linarith
  have key := confHomotopic_strandPos_pathLoop w hΛ hΛ0
  have hlin : ContDiff ℝ ∞ fun s : ℝ => ((w.length : ℝ) + 1) * (s / (2 * Real.pi)) :=
    contDiff_const.mul (contDiff_id.div_const _)
  refine key.trans (confHomotopic_profile w hlin (fun s hs => ?_) (fun s hs => ?_) hD h0 h1)
  · exact mul_nonpos_of_nonneg_of_nonpos hΛ0.le (div_nonpos_of_nonpos_of_nonneg hs hpi.le)
  · have : 1 ≤ s / (2 * Real.pi) := (one_le_div hpi).2 hs
    nlinarith

end Profile

/-! ### Affine changes of the page -/

/-- **An affine change of the page.** Let the coordinates `(r, z)` of the page of a loop of
configurations be replaced by `(a r + b z + e, c r + d z + g)`. If all maps of the segment from
the identity to the linear part of this map are invertible and the new radii are positive, the
new loop is homotopic to the old one. -/
theorem confHomotopic_affine {A : Type*} {π : Equiv.Perm A} {r z : A → ℝ → ℝ}
    (h : IsConfLoop π r z) (a b c d e g : ℝ)
    (hdet : ∀ u ∈ Set.Icc (0 : ℝ) 1, ((1 - u) + u * a) * ((1 - u) + u * d) - u * b * (u * c) ≠ 0)
    (hpos : ∀ k θ, 0 < a * r k θ + b * z k θ + e) :
    ConfHomotopic π r z (fun k θ => a * r k θ + b * z k θ + e)
      (fun k θ => c * r k θ + d * z k θ + g) := by
  refine ⟨fun u k θ => (1 - u) * r k θ + u * (a * r k θ + b * z k θ + e),
    fun u k θ => (1 - u) * z k θ + u * (c * r k θ + d * z k θ + g), fun k => ?_, fun k => ?_,
    fun u hu => ⟨fun k => ?_, fun k => ?_, fun k θ => ?_, fun θ k l hr hz => ?_, fun k θ => ?_,
      fun k θ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hr := (h.contDiff_r k).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hz := (h.contDiff_z k).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact ((contDiff_const.sub contDiff_fst).mul hr).add
      (contDiff_fst.mul (((contDiff_const.mul hr).add (contDiff_const.mul hz)).add contDiff_const))
  · have hr := (h.contDiff_r k).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hz := (h.contDiff_z k).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact ((contDiff_const.sub contDiff_fst).mul hz).add
      (contDiff_fst.mul (((contDiff_const.mul hr).add (contDiff_const.mul hz)).add contDiff_const))
  · exact (contDiff_const.mul (h.contDiff_r k)).add (contDiff_const.mul
      (((contDiff_const.mul (h.contDiff_r k)).add (contDiff_const.mul (h.contDiff_z k))).add
        contDiff_const))
  · exact (contDiff_const.mul (h.contDiff_z k)).add (contDiff_const.mul
      (((contDiff_const.mul (h.contDiff_r k)).add (contDiff_const.mul (h.contDiff_z k))).add
        contDiff_const))
  · have h1 := h.pos k θ
    have h2 := hpos k θ
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      simpa using h1
    · have := mul_pos h0 h2
      have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
      linarith
  · -- the differences of the old coordinates solve a linear system with nonzero determinant
    have hdet' := hdet u hu
    set x := r k θ - r l θ with hx
    set y := z k θ - z l θ with hy
    have e1 : ((1 - u) + u * a) * x + u * b * y = 0 := by
      simp only at hr
      rw [hx, hy]
      linarith
    have e2 : u * c * x + ((1 - u) + u * d) * y = 0 := by
      simp only at hz
      rw [hx, hy]
      linarith
    have hx0 : (((1 - u) + u * a) * ((1 - u) + u * d) - u * b * (u * c)) * x = 0 := by
      linear_combination ((1 - u) + u * d) * e1 - u * b * e2
    have hy0 : (((1 - u) + u * a) * ((1 - u) + u * d) - u * b * (u * c)) * y = 0 := by
      linear_combination ((1 - u) + u * a) * e2 - u * c * e1
    have hx1 : x = 0 := (mul_eq_zero.1 hx0).resolve_left hdet'
    have hy1 : y = 0 := (mul_eq_zero.1 hy0).resolve_left hdet'
    exact h.inj θ k l (sub_eq_zero.1 hx1) (sub_eq_zero.1 hy1)
  · simp only [h.shift_r, h.shift_z]
  · simp only [h.shift_r, h.shift_z]
  · funext k θ; simp
  · funext k θ; simp
  · funext k θ; simp
  · funext k θ; simp

end Plat

end Kontsevich

end
