/-
A periodic local homeomorphism of the upper half-space that folds a horoball onto itself.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A folded horoball

The cubic `w ↦ w³ - 3w` is a local homeomorphism away from `±1` and already maps the simply
connected region `{x + i y | y < |x² - 1|}` onto `ℂ`.  Reading that region as the plane and
composing with `z ↦ exp (2 π i z)` gives a surjective local homeomorphism of the plane with period
one.  Applied to the horizontal coordinate it is a local homeomorphism `foldDev` of the upper
half-space, invariant under the translation by one, that maps the horoball of height one onto
itself although it is injective on no nonempty set invariant under this translation.

* `Hyperbolic.foldDev`: the map.
* `Hyperbolic.isLocalHomeomorph_foldDev`, `Hyperbolic.foldDev_add_intCast`,
  `Hyperbolic.image_foldDev_horoball_one`, `Hyperbolic.not_injOn_foldDev`: its properties.
-/

open Complex Topology

noncomputable section

namespace Hyperbolic

/-! ### The parameter of the region below the graph of `|x² - 1|` -/

/-- The parametrization `x + i s ↦ x + i (|x² - 1| - exp (-s))` of the region
`{x + i y | y < |x² - 1|}` by the plane. -/
def foldRegion (w : ℂ) : ℂ :=
  ⟨w.re, |w.re ^ 2 - 1| - Real.exp (-w.im)⟩

/-- The parametrization of the region as a partial homeomorphism. -/
def foldRegionHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := foldRegion
  invFun w := ⟨w.re, -Real.log (|w.re ^ 2 - 1| - w.im)⟩
  source := Set.univ
  target := {w | w.im < |w.re ^ 2 - 1|}
  map_source' w _ := by simp [foldRegion, Real.exp_pos]
  map_target' _ _ := Set.mem_univ _
  left_inv' w _ := by simp [foldRegion]
  right_inv' w hw := by
    have h : 0 < |w.re ^ 2 - 1| - w.im := sub_pos.2 hw
    simp [foldRegion, Real.exp_log h]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_im (((continuous_re.pow 2).sub continuous_const).abs)
  continuousOn_toFun := by
    have h : Continuous fun w : ℂ =>
        (w.re : ℂ) + (|w.re ^ 2 - 1| - Real.exp (-w.im) : ℝ) * I := by fun_prop
    exact h.continuousOn.congr fun w _ => Complex.mk_eq_add_mul_I _ _
  continuousOn_invFun := by
    have h : ContinuousOn (fun w : ℂ => (w.re : ℂ) + (-Real.log (|w.re ^ 2 - 1| - w.im) : ℝ) * I)
        {w | w.im < |w.re ^ 2 - 1|} :=
      ContinuousOn.add (by fun_prop) ((continuous_ofReal.comp_continuousOn
        ((ContinuousOn.log (by fun_prop) fun w hw => (sub_pos.2 hw).ne').neg)).mul
          continuousOn_const)
    exact h.congr fun w _ => Complex.mk_eq_add_mul_I _ _

/-- The parametrization of the region avoids `1` and `-1`. -/
theorem foldRegion_sq_ne_one (w : ℂ) : foldRegion w ^ 2 ≠ 1 := by
  intro h
  have hlt : (foldRegion w).im < |(foldRegion w).re ^ 2 - 1| :=
    foldRegionHomeomorph.map_source (Set.mem_univ w)
  have h1 : foldRegion w = 1 ∨ foldRegion w = -1 := sq_eq_one_iff.1 h
  rcases h1 with h1 | h1 <;> simp [h1] at hlt

/-! ### The cubic on the region -/

/-- The cubic `w ↦ w³ - 3w` maps every plane neighbourhood of a point other than `±1`
homeomorphically. -/
theorem isLocalHomeomorph_cubic_foldRegion :
    IsLocalHomeomorph fun w : ℂ => foldRegion w ^ 3 - 3 * foldRegion w := by
  intro w
  have h0 : (3 : ℂ) * foldRegion w ^ 2 - 3 ≠ 0 := fun h =>
    foldRegion_sq_ne_one w (by linear_combination h / 3)
  have hd : HasStrictDerivAt (fun u : ℂ => u ^ 3 - 3 * u) (3 * foldRegion w ^ 2 - 3)
      (foldRegion w) := by
    simpa using (hasStrictDerivAt_pow 3 (foldRegion w)).fun_sub
      ((hasStrictDerivAt_id (foldRegion w)).const_mul (3 : ℂ))
  have he := hd.hasStrictFDerivAt_equiv h0
  refine ⟨foldRegionHomeomorph.trans (he.toOpenPartialHomeomorph _), ⟨Set.mem_univ w, ?_⟩, ?_⟩
  · exact he.mem_toOpenPartialHomeomorph_source
  · funext u
    rfl

/-- The cubic maps the region onto the plane, and each value is taken at a point other than the
origin of the parameter. -/
theorem exists_cubic_foldRegion_eq (c : ℂ) :
    ∃ w : ℂ, w ≠ 0 ∧ foldRegion w ^ 3 - 3 * foldRegion w = c := by
  suffices h : ∃ r : ℂ, r ≠ 0 ∧ r.im < |r.re ^ 2 - 1| ∧ r ^ 3 - 3 * r = c by
    obtain ⟨r, hr0, hr, hc⟩ := h
    obtain ⟨w, -, hw⟩ : ∃ w ∈ foldRegionHomeomorph.source, foldRegionHomeomorph w = r :=
      ⟨_, foldRegionHomeomorph.map_target hr, foldRegionHomeomorph.right_inv hr⟩
    have hw' : foldRegion w = r := hw
    exact ⟨w, fun h => hr0 (by simp [← hw', h, foldRegion, Complex.ext_iff]), by rw [hw', hc]⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 3 - 3 * r = c := by
    open Polynomial in
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 3 - C (3 : ℂ) * X - C c : ℂ[X])
      (by rw [show (X ^ 3 - C (3 : ℂ) * X - C c : ℂ[X]).degree = 3 by compute_degree!]; decide)
    exact ⟨r, by simpa [sub_eq_zero] using hr⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (3 - 3 * r ^ 2 / 4) two_pos
  have ha : (-r / 2 + d) ^ 3 - 3 * (-r / 2 + d) = c := by
    linear_combination hr + (-3 * r / 2 + d) * hd
  have hb : (-r / 2 - d) ^ 3 - 3 * (-r / 2 - d) = c := by
    linear_combination hr + (-3 * r / 2 - d) * hd
  -- The three roots have sum zero and sum of squares six.
  set a := -r / 2 + d with ha'
  set b := -r / 2 - d with hb'
  have hsum : r + a + b = 0 := by rw [ha', hb']; ring
  have hsq : r ^ 2 + a ^ 2 + b ^ 2 = 6 := by
    rw [ha', hb']
    linear_combination 2 * hd
  have key : ∀ u : ℂ, u ^ 3 - 3 * u = c → u.im < 0 ∨ (u.im = 0 ∧ 1 < u.re ^ 2) →
      ∃ r : ℂ, r ≠ 0 ∧ r.im < |r.re ^ 2 - 1| ∧ r ^ 3 - 3 * r = c := by
    rintro u hu (h | ⟨h, h1⟩)
    · exact ⟨u, fun h0 => by simp [h0] at h, h.trans_le (abs_nonneg _), hu⟩
    · refine ⟨u, fun h0 => by simp [h0] at h1; linarith, ?_, hu⟩
      rw [h]
      exact abs_pos.2 (by linarith)
  have him := congrArg Complex.im hsum
  have hre := congrArg Complex.re hsq
  simp only [add_im, zero_im] at him
  simp only [add_re, pow_two, mul_re] at hre
  norm_num at hre
  by_cases h1 : r.im < 0
  · exact key r hr (Or.inl h1)
  by_cases h2 : a.im < 0
  · exact key a ha (Or.inl h2)
  by_cases h3 : b.im < 0
  · exact key b hb (Or.inl h3)
  have e1 : r.im = 0 := by linarith
  have e2 : a.im = 0 := by linarith
  have e3 : b.im = 0 := by linarith
  rw [e1, e2, e3] at hre
  by_cases k1 : 1 < r.re ^ 2
  · exact key r hr (Or.inr ⟨e1, k1⟩)
  by_cases k2 : 1 < a.re ^ 2
  · exact key a ha (Or.inr ⟨e2, k2⟩)
  exact key b hb (Or.inr ⟨e3, by nlinarith⟩)

/-! ### The periodic map -/

/-- The periodic surjective local homeomorphism of the plane: the cubic at the point of the region
with parameter `exp (2 π i z)`. -/
def foldPlane (z : ℂ) : ℂ :=
  foldRegion (Complex.exp (2 * Real.pi * I * z)) ^ 3 -
    3 * foldRegion (Complex.exp (2 * Real.pi * I * z))

/-- The map `foldPlane` is a local homeomorphism. -/
theorem isLocalHomeomorph_foldPlane : IsLocalHomeomorph foldPlane :=
  isLocalHomeomorph_cubic_foldRegion.comp (isLocalHomeomorph_cexp.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi * I : ℂ) Complex.two_pi_I_ne_zero).isLocalHomeomorph)

/-- The map `foldPlane` is surjective. -/
theorem surjective_foldPlane : Function.Surjective foldPlane := fun c => by
  obtain ⟨w, hw, hc⟩ := exists_cubic_foldRegion_eq c
  refine ⟨Complex.log w / (2 * Real.pi * I), ?_⟩
  rw [foldPlane, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hw, hc]

/-- The local homeomorphism `(z, t) ↦ (foldPlane z, t)` of the upper half-space. -/
def foldDev (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk (foldPlane p.z) p.t p.t_pos

/-- The map `foldDev` is a local homeomorphism. -/
theorem isLocalHomeomorph_foldDev : IsLocalHomeomorph foldDev := by
  have h1 : IsLocalHomeomorph fun q : ℂ × ℝ => (foldPlane q.1, q.2) := by
    intro q
    obtain ⟨e, he, hfe⟩ := isLocalHomeomorph_foldPlane q.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, Set.mem_univ _⟩, ?_⟩
    funext x
    rw [hfe]
    rfl
  have h2 : IsLocalHomeomorph (UpperHalfSpace.coords ∘ foldDev) :=
    h1.comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
  refine h2.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph ?_
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  exact h2.continuous

/-- The map `foldDev` is invariant under the translations by the integers. -/
theorem foldDev_add_intCast (n : ℤ) (p : UpperHalfSpace) :
    foldDev (UpperHalfSpace.mk (p.z + n) p.t p.t_pos) = foldDev p := by
  refine UpperHalfSpace.ext ?_ rfl
  show foldPlane (p.z + n) = foldPlane p.z
  rw [foldPlane, foldPlane, mul_add, Complex.exp_add, mul_comm (2 * Real.pi * I : ℂ) n,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The map `foldDev` maps the horoball of height one about the point at infinity onto itself. -/
theorem image_foldDev_horoball_one : foldDev '' horoball 1 = horoball 1 := by
  have h1 : horoball 1 = {p : UpperHalfSpace | 1 < p.t} := by simp [horoball]
  rw [h1]
  ext q
  refine ⟨fun ⟨p, hp, hpq⟩ => hpq ▸ hp, fun hq => ?_⟩
  obtain ⟨z, hz⟩ := surjective_foldPlane q.z
  exact ⟨UpperHalfSpace.mk z q.t q.t_pos, hq, UpperHalfSpace.ext hz rfl⟩

/-- The map `foldDev` is injective on no nonempty set that the translation by one maps into
itself. -/
theorem not_injOn_foldDev {N : Set UpperHalfSpace} (hN : N.Nonempty)
    (hinv : ∀ p ∈ N, UpperHalfSpace.mk (p.z + ((1 : ℤ) : ℂ)) p.t p.t_pos ∈ N) :
    ¬ Set.InjOn foldDev N := by
  obtain ⟨p, hp⟩ := hN
  intro h
  have h1 := congrArg UpperHalfSpace.z (h (hinv p hp) hp (foldDev_add_intCast 1 p))
  simp at h1

end Hyperbolic
