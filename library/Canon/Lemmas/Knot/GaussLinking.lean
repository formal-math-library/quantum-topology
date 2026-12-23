/-
The Gauss linking integral of two closed curves in Euclidean 3-space, its invariance along smooth
families of disjoint closed curves, and its values on the standard circles.
-/
import Canon.Lemmas.Analysis.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Knot.StandardCurves

/-!
# The Gauss linking integral of closed curves in `ℝ³`

For two curves `c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)` of period `2π`,
`Knot.linkingIntegral c₁ c₂` is their Gauss linking integral (`4π` times the linking number when the
curves are disjoint and closed).

Everything here is stated for plain curves and plain families of curves, with no reference to the
type of links, so that it can be used to test the notions of link and of isotopy:

* `Knot.linkingIntegral_eq_of_contMDiff_family`: the integral of two members `i ≠ j` of a family of
  `n` curves is constant along a smooth family in which distinct members stay disjoint;
* `Knot.exists_int_linkingIntegral`: the integral of two disjoint continuously differentiable
  closed curves is an integer multiple of `4π`;
* `Knot.linkingIntegral_symm`, `Knot.linkingIntegral_comp_neg_left`,
  `Knot.linkingIntegral_comp_neg_right`, `Knot.linkingIntegral_comp_cond`,
  `Knot.linkingIntegral_mirror`: behaviour under exchange of the curves, reversal of a curve and
  reflection of space;
* `Knot.linkingIntegral_xyCircle`, `Knot.linkingIntegral_unlinkCurve`: coplanar circles have
  integral `0`;
* `Knot.linkingIntegral_hopfCurve`: the two circles of the Hopf link have integral `-4π`.
* `Knot.linkingIntegral_unknotCurve_twistedCurve_neg`: the plane unit circle and a curve that
  winds once around it have negative integral.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The three coordinates of a point of Euclidean 3-space, as a continuous linear map to
`ℝ × ℝ × ℝ`. -/
def coords3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

theorem coords3_apply (x : EuclideanSpace ℝ (Fin 3)) : coords3 x = (x 0, x 1, x 2) := rfl

/-- A point of Euclidean 3-space is determined by its three coordinates. -/
theorem coords3_injective : Function.Injective coords3 := by
  intro x y h
  simp only [coords3_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The Gauss linking integral of two closed curves of period `2π` in Euclidean 3-space: the
integral over `[0, 2π]²` of `det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³`. -/
def linkingIntegral (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  GaussLinking.gaussLinking (2 * Real.pi) (fun s => coords3 (c₁ s)) (fun t => coords3 (c₂ t))

/-! ### Invariance along a family -/

/-- The Gauss linking integral is constant along a twice continuously differentiable family of
pairs of disjoint closed curves of period `2π`. -/
theorem linkingIntegral_eq_of_contDiff_family {g₁ g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2)
    (hp₁ : ∀ u, Function.Periodic (g₁ u) (2 * Real.pi))
    (hp₂ : ∀ u, Function.Periodic (g₂ u) (2 * Real.pi))
    (hne : ∀ u s t, g₁ u s ≠ g₂ u t) (u u' : ℝ) :
    linkingIntegral (g₁ u) (g₂ u) = linkingIntegral (g₁ u') (g₂ u') :=
  GaussLinking.gaussLinking_eq_of_smooth_family
    (g₁ := fun u s => coords3 (g₁ u s)) (g₂ := fun u t => coords3 (g₂ u t))
    (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun u s => congrArg coords3 (hp₁ u s)) (fun u t => congrArg coords3 (hp₂ u t))
    (fun u s t h => hne u s t (coords3_injective h)) u u'

/-- The Gauss linking integral of two distinct members of a family of `n` closed curves is
constant along a smooth family in which distinct members stay disjoint.  The smoothness hypothesis
is joint smoothness, as a map between manifolds, in the parameter of the family and the parameter
of the curve. -/
theorem linkingIntegral_eq_of_contMDiff_family {n : ℕ}
    {F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j) {i j : Fin n} (hij : i ≠ j) (u u' : ℝ) :
    linkingIntegral (F u i) (F u j) = linkingIntegral (F u' i) (F u' j) := by
  have key : ∀ k : Fin n, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 k p.2 := by
    intro k
    have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        fun p : ℝ × ℝ => F p.1 k p.2 := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hF k
    exact (contMDiff_iff_contDiff.1 h₁).of_le ENat.LEInfty.out
  exact linkingIntegral_eq_of_contDiff_family (g₁ := fun u => F u i) (g₂ := fun u => F u j)
    (key i) (key j) (fun u => hper u i) (fun u => hper u j)
    (fun u s t h => hij (hinj u i j s t h)) u u'

/-! ### Integrality -/

/-- The Gauss linking integral of two disjoint continuously differentiable closed curves of period
`2π` is an integer multiple of `4π`. -/
theorem exists_int_linkingIntegral {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    ∃ k : ℤ, linkingIntegral c₁ c₂ = 4 * Real.pi * k :=
  GaussLinking.exists_int_gaussLinking (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun s => congrArg coords3 (hp₁ s)) (fun t => congrArg coords3 (hp₂ t))
    fun s t h => hne s t (coords3_injective h)

/-! ### Symmetries -/

/-- The Gauss linking integral of two disjoint continuously differentiable curves is symmetric in
the two curves. -/
theorem linkingIntegral_symm {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ 1 c₁)
    (h₂ : ContDiff ℝ 1 c₂) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    linkingIntegral c₁ c₂ = linkingIntegral c₂ c₁ :=
  GaussLinking.gaussLinking_symm (by positivity) (coords3.contDiff.comp h₁)
    (coords3.contDiff.comp h₂) fun s t h => hne s t (coords3_injective h)

/-- Running the first curve backwards changes the sign of the Gauss linking integral. -/
theorem linkingIntegral_comp_neg_left {c₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (hp : Function.Periodic c₁ (2 * Real.pi)) :
    linkingIntegral (fun s => c₁ (-s)) c₂ = -linkingIntegral c₁ c₂ :=
  GaussLinking.gaussLinking_comp_neg_left (c₁ := fun s => coords3 (c₁ s)) _
    fun s => congrArg coords3 (hp s)

/-- Running the second curve backwards changes the sign of the Gauss linking integral. -/
theorem linkingIntegral_comp_neg_right (c₁ : ℝ → EuclideanSpace ℝ (Fin 3))
    {c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (hp : Function.Periodic c₂ (2 * Real.pi)) :
    linkingIntegral c₁ (fun t => c₂ (-t)) = -linkingIntegral c₁ c₂ :=
  GaussLinking.gaussLinking_comp_neg_right (c₂ := fun t => coords3 (c₂ t)) _
    fun t => congrArg coords3 (hp t)

/-- Reversing the first curve if `b₁` is true and the second curve if `b₂` is true multiplies the
Gauss linking integral by the product of the corresponding signs. -/
theorem linkingIntegral_comp_cond {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (b₁ b₂ : Bool) :
    linkingIntegral (fun s => c₁ (bif b₁ then -s else s)) (fun t => c₂ (bif b₂ then -t else t)) =
      (bif b₁ then -1 else 1) * (bif b₂ then -1 else 1) * linkingIntegral c₁ c₂ := by
  have hp₁' : Function.Periodic (fun s => c₁ (-s)) (2 * Real.pi) := by
    intro s
    show c₁ (-(s + 2 * Real.pi)) = c₁ (-s)
    rw [neg_add, ← sub_eq_add_neg]
    exact hp₁.sub_eq (-s)
  cases b₁ <;> cases b₂ <;>
    simp only [cond_true, cond_false, linkingIntegral_comp_neg_left _ hp₁,
      linkingIntegral_comp_neg_right _ hp₂] <;> ring

/-- Reversing some of the two curves does not change the absolute value of the Gauss linking
integral. -/
theorem abs_linkingIntegral_comp_cond {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (b₁ b₂ : Bool) :
    |linkingIntegral (fun s => c₁ (bif b₁ then -s else s))
        (fun t => c₂ (bif b₂ then -t else t))| = |linkingIntegral c₁ c₂| := by
  rw [linkingIntegral_comp_cond hp₁ hp₂]
  cases b₁ <;> cases b₂ <;> simp

/-- Reflecting both curves in the plane `z = 0` changes the sign of the Gauss linking integral. -/
theorem linkingIntegral_mirror (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    linkingIntegral (fun s => !₂[c₁ s 0, c₁ s 1, -c₁ s 2])
      (fun t => !₂[c₂ t 0, c₂ t 1, -c₂ t 2]) = -linkingIntegral c₁ c₂ := by
  have h : ∀ x : EuclideanSpace ℝ (Fin 3),
      coords3 !₂[x 0, x 1, -x 2] = GaussLinking.reflection (coords3 x) := by
    intro x
    simp [coords3_apply, GaussLinking.reflection_apply]
  unfold linkingIntegral
  simp only [h]
  exact GaussLinking.gaussLinking_reflection _ _ _

/-! ### Values on the standard circles -/

/-- Two horizontal unit circles have Gauss linking integral `0`. -/
theorem linkingIntegral_xyCircle (c d : ℝ) : linkingIntegral (xyCircle c) (xyCircle d) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun _ => rfl) (fun _ => rfl)

/-- Any two of the standard coplanar circles have Gauss linking integral `0`. -/
theorem linkingIntegral_unlinkCurve (i j : ℕ) :
    linkingIntegral (unlinkCurve i) (unlinkCurve j) = 0 :=
  linkingIntegral_xyCircle _ _

/-- The Gauss linking integral of the two circles of the Hopf link, in their standard order, in
coordinates. -/
theorem linkingIntegral_hopfCurve_zero_one_eq :
    linkingIntegral (hopfCurve 0) (hopfCurve 1) =
      GaussLinking.gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
        (fun t => (1 + Real.cos t, 0, Real.sin t)) := by
  have h₀ : (fun s => coords3 (hopfCurve 0 s)) = fun s => (Real.cos s, Real.sin s, 0) := by
    funext s
    simp [coords3_apply, hopfCurve]
  have h₁ : (fun t => coords3 (hopfCurve 1 t)) = fun t => (1 + Real.cos t, 0, Real.sin t) := by
    funext t
    simp [coords3_apply, hopfCurve]
  unfold linkingIntegral
  rw [h₀, h₁]

/-- The two circles of the Hopf link, in their standard order, have negative Gauss linking
integral. -/
theorem linkingIntegral_hopfCurve_zero_one : linkingIntegral (hopfCurve 0) (hopfCurve 1) < 0 := by
  rw [linkingIntegral_hopfCurve_zero_one_eq]
  exact GaussLinking.gaussLinking_hopf_neg

/-- The Gauss linking integral of the two circles of the Hopf link does not depend on their
order. -/
theorem linkingIntegral_hopfCurve_eq {i j : Fin 2} (hij : i ≠ j) :
    linkingIntegral (hopfCurve i) (hopfCurve j) = linkingIntegral (hopfCurve 0) (hopfCurve 1) := by
  have hne : ∀ s t, hopfCurve 0 s ≠ hopfCurve 1 t := fun s t h => by
    simpa using (hopfCurve_injective h).1
  have hsymm : linkingIntegral (hopfCurve 1) (hopfCurve 0) =
      linkingIntegral (hopfCurve 0) (hopfCurve 1) :=
    (linkingIntegral_symm ((contDiff_hopfCurve 0).of_le ENat.LEInfty.out)
      ((contDiff_hopfCurve 1).of_le ENat.LEInfty.out) hne).symm
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · exact hsymm
  · exact absurd rfl hij

/-- The two circles of the Hopf link, in either order, have negative Gauss linking integral. -/
theorem linkingIntegral_hopfCurve_neg {i j : Fin 2} (hij : i ≠ j) :
    linkingIntegral (hopfCurve i) (hopfCurve j) < 0 := by
  rw [linkingIntegral_hopfCurve_eq hij]
  exact linkingIntegral_hopfCurve_zero_one

/-- The Gauss linking integral of the two circles of the Hopf link, in either order, is exactly
`-4π`. -/
theorem linkingIntegral_hopfCurve {i j : Fin 2} (hij : i ≠ j) :
    linkingIntegral (hopfCurve i) (hopfCurve j) = -(4 * Real.pi) := by
  rw [linkingIntegral_hopfCurve_eq hij, linkingIntegral_hopfCurve_zero_one_eq]
  exact GaussLinking.gaussLinking_hopf_eq

/-- The plane unit circle and the vertical unit circle through its centre have negative Gauss
linking integral. -/
theorem linkingIntegral_unknotCurve_xzCircle_one : linkingIntegral unknotCurve (xzCircle 1) < 0 := by
  rw [← hopfCurve_zero, ← hopfCurve_one]
  exact linkingIntegral_hopfCurve_zero_one

/-! ### A curve that winds once around the plane unit circle -/

/-- The closed curve `t ↦ ((1 + ε cos t) cos t, (1 + ε cos t) sin t, ε sin t)`, which winds once
around the plane unit circle at distance `ε` while going once along it. -/
def twistedCurve (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + ε * Real.cos t) * Real.cos t, (1 + ε * Real.cos t) * Real.sin t, ε * Real.sin t]

/-- The curves `twistedCurve ε` depend smoothly on `ε` and the parameter together, also when `ε`
is a smooth function of another variable. -/
theorem contDiff_twistedCurve {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => twistedCurve (e p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => e p.1 := he.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.add (h1.mul hc)).mul hc
  · exact (contDiff_const.add (h1.mul hc)).mul hs
  · exact h1.mul hs

/-- The curve `twistedCurve ε` has period `2π`. -/
theorem periodic_twistedCurve (ε : ℝ) : Function.Periodic (twistedCurve ε) (2 * Real.pi) := by
  intro t
  simp [twistedCurve]

/-- For `0 < ε < 2` the curve `twistedCurve ε` does not meet the plane unit circle. -/
theorem unknotCurve_ne_twistedCurve {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) (s t : ℝ) :
    unknotCurve s ≠ twistedCurve ε t := by
  intro h
  have e0 : Real.cos s = (1 + ε * Real.cos t) * Real.cos t := by
    simpa [unknotCurve, twistedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 : Real.sin s = (1 + ε * Real.cos t) * Real.sin t := by
    simpa [unknotCurve, twistedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 : (0 : ℝ) = ε * Real.sin t := by
    simpa [unknotCurve, twistedCurve] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hsin : Real.sin t = 0 := by
    rcases mul_eq_zero.1 e2.symm with h' | h'
    · exact absurd h' h0.ne'
    · exact h'
  have hcos : Real.cos t ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hsin] at this
    linarith
  have hs := Real.sin_sq_add_cos_sq s
  rw [e0, e1, hsin] at hs
  have h3 : (1 + ε * Real.cos t) ^ 2 = 1 := by nlinarith
  have h4 : ε * Real.cos t * (2 + ε * Real.cos t) = 0 := by nlinarith
  have hc1 : Real.cos t = 1 ∨ Real.cos t = -1 := by
    have : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h' | h'
    · left; linarith
    · right; linarith
  rcases hc1 with hc1 | hc1
  · rw [hc1] at h4
    nlinarith
  · rw [hc1] at h4
    nlinarith

/-- The straight-line homotopy from the vertical unit circle through `(1, 0, 0)` (at `a = 0`) to
the curve `twistedCurve 1` (at `a = 1`). -/
def twistedHomotopy (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + Real.cos t) * (1 - a + a * Real.cos t), a * (1 + Real.cos t) * Real.sin t, Real.sin t]

theorem twistedHomotopy_zero : twistedHomotopy 0 = xzCircle 1 := by
  funext t
  simp [twistedHomotopy, xzCircle]

theorem twistedHomotopy_one : twistedHomotopy 1 = twistedCurve 1 := by
  funext t
  simp [twistedHomotopy, twistedCurve]

/-- The homotopy `twistedHomotopy` is smooth in both variables. -/
theorem contDiff_twistedHomotopy :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => twistedHomotopy p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.add hc).mul ((contDiff_const.sub h1).add (h1.mul hc))
  · exact (h1.mul (contDiff_const.add hc)).mul hs
  · exact hs

/-- No curve of the homotopy `twistedHomotopy` meets the plane unit circle. -/
theorem unknotCurve_ne_twistedHomotopy (a s t : ℝ) : unknotCurve s ≠ twistedHomotopy a t := by
  intro h
  have e0 : Real.cos s = (1 + Real.cos t) * (1 - a + a * Real.cos t) := by
    simpa [unknotCurve, twistedHomotopy] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 : Real.sin s = a * (1 + Real.cos t) * Real.sin t := by
    simpa [unknotCurve, twistedHomotopy] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 : (0 : ℝ) = Real.sin t := by
    simpa [unknotCurve, twistedHomotopy] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hcos : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by
    have := Real.sin_sq_add_cos_sq t
    rw [← e2] at this
    nlinarith
  have hs := Real.sin_sq_add_cos_sq s
  rw [e0, e1, ← e2] at hs
  rcases mul_eq_zero.1 hcos with h' | h'
  · have hc1 : Real.cos t = 1 := by linarith
    rw [hc1] at hs
    norm_num at hs
  · have hc1 : Real.cos t = -1 := by linarith
    rw [hc1] at hs
    norm_num at hs

/-- For `0 < ε ≤ 1` the Gauss linking integral of the plane unit circle and the curve
`twistedCurve ε` is negative: the two curves are linked like the circles of the Hopf link. -/
theorem linkingIntegral_unknotCurve_twistedCurve_neg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    linkingIntegral unknotCurve (twistedCurve ε) < 0 := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => unknotCurve p.2 :=
    (contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out
  -- from `ε` to `1`
  have he : ContDiff ℝ ∞ fun u : ℝ => ε + Real.smoothTransition u * (1 - ε) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun u t => twistedCurve (ε + Real.smoothTransition u * (1 - ε)) t) hu
    ((contDiff_twistedCurve he).of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve) (fun u => periodic_twistedCurve _)
    (fun u s t => by
      have hs := hσ u
      have hpos : 0 < ε + Real.smoothTransition u * (1 - ε) := by
        have := mul_nonneg hs.1 (sub_nonneg.2 h1)
        linarith
      have hlt : ε + Real.smoothTransition u * (1 - ε) < 2 := by
        have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 h1)
        linarith
      exact unknotCurve_ne_twistedCurve hpos hlt s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at k1
  -- from `twistedCurve 1` to the vertical circle
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun a t => twistedHomotopy a t) hu
    (contDiff_twistedHomotopy.of_le ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve)
    (fun a t => by simp [twistedHomotopy])
    (fun a s t => unknotCurve_ne_twistedHomotopy a s t) 1 0
  have e1 : (fun t => twistedHomotopy 1 t) = twistedCurve 1 := twistedHomotopy_one
  have e0 : (fun t => twistedHomotopy 0 t) = xzCircle 1 := twistedHomotopy_zero
  rw [e1, e0] at k2
  rw [k1, k2]
  exact linkingIntegral_unknotCurve_xzCircle_one

end Knot
