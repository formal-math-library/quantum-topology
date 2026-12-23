/-
Two circles through the spanning disc of a dotted circle.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.Crossing
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples

/-!
# Two circles through one disc

The unit circle of the plane `z = 0`, with a dot, and two unit circles of the planes `y = 0` and
`y = 1/2` round `(1, y, 0)`, each of which passes once through the flat disc of the first.

* `HandleCalculus.ThreeCircles.large`, `HandleCalculus.ThreeCircles.small`: the three circles,
  and the last of them alone.
* `HandleCalculus.ThreeCircles.pair_data`: the first two circles have all the properties of a
  cancelling pair but that the last avoids the disc.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace HandleCalculus.ThreeCircles

open MoveWitness

/-- The planes of the two framed circles. -/
def height : Fin 2 → ℝ := ![0, 1 / 2]

/-- A framed circle. -/
def through (h t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + cos t, h, sin t]

/-- The three curves. -/
def curve : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![Knot.xyCircle 0, through (height 0), through (height 1)]

theorem contDiff_through (h : ℝ) : ContDiff ℝ ∞ (through h) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  exacts [contDiff_const.add contDiff_cos, contDiff_const, contDiff_sin]

theorem hasDerivAt_through (h t : ℝ) :
    HasDerivAt (through h) !₂[-sin t, 0, cos t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  exacts [(hasDerivAt_cos t).const_add 1, hasDerivAt_const t h, hasDerivAt_sin t]

/-- A framed circle and the dotted one are disjoint. -/
theorem xyCircle_ne_through (k : Fin 2) (s t : ℝ) :
    Knot.xyCircle 0 s ≠ through (height k) t := by
  intro e
  have e0 : cos s = 1 + cos t := by
    simpa [Knot.xyCircle, through] using congrFun (congrArg WithLp.ofLp e) 0
  have e1 : sin s = height k := congrFun (congrArg WithLp.ofLp e) 1
  have e2 : (0 : ℝ) = sin t := congrFun (congrArg WithLp.ofLp e) 2
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  rw [← e2] at ht
  rw [e0, e1] at hs
  fin_cases k <;> simp [height] at hs <;> rcases sq_eq_one_iff.1 (show cos t ^ 2 = 1 by
    nlinarith) with hc | hc <;> simp [hc] at hs <;> norm_num at hs

/-- The three circles in space. -/
def circles3 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff curve
    (fun i => by
      fin_cases i
      exacts [Knot.contDiff_xyCircle 0, contDiff_through _, contDiff_through _])
    (fun i t => by fin_cases i <;> simp [curve, Knot.xyCircle, through])
    (fun i t hd => by
      have h1 := sin_sq_add_cos_sq t
      fin_cases i
      · simp [curve, (Knot.hasDerivAt_xyCircle 0 t).deriv] at hd
        nlinarith
      all_goals
        simp [curve, (hasDerivAt_through _ t).deriv] at hd
        nlinarith)
    (fun i j s t e => by
      have hk : ∀ {p q : Fin 2}, through (height p) s = through (height q) t →
          p = q ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
        intro p q e
        have e1 : height p = height q := congrFun (congrArg WithLp.ofLp e) 1
        refine ⟨?_, Knot.xyCircle_injective (c := 0) ?_⟩
        · fin_cases p <;> fin_cases q <;> simp [height] at e1 ⊢
        · have e0 := congrFun (congrArg WithLp.ofLp e) 0
          have e2 : sin s = sin t := congrFun (congrArg WithLp.ofLp e) 2
          simp [through] at e0
          ext m
          fin_cases m <;> simp [Knot.xyCircle, e0, e2]
      fin_cases i <;> fin_cases j <;> simp [curve] at e ⊢
      · exact Knot.xyCircle_injective e
      · exact xyCircle_ne_through 0 s t e
      · exact xyCircle_ne_through 1 s t e
      · exact xyCircle_ne_through 0 t s e.symm
      · exact (hk e).2
      · exact absurd (hk e).1 (by decide)
      · exact xyCircle_ne_through 1 t s e.symm
      · exact absurd (hk e).1 (by decide)
      · exact (hk e).2)

/-- The three circles in the sphere. -/
def circles : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := circles3.toSphere

/-- The circles of the sphere are those of space. -/
theorem circles_apply (i : Fin 3) : circles i = Knot.stereoInv ∘ curve i := rfl

/-- The circles after the first are the framed ones. -/
theorem curve_succ (k : Fin 2) : curve k.succ = through (height k) := by
  fin_cases k <;> rfl

/-- The flat disc spans the dotted circle. -/
theorem isSpanningDisc_flat : IsSpanningDisc circles 0 flat := by
  obtain ⟨h1, h2, h3, -⟩ := flat_disc
  exact ⟨h1, h2, h3, fun t => congrArg Knot.stereoInv (Kirby.flatDisc_exp 0 t)⟩

/-- The three circles, the first with a dot, framings `0`. -/
def large : KirbyDiagram where
  numComponents := 3
  link := ⟨circles, fun _ => 0⟩
  dotted := {(0 : Fin 3)}
  framing_dotted _ _ := rfl
  exists_discs := ⟨fun _ => flat, fun i (hi : i = 0) => hi ▸ isSpanningDisc_flat,
    fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The embedding of the last circle among the three. -/
def last : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun a b _ => Subsingleton.elim a b⟩

/-- The last circle alone. -/
def small : KirbyDiagram := KirbyDiagram.ofUndotted ⟨circles.sublink last, fun _ => 0⟩

/-- The centre of a crossing. -/
def crossing (k : Fin 2) : ℂ := ⟨0, height k⟩

/-- Each framed circle meets the disc only at its crossing, at the angle `π`. -/
theorem meets (k : Fin 2) :
    crossing k ∈ ball (0 : ℂ) 1 ∧ circles k.succ π = flat (crossing k) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, circles k.succ t = flat w → w = crossing k := by
  have hc := curve_succ k
  refine ⟨?_, ?_, fun w hw t h => ?_⟩
  · rw [mem_ball_zero_iff, show crossing k = (height k : ℂ) * Complex.I by
      apply Complex.ext <;> simp [crossing]]
    fin_cases k <;> simp [height]
    norm_num
  · rw [circles_apply, hc, Function.comp_apply, flat, Function.comp_apply, Kirby.flatDisc_apply]
    congr 1
    ext i
    fin_cases i <;> simp [through, crossing]
  · rw [circles_apply, hc] at h
    have h' : through (height k) t = Kirby.flatDisc 0 w := Knot.stereoInv_injective h
    rw [Kirby.flatDisc_apply] at h'
    have h0 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 := congrFun (congrArg WithLp.ofLp h') 1
    have h2 := congrFun (congrArg WithLp.ofLp h') 2
    simp [through] at h0 h1 h2
    have hw' : w.re ≤ 1 := (le_abs_self _).trans
      ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    have hcos : cos t = -1 := by
      rcases sq_eq_one_iff.1 (show cos t ^ 2 = 1 by
        nlinarith [sin_sq_add_cos_sq t]) with hc | hc
      · linarith
      · exact hc
    exact Complex.ext (by rw [← h0, hcos]; simp [crossing]) (by simp [crossing, h1])

/-- An immersion carries a transverse crossing of a curve and a disc to one. -/
theorem notMem_range_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {Φ : EuclideanSpace ℝ (Fin 3) → M} {f : ℂ → EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} {s : ℝ} (hp : γ s = f z)
    (hΦ : MDifferentiable (𝓡 3) I Φ) (hinj : Function.Injective (mfderiv (𝓡 3) I Φ (f z)))
    (hf : DifferentiableAt ℝ f z) (hγ : DifferentiableAt ℝ γ s)
    (htr : deriv γ s ∉ Set.range (fderiv ℝ f z)) :
    mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ γ) s (1 : ℝ) ∉ Set.range (mfderiv 𝓘(ℝ, ℂ) I (Φ ∘ f) z) := by
  rintro ⟨v, hv⟩
  rw [mfderiv_comp s (hΦ _) hγ.mdifferentiableAt, mfderiv_comp z (hΦ _) hf.mdifferentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, hp] at hv
  refine htr ⟨v, ?_⟩
  rw [← fderiv_apply_one_eq_deriv]
  exact hinj hv

/-- A circle through a point of the flat disc crosses the disc transversally at the angle `π`. -/
theorem through_transverse {h : ℝ} {z : ℂ} (hp : through h π = Kirby.flatDisc 0 z)
    {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hg : g = Knot.stereoInv ∘ through h) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g π (1 : ℝ) ∉ Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) flat z) := by
  subst hg
  refine notMem_range_comp hp (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
    (Knot.mfderiv_stereoInv_injective _) ((Kirby.contDiff_flatDisc 0).differentiable (by simp) z)
    ((contDiff_through h).differentiable (by simp) π) ?_
  rintro ⟨v, hv⟩
  rw [Kirby.fderiv_flatDisc, Kirby.flatPlane_apply, (hasDerivAt_through h π).deriv] at hv
  have h3 := congrFun (congrArg WithLp.ofLp hv) 2
  simp at h3

/-- Each framed circle crosses the disc transversally. -/
theorem transverse (k : Fin 2) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles k.succ) π (1 : ℝ) ∉
      Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) flat (crossing k)) := by
  have hg : circles k.succ = Knot.stereoInv ∘ through (height k) :=
    (circles_apply k.succ).trans (congrArg (Knot.stereoInv ∘ ·) (curve_succ k))
  exact through_transverse
    (Knot.stereoInv_injective ((congrFun hg π).symm.trans (meets k).2.1)) hg

/-- Each framed circle links the dotted one. -/
theorem linking_ne_zero (k : Fin 2) : circles.sphereLinkingNumber k.succ 0 ≠ 0 := by
  obtain ⟨hz, h0, honly⟩ := meets k
  obtain ⟨h1, -, h3, h4⟩ := isSpanningDisc_flat
  rcases DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one circles (Fin.succ_ne_zero k) h1 h3 h4
    hz h0 honly (transverse k) with h | h <;> simp [h]

/-- Each framed circle meets the disc once, inside and transversally. -/
theorem exists_crossing (k : Fin 2) :
    ∃ z ∈ ball (0 : ℂ) 1, ∃ s : ℝ, circles k.succ s = flat z ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, circles k.succ t = flat w → w = z) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles k.succ) s (1 : ℝ) ∉
        Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) flat z) :=
  ⟨crossing k, (meets k).1, π, (meets k).2.1, (meets k).2.2, transverse k⟩

/-- The first two circles have all the properties of a cancelling pair added to the last but that
the last avoids the disc. -/
theorem pair_data :
    Set.range last = ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ ∧
      large.link.toLink.sublink last = small.link.toLink ∧
      IsSpanningDisc large.link.toLink (0 : Fin 3) flat ∧
      ∃ z ∈ ball (0 : ℂ) 1, ∃ s : ℝ, circles 1 s = flat z ∧
        (∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, circles 1 t = flat w → w = z) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles 1) s (1 : ℝ) ∉
          Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) flat z) := by
  refine ⟨?_, rfl, isSpanningDisc_flat, exists_crossing 0⟩
  ext k
  fin_cases k <;> simp [last] <;> decide

end HandleCalculus.ThreeCircles
