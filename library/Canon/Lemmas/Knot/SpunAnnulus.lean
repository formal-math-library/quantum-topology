/-
The spun annulus of an arc: the closed curve made of an arc and its mirror image cobounds an
embedded annulus with a round circle.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The spun annulus of an arc

Take an arc in the half-space `x ≤ 0` of `ℝ³` with its two ends on the plane `x = 0`.  With its
mirror image in that plane it forms a closed curve, and the arc turned about the plane in
`ℝ³ × ℝ`, in the plane of the coordinate `x` and of the height, sweeps out a sphere that meets
the level `0` in this closed curve.  This file cuts from that sphere an embedded annulus in
`ℝ³ × [0, 1]` from the closed curve to a round circle, with all the properties asked of a
concordance; no knot and no concordance is mentioned here, only maps of the plane.

The arc is given in the coordinate `B`, the sine of the angle on the unit circle, as
`B ↦ (-Ξ(B) √(1 - B²), Y(B), Z(B))` for `-1 ≤ B ≤ 1`; it is the left half of the unit circle of
the plane `z = 0`, where `Ξ = 1`, `Y = B`, `Z = 0`, outside a window `b₁ < B < b₂` inside
`(0, 1)`, and stays within the distance `r₀ < 1` of the plane `x = 0` inside the window
(`Knot.Annulus.SpinArc`).  The point `(A, B, c)` of the unit sphere is sent to the point
`(Ξ(B) A, Y(B), Z(B))` at the height `Ξ(B) c`.  The image is the spun sphere; it is the round
unit sphere of the space `z = 0` where `B ≤ b₁` or `B ≥ b₂`, and the heights of its points with
`b₁ < B < b₂` are at most `r₀`, so that the part above a level close to `1` is a round cap around
the pole `c = 1`.  The sphere is parametrized by the latitude circles of the round sphere,
`(θ, c) ↦ (√(1 - c²) cos θ, √(1 - c²) sin θ, c)`.  Near the equator the height `Ξ(B) c` is
replaced by `Ξ(B)^(1 - χ(c)) c`, for a cutoff `χ` equal to `1` near `0`, and the first coordinate
is corrected so that the point stays on the sphere; for a cutoff that varies slowly enough this is
still an embedding (`Knot.Annulus.spinMap`), and it preserves the height near the equator and
near the pole.  Stalling the second variable near two such levels gives the collars.

## Main results

* `Knot.Annulus.exists_collared`: an embedded annulus in `E × ℝ` that preserves the height near
  its two ends can be reparametrized into a collared annulus over `[0, 1]`.
* `Knot.Annulus.exists_slow_cutoff`: a cutoff `χ` with `|c χ'(c)|` as small as wanted.
* `Knot.Annulus.SpinArc.exists_annulus`: the closed curve
  `t ↦ (Ξ(sin t) cos t, Y(sin t), Z(sin t))` made of an arc and its mirror image cobounds a
  collared embedded annulus in `ℝ³ × [0, 1]` with a round circle of the plane `z = 0`.
-/

open scoped ContDiff Topology

namespace Knot

namespace Annulus

/-! ### Collaring -/

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a differentiable map along a line through a point is the value of its
differential on the direction of the line. -/
theorem hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → F} {p : V}
    (hf : DifferentiableAt ℝ f p) (w : V) :
    HasDerivAt (fun s : ℝ => f (p + s • w)) (fderiv ℝ f p w) 0 := by
  have hline : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • w) := by
    simpa using hf.hasFDerivAt
  exact h'.comp_hasDerivAt (0 : ℝ) hline

/-- The first component of the velocity of a curve in a product. -/
theorem hasDerivAt_fst {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : ℝ → F₁ × F₂} {f' : F₁ × F₂} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun s => (f s).1) f'.1 x :=
  (ContinuousLinearMap.fst ℝ F₁ F₂).hasFDerivAt.comp_hasDerivAt x h

/-- The second component of the velocity of a curve in a product. -/
theorem hasDerivAt_snd {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : ℝ → F₁ × F₂} {f' : F₁ × F₂} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun s => (f s).2) f'.2 x :=
  (ContinuousLinearMap.snd ℝ F₁ F₂).hasFDerivAt.comp_hasDerivAt x h

/-- Stalling a map `G` of the plane into `E × ℝ` in its second variable, by a function `κ`, and
correcting the height by `u - κ u`, keeps the differential injective at the points sent by
`(t, u) ↦ (t, κ u)` into a region where `G` preserves the height and has injective
differential. -/
theorem injective_fderiv_stall {G : ℝ × ℝ → E × ℝ} {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ)
    {p : ℝ × ℝ} (hGd : DifferentiableAt ℝ G (p.1, κ p.2))
    (hG2 : ∀ᶠ q in 𝓝 ((p.1, κ p.2) : ℝ × ℝ), (G q).2 = q.2)
    (hGi : Function.Injective (fderiv ℝ G (p.1, κ p.2))) :
    Function.Injective (fderiv ℝ
      (fun q : ℝ × ℝ => ((G (q.1, κ q.2)).1, (G (q.1, κ q.2)).2 + (q.2 - κ q.2))) p) := by
  set F : ℝ × ℝ → E × ℝ :=
    fun q => ((G (q.1, κ q.2)).1, (G (q.1, κ q.2)).2 + (q.2 - κ q.2)) with hF
  have hκ2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => κ q.2) p :=
    (hκ p.2).comp p differentiableAt_snd
  have hΨ : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1, κ q.2)) p :=
    differentiableAt_fst.prodMk hκ2
  have hGΨ : DifferentiableAt ℝ (fun q : ℝ × ℝ => G (q.1, κ q.2)) p :=
    DifferentiableAt.comp p hGd hΨ
  have hFd : DifferentiableAt ℝ F p :=
    hGΨ.fst.prodMk (hGΨ.snd.add (differentiableAt_snd.sub hκ2))
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  -- the curve in the domain of `G`
  have hc : HasDerivAt (fun s : ℝ => κ (p.2 + s * w.2)) (deriv κ p.2 * w.2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p.2 + s * w.2) w.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add p.2
    have h2 : HasDerivAt κ (deriv κ p.2) (p.2 + 0 * w.2) := by
      simpa using (hκ p.2).hasDerivAt
    exact h2.comp 0 h1
  have hγ : HasDerivAt (fun s : ℝ => ((p.1 + s * w.1, κ (p.2 + s * w.2)) : ℝ × ℝ))
      (w.1, deriv κ p.2 * w.2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p.1 + s * w.1) w.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1
    exact h1.prodMk hc
  set g : E × ℝ := fderiv ℝ G (p.1, κ p.2) (w.1, deriv κ p.2 * w.2) with hg
  have hGγ : HasDerivAt (fun s : ℝ => G (p.1 + s * w.1, κ (p.2 + s * w.2))) g 0 := by
    have h' : HasFDerivAt G (fderiv ℝ G (p.1, κ p.2))
        ((p.1 + 0 * w.1, κ (p.2 + 0 * w.2)) : ℝ × ℝ) := by
      simpa using hGd.hasFDerivAt
    exact h'.comp_hasDerivAt (0 : ℝ) hγ
  -- the second component of `G` along the curve is the second component of the curve
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (G (p.1 + s * w.1, κ (p.2 + s * w.2))).2 =
      κ (p.2 + s * w.2) := by
    have hcont : ContinuousAt (fun s : ℝ => ((p.1 + s * w.1, κ (p.2 + s * w.2)) : ℝ × ℝ)) 0 :=
      hγ.continuousAt
    have h1 : ∀ᶠ q in 𝓝 ((fun s : ℝ => ((p.1 + s * w.1, κ (p.2 + s * w.2)) : ℝ × ℝ)) 0),
        (G q).2 = q.2 := by
      simpa using hG2
    exact hcont.eventually h1
  have hg2 : g.2 = deriv κ p.2 * w.2 := by
    have h1 : HasDerivAt (fun s : ℝ => (G (p.1 + s * w.1, κ (p.2 + s * w.2))).2) g.2 0 :=
      hasDerivAt_snd hGγ
    have h2 : HasDerivAt (fun s : ℝ => (G (p.1 + s * w.1, κ (p.2 + s * w.2))).2)
        (deriv κ p.2 * w.2) 0 := hc.congr_of_eventuallyEq hev
    exact h1.unique h2
  -- the map along the line
  have hFl : HasDerivAt (fun s : ℝ => F (p + s • w)) 0 0 := by
    have := hasDerivAt_comp_line hFd w
    rwa [hw] at this
  have hFl' : HasDerivAt (fun s : ℝ => F (p + s • w))
      (g.1, g.2 + (w.2 - deriv κ p.2 * w.2)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p.2 + s * w.2) w.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add p.2
    have h2 := (hasDerivAt_fst hGγ).prodMk ((hasDerivAt_snd hGγ).add (h1.sub hc))
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [hF]
  have h0 := hFl.unique hFl'
  have hw2 : w.2 = 0 := by
    have := congrArg Prod.snd h0
    simp only [Prod.snd_zero] at this
    rw [hg2] at this
    linarith
  have hg0 : g = 0 := by
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst h0).symm
    · rw [hg2, hw2, mul_zero]; rfl
  have hv : ((w.1, deriv κ p.2 * w.2) : ℝ × ℝ) = 0 := by
    apply hGi
    rw [map_zero]
    exact hg0
  have hw1 : w.1 = 0 := congrArg Prod.fst hv
  exact Prod.ext hw1 hw2


/-- **Collaring an annulus that preserves the height near its two ends.**  Let `G` be a map of
the plane into `E × ℝ`, smooth and injective modulo the period with injective differential on a
strip `a₀ < c < b₀`, which preserves the height for `c < a₁` and for `c > b₁`, and whose part in
between stays above the height `al` and below the height `bh`.  For two levels `a < al` and
`b > bh` with `0 ≤ a` and `b ≤ 1` there is a map `F` of the whole plane with all the properties of
a collared annulus from the level curve of `G` at `a` to the level curve at `b`: it is smooth,
periodic, a product below a positive height and above a height smaller than `1`, it keeps the
heights between `0` and `1` in `(0, 1)`, it is injective modulo the period, its differential is
injective, and near every point either its height is the parameter or it is `G`. -/
theorem exists_collared {G : ℝ × ℝ → E × ℝ} {a₀ a al a₁ b₁ bh b b₀ : ℝ}
    (h₀ : a₀ < a) (ha : 0 ≤ a) (h₁ : a < al) (h₂ : al < a₁) (h₃ : a₁ ≤ b₁) (h₄ : b₁ < bh)
    (h₅ : bh < b) (hb : b ≤ 1) (h₆ : b < b₀)
    (hsmooth : ∀ p : ℝ × ℝ, a₀ < p.2 → p.2 < b₀ → ContDiffAt ℝ ∞ G p)
    (hper : ∀ t c, G (t + 2 * Real.pi, c) = G (t, c))
    (hbot : ∀ t c, a₀ < c → c < a₁ → (G (t, c)).2 = c)
    (htop : ∀ t c, b₁ < c → c < b₀ → (G (t, c)).2 = c)
    (hlow : ∀ t c, a₁ ≤ c → c < b₀ → al < (G (t, c)).2)
    (hhigh : ∀ t c, a₀ < c → c ≤ b₁ → (G (t, c)).2 < bh)
    (hinj : ∀ s t c c', a₀ < c → c < b₀ → a₀ < c' → c' < b₀ → G (s, c) = G (t, c') →
      c = c' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (himm : ∀ p : ℝ × ℝ, a₀ < p.2 → p.2 < b₀ → Function.Injective (fderiv ℝ G p)) :
    ∃ F : ℝ × ℝ → E × ℝ, ContDiff ℝ ∞ F ∧ (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) = ((G (t, a)).1, u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = ((G (t, b)).1, u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ p, Function.Injective (fderiv ℝ F p)) ∧
      ∀ p, (∀ᶠ q in 𝓝 p, (F q).2 = q.2) ∨ (a < p.2 ∧ p.2 < b ∧ F =ᶠ[𝓝 p] G) := by
  -- the four thresholds
  obtain ⟨A1, A2, hA0, hA1, hA2⟩ : ∃ A1 A2 : ℝ, a < A1 ∧ A1 < A2 ∧ A2 < al :=
    ⟨a + (al - a) / 4, a + (al - a) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨B2, B1, hB2, hB1, hB0⟩ : ∃ B2 B1 : ℝ, bh < B2 ∧ B2 < B1 ∧ B1 < b :=
    ⟨b - (b - bh) / 2, b - (b - bh) / 4, by linarith, by linarith, by linarith⟩
  -- the two steps
  set ψ₁ : ℝ → ℝ := fun u => Real.smoothTransition ((u - A1) / (A2 - A1)) with hψ₁
  set ψ₂ : ℝ → ℝ := fun u => Real.smoothTransition ((u - B2) / (B1 - B2)) with hψ₂
  have hψ₁s : ContDiff ℝ ∞ ψ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ₂s : ContDiff ℝ ∞ ψ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ₁0 : ∀ u, u ≤ A1 → ψ₁ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hψ₁1 : ∀ u, A2 ≤ u → ψ₁ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hψ₂0 : ∀ u, u ≤ B2 → ψ₂ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hψ₂1 : ∀ u, B1 ≤ u → ψ₂ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hψ₁n : ∀ u, 0 ≤ ψ₁ u := fun u => Real.smoothTransition.nonneg _
  have hψ₁l : ∀ u, ψ₁ u ≤ 1 := fun u => Real.smoothTransition.le_one _
  have hψ₂n : ∀ u, 0 ≤ ψ₂ u := fun u => Real.smoothTransition.nonneg _
  have hψ₂l : ∀ u, ψ₂ u ≤ 1 := fun u => Real.smoothTransition.le_one _
  -- the stalling function
  set κ : ℝ → ℝ := fun u => u + (a - u) * (1 - ψ₁ u) + (b - u) * ψ₂ u with hκ
  have hκs : ContDiff ℝ ∞ κ :=
    (contDiff_id.add ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub hψ₁s))).add
      ((contDiff_const.sub contDiff_id).mul hψ₂s)
  have hκd : Differentiable ℝ κ := hκs.differentiable (by simp)
  have hAB : A2 < B2 := by linarith
  have hκlow : ∀ u, u ≤ A1 → κ u = a := fun u hu => by
    simp only [hκ, hψ₁0 u hu, hψ₂0 u (by linarith)]
    ring
  have hκmid : ∀ u, A2 ≤ u → u ≤ B2 → κ u = u := fun u hu hu' => by
    simp only [hκ, hψ₁1 u hu, hψ₂0 u hu']
    ring
  have hκhigh : ∀ u, B1 ≤ u → κ u = b := fun u hu => by
    simp only [hκ, hψ₁1 u (by linarith), hψ₂1 u hu]
    ring
  have hκlo : ∀ u, u ≤ A2 → a ≤ κ u ∧ κ u ≤ A2 := fun u hu => by
    rcases le_or_gt u A1 with h | h
    · rw [hκlow u h]
      exact ⟨le_refl a, by linarith⟩
    · have e : κ u = u + (a - u) * (1 - ψ₁ u) := by
        simp only [hκ, hψ₂0 u (by linarith)]
        ring
      rw [e]
      have h1 := hψ₁n u
      have h2 := hψ₁l u
      constructor
      · nlinarith
      · nlinarith
  have hκhi : ∀ u, B2 ≤ u → B2 ≤ κ u ∧ κ u ≤ b := fun u hu => by
    rcases le_or_gt B1 u with h | h
    · rw [hκhigh u h]
      exact ⟨by linarith, le_refl b⟩
    · have e : κ u = u + (b - u) * ψ₂ u := by
        simp only [hκ, hψ₁1 u (by linarith)]
        ring
      rw [e]
      have h1 := hψ₂n u
      have h2 := hψ₂l u
      constructor
      · nlinarith
      · nlinarith
  have hκmem : ∀ u, a ≤ κ u ∧ κ u ≤ b := fun u => by
    rcases le_or_gt u A2 with h | h
    · exact ⟨(hκlo u h).1, by linarith [(hκlo u h).2]⟩
    · rcases le_or_gt B2 u with h' | h'
      · exact ⟨by linarith [(hκhi u h').1], (hκhi u h').2⟩
      · rw [hκmid u h.le h'.le]
        exact ⟨by linarith, by linarith⟩
  -- the collared map
  set F : ℝ × ℝ → E × ℝ :=
    fun q => ((G (q.1, κ q.2)).1, (G (q.1, κ q.2)).2 + (q.2 - κ q.2)) with hF
  have hFlo : ∀ t u, u ≤ A2 → F (t, u) = ((G (t, κ u)).1, u) := fun t u hu => by
    have h := hbot t (κ u) (by linarith [(hκlo u hu).1]) (by linarith [(hκlo u hu).2])
    simp only [hF, h]
    congr 1
    ring
  have hFhi : ∀ t u, B2 ≤ u → F (t, u) = ((G (t, κ u)).1, u) := fun t u hu => by
    have h := htop t (κ u) (by linarith [(hκhi u hu).1]) (by linarith [(hκhi u hu).2])
    simp only [hF, h]
    congr 1
    ring
  have hFmid : ∀ t u, A2 ≤ u → u ≤ B2 → F (t, u) = G (t, u) := fun t u hu hu' => by
    simp only [hF, hκmid u hu hu', sub_self, add_zero]
  have hmid : ∀ t u, A2 < u → u < B2 → A2 < (G (t, u)).2 ∧ (G (t, u)).2 < B2 := by
    intro t u hu hu'
    constructor
    · rcases lt_or_ge u a₁ with h | h
      · rw [hbot t u (by linarith) h]
        exact hu
      · linarith [hlow t u h (by linarith)]
    · rcases lt_or_ge b₁ u with h | h
      · rw [htop t u h (by linarith)]
        exact hu'
      · linarith [hhigh t u (by linarith) h]
  have hFsmooth : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hG : ContDiffAt ℝ ∞ G (p.1, κ p.2) :=
      hsmooth (p.1, κ p.2) (by linarith [(hκmem p.2).1]) (by linarith [(hκmem p.2).2])
    have hκ2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ q.2) p := (hκs.comp contDiff_snd).contDiffAt
    have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1, κ q.2)) p := contDiffAt_fst.prodMk hκ2
    have hcomp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => G (q.1, κ q.2)) p :=
      ContDiffAt.comp p hG hmap
    exact hcomp.fst.prodMk (hcomp.snd.add (contDiffAt_snd.sub hκ2))
  refine ⟨F, hFsmooth, fun t u => ?_, ⟨A1, by linarith, fun t u hu => ?_⟩,
    ⟨1 - B1, by linarith, fun t u hu => ?_⟩, fun t u hu hu' => ?_, fun s t u v h => ?_,
    fun p => ?_, fun p => ?_⟩
  · simp only [hF, hper]
  · rw [hFlo t u (by linarith), hκlow u hu.le]
  · rw [hFhi t u (by linarith), hκhigh u (by linarith)]
  · rcases le_or_gt u A2 with h | h
    · rw [hFlo t u h]
      exact ⟨hu, hu'⟩
    · rcases le_or_gt B2 u with h' | h'
      · rw [hFhi t u h']
        exact ⟨hu, hu'⟩
      · rw [hFmid t u h.le h'.le]
        obtain ⟨h1, h2⟩ := hmid t u h h'
        exact ⟨by linarith, by linarith⟩
  · -- injectivity
    have key : ∀ s t u, (u ≤ A2 ∨ B2 ≤ u) → (G (s, κ u)).1 = (G (t, κ u)).1 →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
      intro s t u hu h1
      have h2 : (G (s, κ u)).2 = (G (t, κ u)).2 := by
        rcases hu with hu | hu
        · rw [hbot s (κ u) (by linarith [(hκlo u hu).1]) (by linarith [(hκlo u hu).2]),
            hbot t (κ u) (by linarith [(hκlo u hu).1]) (by linarith [(hκlo u hu).2])]
        · rw [htop s (κ u) (by linarith [(hκhi u hu).1]) (by linarith [(hκhi u hu).2]),
            htop t (κ u) (by linarith [(hκhi u hu).1]) (by linarith [(hκhi u hu).2])]
      exact (hinj s t (κ u) (κ u) (by linarith [(hκmem u).1]) (by linarith [(hκmem u).2])
        (by linarith [(hκmem u).1]) (by linarith [(hκmem u).2]) (Prod.ext h1 h2)).2
    -- the height of a point of the annulus
    have hsnd : ∀ t u, (u ≤ A2 ∨ B2 ≤ u) → (F (t, u)).2 = u := by
      intro t u hu
      rcases hu with hu | hu
      · rw [hFlo t u hu]
      · rw [hFhi t u hu]
    have hsndm : ∀ t u, A2 < u → u < B2 → A2 < (F (t, u)).2 ∧ (F (t, u)).2 < B2 := by
      intro t u hu hu'
      rw [hFmid t u hu.le hu'.le]
      exact hmid t u hu hu'
    have h2 : (F (s, u)).2 = (F (t, v)).2 := congrArg Prod.snd h
    have hcase : ∀ w : ℝ, (w ≤ A2 ∨ B2 ≤ w) ∨ (A2 < w ∧ w < B2) := by
      intro w
      rcases le_or_gt w A2 with h | h
      · exact Or.inl (Or.inl h)
      · rcases le_or_gt B2 w with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr ⟨h, h'⟩
    rcases hcase u with hu | hu <;> rcases hcase v with hv | hv
    · rw [hsnd s u hu, hsnd t v hv] at h2
      subst h2
      refine ⟨rfl, key s t u hu ?_⟩
      have h1 : (F (s, u)).1 = (F (t, u)).1 := congrArg Prod.fst h
      rcases hu with hu | hu
      · rwa [hFlo s u hu, hFlo t u hu] at h1
      · rwa [hFhi s u hu, hFhi t u hu] at h1
    · exfalso
      rw [hsnd s u hu] at h2
      obtain ⟨h3, h4⟩ := hsndm t v hv.1 hv.2
      rcases hu with hu | hu
      · linarith
      · linarith
    · exfalso
      rw [hsnd t v hv] at h2
      obtain ⟨h3, h4⟩ := hsndm s u hu.1 hu.2
      rcases hv with hv | hv
      · linarith
      · linarith
    · rw [hFmid s u hu.1.le hu.2.le, hFmid t v hv.1.le hv.2.le] at h
      exact hinj s t u v (by linarith) (by linarith) (by linarith) (by linarith) h
  · -- the differential
    have hGd : ∀ q : ℝ × ℝ, a₀ < q.2 → q.2 < b₀ → DifferentiableAt ℝ G q := fun q h h' =>
      (hsmooth q h h').differentiableAt (by simp)
    rcases le_or_gt p.2 A2 with h | h
    · refine injective_fderiv_stall hκd (hGd _ (by linarith [(hκmem p.2).1])
        (by linarith [(hκmem p.2).2])) ?_ (himm _ (by linarith [(hκmem p.2).1])
        (by linarith [(hκmem p.2).2]))
      have hopen : IsOpen {q : ℝ × ℝ | a₀ < q.2 ∧ q.2 < a₁} :=
        (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      filter_upwards [hopen.mem_nhds (show a₀ < κ p.2 ∧ κ p.2 < a₁ from
        ⟨by linarith [(hκlo p.2 h).1], by linarith [(hκlo p.2 h).2]⟩)] with q hq
      exact hbot q.1 q.2 hq.1 hq.2
    · rcases le_or_gt B2 p.2 with h' | h'
      · refine injective_fderiv_stall hκd (hGd _ (by linarith [(hκmem p.2).1])
          (by linarith [(hκmem p.2).2])) ?_ (himm _ (by linarith [(hκmem p.2).1])
          (by linarith [(hκmem p.2).2]))
        have hopen : IsOpen {q : ℝ × ℝ | b₁ < q.2 ∧ q.2 < b₀} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        filter_upwards [hopen.mem_nhds (show b₁ < κ p.2 ∧ κ p.2 < b₀ from
          ⟨by linarith [(hκhi p.2 h').1], by linarith [(hκhi p.2 h').2]⟩)] with q hq
        exact htop q.1 q.2 hq.1 hq.2
      · have hopen : IsOpen {q : ℝ × ℝ | A2 < q.2 ∧ q.2 < B2} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        have hev : F =ᶠ[𝓝 p] G := by
          filter_upwards [hopen.mem_nhds (show A2 < p.2 ∧ p.2 < B2 from ⟨h, h'⟩)] with q hq
          exact hFmid q.1 q.2 hq.1.le hq.2.le
        rw [hev.fderiv_eq]
        exact himm p (by linarith) (by linarith)
  · -- the height
    rcases lt_or_ge p.2 a₁ with h | h
    · refine Or.inl ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
      obtain ⟨t, u⟩ := q
      rcases le_or_gt u A2 with hu | hu
      · rw [hFlo t u hu]
      · rw [hFmid t u hu.le (by linarith [show u < a₁ from hq])]
        exact hbot t u (by linarith) hq
    · rcases lt_or_ge b₁ p.2 with h' | h'
      · refine Or.inl ?_
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h'] with q hq
        obtain ⟨t, u⟩ := q
        rcases le_or_gt B2 u with hu | hu
        · rw [hFhi t u hu]
        · rw [hFmid t u (by linarith [show b₁ < u from hq]) hu.le]
          exact htop t u hq (by linarith)
      · refine Or.inr ⟨by linarith, by linarith, ?_⟩
        have hopen : IsOpen {q : ℝ × ℝ | A2 < q.2 ∧ q.2 < B2} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        filter_upwards [hopen.mem_nhds (show A2 < p.2 ∧ p.2 < B2 from
          ⟨by linarith, by linarith⟩)] with q hq
        exact hFmid q.1 q.2 hq.1.le hq.2.le

end Collar

/-! ### A slowly varying cutoff -/

/-- The derivative of the smooth transition function is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact le_trans (by simpa using hD x hx) (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq]
        simp
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq]
        simp
    rw [h0, abs_zero]
    exact le_max_right _ _

/-- **A slowly varying cutoff.**  For `c₁ > 0` and `η > 0` there is a smooth function `χ` with
values in `[0, 1]` which is `1` on a neighbourhood `|c| ≤ c₀` of `0`, vanishes for `|c| ≥ c₁`, and
satisfies `|c χ'(c)| ≤ η` everywhere. -/
theorem exists_slow_cutoff {c₁ η : ℝ} (hc₁ : 0 < c₁) (hη : 0 < η) :
    ∃ (χ : ℝ → ℝ) (c₀ : ℝ), 0 < c₀ ∧ c₀ < c₁ ∧ ContDiff ℝ ∞ χ ∧ (∀ c, 0 ≤ χ c) ∧
      (∀ c, χ c ≤ 1) ∧ (∀ c, |c| ≤ c₀ → χ c = 1) ∧ (∀ c, c₁ ≤ |c| → χ c = 0) ∧
      ∀ c, |c * deriv χ c| ≤ η := by
  obtain ⟨D, hD0, hD⟩ := exists_abs_deriv_smoothTransition_le
  set N : ℝ := 2 * D / η + 1 with hN
  have hNpos : 0 < N := by positivity
  set κ : ℝ := c₁ ^ 2 * Real.exp (-N) / 2 with hκ
  have hκpos : 0 < κ := by positivity
  set L : ℝ := Real.log (c₁ ^ 2 + κ) with hL
  set χ : ℝ → ℝ := fun c => Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N) with hχ
  have hpos : ∀ c : ℝ, 0 < c ^ 2 + κ := fun c => by positivity
  have hlog : ContDiff ℝ ∞ fun c : ℝ => Real.log (c ^ 2 + κ) :=
    ((contDiff_id.pow 2).add contDiff_const).log fun c => (hpos c).ne'
  have harg : ContDiff ℝ ∞ fun c : ℝ => (L - Real.log (c ^ 2 + κ)) / N :=
    (contDiff_const.sub hlog).div_const _
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp harg
  have hκlt : κ < c₁ ^ 2 := by
    have h1 : Real.exp (-N) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    have h2 : 0 < c₁ ^ 2 := by positivity
    rw [hκ]
    nlinarith
  refine ⟨χ, Real.sqrt κ, Real.sqrt_pos.2 hκpos, ?_, hχs, fun c => Real.smoothTransition.nonneg _,
    fun c => Real.smoothTransition.le_one _, fun c hc => ?_, fun c hc => ?_, fun c => ?_⟩
  · rw [Real.sqrt_lt' hc₁]
    exact hκlt
  · -- `χ = 1` near `0`
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hNpos]
    have h1 : c ^ 2 ≤ κ := by
      have := Real.sq_sqrt hκpos.le
      have h2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      rw [h2, ← this]
      exact pow_le_pow_left₀ (abs_nonneg c) hc 2
    have h2 : Real.log (c ^ 2 + κ) ≤ Real.log (c₁ ^ 2 * Real.exp (-N)) := by
      apply Real.log_le_log (hpos c)
      rw [hκ] at h1 ⊢
      linarith
    have h3 : Real.log (c₁ ^ 2 * Real.exp (-N)) = Real.log (c₁ ^ 2) - N := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h4 : Real.log (c₁ ^ 2) ≤ L := by
      apply Real.log_le_log (by positivity)
      linarith
    linarith
  · -- `χ = 0` far from `0`
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hNpos.le
    have h1 : c₁ ^ 2 ≤ c ^ 2 := by
      have h2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      rw [h2]
      exact pow_le_pow_left₀ hc₁.le hc 2
    have h2 : L ≤ Real.log (c ^ 2 + κ) := Real.log_le_log (by positivity) (by linarith)
    linarith
  · -- the derivative
    have h1 : HasDerivAt (fun c : ℝ => c ^ 2 + κ) (2 * c) c := by
      simpa using ((hasDerivAt_id c).pow 2).add_const κ
    have h2 : HasDerivAt (fun c : ℝ => Real.log (c ^ 2 + κ)) (2 * c / (c ^ 2 + κ)) c :=
      h1.log (hpos c).ne'
    have h3 : HasDerivAt (fun c : ℝ => (L - Real.log (c ^ 2 + κ)) / N)
        (-(2 * c / (c ^ 2 + κ)) / N) c := by
      simpa using ((hasDerivAt_const c L).sub h2).div_const N
    have h4 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N))
        ((L - Real.log (c ^ 2 + κ)) / N) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h5 : HasDerivAt χ (deriv Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N) *
        (-(2 * c / (c ^ 2 + κ)) / N)) c :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) c h4 h3
    rw [h5.deriv]
    have h6 := hD ((L - Real.log (c ^ 2 + κ)) / N)
    have h7 : c * (deriv Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N) *
        (-(2 * c / (c ^ 2 + κ)) / N)) =
        -(deriv Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N)) *
          ((2 * (c ^ 2 / (c ^ 2 + κ))) / N) := by
      field_simp
    rw [h7, abs_mul, abs_neg]
    have h8 : 0 ≤ c ^ 2 / (c ^ 2 + κ) := by positivity
    have h9 : c ^ 2 / (c ^ 2 + κ) ≤ 1 := by
      rw [div_le_one (hpos c)]
      linarith
    have h10 : |2 * (c ^ 2 / (c ^ 2 + κ)) / N| ≤ 2 / N := by
      rw [abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right _ hNpos.le
      linarith
    have h11 : D * (2 / N) ≤ η := by
      rw [hN]
      have h12 : 0 < 2 * D / η + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ h12]
      have h13 : η * (2 * D / η + 1) = 2 * D + η := by field_simp
      rw [h13]
      linarith
    calc |deriv Real.smoothTransition ((L - Real.log (c ^ 2 + κ)) / N)| *
          |2 * (c ^ 2 / (c ^ 2 + κ)) / N| ≤ D * (2 / N) :=
          mul_le_mul h6 h10 (abs_nonneg _) hD0
      _ ≤ η := h11

/-! ### The spun annulus of an arc -/

/-- The data of an arc to be spun, in the coordinate `B` (the sine of the angle on the unit
circle): the arc is `B ↦ (-Ξ B * √(1 - B²), Y B, Z B)` for `-1 ≤ B ≤ 1`, it is the left half of
the unit circle of the plane `z = 0` outside the window `b₁ < B < b₂`, stays within the distance
`r₀ < 1` of the plane `x = 0` inside the window, is injective and has non-zero velocity. -/
structure SpinArc (Ξ Y Z : ℝ → ℝ) (b₁ b₂ r₀ : ℝ) : Prop where
  smoothΞ : ContDiff ℝ ∞ Ξ
  smoothY : ContDiff ℝ ∞ Y
  smoothZ : ContDiff ℝ ∞ Z
  pos : ∀ B, 0 < Ξ B
  b₁_pos : 0 < b₁
  b₁_lt : b₁ < b₂
  b₂_lt : b₂ < 1
  r₀_pos : 0 < r₀
  r₀_lt : r₀ < 1
  std : ∀ B, ¬(b₁ < B ∧ B < b₂) → Ξ B = 1 ∧ Y B = B ∧ Z B = 0
  bound : ∀ B, b₁ < B → B < b₂ → Ξ B ^ 2 * (1 - B ^ 2) ≤ r₀ ^ 2
  inj : ∀ B B', |B| ≤ 1 → |B'| ≤ 1 → Ξ B ^ 2 * (1 - B ^ 2) = Ξ B' ^ 2 * (1 - B' ^ 2) →
    Y B = Y B' → Z B = Z B' → B = B'
  reg : ∀ B, |B| ≤ 1 → deriv Y B = 0 → deriv Z B = 0 →
    Ξ B * B - deriv Ξ B * (1 - B ^ 2) ≠ 0

/-- A cutoff `χ` adapted to the arc function `Ξ`: it is `1` for `|c| ≤ c₀`, `0` for `|c| ≥ c₁`,
varies slowly compared with the bound `M` of `|log Ξ|`, and `c₁` is small compared with the
window of the arc. -/
structure SpinCutoff (Ξ χ : ℝ → ℝ) (b₂ c₀ c₁ M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ c, 0 ≤ χ c
  le_one : ∀ c, χ c ≤ 1
  one : ∀ c, |c| ≤ c₀ → χ c = 1
  zero : ∀ c, c₁ ≤ |c| → χ c = 0
  slow : ∀ c, |c * deriv χ c| * M ≤ 1 / 2
  c₀_pos : 0 < c₀
  c₀_lt : c₀ < c₁
  logBound : ∀ B, |Real.log (Ξ B)| ≤ M
  c₁_small : c₁ ^ 2 * Real.exp (2 * M) < 1 - b₂ ^ 2

/-- The coordinate `B` of the point of the unit sphere at the angle `p.1` of the latitude circle
of height `p.2`. -/
noncomputable def spinB (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.2 ^ 2) * Real.sin p.1

/-- The coordinate `A` of the point of the unit sphere at the angle `p.1` of the latitude circle
of height `p.2`. -/
noncomputable def spinA (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - p.2 ^ 2) * Real.cos p.1

/-- The factor `Ξ(B) ^ (-χ(c))` by which the height on the sphere is corrected. -/
noncomputable def spinE (Ξ χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(χ p.2 * Real.log (Ξ (spinB p))))

/-- The relative correction of the square of the coordinate `A` that keeps the corrected point on
the sphere. -/
noncomputable def spinOmega (Ξ χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 * (1 - spinE Ξ χ p ^ 2) / (1 - p.2 ^ 2 - spinB p ^ 2)

/-- The factor of the coordinate `A` in the first coordinate of the spun annulus. -/
noncomputable def spinW (Ξ χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ξ (spinB p) * Real.sqrt (1 + spinOmega Ξ χ p)

/-- The first coordinate of the spun annulus. -/
noncomputable def spinX (Ξ χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := spinW Ξ χ p * spinA p

/-- The height of the spun annulus. -/
noncomputable def spinH (Ξ χ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Ξ (spinB p) * p.2 * spinE Ξ χ p

/-- The spun annulus of an arc: the arc is turned about the plane `x = 0` in `ℝ³ × ℝ`, and the
sphere swept out is parametrized by its latitude circles, corrected near the equator so that the
height of the point with parameters `(θ, c)` is `c`. -/
noncomputable def spinMap (Ξ Y Z χ : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (!₂[spinX Ξ χ p, Y (spinB p), Z (spinB p)], spinH Ξ χ p)

section Basic

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- For `|c| ≤ 1` the number `1 - c²` is not negative. -/
theorem one_sub_sq_nonneg {c : ℝ} (hc : |c| ≤ 1) : 0 ≤ 1 - c ^ 2 := by
  have := abs_le.1 hc
  nlinarith

/-- For `|c| < 1` the number `1 - c²` is positive. -/
theorem one_sub_sq_pos {c : ℝ} (hc : |c| < 1) : 0 < 1 - c ^ 2 := by
  have := abs_lt.1 hc
  nlinarith

/-- The point with coordinates `A`, `B` and height `c` lies on the unit sphere. -/
theorem spinB_sq_add_spinA_sq {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    spinB p ^ 2 + spinA p ^ 2 = 1 - p.2 ^ 2 := by
  have h := Real.sq_sqrt (one_sub_sq_nonneg hp)
  have h' := Real.sin_sq_add_cos_sq p.1
  simp only [spinB, spinA, mul_pow, h]
  nlinarith

/-- The square of the coordinate `A` in terms of the height and of the coordinate `B`. -/
theorem spinA_sq {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : spinA p ^ 2 = 1 - p.2 ^ 2 - spinB p ^ 2 := by
  linarith [spinB_sq_add_spinA_sq hp]

/-- The square of the coordinate `B` is at most `1 - c²`. -/
theorem spinB_sq_le {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : spinB p ^ 2 ≤ 1 - p.2 ^ 2 := by
  have := spinB_sq_add_spinA_sq hp
  nlinarith [sq_nonneg (spinA p)]

/-- The coordinate `B` lies in `[-1, 1]`. -/
theorem abs_spinB_le_one {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : |spinB p| ≤ 1 := by
  have h := spinB_sq_le hp
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg p.2]

/-- Outside the window of the arc the height is not corrected. -/
theorem spinE_eq_one_of_not_mem (hA : SpinArc Ξ Y Z b₁ b₂ r₀) {p : ℝ × ℝ}
    (h : ¬(b₁ < spinB p ∧ spinB p < b₂)) : spinE Ξ χ p = 1 := by
  simp [spinE, (hA.std _ h).1]

/-- Where the cutoff vanishes the height is not corrected. -/
theorem spinE_eq_one_of_le (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {p : ℝ × ℝ} (h : c₁ ≤ |p.2|) :
    spinE Ξ χ p = 1 := by
  simp [spinE, hC.zero _ h]

/-- The bound of `|log Ξ|` is not negative. -/
theorem SpinCutoff.M_nonneg (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) : 0 ≤ M :=
  le_trans (abs_nonneg _) (hC.logBound 0)

/-- The exponent of the correction factor is bounded by the bound of `|log Ξ|`. -/
theorem abs_chi_mul_log_le (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) (c B : ℝ) :
    |χ c * Real.log (Ξ B)| ≤ M := by
  rw [abs_mul, abs_of_nonneg (hC.nonneg c)]
  calc χ c * |Real.log (Ξ B)| ≤ 1 * M :=
        mul_le_mul (hC.le_one c) (hC.logBound B) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- The square of the correction factor is bounded in terms of the bound of `|log Ξ|`. -/
theorem spinE_sq_le (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) (p : ℝ × ℝ) :
    spinE Ξ χ p ^ 2 ≤ Real.exp (2 * M) := by
  have h := abs_le.1 (abs_chi_mul_log_le hC p.2 (spinB p))
  rw [spinE, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  push_cast
  linarith [h.1]

/-- Where the correction factor is not `1`, the point is in the window of the arc and near the
equator, and there is room on the sphere for the corrected height. -/
theorem spin_room (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {p : ℝ × ℝ}
    (he : spinE Ξ χ p ≠ 1) :
    b₁ < spinB p ∧ spinB p < b₂ ∧ |p.2| < c₁ ∧
      0 < 1 - spinB p ^ 2 - p.2 ^ 2 * spinE Ξ χ p ^ 2 ∧ 0 < 1 - p.2 ^ 2 - spinB p ^ 2 := by
  have h1 : b₁ < spinB p ∧ spinB p < b₂ := by
    by_contra h
    exact he (spinE_eq_one_of_not_mem hA h)
  have h2 : |p.2| < c₁ := by
    by_contra h
    exact he (spinE_eq_one_of_le hC (not_lt.1 h))
  have h3 : p.2 ^ 2 < c₁ ^ 2 := by
    rw [← sq_abs p.2]
    exact pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
  have h4 : spinB p ^ 2 < b₂ ^ 2 :=
    pow_lt_pow_left₀ h1.2 (by linarith [hA.b₁_pos]) two_ne_zero
  have h5 := hC.c₁_small
  have h6 := spinE_sq_le hC p
  have h7 : (1 : ℝ) ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith [hC.M_nonneg])
  have h8 : 0 ≤ p.2 ^ 2 := sq_nonneg _
  have h9 : 0 ≤ spinE Ξ χ p ^ 2 := sq_nonneg _
  refine ⟨h1.1, h1.2, h2, ?_, ?_⟩
  · have : p.2 ^ 2 * spinE Ξ χ p ^ 2 ≤ c₁ ^ 2 * Real.exp (2 * M) :=
      mul_le_mul h3.le h6 h9 (sq_nonneg _)
    linarith
  · have : c₁ ^ 2 * 1 ≤ c₁ ^ 2 * Real.exp (2 * M) :=
      mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
    linarith

/-- Where the height is not corrected, the coordinate `A` is not corrected either. -/
theorem spinOmega_eq_zero {p : ℝ × ℝ} (he : spinE Ξ χ p = 1) : spinOmega Ξ χ p = 0 := by
  simp [spinOmega, he]

/-- The corrected point stays on the same side of the plane `A = 0`. -/
theorem one_add_spinOmega_pos (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    (p : ℝ × ℝ) : 0 < 1 + spinOmega Ξ χ p := by
  by_cases he : spinE Ξ χ p = 1
  · rw [spinOmega_eq_zero he]
    norm_num
  · obtain ⟨-, -, -, h4, h5⟩ := spin_room hA hC he
    have : 1 + spinOmega Ξ χ p =
        (1 - spinB p ^ 2 - p.2 ^ 2 * spinE Ξ χ p ^ 2) / (1 - p.2 ^ 2 - spinB p ^ 2) := by
      rw [spinOmega]
      field_simp
      ring
    rw [this]
    exact div_pos h4 h5

/-- The point of the spun annulus lies on the circle swept by the point of the arc with
coordinate `B`. -/
theorem spinX_sq_add_spinH_sq (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    spinX Ξ χ p ^ 2 + spinH Ξ χ p ^ 2 = Ξ (spinB p) ^ 2 * (1 - spinB p ^ 2) := by
  have h1 := Real.sq_sqrt (one_add_spinOmega_pos hA hC p).le
  have h2 := spinA_sq hp
  simp only [spinX, spinW, spinH, mul_pow, h1, h2]
  by_cases he : spinE Ξ χ p = 1
  · rw [spinOmega_eq_zero he, he]
    ring
  · obtain ⟨-, -, -, h4, h5⟩ := spin_room hA hC he
    have : (1 + spinOmega Ξ χ p) * (1 - p.2 ^ 2 - spinB p ^ 2) =
        1 - spinB p ^ 2 - p.2 ^ 2 * spinE Ξ χ p ^ 2 := by
      rw [spinOmega]
      field_simp
      ring
    calc Ξ (spinB p) ^ 2 * (1 + spinOmega Ξ χ p) * (1 - p.2 ^ 2 - spinB p ^ 2) +
          Ξ (spinB p) ^ 2 * p.2 ^ 2 * spinE Ξ χ p ^ 2
        = Ξ (spinB p) ^ 2 * ((1 + spinOmega Ξ χ p) * (1 - p.2 ^ 2 - spinB p ^ 2)) +
          Ξ (spinB p) ^ 2 * p.2 ^ 2 * spinE Ξ χ p ^ 2 := by ring
      _ = Ξ (spinB p) ^ 2 * (1 - spinB p ^ 2) := by rw [this]; ring

end Basic

section Smooth

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- The coordinate `B` is smooth away from the poles. -/
theorem contDiffAt_spinB {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ spinB p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_snd.pow 2)
  exact (h1.sqrt (one_sub_sq_pos hp).ne').mul (Real.contDiff_sin.contDiffAt.comp p contDiffAt_fst)

/-- The coordinate `A` is smooth away from the poles. -/
theorem contDiffAt_spinA {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ spinA p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_snd.pow 2)
  exact (h1.sqrt (one_sub_sq_pos hp).ne').mul (Real.contDiff_cos.contDiffAt.comp p contDiffAt_fst)

/-- The correction factor of the height is smooth away from the poles. -/
theorem contDiffAt_spinE (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ (spinE Ξ χ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => Ξ (spinB q)) p :=
    hA.smoothΞ.contDiffAt.comp p (contDiffAt_spinB hp)
  have h2 : ContDiffAt ℝ ∞ (fun q => Real.log (Ξ (spinB q))) p := h1.log (hA.pos _).ne'
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => χ q.2) p :=
    hC.smooth.contDiffAt.comp p contDiffAt_snd
  exact ((h3.mul h2).neg).exp

/-- The relative correction of the coordinate `A` is smooth away from the poles: near the
points with `A = 0` it vanishes identically. -/
theorem contDiffAt_spinOmega (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ (spinOmega Ξ χ) p := by
  by_cases hD : 1 - p.2 ^ 2 - spinB p ^ 2 = 0
  · -- the correction vanishes near `p`
    have hev : spinOmega Ξ χ =ᶠ[𝓝 p] fun _ => 0 := by
      have hcont : ContinuousAt spinB p := (contDiffAt_spinB hp).continuousAt
      by_cases hB : b₁ ≤ spinB p ∧ spinB p ≤ b₂
      · have hc : c₁ < |p.2| := by
          by_contra hcon
          rw [not_lt] at hcon
          have h1 : p.2 ^ 2 ≤ c₁ ^ 2 := by
            rw [← sq_abs p.2]
            exact pow_le_pow_left₀ (abs_nonneg _) hcon 2
          have h2 : spinB p ^ 2 ≤ b₂ ^ 2 :=
            pow_le_pow_left₀ (by linarith [hA.b₁_pos, hB.1]) hB.2 2
          have h3 := hC.c₁_small
          have h4 : (1 : ℝ) ≤ Real.exp (2 * M) := Real.one_le_exp (by linarith [hC.M_nonneg])
          have h5 : c₁ ^ 2 * 1 ≤ c₁ ^ 2 * Real.exp (2 * M) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          linarith
        have hopen : ∀ᶠ q : ℝ × ℝ in 𝓝 p, c₁ < |q.2| :=
          (continuous_abs.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hc)
        filter_upwards [hopen] with q hq
        exact spinOmega_eq_zero (spinE_eq_one_of_le hC hq.le)
      · rw [not_and_or, not_le, not_le] at hB
        rcases hB with hB | hB
        · filter_upwards [hcont.eventually (gt_mem_nhds hB)] with q hq
          exact spinOmega_eq_zero (spinE_eq_one_of_not_mem hA fun h => by linarith [h.1])
        · filter_upwards [hcont.eventually (lt_mem_nhds hB)] with q hq
          exact spinOmega_eq_zero (spinE_eq_one_of_not_mem hA fun h => by linarith [h.2])
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hE := contDiffAt_spinE hA hC hp
    have hB := contDiffAt_spinB hp
    have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 ^ 2 * (1 - spinE Ξ χ q ^ 2)) p :=
      (contDiffAt_snd.pow 2).mul (contDiffAt_const.sub (hE.pow 2))
    have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2 - spinB q ^ 2) p :=
      (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sub (hB.pow 2)
    exact hnum.div hden hD

/-- The factor of the coordinate `A` is smooth away from the poles. -/
theorem contDiffAt_spinW (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ (spinW Ξ χ) p :=
  (hA.smoothΞ.contDiffAt.comp p (contDiffAt_spinB hp)).mul
    ((contDiffAt_const.add (contDiffAt_spinOmega hA hC hp)).sqrt
      (one_add_spinOmega_pos hA hC p).ne')

/-- The spun annulus is smooth away from the poles. -/
theorem contDiffAt_spinMap (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : ContDiffAt ℝ ∞ (spinMap Ξ Y Z χ) p := by
  have hB := contDiffAt_spinB hp
  refine ContDiffAt.prodMk ?_ ?_
  · rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (contDiffAt_spinW hA hC hp).mul (contDiffAt_spinA hp)
    · exact hA.smoothY.contDiffAt.comp p hB
    · exact hA.smoothZ.contDiffAt.comp p hB
  · exact ((hA.smoothΞ.contDiffAt.comp p hB).mul contDiffAt_snd).mul (contDiffAt_spinE hA hC hp)

end Smooth

section Levels

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- The spun annulus is periodic in the angle. -/
theorem spinMap_periodic (t c : ℝ) :
    spinMap Ξ Y Z χ (t + 2 * Real.pi, c) = spinMap Ξ Y Z χ (t, c) := by
  simp [spinMap, spinX, spinW, spinOmega, spinE, spinH, spinB, spinA]

/-- Near the equator the height of the point with parameters `(θ, c)` is `c`. -/
theorem spinH_of_abs_le (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (h : |p.2| ≤ c₀) : spinH Ξ χ p = p.2 := by
  have hpos := hA.pos (spinB p)
  rw [spinH, spinE, hC.one _ h, one_mul, Real.exp_neg, Real.exp_log hpos]
  field_simp

/-- At the equator the spun annulus is the closed curve made of the arc and its mirror image. -/
theorem spinMap_zero (t : ℝ) : spinMap Ξ Y Z χ (t, 0) =
    (!₂[Ξ (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)], 0) := by
  simp [spinMap, spinX, spinW, spinOmega, spinH, spinB, spinA]

/-- Near the top the spun annulus is the round sphere, parametrized by its latitude circles. -/
theorem spinMap_of_lt (hA : SpinArc Ξ Y Z b₁ b₂ r₀) {p : ℝ × ℝ} (hp : |p.2| < 1)
    (h : 1 - b₁ ^ 2 < p.2 ^ 2) : spinMap Ξ Y Z χ p =
      (!₂[Real.sqrt (1 - p.2 ^ 2) * Real.cos p.1, Real.sqrt (1 - p.2 ^ 2) * Real.sin p.1, 0],
        p.2) := by
  have h1 := spinB_sq_le hp.le
  have h2 : ¬(b₁ < spinB p ∧ spinB p < b₂) := by
    rintro ⟨h3, -⟩
    have h4 : b₁ ^ 2 < spinB p ^ 2 := pow_lt_pow_left₀ h3 hA.b₁_pos.le two_ne_zero
    linarith
  obtain ⟨h3, h4, h5⟩ := hA.std _ h2
  have h6 : spinE Ξ χ p = 1 := spinE_eq_one_of_not_mem hA h2
  have h7 : spinOmega Ξ χ p = 0 := spinOmega_eq_zero h6
  simp only [spinMap, spinX, spinW, spinH, h3, h4, h5, h6, h7]
  simp [spinA, spinB]

/-- The product of `Ξ` and the correction factor is bounded below. -/
theorem exp_neg_le_mul_spinE (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    (p : ℝ × ℝ) : Real.exp (-M) ≤ Ξ (spinB p) * spinE Ξ χ p := by
  have hpos := hA.pos (spinB p)
  have h1 : Ξ (spinB p) * spinE Ξ χ p =
      Real.exp ((1 - χ p.2) * Real.log (Ξ (spinB p))) := by
    rw [spinE, ← Real.exp_log hpos, ← Real.exp_add, Real.log_exp]
    congr 1
    ring
  rw [h1]
  apply Real.exp_le_exp.2
  have h2 := abs_le.1 (hC.logBound (spinB p))
  have h3 := hC.nonneg p.2
  have h4 := hC.le_one p.2
  nlinarith

/-- The height of the spun annulus is bounded below in terms of the parameter. -/
theorem mul_exp_neg_le_spinH (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hc : 0 ≤ p.2) : p.2 * Real.exp (-M) ≤ spinH Ξ χ p := by
  have h := exp_neg_le_mul_spinE hA hC p
  have : spinH Ξ χ p = p.2 * (Ξ (spinB p) * spinE Ξ χ p) := by
    rw [spinH]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h hc

/-- The height of the spun annulus is at most the parameter outside the window of the arc, and
at most `r₀` inside. -/
theorem spinH_le_max (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : spinH Ξ χ p ≤ max p.2 r₀ := by
  by_cases h : b₁ < spinB p ∧ spinB p < b₂
  · have h1 := spinX_sq_add_spinH_sq hA hC hp
    have h2 := hA.bound _ h.1 h.2
    have h3 : spinH Ξ χ p ^ 2 ≤ r₀ ^ 2 := by nlinarith [sq_nonneg (spinX Ξ χ p)]
    exact le_trans (abs_le_of_sq_le_sq' h3 hA.r₀_pos.le).2 (le_max_right _ _)
  · have h1 : spinE Ξ χ p = 1 := spinE_eq_one_of_not_mem hA h
    rw [spinH, h1, (hA.std _ h).1]
    simp

end Levels

section Embedding

variable {Ξ Y Z χ : ℝ → ℝ} {b₁ b₂ r₀ c₀ c₁ M : ℝ}

/-- The corrected height `c ↦ c * exp (-(χ c * ℓ))` is strictly increasing, as the cutoff varies
slowly. -/
theorem strictMono_mul_exp (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M) {ℓ : ℝ} (hℓ : |ℓ| ≤ M) :
    StrictMono fun c : ℝ => c * Real.exp (-(χ c * ℓ)) := by
  apply strictMono_of_deriv_pos
  intro c
  have hχ : HasDerivAt χ (deriv χ c) c := (hC.smooth.differentiable (by simp) c).hasDerivAt
  have h1 : HasDerivAt (fun c : ℝ => Real.exp (-(χ c * ℓ)))
      (Real.exp (-(χ c * ℓ)) * (-(deriv χ c * ℓ))) c := ((hχ.mul_const ℓ).neg).exp
  have h2 : HasDerivAt (fun c : ℝ => c * Real.exp (-(χ c * ℓ)))
      (1 * Real.exp (-(χ c * ℓ)) + c * (Real.exp (-(χ c * ℓ)) * (-(deriv χ c * ℓ)))) c :=
    (hasDerivAt_id c).mul h1
  rw [h2.deriv]
  have h3 : |c * deriv χ c * ℓ| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |c * deriv χ c| * |ℓ| ≤ |c * deriv χ c| * M :=
          mul_le_mul_of_nonneg_left hℓ (abs_nonneg _)
      _ ≤ 1 / 2 := hC.slow c
  have h4 := (abs_le.1 h3).2
  have h5 : 0 < Real.exp (-(χ c * ℓ)) := Real.exp_pos _
  have h6 : 1 * Real.exp (-(χ c * ℓ)) + c * (Real.exp (-(χ c * ℓ)) * (-(deriv χ c * ℓ))) =
      Real.exp (-(χ c * ℓ)) * (1 - c * deriv χ c * ℓ) := by ring
  rw [h6]
  exact mul_pos h5 (by linarith)

/-- The spun annulus is injective modulo the period of the angle. -/
theorem spinMap_injective (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p q : ℝ × ℝ} (hp : |p.2| < 1) (hq : |q.2| < 1)
    (h : spinMap Ξ Y Z χ p = spinMap Ξ Y Z χ q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  have h1 : (spinMap Ξ Y Z χ p).1 = (spinMap Ξ Y Z χ q).1 := congrArg Prod.fst h
  have hH : spinH Ξ χ p = spinH Ξ χ q := congrArg Prod.snd h
  have hX : spinX Ξ χ p = spinX Ξ χ q := congrFun (congrArg WithLp.ofLp h1) 0
  have hY : Y (spinB p) = Y (spinB q) := congrFun (congrArg WithLp.ofLp h1) 1
  have hZ : Z (spinB p) = Z (spinB q) := congrFun (congrArg WithLp.ofLp h1) 2
  have hB : spinB p = spinB q := by
    refine hA.inj _ _ (abs_spinB_le_one hp.le) (abs_spinB_le_one hq.le) ?_ hY hZ
    rw [← spinX_sq_add_spinH_sq hA hC hp.le, ← spinX_sq_add_spinH_sq hA hC hq.le, hX, hH]
  have hpos := hA.pos (spinB p)
  have hc : p.2 = q.2 := by
    have hmono := strictMono_mul_exp hC (hC.logBound (spinB p))
    apply hmono.injective
    have h2 : Ξ (spinB p) * (p.2 * Real.exp (-(χ p.2 * Real.log (Ξ (spinB p))))) =
        Ξ (spinB p) * (q.2 * Real.exp (-(χ q.2 * Real.log (Ξ (spinB p))))) := by
      have h3 := hH
      simp only [spinH, spinE] at h3
      rw [← hB] at h3
      linarith
    exact mul_left_cancel₀ hpos.ne' h2
  refine ⟨hc, ?_⟩
  have hE : spinE Ξ χ p = spinE Ξ χ q := by simp only [spinE, hB, hc]
  have hO : spinOmega Ξ χ p = spinOmega Ξ χ q := by simp only [spinOmega, hB, hc, hE]
  have hW : spinW Ξ χ p = spinW Ξ χ q := by simp only [spinW, hB, hO]
  have hWpos : 0 < spinW Ξ χ p :=
    mul_pos hpos (Real.sqrt_pos.2 (one_add_spinOmega_pos hA hC p))
  have hAeq : spinA p = spinA q := by
    have h2 : spinW Ξ χ p * spinA p = spinW Ξ χ p * spinA q := by
      have h3 := hX
      simp only [spinX] at h3
      rw [← hW] at h3
      exact h3
    exact mul_left_cancel₀ hWpos.ne' h2
  have hR : 0 < Real.sqrt (1 - p.2 ^ 2) := Real.sqrt_pos.2 (one_sub_sq_pos hp)
  have hcos : Real.cos p.1 = Real.cos q.1 := by
    have h2 := hAeq
    simp only [spinA, ← hc] at h2
    exact mul_left_cancel₀ hR.ne' h2
  have hsin : Real.sin p.1 = Real.sin q.1 := by
    have h2 := hB
    simp only [spinB, ← hc] at h2
    exact mul_left_cancel₀ hR.ne' h2
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin

/-- The differential of the spun annulus is injective. -/
theorem injective_fderiv_spinMap (hA : SpinArc Ξ Y Z b₁ b₂ r₀) (hC : SpinCutoff Ξ χ b₂ c₀ c₁ M)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : Function.Injective (fderiv ℝ (spinMap Ξ Y Z χ) p) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hd : DifferentiableAt ℝ (spinMap Ξ Y Z χ) p :=
    (contDiffAt_spinMap hA hC hp).differentiableAt (by simp)
  have hline := hasDerivAt_comp_line hd w
  rw [hw] at hline
  -- the parameters along the line
  set θ : ℝ → ℝ := fun s => p.1 + s * w.1 with hθ
  set c : ℝ → ℝ := fun s => p.2 + s * w.2 with hc
  have hpt : ∀ s : ℝ, p + s • w = (θ s, c s) := fun s => by
    ext <;> simp [hθ, hc]
  have hθd : HasDerivAt θ w.1 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1).congr_deriv (one_mul _)
  have hcd : HasDerivAt c w.2 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add p.2).congr_deriv (one_mul _)
  have hθ0 : θ 0 = p.1 := by simp [hθ]
  have hc0 : c 0 = p.2 := by simp [hc]
  have hline' : HasDerivAt (fun s : ℝ => spinMap Ξ Y Z χ (θ s, c s)) 0 0 := by
    refine hline.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [hpt]
  -- the coordinates along the line
  have hH : HasDerivAt (fun s : ℝ => spinH Ξ χ (θ s, c s)) 0 0 := hasDerivAt_snd hline'
  have h1 : HasDerivAt (fun s : ℝ => (spinMap Ξ Y Z χ (θ s, c s)).1)
      (0 : EuclideanSpace ℝ (Fin 3)) 0 := hasDerivAt_fst hline'
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ => (spinMap Ξ Y Z χ (θ s, c s)).1 i) 0 0 :=
    hasDerivAt_euclidean_iff.1 h1
  have hX : HasDerivAt (fun s : ℝ => spinX Ξ χ (θ s, c s)) 0 0 := hcoord 0
  have hYd : HasDerivAt (fun s : ℝ => Y (spinB (θ s, c s))) 0 0 := hcoord 1
  have hZd : HasDerivAt (fun s : ℝ => Z (spinB (θ s, c s))) 0 0 := hcoord 2
  -- the coordinate `B` along the line
  set R : ℝ := Real.sqrt (1 - p.2 ^ 2) with hR
  have hRpos : 0 < R := Real.sqrt_pos.2 (one_sub_sq_pos hp)
  have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 - c s ^ 2)) (-(p.2 * w.2) / R) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => 1 - c s ^ 2) (-(2 * p.2 * w.2)) 0 :=
      ((hcd.pow 2).const_sub 1).congr_deriv (by rw [hc0]; norm_num)
    have h4 := h2.sqrt (by rw [hc0]; exact (one_sub_sq_pos hp).ne')
    refine h4.congr_deriv ?_
    rw [hc0, ← hR]
    field_simp
  set Bc : ℝ → ℝ := fun s => spinB (θ s, c s) with hBc
  set Bd : ℝ := -(p.2 * w.2) / R * Real.sin p.1 + R * (Real.cos p.1 * w.1) with hBd
  have hB : HasDerivAt Bc Bd 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (θ s)) (Real.cos p.1 * w.1) 0 := by
      have h3 := (Real.hasDerivAt_sin (θ 0)).comp 0 hθd
      rwa [hθ0] at h3
    have h4 := hsq.mul h2
    rw [hθ0, hc0, ← hR] at h4
    exact h4
  have hB0 : Bc 0 = spinB p := by simp [hBc, hθ0, hc0]
  -- the point stays on the circle of the arc point
  have hid : (fun s : ℝ => Ξ (Bc s) ^ 2 * (1 - Bc s ^ 2)) =ᶠ[𝓝 0]
      fun s : ℝ => spinX Ξ χ (θ s, c s) ^ 2 + spinH Ξ χ (θ s, c s) ^ 2 := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |c s| < 1 := by
      have hcc : ContinuousAt (fun s : ℝ => |c s|) 0 := hcd.continuousAt.abs
      exact hcc.eventually (gt_mem_nhds (by show |c 0| < 1; rw [hc0]; exact hp))
    filter_upwards [hev] with s hs
    exact (spinX_sq_add_spinH_sq hA hC (p := (θ s, c s)) hs.le).symm
  have hL : HasDerivAt (fun s : ℝ => spinX Ξ χ (θ s, c s) ^ 2 + spinH Ξ χ (θ s, c s) ^ 2)
      (0 : ℝ) 0 := by
    have h2 : HasDerivAt
        (fun s : ℝ => spinX Ξ χ (θ s, c s) ^ 2 + spinH Ξ χ (θ s, c s) ^ 2) _ 0 :=
      (hX.pow 2).add (hH.pow 2)
    exact h2.congr_deriv (by simp)
  have hΞd : ∀ B : ℝ, HasDerivAt Ξ (deriv Ξ B) B := fun B =>
    (hA.smoothΞ.differentiable (by simp) B).hasDerivAt
  have hΞB : HasDerivAt (fun s : ℝ => Ξ (Bc s)) (deriv Ξ (Bc 0) * Bd) 0 :=
    (hΞd (Bc 0)).comp 0 hB
  have hRHS : HasDerivAt (fun s : ℝ => Ξ (Bc s) ^ 2 * (1 - Bc s ^ 2))
      (2 * Ξ (Bc 0) * (deriv Ξ (Bc 0) * Bd) * (1 - Bc 0 ^ 2) +
        Ξ (Bc 0) ^ 2 * (-(2 * Bc 0 * Bd))) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Ξ (Bc s) ^ 2 * (1 - Bc s ^ 2)) _ 0 :=
      (hΞB.pow 2).mul ((hB.pow 2).const_sub 1)
    refine h2.congr_deriv ?_
    norm_num
  have hkey : 2 * Ξ (Bc 0) * (deriv Ξ (Bc 0) * Bd) * (1 - Bc 0 ^ 2) +
      Ξ (Bc 0) ^ 2 * (-(2 * Bc 0 * Bd)) = 0 :=
    hRHS.unique (hL.congr_of_eventuallyEq hid)
  have hΞpos := hA.pos (Bc 0)
  -- the coordinate `B` is stationary
  have hBd0 : Bd = 0 := by
    by_contra hne
    have hY' : deriv Y (Bc 0) = 0 := by
      have h2 : HasDerivAt (fun s : ℝ => Y (Bc s)) (deriv Y (Bc 0) * Bd) 0 :=
        ((hA.smoothY.differentiable (by simp) (Bc 0)).hasDerivAt).comp 0 hB
      exact (mul_eq_zero.1 (h2.unique hYd)).resolve_right hne
    have hZ' : deriv Z (Bc 0) = 0 := by
      have h2 : HasDerivAt (fun s : ℝ => Z (Bc s)) (deriv Z (Bc 0) * Bd) 0 :=
        ((hA.smoothZ.differentiable (by simp) (Bc 0)).hasDerivAt).comp 0 hB
      exact (mul_eq_zero.1 (h2.unique hZd)).resolve_right hne
    have hreg := hA.reg (Bc 0) (by rw [hB0]; exact abs_spinB_le_one hp.le) hY' hZ'
    apply hreg
    have h3 : Ξ (Bc 0) * Bd * (Ξ (Bc 0) * Bc 0 - deriv Ξ (Bc 0) * (1 - Bc 0 ^ 2)) = 0 := by
      linear_combination (-1 / 2 : ℝ) * hkey
    rcases mul_eq_zero.1 h3 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hΞpos.ne'
      · exact absurd h hne
    · exact h
  rw [hBd0] at hB hΞB
  -- the height
  have hχd : HasDerivAt (fun s : ℝ => χ (c s)) (deriv χ p.2 * w.2) 0 := by
    have h2 := ((hC.smooth.differentiable (by simp) (c 0)).hasDerivAt).comp 0 hcd
    rwa [hc0] at h2
  have hlog : HasDerivAt (fun s : ℝ => Real.log (Ξ (Bc s)))
      (deriv Ξ (Bc 0) * 0 / Ξ (Bc 0)) 0 := hΞB.log hΞpos.ne'
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(χ (c s) * Real.log (Ξ (Bc s)))))
      (Real.exp (-(χ (c 0) * Real.log (Ξ (Bc 0)))) *
        (-(deriv χ p.2 * w.2 * Real.log (Ξ (Bc 0)) +
          χ (c 0) * (deriv Ξ (Bc 0) * 0 / Ξ (Bc 0))))) 0 := ((hχd.mul hlog).neg).exp
  have hH' : HasDerivAt (fun s : ℝ => spinH Ξ χ (θ s, c s))
      ((deriv Ξ (Bc 0) * 0 * c 0 + Ξ (Bc 0) * w.2) *
          Real.exp (-(χ (c 0) * Real.log (Ξ (Bc 0)))) +
        Ξ (Bc 0) * c 0 * (Real.exp (-(χ (c 0) * Real.log (Ξ (Bc 0)))) *
          (-(deriv χ p.2 * w.2 * Real.log (Ξ (Bc 0)) +
            χ (c 0) * (deriv Ξ (Bc 0) * 0 / Ξ (Bc 0)))))) 0 := (hΞB.mul hcd).mul hexp
  have hkey2 := hH'.unique hH
  have hw2 : w.2 = 0 := by
    have he := Real.exp_pos (-(χ (c 0) * Real.log (Ξ (Bc 0))))
    have hslow : |p.2 * deriv χ p.2 * Real.log (Ξ (Bc 0))| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |p.2 * deriv χ p.2| * |Real.log (Ξ (Bc 0))| ≤ |p.2 * deriv χ p.2| * M :=
            mul_le_mul_of_nonneg_left (hC.logBound _) (abs_nonneg _)
        _ ≤ 1 / 2 := hC.slow p.2
    have h3 : Ξ (Bc 0) * Real.exp (-(χ (c 0) * Real.log (Ξ (Bc 0)))) *
        (w.2 * (1 - p.2 * deriv χ p.2 * Real.log (Ξ (Bc 0)))) = 0 := by
      rw [hc0] at hkey2 ⊢
      linear_combination hkey2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (mul_pos hΞpos he).ne'
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exfalso
        linarith [(abs_le.1 hslow).2]
  have hBd' : R * (Real.cos p.1 * w.1) = 0 := by
    have h3 := hBd0
    rw [hBd, hw2] at h3
    simpa using h3
  by_cases hcos : Real.cos p.1 = 0
  · -- at the two points of the latitude circle with `A = 0` the first coordinate decides
    have hsin : Real.sin p.1 ≠ 0 := by
      intro h
      have h3 := Real.sin_sq_add_cos_sq p.1
      rw [h, hcos] at h3
      norm_num at h3
    have hWd : DifferentiableAt ℝ (fun s : ℝ => spinW Ξ χ (θ s, c s)) 0 := by
      have h3 : DifferentiableAt ℝ (spinW Ξ χ) (θ 0, c 0) := by
        rw [hθ0, hc0]
        exact (contDiffAt_spinW hA hC hp).differentiableAt (by simp)
      have h4 : DifferentiableAt ℝ (fun s : ℝ => ((θ s, c s) : ℝ × ℝ)) 0 :=
        hθd.differentiableAt.prodMk hcd.differentiableAt
      exact DifferentiableAt.comp (0 : ℝ) h3 h4
    have hAd : HasDerivAt (fun s : ℝ => spinA (θ s, c s)) (R * (-Real.sin p.1 * w.1)) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => Real.cos (θ s)) (-Real.sin p.1 * w.1) 0 := by
        have h4 := (Real.hasDerivAt_cos (θ 0)).comp 0 hθd
        rwa [hθ0] at h4
      have h5 : HasDerivAt (fun s : ℝ => spinA (θ s, c s)) _ 0 := hsq.mul h3
      refine h5.congr_deriv ?_
      rw [hθ0, hc0, ← hR, hw2]
      simp
    have hX' : HasDerivAt (fun s : ℝ => spinX Ξ χ (θ s, c s))
        (deriv (fun s : ℝ => spinW Ξ χ (θ s, c s)) 0 * spinA (θ 0, c 0) +
          spinW Ξ χ (θ 0, c 0) * (R * (-Real.sin p.1 * w.1))) 0 := hWd.hasDerivAt.mul hAd
    have hkey3 := hX'.unique hX
    have hA0 : spinA (θ 0, c 0) = 0 := by simp [spinA, hθ0, hcos]
    have hW0 : 0 < spinW Ξ χ (θ 0, c 0) :=
      mul_pos (hA.pos _) (Real.sqrt_pos.2 (one_add_spinOmega_pos hA hC _))
    rw [hA0] at hkey3
    have h6 : spinW Ξ χ (θ 0, c 0) * R * Real.sin p.1 * w.1 = 0 := by
      linear_combination -hkey3
    have hw1 : w.1 = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · exfalso
        rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact hW0.ne' h
          · exact hRpos.ne' h
        · exact hsin h
      · exact h
    exact Prod.ext hw1 hw2
  · have hw1 : w.1 = 0 := by
      rcases mul_eq_zero.1 hBd' with h | h
      · exact absurd h hRpos.ne'
      · exact (mul_eq_zero.1 h).resolve_left hcos
    exact Prod.ext hw1 hw2

end Embedding

section Assembly

variable {Ξ Y Z : ℝ → ℝ} {b₁ b₂ r₀ : ℝ}

/-- The logarithm of the arc function `Ξ` is bounded. -/
theorem SpinArc.exists_abs_log_le (hA : SpinArc Ξ Y Z b₁ b₂ r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B, |Real.log (Ξ B)| ≤ M := by
  have hc : Continuous fun B => Real.log (Ξ B) :=
    Real.continuousOn_log.comp_continuous hA.smoothΞ.continuous fun B => (hA.pos B).ne'
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc b₁ b₂)
    hc.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun B => ?_⟩
  by_cases hB : b₁ < B ∧ B < b₂
  · exact le_trans (by simpa using hM₀ B ⟨hB.1.le, hB.2.le⟩) (le_max_left _ _)
  · rw [(hA.std B hB).1, Real.log_one, abs_zero]
    exact le_max_right _ _

/-- A cutoff adapted to an arc exists. -/
theorem SpinArc.exists_spinCutoff (hA : SpinArc Ξ Y Z b₁ b₂ r₀) :
    ∃ (χ : ℝ → ℝ) (c₀ c₁ M : ℝ), SpinCutoff Ξ χ b₂ c₀ c₁ M ∧ c₁ ≤ 1 / 2 := by
  obtain ⟨M, hM0, hM⟩ := hA.exists_abs_log_le
  have hb : 0 < 1 - b₂ ^ 2 := by nlinarith [hA.b₂_lt, hA.b₁_lt, hA.b₁_pos]
  set c₁ : ℝ := Real.sqrt (1 - b₂ ^ 2) * Real.exp (-M) / 2 with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  have hsq : Real.sqrt (1 - b₂ ^ 2) ^ 2 = 1 - b₂ ^ 2 := Real.sq_sqrt hb.le
  have hexp : Real.exp (-M) ^ 2 * Real.exp (2 * M) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : ((2 : ℕ) : ℝ) * -M + 2 * M = 0 := by push_cast; ring
    rw [this, Real.exp_zero]
  have hsmall : c₁ ^ 2 * Real.exp (2 * M) < 1 - b₂ ^ 2 := by
    have h1 : c₁ ^ 2 * Real.exp (2 * M) = (1 - b₂ ^ 2) / 4 := by
      rw [hc₁]
      calc (Real.sqrt (1 - b₂ ^ 2) * Real.exp (-M) / 2) ^ 2 * Real.exp (2 * M)
          = Real.sqrt (1 - b₂ ^ 2) ^ 2 * (Real.exp (-M) ^ 2 * Real.exp (2 * M)) / 4 := by ring
        _ = (1 - b₂ ^ 2) / 4 := by rw [hsq, hexp, mul_one]
    rw [h1]
    linarith
  have hc₁le : c₁ ≤ 1 / 2 := by
    have h1 : Real.sqrt (1 - b₂ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
      nlinarith [sq_nonneg b₂]
    have h2 : Real.exp (-M) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 : 0 ≤ Real.sqrt (1 - b₂ ^ 2) := Real.sqrt_nonneg _
    have h4 : 0 < Real.exp (-M) := Real.exp_pos _
    rw [hc₁]
    nlinarith
  have hη : 0 < 1 / (2 * (M + 1)) := by positivity
  obtain ⟨χ, c₀, hc₀, hc₀₁, hχs, hχ0, hχ1, hone, hzero, hslow⟩ := exists_slow_cutoff hc₁pos hη
  refine ⟨χ, c₀, c₁, M, ⟨hχs, hχ0, hχ1, hone, hzero, fun c => ?_, hc₀, hc₀₁, hM, hsmall⟩, hc₁le⟩
  have h1 := hslow c
  have h2 : 1 / (2 * (M + 1)) * M ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |c * deriv χ c| * M ≤ 1 / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right h1 hM0
    _ ≤ 1 / 2 := h2

/-- **The spun annulus of an arc.**  For an arc as in `Knot.Annulus.SpinArc` there is a collared
annulus in `ℝ³ × ℝ` from the closed curve `t ↦ (Ξ (sin t) cos t, Y (sin t), Z (sin t))`, made of
the arc and its mirror image in the plane `x = 0`, to a round circle of the plane `z = 0` centred
at the origin.  Near every point its height is the parameter or it is the spun map of a cutoff. -/
theorem SpinArc.exists_annulus (hA : SpinArc Ξ Y Z b₁ b₂ r₀) :
    ∃ (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ F ∧
      (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) =
        (!₂[Ξ (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)], u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (!₂[r * Real.cos t, r * Real.sin t, 0], u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ p, Function.Injective (fderiv ℝ F p)) ∧
      ∃ χ c₀ c₁ M, SpinCutoff Ξ χ b₂ c₀ c₁ M ∧ ∀ p, (∀ᶠ q in 𝓝 p, (F q).2 = q.2) ∨
        (0 < p.2 ∧ p.2 < 1 ∧ F =ᶠ[𝓝 p] spinMap Ξ Y Z χ) := by
  obtain ⟨χ, c₀, c₁, M, hC, hc₁le⟩ := hA.exists_spinCutoff
  have hM0 := hC.M_nonneg
  have hc₀ := hC.c₀_pos
  have hc₀₁ := hC.c₀_lt
  have hb₁ := hA.b₁_pos
  have hb₁1 : b₁ < 1 := lt_trans hA.b₁_lt hA.b₂_lt
  have hexp0 : 0 < Real.exp (-M) := Real.exp_pos _
  have hexp1 : Real.exp (-M) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith)
  -- the level above which the annulus is round
  set c₂ : ℝ := Real.sqrt (1 - b₁ ^ 2 / 2) with hc₂
  have hc₂sq : c₂ ^ 2 = 1 - b₁ ^ 2 / 2 := Real.sq_sqrt (by nlinarith)
  have hc₂half : 1 / 2 < c₂ := by
    rw [hc₂, Real.lt_sqrt (by norm_num)]
    nlinarith
  have hc₂lt : c₂ < 1 := by
    rw [hc₂, Real.sqrt_lt' one_pos]
    nlinarith
  set bh : ℝ := (1 + max c₂ r₀) / 2 with hbh
  have hmax : max c₂ r₀ < 1 := max_lt hc₂lt hA.r₀_lt
  have hbh1 : max c₂ r₀ < bh := by rw [hbh]; linarith
  have hbh2 : bh < 1 := by rw [hbh]; linarith
  set b : ℝ := (1 + bh) / 2 with hb
  have habs : ∀ c : ℝ, -c₀ < c → c < 1 → |c| < 1 := fun c h h' =>
    abs_lt.2 ⟨by linarith, h'⟩
  have hround : ∀ t c : ℝ, c₂ < c → c < 1 → spinMap Ξ Y Z χ (t, c) =
      (!₂[Real.sqrt (1 - c ^ 2) * Real.cos t, Real.sqrt (1 - c ^ 2) * Real.sin t, 0], c) := by
    intro t c h h'
    refine spinMap_of_lt hA (p := (t, c)) (abs_lt.2 ⟨by linarith, h'⟩) ?_
    have : c₂ ^ 2 < c ^ 2 := pow_lt_pow_left₀ h (by linarith) two_ne_zero
    show 1 - b₁ ^ 2 < c ^ 2
    nlinarith
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8⟩ := exists_collared
    (G := spinMap Ξ Y Z χ) (a₀ := -c₀) (a := 0) (al := c₀ * Real.exp (-M) / 2) (a₁ := c₀)
    (b₁ := c₂) (bh := bh) (b := b) (b₀ := 1) (by linarith) le_rfl (by positivity)
    (by nlinarith) (by linarith) (lt_of_le_of_lt (le_max_left _ _) hbh1) (by rw [hb]; linarith)
    (by rw [hb]; linarith) (by rw [hb]; linarith)
    (fun p h h' => contDiffAt_spinMap hA hC (habs _ h h'))
    (fun t c => spinMap_periodic t c)
    (fun t c h h' => spinH_of_abs_le hA hC (p := (t, c)) (abs_le.2 ⟨by linarith, by linarith⟩))
    (fun t c h h' => by rw [hround t c h h'])
    (fun t c h h' => by
      have h1 := mul_exp_neg_le_spinH hA hC (p := (t, c)) (by linarith)
      have h2 : c₀ * Real.exp (-M) ≤ c * Real.exp (-M) :=
        mul_le_mul_of_nonneg_right h hexp0.le
      have h3 : 0 < c₀ * Real.exp (-M) := by positivity
      show c₀ * Real.exp (-M) / 2 < spinH Ξ χ (t, c)
      linarith)
    (fun t c h h' => by
      have h1 := spinH_le_max hA hC (p := (t, c))
        (abs_le.2 ⟨by linarith, by linarith⟩)
      have h2 : max c r₀ ≤ max c₂ r₀ := max_le_max h' le_rfl
      show spinH Ξ χ (t, c) < bh
      linarith)
    (fun s t c c' h1 h2 h3 h4 h =>
      spinMap_injective hA hC (p := (s, c)) (q := (t, c')) (habs _ h1 h2) (habs _ h3 h4) h)
    (fun p h h' => injective_fderiv_spinMap hA hC (habs _ h h'))
  have hb0 : c₂ < b := by
    have := lt_of_le_of_lt (le_max_left c₂ r₀) hbh1
    rw [hb]
    linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  have hbpos : 0 < 1 - b ^ 2 := by nlinarith
  refine ⟨F, Real.sqrt (1 - b ^ 2), Real.sqrt_pos.2 hbpos, hF1, hF2, ?_, ?_, hF5, hF6, hF7,
    χ, c₀, c₁, M, hC, fun p => (hF8 p).imp_right fun h => ⟨h.1, h.2.1.trans hb1, h.2.2⟩⟩
  · obtain ⟨ε, hε, h⟩ := hF3
    refine ⟨ε, hε, fun t u hu => ?_⟩
    rw [h t u hu, spinMap_zero]
  · obtain ⟨ε, hε, h⟩ := hF4
    refine ⟨ε, hε, fun t u hu => ?_⟩
    rw [h t u hu, hround t b hb0 hb1]

end Assembly

end Annulus

end Knot
