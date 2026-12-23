/-
The orbit box: near a point, a curve cut out by two coordinates is a short piece of an orbit.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.Gronwall

/-!
# The orbit box of a curve cut out by two coordinates

Let `Θ` be the flow of a vector field `V` on `ℝ³`, and let a set `Γ` be given near a point `p`
as the set where the first two coordinates of a local diffeomorphism `Ψ` have their values at
`p` (and, for a curve with an end point at `p`, where the third coordinate is at least its value
at `p`).  If the field preserves the second coordinate, and changes the first coordinate at a
rate bounded by the deviation of that coordinate from its value at `p`, then the orbit of `p`
stays in the curve by Grönwall's lemma, the third coordinate is strictly monotone along it, and
by the inverse function theorem the curve is, near `p`, a short segment of the orbit of `p`
(`Knot.exists_orbit_box`).

This is the local input for the classification of the level curves of a surface in `ℝ³` by the
flow of a tangent field (`Flow.IsLocallyOrbit`).
-/

open Set Filter Topology
open scoped ContDiff

namespace Knot

/-- **Grönwall's lemma between the times `0` and `t`**, for `t` of either sign: a function that
vanishes at `0` and whose derivative is bounded by a multiple of its absolute value between `0`
and `t` vanishes at `t`. -/
theorem eq_zero_of_abs_hasDerivAt_le_uIcc {g g' : ℝ → ℝ} {M t : ℝ}
    (hg : ∀ s ∈ uIcc 0 t, HasDerivAt g (g' s) s) (hb : ∀ s ∈ uIcc 0 t, |g' s| ≤ M * |g s|)
    (h0 : g 0 = 0) : g t = 0 := by
  rcases le_total 0 t with h | h
  · rw [uIcc_of_le h] at hg hb
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := g) (f' := g') (K := M)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) h0
      (fun s hs => by simpa [Real.norm_eq_abs] using hb s ⟨hs.1, hs.2.le⟩) t ⟨h, le_rfl⟩
  · rw [uIcc_of_ge h] at hg hb
    have hd : ∀ s ∈ Icc 0 (-t), HasDerivAt (fun s => g (-s)) (-g' (-s)) s := by
      intro s hs
      have h1 := (hg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h1
    have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun s => g (-s))
      (f' := fun s => -g' (-s)) (K := M) (a := 0) (b := -t)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simpa using h0)
      (fun s hs => by
        simpa [Real.norm_eq_abs] using hb (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (-t) ⟨by linarith, le_rfl⟩
    simpa using key

/-- A smooth map of `ℝ³` to itself whose derivative at `p` is injective is injective on an open
neighbourhood of `p` (inverse function theorem). -/
theorem exists_isOpen_injOn_of_injective_fderiv
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} (hW : IsOpen W)
    (hpW : p ∈ W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (hinj : Function.Injective (fderiv ℝ Ψ p)) :
    ∃ W₁ : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W₁ ∧ p ∈ W₁ ∧ W₁ ⊆ W ∧ InjOn Ψ W₁ := by
  have hcd : ContDiffAt ℝ ∞ Ψ p := hΨ.contDiffAt (hW.mem_nhds hpW)
  set e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ p).toLinearMap hinj).toContinuousLinearEquiv with he
  have hee : (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Ψ p := by
    ext z
    simp [he]
  have hd : HasFDerivAt Ψ (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p := by
    rw [hee]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  refine ⟨(hcd.toOpenPartialHomeomorph Ψ hd (by simp)).source ∩ W,
    (hcd.toOpenPartialHomeomorph Ψ hd (by simp)).open_source.inter hW,
    ⟨hcd.mem_toOpenPartialHomeomorph_source hd (by simp), hpW⟩, inter_subset_right, ?_⟩
  intro q₁ h₁ q₂ h₂ h
  refine (hcd.toOpenPartialHomeomorph Ψ hd (by simp)).injOn h₁.1 h₂.1 ?_
  rw [ContDiffAt.toOpenPartialHomeomorph_coe]
  exact h

/-- **The orbit box.**  Let `Θ` be the flow of the continuous field `V` on `ℝ³`, and let the set
`Γ` be given near the point `p` by a smooth map `Ψ` with injective derivative at `p`: inside the
open set `W` it consists of the points where the first two coordinates of `Ψ` have their values
at `p` and the third coordinate lies in an interval `Q` containing its value at `p`.  Suppose
that the field does not vanish at `p`, preserves the second coordinate of `Ψ`, and changes the
first coordinate at a rate bounded by its deviation from the value at `p` where the third
coordinate is in `Q`.  Then the third coordinate is strictly monotone along the orbit of `p` for
a short time, and in a neighbourhood of `p` the set `Γ` is the part of that short orbit segment
where the third coordinate is in `Q`. -/
theorem exists_orbit_box {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : Continuous V)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t)
    {Γ W : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)} (hW : IsOpen W)
    (hpW : p ∈ W) (hVp : V p ≠ 0)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (hΨinj : Function.Injective (fderiv ℝ Ψ p))
    {Q : Set ℝ} (hQ : Q.OrdConnected) (hpQ : Ψ p 2 ∈ Q)
    (hΓ : Γ ∩ W = {q | q ∈ W ∧ Ψ q 0 = Ψ p 0 ∧ Ψ q 1 = Ψ p 1 ∧ Ψ q 2 ∈ Q})
    (h1 : ∀ q ∈ W, fderiv ℝ Ψ q (V q) 1 = 0)
    {M : ℝ} (h0 : ∀ q ∈ W, Ψ q 2 ∈ Q → |fderiv ℝ Ψ q (V q) 0| ≤ M * |Ψ q 0 - Ψ p 0|) :
    ∃ ε > 0, ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      (StrictMonoOn (fun t => Ψ (Θ t p) 2) (Ioo (-ε) ε) ∨
        StrictAntiOn (fun t => Ψ (Θ t p) 2) (Ioo (-ε) ε)) ∧
      Γ ∩ U = (fun t => Θ t p) '' {t | t ∈ Ioo (-ε) ε ∧ Ψ (Θ t p) 2 ∈ Q} := by
  set x : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Θ t p with hxdef
  have hx : ∀ t, HasDerivAt x (V (x t)) t := fun t => hΘ t p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hx0 : x 0 = p := hΘ0 p
  -- the orbit stays in `W` for a short time
  obtain ⟨δ₀, hδ₀, hδ₀W⟩ : ∃ δ₀ > 0, ∀ t, |t| < δ₀ → x t ∈ W := by
    have hmem : x ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hxc.continuousAt.preimage_mem_nhds (by rw [hx0]; exact hW.mem_nhds hpW)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨δ, hδ, fun t ht => hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])⟩
  -- the derivatives of the coordinates of `Ψ` along the orbit
  have hdiff : ∀ q ∈ W, DifferentiableAt ℝ Ψ q := fun q hq =>
    (hΨ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq)
  have hder : ∀ t, x t ∈ W → ∀ i : Fin 3,
      HasDerivAt (fun s => Ψ (x s) i) (fderiv ℝ Ψ (x t) (V (x t)) i) t := by
    intro t ht i
    have h2 : HasDerivAt (fun s => Ψ (x s)) (fderiv ℝ Ψ (x t) (V (x t))) t :=
      (hdiff _ ht).hasFDerivAt.comp_hasDerivAt t (hx t)
    exact (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2
  -- the third coordinate moves along the orbit at `p`
  set κ : ℝ := fderiv ℝ Ψ p (V p) 2 with hκ
  have hκ0 : κ ≠ 0 := by
    intro h
    apply hVp
    apply hΨinj
    rw [map_zero]
    ext i
    fin_cases i
    · have := h0 p hpW hpQ
      rw [sub_self, abs_zero, mul_zero] at this
      simpa using abs_nonpos_iff.1 this
    · simpa using h1 p hpW
    · simpa using h
  have hcont : ContinuousAt (fun t => κ * fderiv ℝ Ψ (x t) (V (x t)) 2) 0 := by
    have h2 : ContinuousAt (fderiv ℝ Ψ) (x 0) := by
      rw [hx0]
      exact (hΨ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hpW)
    have h3 : ContinuousAt (fun t => fderiv ℝ Ψ (x t)) 0 :=
      ContinuousAt.comp (f := x) h2 hxc.continuousAt
    have h4 : ContinuousAt (fun t => fderiv ℝ Ψ (x t) (V (x t))) 0 :=
      h3.clm_apply (hV.comp hxc).continuousAt
    exact continuousAt_const.mul ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp h4)
  have hpos0 : 0 < κ * fderiv ℝ Ψ (x 0) (V (x 0)) 2 := by
    rw [hx0]
    exact mul_self_pos.2 hκ0
  obtain ⟨δ₁, hδ₁, hδ₁δ₀, hδ₁pos⟩ : ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧
      ∀ t, |t| < δ₁ → 0 < κ * fderiv ℝ Ψ (x t) (V (x t)) 2 := by
    have hmem := hcont.eventually (lt_mem_nhds hpos0)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨min δ δ₀, lt_min hδ hδ₀, min_le_right _ _, fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht (min_le_left _ _))⟩
  have hIW : ∀ t ∈ Ioo (-δ₁) δ₁, x t ∈ W := fun t ht =>
    hδ₀W t (lt_of_lt_of_le (abs_lt.2 ht) hδ₁δ₀)
  have h0I : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
  -- so the third coordinate is strictly monotone along the orbit
  have hmonoκ : StrictMonoOn (fun t => κ * Ψ (x t) 2) (Ioo (-δ₁) δ₁) := by
    have hd : ∀ t ∈ Ioo (-δ₁) δ₁, HasDerivAt (fun s => κ * Ψ (x s) 2)
        (κ * fderiv ℝ Ψ (x t) (V (x t)) 2) t := fun t ht => (hder t (hIW t ht) 2).const_mul κ
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hd t ht).deriv]
    exact hδ₁pos t (abs_lt.2 ht)
  have hmono : StrictMonoOn (fun t => Ψ (x t) 2) (Ioo (-δ₁) δ₁) ∨
      StrictAntiOn (fun t => Ψ (x t) 2) (Ioo (-δ₁) δ₁) := by
    rcases lt_or_gt_of_ne hκ0 with hneg | hpos
    · right
      intro s hs t ht hst
      exact (mul_lt_mul_left_of_neg hneg).1 (hmonoκ hs ht hst)
    · left
      intro s hs t ht hst
      exact lt_of_mul_lt_mul_left (hmonoκ hs ht hst) hpos.le
  have hbetween : ∀ t ∈ Ioo (-δ₁) δ₁, ∀ s ∈ uIcc 0 t,
      s ∈ Ioo (-δ₁) δ₁ ∧ Ψ (x s) 2 ∈ uIcc (Ψ p 2) (Ψ (x t) 2) := by
    intro t ht s hs
    have hsI : s ∈ Ioo (-δ₁) δ₁ := ordConnected_Ioo.uIcc_subset h0I ht hs
    refine ⟨hsI, ?_⟩
    have hp2 : Ψ p 2 = Ψ (x 0) 2 := by rw [hx0]
    rw [hp2]
    rcases hmono with hm | hm
    · rcases mem_uIcc.1 hs with h | h
      · exact mem_uIcc.2 (Or.inl ⟨hm.monotoneOn h0I hsI h.1, hm.monotoneOn hsI ht h.2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨hm.monotoneOn ht hsI h.1, hm.monotoneOn hsI h0I h.2⟩)
    · rcases mem_uIcc.1 hs with h | h
      · exact mem_uIcc.2 (Or.inr ⟨hm.antitoneOn hsI ht h.2, hm.antitoneOn h0I hsI h.1⟩)
      · exact mem_uIcc.2 (Or.inl ⟨hm.antitoneOn hsI h0I h.2, hm.antitoneOn ht hsI h.1⟩)
  -- the first two coordinates keep their values while the third is in `Q`
  have hconst1 : ∀ t ∈ Ioo (-δ₁) δ₁, Ψ (x t) 1 = Ψ p 1 := by
    intro t ht
    have key := eq_zero_of_abs_hasDerivAt_le_uIcc (g := fun s => Ψ (x s) 1 - Ψ p 1)
      (g' := fun s => fderiv ℝ Ψ (x s) (V (x s)) 1) (M := 0) (t := t)
      (fun s hs => (hder s (hIW s (hbetween t ht s hs).1) 1).sub_const _)
      (fun s hs => by rw [h1 _ (hIW s (hbetween t ht s hs).1)]; simp) (by simp [hx0])
    exact sub_eq_zero.1 key
  have hgron : ∀ t ∈ Ioo (-δ₁) δ₁, Ψ (x t) 2 ∈ Q → Ψ (x t) 0 = Ψ p 0 := by
    intro t ht htQ
    have key := eq_zero_of_abs_hasDerivAt_le_uIcc (g := fun s => Ψ (x s) 0 - Ψ p 0)
      (g' := fun s => fderiv ℝ Ψ (x s) (V (x s)) 0) (M := M) (t := t)
      (fun s hs => (hder s (hIW s (hbetween t ht s hs).1) 0).sub_const _)
      (fun s hs => h0 _ (hIW s (hbetween t ht s hs).1)
        (hQ.uIcc_subset hpQ htQ (hbetween t ht s hs).2)) (by simp [hx0])
    exact sub_eq_zero.1 key
  -- a neighbourhood on which `Ψ` is injective, and a shorter time
  obtain ⟨W₁, hW₁o, hpW₁, hW₁W, hW₁inj⟩ :=
    exists_isOpen_injOn_of_injective_fderiv hW hpW hΨ hΨinj
  obtain ⟨ε, hε, hεδ₁, hεW₁⟩ : ∃ ε > 0, ε < δ₁ ∧ ∀ t, |t| ≤ ε → x t ∈ W₁ := by
    have hmem : x ⁻¹' W₁ ∈ 𝓝 (0 : ℝ) :=
      hxc.continuousAt.preimage_mem_nhds (by rw [hx0]; exact hW₁o.mem_nhds hpW₁)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hmem
    refine ⟨min η δ₁ / 2, by positivity, ?_, fun t ht => hball ?_⟩
    · have := min_le_right η δ₁
      linarith
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have := min_le_left η δ₁
      linarith
  have hIsub : Icc (-ε) ε ⊆ Ioo (-δ₁) δ₁ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcκ : ContinuousOn (fun t => κ * Ψ (x t) 2) (Icc (-ε) ε) := fun t ht =>
    ((hder t (hIW t (hIsub ht)) 2).const_mul κ).continuousAt.continuousWithinAt
  refine ⟨ε, hε, W₁ ∩ (fun q => κ * Ψ q 2) ⁻¹' Ioo (κ * Ψ (x (-ε)) 2) (κ * Ψ (x ε) 2),
    ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun q => κ * Ψ q 2) W₁ :=
      continuousOn_const.mul ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
          (hΨ.continuousOn.mono hW₁W))
    exact hc.isOpen_inter_preimage hW₁o isOpen_Ioo
  · refine ⟨hpW₁, ?_⟩
    have hm1 := hmonoκ (hIsub ⟨le_rfl, by linarith⟩) h0I (by linarith : -ε < 0)
    have hm2 := hmonoκ h0I (hIsub ⟨by linarith, le_rfl⟩) hε
    simp only [hx0] at hm1 hm2
    exact ⟨hm1, hm2⟩
  · rcases hmono with hm | hm
    · exact Or.inl (hm.mono fun t ht => hIsub ⟨ht.1.le, ht.2.le⟩)
    · exact Or.inr (hm.mono fun t ht => hIsub ⟨ht.1.le, ht.2.le⟩)
  · ext q
    constructor
    · rintro ⟨hqΓ, hqW₁, hqI⟩
      have hq : q ∈ Γ ∩ W := ⟨hqΓ, hW₁W hqW₁⟩
      rw [hΓ] at hq
      obtain ⟨-, hq0, hq1, hqQ⟩ := hq
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Ioo (by linarith : -ε ≤ ε) hcκ hqI
      have hteq' : Ψ (x t) 2 = Ψ q 2 := mul_left_cancel₀ hκ0 hteq
      have htI : t ∈ Ioo (-δ₁) δ₁ := hIsub ⟨ht.1.le, ht.2.le⟩
      have htQ : Ψ (x t) 2 ∈ Q := by
        rw [hteq']
        exact hqQ
      refine ⟨t, ⟨ht, htQ⟩, ?_⟩
      apply hW₁inj (hεW₁ t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)) hqW₁
      ext i
      fin_cases i
      · simpa using (hgron t htI htQ).trans hq0.symm
      · simpa using (hconst1 t htI).trans hq1.symm
      · simpa using hteq'
    · rintro ⟨t, ⟨ht, htQ⟩, rfl⟩
      have htI : t ∈ Ioo (-δ₁) δ₁ := hIsub ⟨ht.1.le, ht.2.le⟩
      have hmem : x t ∈ Γ ∩ W := by
        rw [hΓ]
        exact ⟨hIW t htI, hgron t htI htQ, hconst1 t htI, htQ⟩
      refine ⟨hmem.1, hεW₁ t (abs_le.2 ⟨ht.1.le, ht.2.le⟩), ?_, ?_⟩
      · exact hmonoκ (hIsub ⟨le_rfl, by linarith⟩) htI ht.1
      · exact hmonoκ htI (hIsub ⟨by linarith, le_rfl⟩) ht.2

end Knot
