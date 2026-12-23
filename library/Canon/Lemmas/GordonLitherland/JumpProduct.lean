/-
The product of two jumps along a crossing circle and its changes at crossings.
-/
import Canon.Lemmas.GordonLitherland.CrossingSign
import Canon.Lemmas.Knot.GordonLitherland.TangentCone

/-!
# The product of two jumps along a circle

Two weighted families of loops of a crossed pair, each with a potential on the colour `C`, give
at every point of the circles off both a product of jumps, which does not depend on the chart and
is locally constant.  Where exactly one loop of one family crosses a circle, the product changes
by `-4π` times the crossing sign, the weight, the direction of the loop and the other jump; round
each circle the changes sum to zero.

## Main definitions

* `Knot.GordonLitherland.IsGenericFamily`: loops in general position to the circles.
* `Knot.GordonLitherland.jumpProduct`, `Knot.GordonLitherland.circleSign`.

## Main results

* `Knot.GordonLitherland.eventually_jumpProduct_sub_eq`: the change at a crossing.
* `Knot.GordonLitherland.sum_jumpProduct_changes_eq_zero`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- Finitely many loops, each in `F` or in `S`, that meet `X` in finitely many points, each
point once, and cross `X` there. -/
structure IsGenericFamily {J : Type*} (F S X : Set E3) (a : J → ℝ → E3) : Prop where
  /-- The loops are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (a j)
  /-- The loops are closed. -/
  periodic : ∀ j, Function.Periodic (a j) (2 * Real.pi)
  /-- Each loop lies in one of the surfaces. -/
  mem : ∀ j, (∀ t, a j t ∈ F) ∨ ∀ t, a j t ∈ S
  /-- The loops meet the circles in finitely many points. -/
  finite : (curveSupport a ∩ X).Finite
  /-- Each of these points is passed once. -/
  unique : ∀ j j' t t', a j t ∈ X → a j' t' = a j t →
    j' = j ∧ ∃ k : ℤ, t' - t = k * (2 * Real.pi)
  /-- At these points the loops are not tangent to the circles. -/
  transversal : ∀ j t, a j t ∈ X →
    ¬(deriv (a j) t ∈ tangentConeAt ℝ F (a j t) ∧ deriv (a j) t ∈ tangentConeAt ℝ S (a j t))

/-- A value of the product of the jumps of `Φ` and `Φ'` at `y`, in some chart. -/
def IsJumpProduct {p : ℝ} (F S X B C : Set E3) (Φ Φ' : E3 → AddCircle p) (f f' : E3 → ℝ) (y : E3)
    (v : ℝ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph E3 E3) (g g' : ℝ), IsCrossingChart F S X B C φ ∧ y ∈ φ.source ∧
    ContinuousOn Φ φ.source ∧ ContinuousOn Φ' φ.source ∧ IsQuadrantJump Φ f φ g ∧
      IsQuadrantJump Φ' f' φ g' ∧ v = g * g'

/-- The product of the jumps at `y`; `0` where there is none. -/
def jumpProduct {p : ℝ} (F S X B C : Set E3) (Φ Φ' : E3 → AddCircle p) (f f' : E3 → ℝ)
    (y : E3) : ℝ :=
  open scoped Classical in
  if h : ∃ v, IsJumpProduct F S X B C Φ Φ' f f' y v then h.choose else 0

/-- The sign of the crossing at time `t` of the curve `γ` of a circle. -/
def circleSign (F S X B C : Set E3) (γ : ℝ → E3) (t : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ φ : OpenPartialHomeomorph E3 E3, IsCrossingChart F S X B C φ ∧ γ t ∈ φ.source then
    crossingSign h.choose (γ t) (deriv γ t)
  else 0

variable {F S X B C : Set E3} {φ ψ : OpenPartialHomeomorph E3 E3} {p : ℝ}
  {Φ Φ' : E3 → AddCircle p} {f f' : E3 → ℝ} {y x : E3} {v g : ℝ}

/-- The sign of a product is the product of the signs. -/
theorem real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
      ring
    · simp
    · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
      ring
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
      ring
    · simp
    · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
      ring

/-- A chart that is part of another one has the same jump. -/
theorem IsQuadrantJump.restrict (hg : IsQuadrantJump Φ f φ g) (h : IsCrossingChart F S X B C φ)
    (hψ : IsCrossingChart F S X B C ψ) (hsub : ∀ q ∈ ψ.source, q ∈ φ.source ∧ ψ q = φ q)
    (hΦ : ContinuousOn Φ φ.source) : IsQuadrantJump Φ f ψ g := by
  intro θ hθ hlift q hq q' hq' h0 h1 h0' h1'
  obtain ⟨θ₀, hθ₀, hlift₀⟩ := h.exists_lift hΦ
  have hss : ψ.source ⊆ φ.source := fun z hz => (hsub z hz).1
  have e := hψ.lift_sub_eq hθ hlift (hθ₀.mono hss) (fun z hz => hlift₀ z (hss hz)) hq hq'
  rw [(hsub q hq).2] at h0 h1
  rw [(hsub q' hq').2] at h0' h1'
  have := hg θ₀ hθ₀ hlift₀ q (hss hq) q' (hss hq') h0 h1 h0' h1'
  linarith

/-- The product of the jumps is computed in any chart. -/
theorem jumpProduct_eq (hf : IsPotentialOn C Φ f) (hf' : IsPotentialOn C Φ' f') (hy : y ∈ X)
    (hv : IsJumpProduct F S X B C Φ Φ' f f' y v) : jumpProduct F S X B C Φ Φ' f f' y = v := by
  have hex : ∃ v, IsJumpProduct F S X B C Φ Φ' f f' y v := ⟨v, hv⟩
  rw [jumpProduct, dif_pos hex]
  obtain ⟨φ₁, g₁, g₁', h₁, hy₁, hc₁, hc₁', hg₁, hg₁', e₁⟩ := hex.choose_spec
  obtain ⟨φ₂, g₂, g₂', h₂, hy₂, hc₂, hc₂', hg₂, hg₂', e₂⟩ := hv
  rw [e₁, e₂]
  exact IsQuadrantJump.mul_eq_mul h₁ h₂ hy₁ hy₂ hy hc₁ hc₂ hc₁' hc₂' hf hf' hg₁ hg₁' hg₂ hg₂'

/-- In any chart, a velocity of a loop crossing the circles has different transverse
components, and only one of them when the loop lies in one of the surfaces. -/
theorem IsCrossingChart.fderiv_loop_apply (h : IsCrossingChart F S X B C φ) {z : ℝ → E3} {t : ℝ}
    (hz : DifferentiableAt ℝ z t) (hmem : (∀ s, z s ∈ F) ∨ ∀ s, z s ∈ S) (hzX : z t ∈ X)
    (hq : z t ∈ φ.source)
    (htr : ¬(deriv z t ∈ tangentConeAt ℝ F (z t) ∧ deriv z t ∈ tangentConeAt ℝ S (z t))) :
    ((∀ s, z s ∈ F) → fderiv ℝ φ (z t) (deriv z t) 0 = 0) ∧
      ((∀ s, z s ∈ S) → fderiv ℝ φ (z t) (deriv z t) 1 = 0) ∧
        fderiv ℝ φ (z t) (deriv z t) 0 ≠ fderiv ℝ φ (z t) (deriv z t) 1 := by
  set v := fderiv ℝ φ (z t) (deriv z t) with hv
  have hd := hasDerivAt_chart_comp h.mem_maximalAtlas hz hq
  have hev : ∀ᶠ s in 𝓝 t, z s ∈ φ.source :=
    hz.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq)
  have hcomp : ∀ k : Fin 3, (∀ᶠ s in 𝓝 t, φ (z s) k = 0) → v k = 0 := fun k hk =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hk)
  have hF0 : (∀ s, z s ∈ F) → v 0 = 0 := fun hF =>
    hcomp 0 (hev.mono fun s hs => (h.mem_left_iff _ hs).1 (hF s))
  have hS1 : (∀ s, z s ∈ S) → v 1 = 0 := fun hS =>
    hcomp 1 (hev.mono fun s hs => (h.mem_right_iff _ hs).1 (hS s))
  refine ⟨hF0, hS1, fun heq => htr ?_⟩
  have h01 : v 0 = 0 ∧ v 1 = 0 := by
    rcases hmem with hF | hS
    · exact ⟨hF0 hF, heq ▸ hF0 hF⟩
    · exact ⟨heq.trans (hS1 hS), hS1 hS⟩
  obtain ⟨e0, e1⟩ := (h.mem_circles_iff _ hq).1 hzX
  have hcone : ∀ A H, φ '' (φ.source ∩ A) = φ.target ∩ H →
      (∀ s : ℝ, φ (z t) + s • v ∈ H) → deriv z t ∈ tangentConeAt ℝ A (z t) := fun A H hA hH => by
    have := tangentConeAt_mono_field (𝕜' := ℝ) (fderiv_chart_symm_mem_posTangentConeAt
      h.mem_maximalAtlas hA hq (v := v) (Eventually.of_forall hH))
    rwa [hv, (fderiv_chart_apply_symm h.mem_maximalAtlas hq _).2] at this
  exact ⟨hcone F {w | w 0 = 0} (image_eq_of_mem_iff h.mem_left_iff) fun s => by
      simp [e0, h01.1],
    hcone S {w | w 1 = 0} (image_eq_of_mem_iff h.mem_right_iff) fun s => by simp [e1, h01.2]⟩

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}
  {J J' : Type*} [Fintype J] [Fintype J'] {w : J → ℤ} {w' : J' → ℤ} {a : J → ℝ → E3}
  {a' : J' → ℝ → E3}

/-- The velocity of a component of a link does not vanish. -/
theorem deriv_link_ne_zero (c : Link (𝓡 3) E3 m) (i : Fin m) (t : ℝ) : deriv (c i) t ≠ 0 := by
  have h := c.mfderiv_ne_zero i t
  rw [mfderiv_eq_fderiv] at h
  intro h0
  refine h (ContinuousLinearMap.ext_ring ?_)
  rw [fderiv_apply_one_eq_deriv, h0]
  rfl

/-- A component of a link is smooth as a curve. -/
theorem contDiff_link (c : Link (𝓡 3) E3 m) (i : Fin m) : ContDiff ℝ ∞ (c i) :=
  contMDiff_iff_contDiff.1 (c.contMDiff i)

/-- The sign of the crossing is computed in any chart. -/
theorem circleSign_eq (i : Fin m) {t : ℝ} (hφ : IsCrossingChart F S c.carrier B C φ)
    (hq : c i t ∈ φ.source) :
    circleSign F S c.carrier B C (c i) t = crossingSign φ (c i t) (deriv (c i) t) := by
  have hX : ∀ s, c i s ∈ c.carrier := fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have hex : ∃ ψ : OpenPartialHomeomorph E3 E3,
      IsCrossingChart F S c.carrier B C ψ ∧ c i t ∈ ψ.source := ⟨φ, hφ, hq⟩
  rw [circleSign, dif_pos hex]
  obtain ⟨hψ, hqψ⟩ := hex.choose_spec
  have hd := ((contDiff_link c i).differentiable (by simp) t)
  obtain ⟨u0, u1⟩ := hψ.fderiv_circle_apply hd hX hqψ
  obtain ⟨u0', u1'⟩ := hφ.fderiv_circle_apply hd hX hq
  exact hψ.crossingSign_eq hφ hqψ hq (hX t) u0 u1 u0' u1'

/-- The sign of a crossing is `1` or `-1`, and it is constant along each circle. -/
theorem circleSign_eq_circleSign (h : IsCrossedPair L c F S) (hc : IsColouring F S B C) (i : Fin m)
    (t : ℝ) : circleSign F S c.carrier B C (c i) t = circleSign F S c.carrier B C (c i) 0 ∧
      circleSign F S c.carrier B C (c i) t ^ 2 = 1 := by
  have hX : ∀ s, c i s ∈ c.carrier := fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have hloc : ∀ t, ∀ᶠ s in 𝓝 t, circleSign F S c.carrier B C (c i) t =
      circleSign F S c.carrier B C (c i) s := by
    intro t
    obtain ⟨φ, hφ, hq, -⟩ := h.exists_isCrossingChart hc (hX t) univ_mem
    filter_upwards [hφ.eventually_crossingSign_eq (contDiff_link c i) hX
        (deriv_link_ne_zero c i t) hq,
      (contDiff_link c i).continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq)]
      with s hs hsq
    rw [circleSign_eq i hφ hq, circleSign_eq i hφ hsq, hs]
  refine ⟨isPreconnected_univ.induction₂ (fun s r => circleSign F S c.carrier B C (c i) s =
    circleSign F S c.carrier B C (c i) r) (fun s _ => nhdsWithin_le_nhds (hloc s))
    (fun _ _ _ _ _ _ e e' => e.trans e') (fun _ _ _ _ e => e.symm) (mem_univ t) (mem_univ 0), ?_⟩
  obtain ⟨φ, hφ, hq, -⟩ := h.exists_isCrossingChart hc (hX t) univ_mem
  obtain ⟨u0, u1⟩ := hφ.fderiv_circle_apply ((contDiff_link c i).differentiable (by simp) t) hX hq
  rw [circleSign_eq i hφ hq, crossingSign]
  rcases lt_or_gt_of_ne (crossingTriple_ne_zero hφ.mem_maximalAtlas hq u0 u1
    (deriv_link_ne_zero c i t)) with hlt | hgt
  · rw [Real.sign_of_neg hlt]; norm_num
  · rw [Real.sign_of_pos hgt]; norm_num

/-- The product of jumps is locally constant off the two families. -/
theorem eventually_jumpProduct_eq (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) (hp' : ∀ j, Function.Periodic (a' j) (2 * Real.pi))
    {f f' : E3 → ℝ} (hf : IsPotentialOn C (angleSum w a) f)
    (hf' : IsPotentialOn C (angleSum w' a') f') (i : Fin m) {t : ℝ}
    (hoff : c i t ∉ curveSupport a ∪ curveSupport a') :
    ∀ᶠ s in 𝓝 t,
      jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i s) =
        jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i t) := by
  have hX : ∀ s, c i s ∈ c.carrier := fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have hop : IsOpen (curveSupport a ∪ curveSupport a')ᶜ :=
    ((isClosed_curveSupport (fun j => (ha j).continuous) hp).union
      (isClosed_curveSupport (fun j => (ha' j).continuous) hp')).isOpen_compl
  obtain ⟨φ, hφ, hq, hsub⟩ := h.exists_isCrossingChart hc (hX t) (hop.mem_nhds hoff)
  have hc1 : ContinuousOn (angleSum w a) φ.source :=
    (continuousOn_angleSum (fun j => (ha j).of_le ENat.LEInfty.out) hp).mono
      fun q hq hqa => hsub hq (Or.inl hqa)
  have hc2 : ContinuousOn (angleSum w' a') φ.source :=
    (continuousOn_angleSum (fun j => (ha' j).of_le ENat.LEInfty.out) hp').mono
      fun q hq hqa => hsub hq (Or.inr hqa)
  obtain ⟨g, hg⟩ := hφ.exists_isQuadrantJump hc1 hf
  obtain ⟨g', hg'⟩ := hφ.exists_isQuadrantJump hc2 hf'
  filter_upwards [(contDiff_link c i).continuous.continuousAt.preimage_mem_nhds
    (φ.open_source.mem_nhds hq)] with s hs
  rw [jumpProduct_eq hf hf' (hX s) ⟨φ, g, g', hφ, hs, hc1, hc2, hg, hg', rfl⟩,
    jumpProduct_eq hf hf' (hX t) ⟨φ, g, g', hφ, hq, hc1, hc2, hg, hg', rfl⟩]

/-- The product of two jumps is symmetric in the two families. -/
theorem jumpProduct_comm {Φ Φ' : E3 → AddCircle p} {f f' : E3 → ℝ} (hf : IsPotentialOn C Φ f)
    (hf' : IsPotentialOn C Φ' f') (hy : y ∈ X) :
    jumpProduct F S X B C Φ' Φ f' f y = jumpProduct F S X B C Φ Φ' f f' y := by
  by_cases hex : ∃ v, IsJumpProduct F S X B C Φ Φ' f f' y v
  · obtain ⟨v, hv⟩ := hex
    obtain ⟨φ, g, g', h, hys, hc, hc', hg, hg', e⟩ := hv
    rw [jumpProduct_eq hf hf' hy ⟨φ, g, g', h, hys, hc, hc', hg, hg', e⟩,
      jumpProduct_eq hf' hf hy ⟨φ, g', g, h, hys, hc', hc, hg', hg, rfl⟩, e, mul_comm]
  · have hex' : ¬∃ v, IsJumpProduct F S X B C Φ' Φ f' f y v :=
      fun ⟨_, φ, g, g', h, hys, hc, hc', hg, hg', _⟩ =>
        hex ⟨g' * g, φ, g', g, h, hys, hc', hc, hg', hg, rfl⟩
    rw [jumpProduct, jumpProduct, dif_neg hex, dif_neg hex']

/-- **The change at a crossing.**  Let the second family pass through the point `c i τ`, off the
first, at time `t` of its loop `j`.  Then the product changes there by `-4π` times the sign of
the crossing, the weight, the direction of the loop and the jump of the first family. -/
theorem eventually_jumpProduct_sub_eq (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hgen : IsGenericFamily F S c.carrier a') {f f' : E3 → ℝ}
    (hf : IsPotentialOn C (angleSum w a) f) (hf' : IsPotentialOn C (angleSum w' a') f')
    (hφ : IsCrossingChart F S c.carrier B C φ) (hdisj : Disjoint φ.source (curveSupport a))
    (hg : IsQuadrantJump (angleSum w a) f φ g) {i : Fin m} {τ : ℝ} {j : J'} {t : ℝ}
    (hhit : a' j t = c i τ) (hq : c i τ ∈ φ.source) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ + s)) -
        jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ - s)) =
      -(4 * Real.pi) * crossingSign φ (c i τ) (deriv (c i) τ) *
        ((w' j : ℝ) * Real.sign (fderiv ℝ φ (a' j t) (deriv (a' j) t) 1 -
          fderiv ℝ φ (a' j t) (deriv (a' j) t) 0)) * g := by
  have hX : ∀ s, c i s ∈ c.carrier := fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  have hzX : a' j t ∈ c.carrier := hhit ▸ hX τ
  have hzq : a' j t ∈ φ.source := hhit ▸ hq
  obtain ⟨-, -, hne⟩ := hφ.fderiv_loop_apply ((hgen.contDiff j).differentiable (by simp) t)
    (hgen.mem j) hzX hzq (hgen.transversal j t hzX)
  have hFS : curveSupport a' ⊆ F ∪ S := by
    intro z hz
    obtain ⟨j', s, rfl⟩ := mem_iUnion.1 hz
    exact (hgen.mem j').elim (fun h => Or.inl (h s)) fun h => Or.inr (h s)
  obtain ⟨φp, φm, gp, gm, r₀, hr₀, hφp, hφm, hdp, hdm, hap, ham, hsp, hsm, hgp, hgm, hval⟩ :=
    hφ.exists_sub_eq_crossing hgen.contDiff hgen.periodic hFS hf' hzq hzX rfl
      (fun j' t' e => hgen.unique j j' t t' hzX e) hne
  have hΦ : ContinuousOn (angleSum w a) φ.source :=
    (continuousOn_angleSum (fun j => (ha j).of_le ENat.LEInfty.out) hp).mono
      fun q hq => disjoint_left.1 hdisj hq
  have hprod : ∀ (ψ : OpenPartialHomeomorph E3 E3) (gv : ℝ),
      IsCrossingChart F S c.carrier B C ψ → Disjoint ψ.source (curveSupport a') →
      (∀ q ∈ ψ.source, q ∈ φ.source ∧ ψ q = φ q) →
      IsQuadrantJump (angleSum w' a') f' ψ gv → ∀ s, c i s ∈ ψ.source →
      jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i s) = g * gv :=
    fun ψ gv hψ hd hs hgv s hmem => jumpProduct_eq hf hf' (hX s) ⟨ψ, g, gv, hψ, hmem,
      hΦ.mono fun q hq => (hs q hq).1, (continuousOn_angleSum
        (fun j => (hgen.contDiff j).of_le ENat.LEInfty.out) hgen.periodic).mono
          fun q hq => disjoint_left.1 hd hq,
      hg.restrict hφ hψ hs hΦ, hgv, rfl⟩
  -- the sides of the point along the direction of the circle
  obtain ⟨u0, u1⟩ := hφ.fderiv_circle_apply ((contDiff_link c i).differentiable (by simp) τ) hX hq
  set γ₂ := fderiv ℝ φ (c i τ) (deriv (c i) τ) 2 with hγ₂
  have hγne : γ₂ ≠ 0 := by
    intro h0
    refine crossingTriple_ne_zero hφ.mem_maximalAtlas hq u0 u1 (deriv_link_ne_zero c i τ) ?_
    rw [crossingTriple_eq_mul hφ.mem_maximalAtlas hq, ← hγ₂, h0, zero_mul]
  have hd : HasDerivAt (fun s => φ (c i s) 2) γ₂ τ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_chart_comp hφ.mem_maximalAtlas
        ((contDiff_link c i).differentiable (by simp) τ) hq)
  have hnear : ∀ᶠ s in 𝓝 τ, c i s ∈ φ.source ∧ |φ (c i s) 2 - φ (c i τ) 2| < r₀ :=
    Filter.Eventually.and (p := fun s => c i s ∈ φ.source)
      ((contDiff_link c i).continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq))
      ((hd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr₀)).mono fun s hs => by
        rwa [Real.dist_eq] at hs)
  have hdir : ∀ᶠ s in 𝓝[≠] τ, 0 < γ₂ * ((s - τ) * (φ (c i s) 2 - φ (c i τ) 2)) := by
    have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).const_mul γ₂
    filter_upwards [hlim.eventually_const_lt (mul_self_pos.2 hγne), self_mem_nhdsWithin]
      with s hs hne
    rw [slope_def_field] at hs
    have hsq : 0 < (s - τ) * (s - τ) := mul_self_pos.2 (sub_ne_zero.2 hne)
    have := mul_pos hs hsq
    have e : γ₂ * ((φ (c i s) 2 - φ (c i τ) 2) / (s - τ)) * ((s - τ) * (s - τ)) =
        γ₂ * ((s - τ) * (φ (c i s) 2 - φ (c i τ) 2)) := by
      field_simp [sub_ne_zero.2 hne]
    linarith
  have hall : ∀ᶠ s in 𝓝 τ, s ≠ τ → 0 < γ₂ * ((s - τ) * (φ (c i s) 2 - φ (c i τ) 2)) ∧
      c i s ∈ φ.source ∧ |φ (c i s) 2 - φ (c i τ) 2| < r₀ := by
    filter_upwards [eventually_nhdsWithin_iff.1 hdir, hnear] with s hs hs' hne
    exact ⟨hs hne, hs'.1, hs'.2⟩
  have hplus : Tendsto (fun s : ℝ => τ + s) (𝓝[>] 0) (𝓝 τ) :=
    ((continuous_const.add continuous_id).tendsto' 0 τ (add_zero τ)).mono_left nhdsWithin_le_nhds
  have hminus : Tendsto (fun s : ℝ => τ - s) (𝓝[>] 0) (𝓝 τ) :=
    ((continuous_const.sub continuous_id).tendsto' 0 τ (sub_zero τ)).mono_left nhdsWithin_le_nhds
  have hxτ : φ (a' j t) = φ (c i τ) := by rw [hhit]
  filter_upwards [hplus.eventually hall, hminus.eventually hall, self_mem_nhdsWithin]
    with s hs hs' hs0
  have hs0' : (0 : ℝ) < s := hs0
  obtain ⟨d1, m1, n1⟩ := hs (by linarith)
  obtain ⟨d2, m2, n2⟩ := hs' (by linarith)
  rw [abs_lt] at n1 n2
  rw [add_sub_cancel_left] at d1
  rw [sub_sub_cancel_left] at d2
  have hsgn : crossingSign φ (c i τ) (deriv (c i) τ) * Real.sign
      (fderiv ℝ φ (a' j t) (deriv (a' j) t) 1 - fderiv ℝ φ (a' j t) (deriv (a' j) t) 0) =
      Real.sign γ₂ * Real.sign (tripleProduct
          (fderiv ℝ φ.symm (φ (a' j t)) (EuclideanSpace.single 0 1))
          (fderiv ℝ φ.symm (φ (a' j t)) (EuclideanSpace.single 1 1))
          (fderiv ℝ φ.symm (φ (a' j t)) (EuclideanSpace.single 2 1)) *
        (fderiv ℝ φ (a' j t) (deriv (a' j) t) 1 - fderiv ℝ φ (a' j t) (deriv (a' j) t) 0)) := by
    rw [crossingSign, crossingTriple_eq_mul hφ.mem_maximalAtlas hq, ← hγ₂, hxτ, real_sign_mul,
      real_sign_mul]
    ring
  rcases lt_or_gt_of_ne hγne with hneg | hpos
  · have e1 : φ (c i (τ + s)) 2 < φ (c i τ) 2 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hs0'.le (sub_nonneg.2 hle)]
    have e2 : φ (c i τ) 2 < φ (c i (τ - s)) 2 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hs0'.le (sub_nonneg.2 hle)]
    rw [hprod φm gm hφm hdm hsm hgm _ (ham _ m1 (hX _) (by rw [hxτ]; linarith) (hxτ ▸ e1)),
      hprod φp gp hφp hdp hsp hgp _ (hap _ m2 (hX _) (hxτ ▸ e2) (by rw [hxτ]; linarith))]
    rw [Real.sign_of_neg hneg] at hsgn
    linear_combination (-g) * hval + (4 * Real.pi * (w' j : ℝ) * g) * hsgn
  · have e1 : φ (c i τ) 2 < φ (c i (τ + s)) 2 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hs0'.le (sub_nonneg.2 hle)]
    have e2 : φ (c i (τ - s)) 2 < φ (c i τ) 2 := by
      by_contra hle
      push Not at hle
      nlinarith [mul_nonneg hs0'.le (sub_nonneg.2 hle)]
    rw [hprod φp gp hφp hdp hsp hgp _ (hap _ m1 (hX _) (hxτ ▸ e1) (by rw [hxτ]; linarith)),
      hprod φm gm hφm hdm hsm hgm _ (ham _ m2 (hX _) (by rw [hxτ]; linarith) (hxτ ▸ e2))]
    rw [Real.sign_of_pos hpos] at hsgn
    linear_combination g * hval + (4 * Real.pi * (w' j : ℝ) * g) * hsgn

/-- **Round a circle the changes sum to zero.** -/
theorem sum_jumpProduct_changes_eq_zero (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) (hp' : ∀ j, Function.Periodic (a' j) (2 * Real.pi))
    {f f' : E3 → ℝ} (hf : IsPotentialOn C (angleSum w a) f)
    (hf' : IsPotentialOn C (angleSum w' a') f') (i : Fin m) (T : Finset ℝ) (a₀ : ℝ)
    (hT : ∀ τ ∈ T, τ ∈ Ioo a₀ (a₀ + 2 * Real.pi))
    (hall : ∀ t ∈ Icc a₀ (a₀ + 2 * Real.pi),
      c i t ∈ curveSupport a ∪ curveSupport a' → t ∈ T)
    {d : ℝ → ℝ} (hd : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ + s)) -
        jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ - s)) = d τ) :
    ∑ τ ∈ T, d τ = 0 :=
  AddCircle.sum_jumps_eq_zero
    (G := fun t => jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i t))
    T Real.two_pi_pos.le (by simp only [c.periodic i a₀]) hT
    (fun t ht htT => nhdsWithin_le_nhds (eventually_jumpProduct_eq h hc ha hp ha' hp' hf hf' i
      fun hs => htT (hall t ht hs))) hd

end Knot.GordonLitherland
