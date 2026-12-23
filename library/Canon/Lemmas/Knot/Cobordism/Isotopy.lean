/-
Isotopies of link cobordisms: changes of the height coordinate, isotopies of pieces, and the laws
of stacking up to isotopy.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Canon.Lemmas.Knot.Cobordism.Charts
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Convex.Topology
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder

section

/-
Smooth increasing changes of the height coordinate, glued from affine pieces.
-/

/-!
# Smooth increasing functions glued from pieces

Tools to build smooth functions `ℝ → ℝ` with positive derivative that agree with prescribed
functions on prescribed rays:

* `Knot.exists_glue_of_le`: two such functions `f ≤ g` on `[a, b]` are joined to one that is `f`
  up to `a` and `g` from `b` on;
* `Knot.exists_glue_affine`: such a function `f` is joined to an increasing affine function
  `t ↦ m * t + k` as soon as `f a < m * b + k`;
* `Knot.exists_equiv_of_deriv_pos`: a surjective smooth function with positive derivative is a
  bijection with smooth inverse.

They serve to reparametrize the height of link cobordisms.
-/

open scoped ContDiff Topology

namespace Knot

/-- A smooth monotone function that is `0` up to `a` and `1` from `b` on. -/
noncomputable def smoothStep (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem smoothStep_nonneg (a b t : ℝ) : 0 ≤ smoothStep a b t := Real.smoothTransition.nonneg _

theorem smoothStep_le_one (a b t : ℝ) : smoothStep a b t ≤ 1 := Real.smoothTransition.le_one _

theorem smoothStep_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : smoothStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hab).le)

theorem smoothStep_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

theorem monotone_smoothStep {a b : ℝ} (hab : a < b) : Monotone (smoothStep a b) :=
  Real.smoothTransition.monotone.comp fun _ _ h =>
    div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le

/-- Two smooth functions with positive derivatives, `f ≤ g` on `[a, b]`, are joined to a smooth
function with positive derivative that is `f` up to `a` and `g` from `b` on. -/
theorem exists_glue_of_le {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t) {a b : ℝ} (hab : a < b)
    (hle : ∀ t ∈ Set.Icc a b, f t ≤ g t) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ≤ a, h t = f t) ∧
      ∀ t, b ≤ t → h t = g t := by
  refine ⟨fun t => f t + smoothStep a b t * (g t - f t),
    hf.add ((contDiff_smoothStep a b).mul (hg.sub hf)), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rcases lt_or_ge t a with hta | hta
    · have hev : (fun t => f t + smoothStep a b t * (g t - f t)) =ᶠ[𝓝 t] f := by
        filter_upwards [gt_mem_nhds hta] with s hs
        simp [smoothStep_of_le hab hs.le]
      rw [hev.deriv_eq]
      exact hf' t
    rcases lt_or_ge b t with htb | htb
    · have hev : (fun t => f t + smoothStep a b t * (g t - f t)) =ᶠ[𝓝 t] g := by
        filter_upwards [lt_mem_nhds htb] with s hs
        simp [smoothStep_of_ge hab hs.le]
      rw [hev.deriv_eq]
      exact hg' t
    have hfd : HasDerivAt f (deriv f t) t :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    have hgd : HasDerivAt g (deriv g t) t :=
      (hg.differentiable (by simp)).differentiableAt.hasDerivAt
    have hσd : HasDerivAt (smoothStep a b) (deriv (smoothStep a b) t) t :=
      ((contDiff_smoothStep a b).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun t => f t + smoothStep a b t * (g t - f t))
        (deriv f t + (deriv (smoothStep a b) t * (g t - f t) +
          smoothStep a b t * (deriv g t - deriv f t))) t := hfd.add (hσd.mul (hgd.sub hfd))
    rw [hd.deriv]
    have h1 : 0 ≤ deriv (smoothStep a b) t := (monotone_smoothStep hab).deriv_nonneg
    have h2 : 0 ≤ g t - f t := sub_nonneg.2 (hle t ⟨hta, htb⟩)
    have h3 := smoothStep_nonneg a b t
    have h4 := smoothStep_le_one a b t
    have h5 := hf' t
    have h6 := hg' t
    have h7 := mul_nonneg h1 h2
    rcases le_or_gt (smoothStep a b t) (1 / 2) with h8 | h8
    · nlinarith [mul_nonneg h3 h6.le, mul_nonneg (sub_nonneg.2 h8) h5.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 h4) h5.le, mul_nonneg (sub_nonneg.2 h8.le) h6.le]
  · simp [smoothStep_of_le hab ht]
  · simp [smoothStep_of_ge hab ht]

/-- A smooth function `f` with positive derivative is joined to the increasing affine function
`t ↦ m * t + k`, as soon as `f a < m * b + k`: there is a smooth function with positive
derivative that is `f` up to `a` and `t ↦ m * t + k` from `b` on. -/
theorem exists_glue_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) {m : ℝ}
    (hm : 0 < m) (k : ℝ) {a b : ℝ} (hab : a < b) (hlt : f a < m * b + k) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ≤ a, h t = f t) ∧
      ∀ t, b ≤ t → h t = m * t + k := by
  have hba : 0 < b - a := sub_pos.2 hab
  set P := f a with hP
  set Q := m * b + k with hQ
  set μ := (Q - P) / (2 * (b - a)) with hμ
  have hμpos : 0 < μ := div_pos (sub_pos.2 hlt) (by positivity)
  have hμba : μ * (b - a) = (Q - P) / 2 := by
    rw [hμ]
    field_simp
  set ℓ : ℝ → ℝ := fun t => (P + Q) / 2 + μ * (t - (a + b) / 2) with hℓ
  have hℓc : ContDiff ℝ ∞ ℓ := by fun_prop
  have hℓd : ∀ t, deriv ℓ t = μ := by
    intro t
    have : HasDerivAt ℓ (μ * 1) t := (((hasDerivAt_id t).sub_const _).const_mul μ).const_add _
    rw [this.deriv, mul_one]
  have hℓ' : ∀ t, 0 < deriv ℓ t := fun t => by rw [hℓd]; exact hμpos
  set g : ℝ → ℝ := fun t => m * t + k with hg
  have hgc : ContDiff ℝ ∞ g := by fun_prop
  have hgd : ∀ t, deriv g t = m := by
    intro t
    have : HasDerivAt g (m * 1) t := ((hasDerivAt_id t).const_mul m).add_const _
    rw [this.deriv, mul_one]
  have hg' : ∀ t, 0 < deriv g t := fun t => by rw [hgd]; exact hm
  have hℓa : f a < ℓ a := by
    show P < (P + Q) / 2 + μ * (a - (a + b) / 2)
    have : μ * (a - (a + b) / 2) = -(μ * (b - a)) / 2 := by ring
    rw [this, hμba]
    linarith
  have hℓb : ℓ b < g b := by
    show (P + Q) / 2 + μ * (b - (a + b) / 2) < Q
    have : μ * (b - (a + b) / 2) = μ * (b - a) / 2 := by ring
    rw [this, hμba]
    linarith
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1
    (hf.continuous.continuousAt.eventually_lt hℓc.continuous.continuousAt hℓa)
  obtain ⟨δ', hδ', hδg⟩ := Metric.eventually_nhds_iff.1
    (hℓc.continuous.continuousAt.eventually_lt hgc.continuous.continuousAt hℓb)
  set a₁ := a + min (δ / 2) ((b - a) / 4) with ha₁
  set b₁ := b - min (δ' / 2) ((b - a) / 4) with hb₁
  have hmin1 : 0 < min (δ / 2) ((b - a) / 4) := by positivity
  have hmin2 : 0 < min (δ' / 2) ((b - a) / 4) := by positivity
  have haa₁ : a < a₁ := by linarith
  have hb₁b : b₁ < b := by linarith
  have ha₁b₁ : a₁ ≤ b₁ := by
    have := min_le_right (δ / 2) ((b - a) / 4)
    have := min_le_right (δ' / 2) ((b - a) / 4)
    linarith
  obtain ⟨h₁, h₁c, h₁', h₁a, h₁b⟩ := exists_glue_of_le hf hℓc hf' hℓ' haa₁ (by
    intro t ht
    refine (hδf ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    have := min_le_left (δ / 2) ((b - a) / 4)
    linarith [ht.2])
  obtain ⟨h, hc, h', ha, hb⟩ := exists_glue_of_le h₁c hgc h₁' hg' hb₁b (by
    intro t ht
    rw [h₁b t (ha₁b₁.trans ht.1)]
    refine (hδg ?_).le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.2)]
    have := min_le_left (δ' / 2) ((b - a) / 4)
    linarith [ht.1])
  refine ⟨h, hc, h', fun t ht => ?_, fun t ht => hb t ht⟩
  rw [ha t (by linarith), h₁a t ht]

/-- A continuous function that is the identity outside the unit interval is surjective. -/
theorem surjective_of_eq_id_outside {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ t ≤ 0, g t = t)
    (h1 : ∀ t, 1 ≤ t → g t = t) : Function.Surjective g := by
  intro y
  rcases le_or_gt y 0 with hy | hy
  · exact ⟨y, h0 y hy⟩
  rcases le_or_gt 1 y with hy1 | hy1
  · exact ⟨y, h1 y hy1⟩
  have := intermediate_value_Icc zero_le_one hc.continuousOn
  rw [h0 0 le_rfl, h1 1 le_rfl] at this
  obtain ⟨x, -, hx⟩ := this ⟨hy.le, hy1.le⟩
  exact ⟨x, hx⟩

/-- A surjective smooth function with positive derivative is a bijection of the line with smooth
inverse. -/
theorem exists_equiv_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hsurj : Function.Surjective g) :
    ∃ e : ℝ ≃ ℝ, (∀ t, e t = g t) ∧ ContDiff ℝ ∞ e.symm := by
  let e₀ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective g (strictMono_of_deriv_pos hg') hsurj
  refine ⟨e₀.toEquiv, fun _ => rfl, ?_⟩
  exact Homeomorph.contDiff_symm_deriv (f := e₀.toHomeomorph) (f' := deriv g)
    (fun x => (hg' x).ne')
    (fun x => (hg.differentiable (by simp)).differentiableAt.hasDerivAt) hg

end Knot


end

section

/-
A change of the height coordinate of a link cobordism is an isotopy.
-/

/-!
# Reparametrizing the height of a link cobordism

If a smooth increasing map `θ` of the line that is the identity outside the unit interval carries
the link cobordism `X` to the link cobordism `Y`, heights being changed by `θ`, then `X` and `Y`
are isotopic (`Knot.LinkCobordism.isotopic_of_timeChange`).
-/

open scoped Manifold ContDiff

namespace Knot

/-- The diffeomorphism `(x, t) ↦ (x, e t)` of `F × ℝ`, for a smooth bijection `e` of the line with
smooth inverse. -/
noncomputable def timeDiffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ℝ ≃ ℝ)
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) :
    (F × ℝ) ≃ₘ⟮𝓘(ℝ, F × ℝ), 𝓘(ℝ, F × ℝ)⟯ (F × ℝ) where
  toEquiv := (Equiv.refl F).prodCongr e
  contMDiff_toFun := by
    refine contMDiff_iff_contDiff.2 ?_
    show ContDiff ℝ ∞ (fun p : F × ℝ => (p.1, e p.2))
    exact contDiff_fst.prodMk (he.comp contDiff_snd)
  contMDiff_invFun := by
    refine contMDiff_iff_contDiff.2 ?_
    show ContDiff ℝ ∞ (fun p : F × ℝ => (p.1, e.symm p.2))
    exact contDiff_fst.prodMk (he'.comp contDiff_snd)

@[simp] theorem timeDiffeo_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : ℝ ≃ ℝ)
    (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm) (p : F × ℝ) :
    timeDiffeo e he he' p = (p.1, e p.2) := rfl

namespace LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Let `θ` be a smooth map of the line with positive derivative that is the identity outside
the unit interval.  If `(x, t) ↦ (x, θ t)` maps the link cobordism `X` onto the link cobordism
`Y` and the pair of forms of `X` is the rescaled pull-back of that of `Y` on `X`, then `X` and `Y`
are isotopic. -/
theorem isotopic_of_timeChange {X Y : LinkCobordism L₀ L₁} (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hpos : ∀ t, 0 < deriv θ t) (h0 : ∀ t ≤ 0, θ t = t) (h1 : ∀ t, 1 ≤ t → θ t = t)
    (hcar : ∀ t x, (x, θ t) ∈ Y.carrier ↔ (x, t) ∈ X.carrier)
    (hcof : ∀ t x, (x, t) ∈ X.carrier →
      X.coframe (x, t) = rescaleCoframe (deriv θ t) (Y.coframe (x, θ t))) :
    X.IsotopicB Y := by
  let g : ℝ → ℝ → ℝ := fun u t => t + Real.smoothTransition u * (θ t - t)
  have hgc : ∀ u, ContDiff ℝ ∞ (g u) := fun u =>
    contDiff_id.add (contDiff_const.mul (hθ.sub contDiff_id))
  have hθd : ∀ t, HasDerivAt θ (deriv θ t) t := fun t =>
    (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hgd : ∀ u t, HasDerivAt (g u) (1 + Real.smoothTransition u * (deriv θ t - 1)) t :=
    fun u t => (hasDerivAt_id t).add (((hθd t).sub (hasDerivAt_id t)).const_mul _)
  have hg' : ∀ u t, 0 < deriv (g u) t := by
    intro u t
    rw [(hgd u t).deriv]
    have h3 := Real.smoothTransition.nonneg u
    have h4 := Real.smoothTransition.le_one u
    have h5 := hpos t
    rcases le_or_gt (Real.smoothTransition u) (1 / 2) with h8 | h8
    · nlinarith [mul_nonneg h3 h5.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 h8.le) h5.le]
  have hg0 : ∀ u t, t ≤ 0 → g u t = t := fun u t ht => by simp [g, h0 t ht]
  have hg1 : ∀ u t, 1 ≤ t → g u t = t := fun u t ht => by simp [g, h1 t ht]
  have hsurj : ∀ u, Function.Surjective (g u) := fun u =>
    surjective_of_eq_id_outside (hgc u).continuous (hg0 u) (hg1 u)
  choose e he hesymm using fun u => exists_equiv_of_deriv_pos (hgc u) (hg' u) (hsurj u)
  have hec : ∀ u, ContDiff ℝ ∞ (e u) := fun u => by
    have : ⇑(e u) = g u := funext (he u)
    rw [this]
    exact hgc u
  have he1 : ∀ t, e 1 t = θ t := fun t => by
    rw [he]
    simp [g, Real.smoothTransition.one]
  have hΨ : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2)) =
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2) := by
    funext p
    rw [he1]
  have himage : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2)) '' X.carrier =
      Y.carrier := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (p.1, e 1 p.2) ∈ Y.carrier
      rw [he1]
      exact (hcar _ _).2 hp
    · intro hq
      obtain ⟨t, ht⟩ := (e 1).surjective q.2
      refine ⟨(q.1, t), ?_, Prod.ext rfl ht⟩
      refine (hcar t q.1).1 ?_
      rw [← he1, ht]
      exact hq
  refine ⟨fun u => timeDiffeo (e u) (hec u) (hesymm u), ?_, ?_, ?_, himage, ?_⟩
  · have : (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
        timeDiffeo (e p.1) (hec p.1) (hesymm p.1) p.2) =
        fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
          (p.2.1, p.2.2 + Real.smoothTransition p.1 * (θ p.2.2 - p.2.2)) := by
      funext p
      rw [timeDiffeo_apply, he]
    rw [this]
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((hs.comp contDiff_fst).mul ((hθ.comp (contDiff_snd.comp contDiff_snd)).sub
        (contDiff_snd.comp contDiff_snd))))
  · intro p
    rw [timeDiffeo_apply, he]
    simp [g, Real.smoothTransition.zero]
  · rintro u p (hp | hp)
    · rw [timeDiffeo_apply, he, hg0 u _ hp]
    · rw [timeDiffeo_apply, he, hg1 u _ hp]
  · intro V φ hφ
    have key := hφ.comp_homeomorph (timeDiffeo (e 1) (hec 1) (hesymm 1)).toHomeomorph
      (c' := Y.coframe)
      (by
        show ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2))
        exact contDiff_fst.prodMk ((hec 1).comp contDiff_snd))
      (by
        intro q hq
        show 0 < wedge (Y.coframe ((φ q).1, e 1 (φ q).2))
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2)) (φ q)
            (fderiv ℝ φ q (1, 0)))
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, e 1 p.2)) (φ q)
            (fderiv ℝ φ q (0, 1)))
        rw [hΨ, he1, (hasFDerivAt_prodMk_fst_comp_snd (hθd (φ q).2)).fderiv]
        have hX : ((φ q).1, (φ q).2) ∈ X.carrier := hφ.mapsTo hq
        have hw := hφ.wedge_pos hq
        have hc := hcof (φ q).2 (φ q).1 hX
        rw [show φ q = ((φ q).1, (φ q).2) from rfl, hc, wedge_rescaleCoframe] at hw
        exact (mul_pos_iff_of_pos_left (inv_pos.2 (hpos _))).1 hw)
    have himage' : (timeDiffeo (e 1) (hec 1) (hesymm 1)).toHomeomorph '' X.carrier =
        Y.carrier := himage
    rw [himage'] at key
    exact key

end LinkCobordism

end Knot


end

section

/-
An isotopy of a piece of a link cobordism extends to an isotopy of the cobordism.
-/

/-!
# Isotopies of pieces

Let the link cobordisms `X` and `Y` contain, over the same slab of heights, rescaled copies of
link cobordisms `S` and `S'`, and agree outside this slab.  If `S` and `S'` are isotopic, then so
are `X` and `Y` (`Knot.LinkCobordism.isotopic_of_isPieceOn`): the isotopy is the given one,
rescaled into the slab.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The diffeomorphism `(x, t) ↦ (x, m * t + k)` of `F × ℝ`, for `m ≠ 0`. -/
noncomputable def timeAffineDiffeo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m k : ℝ) (hm : m ≠ 0) : (F × ℝ) ≃ₘ⟮𝓘(ℝ, F × ℝ), 𝓘(ℝ, F × ℝ)⟯ (F × ℝ) where
  toEquiv := (timeAffine m k hm).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_timeAffine m k hm)
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_timeAffine_symm m k hm)

/-- A map that is differentiable at a point `p` of a convex set with nonempty interior and fixes
every point of this set has the identity as derivative at `p`. -/
theorem fderiv_eq_id_of_eqOn_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → E} {H : Set E} (hH : Convex ℝ H) (hint : (interior H).Nonempty) {p : E} (hp : p ∈ H)
    (hfix : ∀ y ∈ H, Φ y = y) (hd : DifferentiableAt ℝ Φ p) :
    fderiv ℝ Φ p = ContinuousLinearMap.id ℝ E := by
  have hud : UniqueDiffWithinAt ℝ H p := uniqueDiffOn_convex hH hint p hp
  have h1 : fderivWithin ℝ Φ H p = fderiv ℝ Φ p := hd.fderivWithin hud
  have h2 : fderivWithin ℝ Φ H p = fderivWithin ℝ id H p :=
    fderivWithin_congr (fun y hy => hfix y hy) (hfix p hp)
  rw [← h1, h2, fderivWithin_id hud]

theorem convex_setOf_affine_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m k : ℝ) :
    Convex ℝ {y : F × ℝ | m * y.2 + k ≤ 0} := by
  intro x hx y hy a b ha hb hab
  have hx' : m * x.2 + k ≤ 0 := hx
  have hy' : m * y.2 + k ≤ 0 := hy
  show m * (a • x + b • y).2 + k ≤ 0
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have e : m * (a * x.2 + b * y.2) + k = a * (m * x.2 + k) + b * (m * y.2 + k) := by
    linear_combination (-k) * hab
  rw [e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx') (mul_nonpos_of_nonneg_of_nonpos hb hy')

theorem convex_setOf_le_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m k : ℝ) :
    Convex ℝ {y : F × ℝ | 1 ≤ m * y.2 + k} := by
  intro x hx y hy a b ha hb hab
  have hx' : 1 ≤ m * x.2 + k := hx
  have hy' : 1 ≤ m * y.2 + k := hy
  show 1 ≤ m * (a • x + b • y).2 + k
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have e : m * (a * x.2 + b * y.2) + k = a * (m * x.2 + k) + b * (m * y.2 + k) := by
    linear_combination (-k) * hab
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hx' ha
  have h2 := mul_le_mul_of_nonneg_left hy' hb
  linarith

theorem nonempty_interior_setOf_affine_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℝ} (hm : m ≠ 0) (k : ℝ) : (interior {y : F × ℝ | m * y.2 + k ≤ 0}).Nonempty := by
  have ho : IsOpen {y : F × ℝ | m * y.2 + k < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hsub : {y : F × ℝ | m * y.2 + k < 0} ⊆ {y : F × ℝ | m * y.2 + k ≤ 0} :=
    fun y (hy : m * y.2 + k < 0) => show m * y.2 + k ≤ 0 from le_of_lt hy
  have hmem : ((0 : F), (-k - 1) / m) ∈ {y : F × ℝ | m * y.2 + k < 0} := by
    show m * ((-k - 1) / m) + k < 0
    rw [mul_div_cancel₀ _ hm]
    linarith
  exact ⟨_, interior_maximal hsub ho hmem⟩

theorem nonempty_interior_setOf_le_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℝ} (hm : m ≠ 0) (k : ℝ) : (interior {y : F × ℝ | 1 ≤ m * y.2 + k}).Nonempty := by
  have ho : IsOpen {y : F × ℝ | 1 < m * y.2 + k} :=
    isOpen_lt continuous_const (by fun_prop)
  have hsub : {y : F × ℝ | 1 < m * y.2 + k} ⊆ {y : F × ℝ | 1 ≤ m * y.2 + k} :=
    fun y (hy : 1 < m * y.2 + k) => show 1 ≤ m * y.2 + k from le_of_lt hy
  have hmem : ((0 : F), (-k + 2) / m) ∈ {y : F × ℝ | 1 < m * y.2 + k} := by
    show 1 < m * ((-k + 2) / m) + k
    rw [mul_div_cancel₀ _ hm]
    linarith
  exact ⟨_, interior_maximal hsub ho hmem⟩

namespace LinkCobordism

variable {n₀ n₁ r₀ r₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₁}

/-- Let `X` and `Y` be link cobordisms that are, over the slab of the heights `t` with
`0 < m * t + k < 1`, the rescaled copies of the link cobordisms `S` and `S'`, and that agree
outside this slab, which lies between the heights `0` and `1`.  If `S` and `S'` are isotopic,
then `X` and `Y` are isotopic. -/
theorem isotopic_of_isPieceOn {X Y : LinkCobordism K₀ K₁} {S S' : LinkCobordism L₀ L₁}
    (h : S.IsotopicB S') {m k : ℝ} (hm : 0 < m) (hk : k ≤ 0) (hmk : 1 ≤ m + k)
    (hX : IsPieceOn X.carrier X.coframe {t | 0 < m * t + k ∧ m * t + k < 1} S m k)
    (hY : IsPieceOn Y.carrier Y.coframe {t | 0 < m * t + k ∧ m * t + k < 1} S' m k)
    (hout : ∀ t, (m * t + k ≤ 0 ∨ 1 ≤ m * t + k) → ∀ x,
      ((x, t) ∈ X.carrier ↔ (x, t) ∈ Y.carrier) ∧
        ((x, t) ∈ X.carrier → Y.coframe (x, t) = X.coframe (x, t))) :
    X.IsotopicB Y := by
  obtain ⟨ψ, hψc, hψ0, hψfix, hψim, hψch⟩ := h
  have hm0 : m ≠ 0 := hm.ne'
  set c : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    timeAffine m k hm0 with hc
  let Ξ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) := fun u =>
    ((timeAffineDiffeo m k hm0).trans (ψ u)).trans (timeAffineDiffeo m k hm0).symm
  have hΞ : ∀ u p, Ξ u p = c.symm (ψ u (c p)) := fun u p => rfl
  have hcΞ : ∀ u p, c (Ξ u p) = ψ u (c p) := fun u p => by
    rw [hΞ]
    exact c.apply_symm_apply _
  have hnot : ∀ t : ℝ, ¬(0 < t ∧ t < 1) → t ≤ 0 ∨ 1 ≤ t := by
    intro t ht
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact ht hcon
  have hslab : ∀ u p, (0 < (ψ u p).2 ∧ (ψ u p).2 < 1) ↔ (0 < p.2 ∧ p.2 < 1) := by
    intro u p
    constructor
    · intro hin
      by_contra hcon
      rw [hψfix u p (hnot _ hcon)] at hin
      exact hcon hin
    · intro hin
      by_contra hcon
      have hfix := hψfix u (ψ u p) (hnot _ hcon)
      have hpp : ψ u p = p := (ψ u).injective hfix
      rw [hpp] at hcon
      exact hcon hin
  have hΞslab : ∀ u p, (0 < m * (Ξ u p).2 + k ∧ m * (Ξ u p).2 + k < 1) ↔
      (0 < m * p.2 + k ∧ m * p.2 + k < 1) := by
    intro u p
    have h1 := hslab u (c p)
    rw [← hcΞ u p] at h1
    exact h1
  have hΞfix : ∀ u p, (m * p.2 + k ≤ 0 ∨ 1 ≤ m * p.2 + k) → Ξ u p = p := by
    intro u p hp
    rw [hΞ, hψfix u (c p) hp]
    exact c.symm_apply_apply p
  have himage : Ξ 1 '' X.carrier = Y.carrier := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hin : 0 < m * p.2 + k ∧ m * p.2 + k < 1
      · have h1 : c p ∈ S.carrier := ((hX p.2 hin p.1).1).1 hp
        have h2 : ψ 1 (c p) ∈ S'.carrier := by
          rw [← hψim]
          exact ⟨_, h1, rfl⟩
        have hin' : 0 < m * (Ξ 1 p).2 + k ∧ m * (Ξ 1 p).2 + k < 1 := (hΞslab 1 p).2 hin
        have h3 : ((Ξ 1 p).1, m * (Ξ 1 p).2 + k) = ψ 1 (c p) := hcΞ 1 p
        have hYq := (hY (Ξ 1 p).2 hin' (Ξ 1 p).1).1
        exact hYq.2 (by rw [h3]; exact h2)
      · have hout' := hnot _ hin
        rw [hΞfix 1 p hout']
        exact ((hout p.2 hout' p.1).1).1 hp
    · intro hq
      by_cases hin : 0 < m * q.2 + k ∧ m * q.2 + k < 1
      · have h1 : c q ∈ S'.carrier := ((hY q.2 hin q.1).1).1 hq
        rw [← hψim] at h1
        obtain ⟨p', hp', hp'q⟩ := h1
        have hp'in : 0 < p'.2 ∧ p'.2 < 1 := (hslab 1 p').1 (by rw [hp'q]; exact hin)
        have hcc : c (c.symm p') = p' := c.apply_symm_apply p'
        have hh : m * (c.symm p').2 + k = p'.2 := congrArg Prod.snd hcc
        have hin₂ : 0 < m * (c.symm p').2 + k ∧ m * (c.symm p').2 + k < 1 := by
          rw [hh]
          exact hp'in
        refine ⟨c.symm p', ?_, ?_⟩
        · have h3 : ((c.symm p').1, m * (c.symm p').2 + k) = p' := hcc
          have hXq := (hX (c.symm p').2 hin₂ (c.symm p').1).1
          exact hXq.2 (by rw [h3]; exact hp')
        · rw [hΞ, hcc, hp'q]
          exact c.symm_apply_apply q
      · have hout' := hnot _ hin
        exact ⟨q, ((hout q.2 hout' q.1).1).2 hq, hΞfix 1 q hout'⟩
  refine ⟨Ξ, ?_, ?_, ?_, himage, ?_⟩
  · show ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => c.symm (ψ p.1 (c p.2)))
    exact (contDiff_timeAffine_symm m k hm0).comp
      (hψc.comp (contDiff_fst.prodMk ((contDiff_timeAffine m k hm0).comp contDiff_snd)))
  · intro p
    rw [hΞ, hψ0]
    exact c.symm_apply_apply p
  · rintro u p (hp | hp)
    · exact hΞfix u p (Or.inl (by nlinarith))
    · exact hΞfix u p (Or.inr (by nlinarith))
  · intro V φ hφ
    have key : IsPositiveChart ((Ξ 1).toHomeomorph '' X.carrier) Y.coframe V
        ((Ξ 1).toHomeomorph ∘ φ) := by
      refine hφ.comp_homeomorph (Ξ 1).toHomeomorph (Ξ 1).contDiff fun q hq => ?_
      show 0 < wedge (Y.coframe (Ξ 1 (φ q))) (fderiv ℝ (Ξ 1) (φ q) (fderiv ℝ φ q (1, 0)))
        (fderiv ℝ (Ξ 1) (φ q) (fderiv ℝ φ q (0, 1)))
      have hpX : φ q ∈ X.carrier := hφ.mapsTo hq
      have hdΞ : DifferentiableAt ℝ (Ξ 1) (φ q) :=
        ((Ξ 1).contDiff.differentiable (by simp)).differentiableAt
      by_cases hin : 0 < m * (φ q).2 + k ∧ m * (φ q).2 + k < 1
      · -- inside the slab: go through `S` and `S'`
        have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => m * p.2 + k) := by
          fun_prop
        have hWo : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ |
            0 < m * p.2 + k ∧ m * p.2 + k < 1} :=
          (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
        have hU₀o : IsOpen {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ p.2 < 1} :=
          (isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)
        set V₁ : Set (ℝ × ℝ) := V ∩ φ ⁻¹' {p | 0 < m * p.2 + k ∧ m * p.2 + k < 1} with hV₁
        have hV₁o : IsOpen V₁ := hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen hWo
        have hq₁ : q ∈ V₁ := ⟨hq, hin⟩
        have hφ₁ := hφ.mono Set.inter_subset_left hV₁o
        have hch₂ : IsPositiveChart (c '' X.carrier) S.coframe V₁ (c ∘ φ) := by
          refine hφ₁.comp_homeomorph c (contDiff_timeAffine m k hm0) fun q' hq' => ?_
          have hpX' : φ q' ∈ X.carrier := hφ₁.mapsTo hq'
          have hcof := (hX (φ q').2 hq'.2 (φ q').1).2 hpX'
          have hw := hφ₁.wedge_pos hq'
          rw [show φ q' = ((φ q').1, (φ q').2) from rfl, hcof, wedge_rescaleCoframe] at hw
          rw [hc, fderiv_timeAffine]
          exact (mul_pos_iff_of_pos_left (inv_pos.2 hm)).1 hw
        have hinter : c '' X.carrier ∩ {p | 0 < p.2 ∧ p.2 < 1} =
            S.carrier ∩ {p | 0 < p.2 ∧ p.2 < 1} := by
          ext y
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hy⟩
            exact ⟨((hX x.2 hy x.1).1).1 hx, hy⟩
          · rintro ⟨hy1, hy2⟩
            have hcc : c (c.symm y) = y := c.apply_symm_apply y
            have hh : m * (c.symm y).2 + k = y.2 := congrArg Prod.snd hcc
            have hin₂ : 0 < m * (c.symm y).2 + k ∧ m * (c.symm y).2 + k < 1 := by
              rw [hh]
              exact hy2
            refine ⟨⟨c.symm y, ?_, hcc⟩, hy2⟩
            have h3 : ((c.symm y).1, m * (c.symm y).2 + k) = y := hcc
            have hXq := (hX (c.symm y).2 hin₂ (c.symm y).1).1
            exact hXq.2 (by rw [h3]; exact hy1)
        have hch₃ : IsPositiveChart S.carrier S.coframe V₁ (c ∘ φ) :=
          hch₂.of_inter_eq hU₀o hinter (fun q' hq' => hq'.2) (fun _ _ => rfl)
        have hw := (hψch V₁ (c ∘ φ) hch₃).wedge_pos hq₁
        have hfun : (ψ 1 ∘ (c ∘ φ)) = c ∘ (Ξ 1 ∘ φ) := by
          funext q'
          exact (hcΞ 1 (φ q')).symm
        have hdφ : DifferentiableAt ℝ φ q := hφ.differentiableAt hq
        have hdc : ∀ y, DifferentiableAt ℝ c y := fun y =>
          ((contDiff_timeAffine m k hm0).differentiable (by simp)).differentiableAt
        have hD : fderiv ℝ (c ∘ (Ξ 1 ∘ φ)) q =
            (timeScale m).comp ((fderiv ℝ (Ξ 1) (φ q)).comp (fderiv ℝ φ q)) := by
          rw [fderiv_comp q (hdc _) (hdΞ.comp q hdφ), fderiv_comp q hdΞ hdφ, hc,
            fderiv_timeAffine]
        have hin' : 0 < m * (Ξ 1 (φ q)).2 + k ∧ m * (Ξ 1 (φ q)).2 + k < 1 :=
          (hΞslab 1 (φ q)).2 hin
        have hYmem : Ξ 1 (φ q) ∈ Y.carrier := by
          rw [← himage]
          exact ⟨φ q, hpX, rfl⟩
        have hcofY := (hY (Ξ 1 (φ q)).2 hin' (Ξ 1 (φ q)).1).2 hYmem
        rw [show Ξ 1 (φ q) = ((Ξ 1 (φ q)).1, (Ξ 1 (φ q)).2) from rfl, hcofY,
          wedge_rescaleCoframe]
        refine mul_pos (inv_pos.2 hm) ?_
        rw [hfun, hD] at hw
        exact hw
      · -- outside the slab the isotopy is stationary
        have hout' := hnot _ hin
        have hfd : fderiv ℝ (Ξ 1) (φ q) = ContinuousLinearMap.id ℝ _ := by
          rcases hout' with hle | hge
          · exact fderiv_eq_id_of_eqOn_convex (convex_setOf_affine_le m k)
              (nonempty_interior_setOf_affine_le hm0 k) hle
              (fun y hy => hΞfix 1 y (Or.inl hy)) hdΞ
          · exact fderiv_eq_id_of_eqOn_convex (convex_setOf_le_affine m k)
              (nonempty_interior_setOf_le_affine hm0 k) hge
              (fun y hy => hΞfix 1 y (Or.inr hy)) hdΞ
        rw [hfd, hΞfix 1 (φ q) hout', (hout (φ q).2 hout' (φ q).1).2 hpX]
        exact hφ.wedge_pos hq
    have himage' : (Ξ 1).toHomeomorph '' X.carrier = Y.carrier := himage
    rw [himage'] at key
    exact key

end LinkCobordism

end Knot


end

section

/-
Stacking link cobordisms is compatible with isotopy, unital and associative up to isotopy.
-/

/-!
# The laws of stacking

* `Knot.LinkCobordism.IsotopicB.stack_left`, `Knot.LinkCobordism.IsotopicB.stack_right`: the stack
  of isotopic link cobordisms is isotopic to the stack of the given ones;
* `Knot.LinkCobordism.isotopic_stack_cylinder`, `Knot.LinkCobordism.isotopic_cylinder_stack`:
  stacking with a product cobordism gives an isotopic cobordism;
* `Knot.LinkCobordism.isotopic_stack_assoc`: stacking is associative up to isotopy.

The last three isotopies are changes of the height coordinate.
-/

open scoped Manifold ContDiff Topology

namespace Knot

section Generic

variable {n₀ n₁ r₀ r₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {K₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₀}
  {K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) r₁}
  {C C' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}

/-- A link cobordism is a piece of itself. -/
theorem LinkCobordism.isPieceOn_self (S : LinkCobordism L₀ L₁) :
    IsPieceOn S.carrier S.coframe Set.univ S 1 0 := by
  intro t _ x
  rw [one_mul, add_zero, rescaleCoframe_one]
  exact ⟨Iff.rfl, fun _ => rfl⟩

/-- A piece of a piece is a piece. -/
theorem IsPieceOn.trans {S : LinkCobordism L₀ L₁} {S' : LinkCobordism K₀ K₁} {m k m' k' : ℝ}
    {I J : Set ℝ} (h : IsPieceOn C c I S m k)
    (h' : IsPieceOn S.carrier S.coframe J S' m' k') :
    IsPieceOn C c (I ∩ {t | m * t + k ∈ J}) S' (m' * m) (m' * k + k') := by
  rintro t ⟨htI, htJ⟩ x
  have e : m' * m * t + (m' * k + k') = m' * (m * t + k) + k' := by ring
  rw [e]
  refine ⟨((h t htI x).1).trans ((h' _ htJ x).1), fun hC => ?_⟩
  rw [(h t htI x).2 hC, (h' _ htJ x).2 (((h t htI x).1).1 hC), rescaleCoframe_rescaleCoframe]

/-- Two sets that are pieces of the same link cobordism over `I` agree over `I`. -/
theorem IsPieceOn.agree {S : LinkCobordism L₀ L₁} {m k : ℝ} {I : Set ℝ}
    (h : IsPieceOn C c I S m k) (h' : IsPieceOn C' c' I S m k) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((x, t) ∈ C ↔ (x, t) ∈ C') ∧ ((x, t) ∈ C → c' (x, t) = c (x, t)) := by
  have hiff : (x, t) ∈ C ↔ (x, t) ∈ C' := ((h t ht x).1).trans ((h' t ht x).1).symm
  refine ⟨hiff, fun hC => ?_⟩
  rw [(h t ht x).2 hC, (h' t ht x).2 (hiff.1 hC)]

/-- Two sets that are collars over the same link over `I` agree over `I`. -/
theorem IsCollarOn.agree {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {I : Set ℝ}
    (h : IsCollarOn C c I L) (h' : IsCollarOn C' c' I L) {t : ℝ} (ht : t ∈ I)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((x, t) ∈ C ↔ (x, t) ∈ C') ∧ ((x, t) ∈ C → c' (x, t) = c (x, t)) := by
  refine ⟨((h t ht).1 x).trans ((h' t ht).1 x).symm, fun hC => ?_⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((h t ht).1 x).1 hC)
  rw [(h t ht).2 i s, (h' t ht).2 i s]

/-- A function that is affine on an interval has the slope as derivative inside it. -/
theorem deriv_eq_of_eqOn_Icc {θ : ℝ → ℝ} {m₀ k₀ a b : ℝ}
    (hθ : ∀ s ∈ Set.Icc a b, θ s = m₀ * s + k₀) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv θ t = m₀ := by
  have hev : θ =ᶠ[𝓝 t] fun s => m₀ * s + k₀ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hθ s ⟨hs.1.le, hs.2.le⟩
  rw [hev.deriv_eq]
  have : HasDerivAt (fun s : ℝ => m₀ * s + k₀) (m₀ * 1) t :=
    ((hasDerivAt_id t).const_mul m₀).add_const k₀
  rw [this.deriv, mul_one]

/-- Where a change of height `θ` is affine and carries a piece of `S` in `C` to a piece of `S`
in `C'`, it carries `C` to `C'` and the pairs of forms correspond. -/
theorem IsPieceOn.timeChange {S : LinkCobordism L₀ L₁} {m k m' k' : ℝ} {I I' : Set ℝ}
    (h : IsPieceOn C c I S m k) (h' : IsPieceOn C' c' I' S m' k') {θ : ℝ → ℝ}
    {m₀ k₀ a b : ℝ} (hθ : ∀ s ∈ Set.Icc a b, θ s = m₀ * s + k₀) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) (htI : t ∈ I) (htI' : m₀ * t + k₀ ∈ I') (h1 : m' * m₀ = m)
    (h2 : m' * k₀ + k' = k) (x : EuclideanSpace ℝ (Fin 3)) :
    ((x, θ t) ∈ C' ↔ (x, t) ∈ C) ∧
      ((x, t) ∈ C → c (x, t) = rescaleCoframe (deriv θ t) (c' (x, θ t))) := by
  rw [deriv_eq_of_eqOn_Icc hθ ht, hθ t ⟨ht.1.le, ht.2.le⟩]
  have e : m' * (m₀ * t + k₀) + k' = m * t + k := by
    rw [← h1, ← h2]
    ring
  have hiff : (x, m₀ * t + k₀) ∈ C' ↔ (x, t) ∈ C := by
    rw [(h' _ htI' x).1, e]
    exact ((h t htI x).1).symm
  refine ⟨hiff, fun hC => ?_⟩
  rw [(h t htI x).2 hC, (h' _ htI' x).2 (hiff.2 hC), rescaleCoframe_rescaleCoframe, e, h1]

/-- A change of height that carries a collar of `C` into a collar of `C'` over the same link
carries `C` to `C'` there, and the pairs of forms correspond. -/
theorem IsCollarOn.timeChange {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {I I' : Set ℝ}
    (h : IsCollarOn C c I L) (h' : IsCollarOn C' c' I' L) {θ : ℝ → ℝ} {t : ℝ} (htI : t ∈ I)
    (htI' : θ t ∈ I') (hd : deriv θ t ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    ((x, θ t) ∈ C' ↔ (x, t) ∈ C) ∧
      ((x, t) ∈ C → c (x, t) = rescaleCoframe (deriv θ t) (c' (x, θ t))) := by
  refine ⟨((h' _ htI').1 x).trans ((h t htI).1 x).symm, fun hC => ?_⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((h t htI).1 x).1 hC)
  rw [(h t htI).2 i s, (h' _ htI').2 i s, rescaleCoframe_collarCoframe hd]

end Generic

namespace LinkCobordism

variable {n₀ n₁ n₂ n₃ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {L₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₃}

/-- Up to the height `1 / 2` a stack is its first cobordism, squeezed. -/
theorem stack_isPieceOn_left (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    IsPieceOn (S.stack S').carrier (S.stack S').coframe (Set.Iic (1 / 2)) S 2 0 :=
  isPieceOn_stack_left S S'

/-- From the height `1 / 2` on a stack is its second cobordism, squeezed. -/
theorem stack_isPieceOn_right (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    IsPieceOn (S.stack S').carrier (S.stack S').coframe (Set.Ici (1 / 2)) S' 2 (-1) :=
  isPieceOn_stack_right S S'

/-- A product cobordism is a collar at all heights. -/
theorem cylinder_isCollarOn (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀) :
    IsCollarOn (cylinder L).carrier (cylinder L).coframe Set.univ L :=
  fun _ _ => ⟨fun _ => Iff.rfl, fun i s => by
    show collarCoframe (L.velocityAt (L i s)) = _
    rw [L.velocityAt_apply]⟩

/-- The stack of a link cobordism isotopic to `S` with `T` is isotopic to the stack of `S`
with `T`. -/
theorem IsotopicB.stack_left {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S')
    (T : LinkCobordism L₁ L₂) : (S.stack T).IsotopicB (S'.stack T) := by
  obtain ⟨ε, hε, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε', hε', hbot'⟩ := S'.exists_isCollarOn_bottom
  refine isotopic_of_isPieceOn h two_pos le_rfl (by norm_num)
    ((stack_isPieceOn_left S T).mono ?_) ((stack_isPieceOn_left S' T).mono ?_) ?_
  · rintro t ⟨-, ht⟩
    show t ≤ 1 / 2
    linarith
  · rintro t ⟨-, ht⟩
    show t ≤ 1 / 2
    linarith
  · rintro t (ht | ht) x
    · have h1 := (stack_isPieceOn_left S T).isCollarOn two_ne_zero hbot
      have h2 := (stack_isPieceOn_left S' T).isCollarOn two_ne_zero hbot'
      have ht1 : t ∈ Set.Iic (1 / 2 : ℝ) ∩ {t | 2 * t + 0 ∈ Set.Iio ε} := by
        refine ⟨?_, ?_⟩
        · show t ≤ 1 / 2
          linarith
        · show 2 * t + 0 < ε
          linarith
      have ht2 : t ∈ Set.Iic (1 / 2 : ℝ) ∩ {t | 2 * t + 0 ∈ Set.Iio ε'} := by
        refine ⟨?_, ?_⟩
        · show t ≤ 1 / 2
          linarith
        · show 2 * t + 0 < ε'
          linarith
      exact (h1.mono (Set.singleton_subset_iff.2 ht1)).agree
        (h2.mono (Set.singleton_subset_iff.2 ht2)) rfl x
    · have ht' : t ∈ Set.Ici (1 / 2 : ℝ) := by
        show 1 / 2 ≤ t
        linarith
      exact (stack_isPieceOn_right S T).agree (stack_isPieceOn_right S' T) ht' x

/-- The stack of `S` with a link cobordism isotopic to `T` is isotopic to the stack of `S`
with `T`. -/
theorem IsotopicB.stack_right (S : LinkCobordism L₀ L₁) {T T' : LinkCobordism L₁ L₂}
    (h : T.IsotopicB T') : (S.stack T).IsotopicB (S.stack T') := by
  obtain ⟨ε, hε, htop⟩ := T.exists_isCollarOn_top
  obtain ⟨ε', hε', htop'⟩ := T'.exists_isCollarOn_top
  refine isotopic_of_isPieceOn h two_pos (by norm_num) (by norm_num)
    ((stack_isPieceOn_right S T).mono ?_) ((stack_isPieceOn_right S T').mono ?_) ?_
  · rintro t ⟨ht, -⟩
    show 1 / 2 ≤ t
    linarith
  · rintro t ⟨ht, -⟩
    show 1 / 2 ≤ t
    linarith
  · rintro t (ht | ht) x
    · have ht' : t ∈ Set.Iic (1 / 2 : ℝ) := by
        show t ≤ 1 / 2
        linarith
      exact (stack_isPieceOn_left S T).agree (stack_isPieceOn_left S T') ht' x
    · have h1 := (stack_isPieceOn_right S T).isCollarOn two_ne_zero htop
      have h2 := (stack_isPieceOn_right S T').isCollarOn two_ne_zero htop'
      have ht1 : t ∈ Set.Ici (1 / 2 : ℝ) ∩ {t | 2 * t + -1 ∈ Set.Ioi (1 - ε)} := by
        refine ⟨?_, ?_⟩
        · show 1 / 2 ≤ t
          linarith
        · show 1 - ε < 2 * t + -1
          linarith
      have ht2 : t ∈ Set.Ici (1 / 2 : ℝ) ∩ {t | 2 * t + -1 ∈ Set.Ioi (1 - ε')} := by
        refine ⟨?_, ?_⟩
        · show 1 / 2 ≤ t
          linarith
        · show 1 - ε' < 2 * t + -1
          linarith
      exact (h1.mono (Set.singleton_subset_iff.2 ht1)).agree
        (h2.mono (Set.singleton_subset_iff.2 ht2)) rfl x

/-- A link cobordism is isotopic to its stack with the product cobordism of its target. -/
theorem isotopic_stack_cylinder (S : LinkCobordism L₀ L₁) :
    S.IsotopicB (S.stack (cylinder L₁)) := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  set δ := min (1 / 4) (min ε₀ ε₁ / 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδm : δ ≤ min ε₀ ε₁ / 2 := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := by positivity
  have hδ0 : δ < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hδ1 : δ < ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 1 / 2) (by norm_num) 0 (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₁b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθmid : ∀ s ∈ Set.Icc δ (1 - δ), θ s = 1 / 2 * s + 0 := fun s hs => by
    rw [hθa s hs.2, hθ₁b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hYl := stack_isPieceOn_left S (cylinder L₁)
  have hYr := stack_isPieceOn_right S (cylinder L₁)
  have hYbot := hYl.isCollarOn two_ne_zero hbot
  have hYtop1 := hYl.isCollarOn two_ne_zero htop
  have hYtop2 := hYr.isCollarOn two_ne_zero (cylinder_isCollarOn L₁)
  have key : ∀ t x, ((x, θ t) ∈ (S.stack (cylinder L₁)).carrier ↔ (x, t) ∈ S.carrier) ∧
      ((x, t) ∈ S.carrier → S.coframe (x, t) =
        rescaleCoframe (deriv θ t) ((S.stack (cylinder L₁)).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · have e1 : θ δ = 1 / 2 * δ + 0 := hθmid δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine hbot.timeChange hYbot (lt_of_le_of_lt h1 hδ0) ⟨?_, ?_⟩ (hθ' t).ne' x
      · show θ t ≤ 1 / 2
        linarith
      · show 2 * θ t + 0 < ε₀
        linarith
    rcases lt_or_ge t (1 - δ) with h2 | h2
    · refine S.isPieceOn_self.timeChange hYl hθmid ⟨h1, h2⟩ (Set.mem_univ t) ?_ (by norm_num)
        (by norm_num) x
      show 1 / 2 * t + 0 ≤ 1 / 2
      linarith
    · have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 0 := hθmid (1 - δ) ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h2
      refine htop.timeChange (hYtop1.union hYtop2) ?_ ?_ (hθ' t).ne' x
      · show 1 - ε₁ < t
        linarith
      · rcases le_total (θ t) (1 / 2) with h3 | h3
        · refine Or.inl ⟨h3, ?_⟩
          show 1 - ε₁ < 2 * θ t + 0
          linarith
        · exact Or.inr ⟨h3, Set.mem_univ _⟩
  exact isotopic_of_timeChange θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

/-- A link cobordism is isotopic to the stack of the product cobordism of its source with it. -/
theorem isotopic_cylinder_stack (S : LinkCobordism L₀ L₁) :
    S.IsotopicB ((cylinder L₀).stack S) := by
  obtain ⟨ε₀, hε₀, hbot⟩ := S.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop⟩ := S.exists_isCollarOn_top
  set δ := min (1 / 4) (min ε₀ ε₁ / 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδm : δ ≤ min ε₀ ε₁ / 2 := min_le_right _ _
  have hmpos : 0 < min ε₀ ε₁ := by positivity
  have hδ0 : δ < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hδ1 : δ < ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 1 / 2) (by norm_num) (1 / 2) (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₁b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθmid : ∀ s ∈ Set.Icc δ (1 - δ), θ s = 1 / 2 * s + 1 / 2 := fun s hs => by
    rw [hθa s hs.2, hθ₁b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hYl := stack_isPieceOn_left (cylinder L₀) S
  have hYr := stack_isPieceOn_right (cylinder L₀) S
  have hYbot1 := hYl.isCollarOn two_ne_zero (cylinder_isCollarOn L₀)
  have hYbot2 := hYr.isCollarOn two_ne_zero hbot
  have hYtop := hYr.isCollarOn two_ne_zero htop
  have key : ∀ t x, ((x, θ t) ∈ ((cylinder L₀).stack S).carrier ↔ (x, t) ∈ S.carrier) ∧
      ((x, t) ∈ S.carrier → S.coframe (x, t) =
        rescaleCoframe (deriv θ t) (((cylinder L₀).stack S).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · have e1 : θ δ = 1 / 2 * δ + 1 / 2 := hθmid δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine hbot.timeChange (hYbot1.union hYbot2) (lt_of_le_of_lt h1 hδ0) ?_ (hθ' t).ne' x
      rcases le_total (θ t) (1 / 2) with h3 | h3
      · exact Or.inl ⟨h3, Set.mem_univ _⟩
      · refine Or.inr ⟨h3, ?_⟩
        show 2 * θ t + -1 < ε₀
        linarith
    rcases lt_or_ge t (1 - δ) with h2 | h2
    · refine S.isPieceOn_self.timeChange hYr hθmid ⟨h1, h2⟩ (Set.mem_univ t) ?_ (by norm_num)
        (by norm_num) x
      show 1 / 2 ≤ 1 / 2 * t + 1 / 2
      linarith
    · have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 1 / 2 := hθmid (1 - δ) ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h2
      refine htop.timeChange hYtop ?_ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show 1 - ε₁ < t
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 1 - ε₁ < 2 * θ t + -1
        linarith
  exact isotopic_of_timeChange θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

/-- Stacking link cobordisms is associative up to isotopy. -/
theorem isotopic_stack_assoc (S₁ : LinkCobordism L₀ L₁) (S₂ : LinkCobordism L₁ L₂)
    (S₃ : LinkCobordism L₂ L₃) :
    ((S₁.stack S₂).stack S₃).IsotopicB (S₁.stack (S₂.stack S₃)) := by
  obtain ⟨ε₀, hε₀, hbot₁⟩ := S₁.exists_isCollarOn_bottom
  obtain ⟨ε₁, hε₁, htop₁⟩ := S₁.exists_isCollarOn_top
  obtain ⟨ε₂, hε₂, htop₂⟩ := S₂.exists_isCollarOn_top
  obtain ⟨ε₃, hε₃, htop₃⟩ := S₃.exists_isCollarOn_top
  set δ := min (1 / 16) (min (min ε₀ ε₁) (min ε₂ ε₃) / 8) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδm : δ ≤ min (min ε₀ ε₁) (min ε₂ ε₃) / 8 := min_le_right _ _
  have hδ0 : 8 * δ ≤ ε₀ := by
    have := (min_le_left (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_left ε₀ ε₁)
    linarith
  have hδ1 : 8 * δ ≤ ε₁ := by
    have := (min_le_left (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_right ε₀ ε₁)
    linarith
  have hδ2 : 8 * δ ≤ ε₂ := by
    have := (min_le_right (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_left ε₂ ε₃)
    linarith
  have hδ3 : 8 * δ ≤ ε₃ := by
    have := (min_le_right (min ε₀ ε₁) (min ε₂ ε₃)).trans (min_le_right ε₂ ε₃)
    linarith
  obtain ⟨θ₁, hθ₁c, hθ₁', hθ₁a, hθ₁b⟩ := exists_glue_affine (f := id) contDiff_id
    (fun t => by simp) (m := 2) two_pos 0 (a := 0) (b := δ) hδpos
    (by simp only [id]; linarith)
  obtain ⟨θ₂, hθ₂c, hθ₂', hθ₂a, hθ₂b⟩ := exists_glue_affine hθ₁c hθ₁' (m := 1) one_pos (1 / 4)
    (a := 1 / 4 - δ) (b := 1 / 4) (by linarith)
    (by rw [hθ₁b (1 / 4 - δ) (by linarith)]; linarith)
  obtain ⟨θ₃, hθ₃c, hθ₃', hθ₃a, hθ₃b⟩ := exists_glue_affine hθ₂c hθ₂' (m := 1 / 2)
    (by norm_num) (1 / 2) (a := 1 / 2 - δ) (b := 1 / 2) (by linarith)
    (by rw [hθ₂b (1 / 2 - δ) (by linarith)]; linarith)
  obtain ⟨θ, hθc, hθ', hθa, hθb⟩ := exists_glue_affine hθ₃c hθ₃' (m := 1) one_pos 0
    (a := 1 - δ) (b := 1) (by linarith) (by rw [hθ₃b (1 - δ) (by linarith)]; linarith)
  have hθ0 : ∀ t ≤ 0, θ t = t := fun t ht => by
    rw [hθa t (by linarith), hθ₃a t (by linarith), hθ₂a t (by linarith), hθ₁a t ht]
    rfl
  have hθ1 : ∀ t, 1 ≤ t → θ t = t := fun t ht => by
    rw [hθb t ht]
    ring
  have hθA : ∀ s ∈ Set.Icc δ (1 / 4 - δ), θ s = 2 * s + 0 := fun s hs => by
    rw [hθa s (by linarith [hs.2]), hθ₃a s (by linarith [hs.2]), hθ₂a s hs.2, hθ₁b s hs.1]
  have hθB : ∀ s ∈ Set.Icc (1 / 4) (1 / 2 - δ), θ s = 1 * s + 1 / 4 := fun s hs => by
    rw [hθa s (by linarith [hs.2]), hθ₃a s hs.2, hθ₂b s hs.1]
  have hθC : ∀ s ∈ Set.Icc (1 / 2) (1 - δ), θ s = 1 / 2 * s + 1 / 2 := fun s hs => by
    rw [hθa s hs.2, hθ₃b s hs.1]
  have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
  have hX1 := (stack_isPieceOn_left (S₁.stack S₂) S₃).trans (stack_isPieceOn_left S₁ S₂)
  have hX2 := (stack_isPieceOn_left (S₁.stack S₂) S₃).trans (stack_isPieceOn_right S₁ S₂)
  have hX3 := stack_isPieceOn_right (S₁.stack S₂) S₃
  have hY1 := stack_isPieceOn_left S₁ (S₂.stack S₃)
  have hY2 := (stack_isPieceOn_right S₁ (S₂.stack S₃)).trans (stack_isPieceOn_left S₂ S₃)
  have hY3 := (stack_isPieceOn_right S₁ (S₂.stack S₃)).trans (stack_isPieceOn_right S₂ S₃)
  have h4 : (2 : ℝ) * 2 ≠ 0 := by norm_num
  have cX0 := hX1.isCollarOn h4 hbot₁
  have cX1 := hX1.isCollarOn h4 htop₁
  have cX2 := hX2.isCollarOn h4 htop₂
  have cX3 := hX3.isCollarOn two_ne_zero htop₃
  have cY0 := hY1.isCollarOn two_ne_zero hbot₁
  have cY1 := hY1.isCollarOn two_ne_zero htop₁
  have cY2 := hY2.isCollarOn h4 htop₂
  have cY3 := hY3.isCollarOn h4 htop₃
  have key : ∀ t x, ((x, θ t) ∈ (S₁.stack (S₂.stack S₃)).carrier ↔
        (x, t) ∈ ((S₁.stack S₂).stack S₃).carrier) ∧
      ((x, t) ∈ ((S₁.stack S₂).stack S₃).carrier → ((S₁.stack S₂).stack S₃).coframe (x, t) =
        rescaleCoframe (deriv θ t) ((S₁.stack (S₂.stack S₃)).coframe (x, θ t))) := by
    intro t x
    rcases le_or_gt t δ with h1 | h1
    · -- the collar over `L₀`
      have e1 : θ δ = 2 * δ + 0 := hθA δ ⟨le_rfl, by linarith⟩
      have hle : θ t ≤ θ δ := hmono h1
      refine cX0.timeChange cY0 ⟨⟨?_, ?_⟩, ?_⟩ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 2 * 2 * t + (2 * 0 + 0) < ε₀
        linarith
      · show θ t ≤ 1 / 2
        linarith
      · show 2 * θ t + 0 < ε₀
        linarith
    rcases lt_or_ge t (1 / 4 - δ) with h2 | h2
    · -- the piece of `S₁`
      refine hX1.timeChange hY1 hθA ⟨h1, h2⟩ ⟨?_, ?_⟩ ?_ rfl rfl x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
    rcases le_or_gt t (1 / 4) with h3 | h3
    · -- the collar over `L₁`
      have e1 : θ (1 / 4 - δ) = 2 * (1 / 4 - δ) + 0 := hθA _ ⟨by linarith, le_rfl⟩
      have e2 : θ (1 / 4) = 1 * (1 / 4) + 1 / 4 := hθB _ ⟨le_rfl, by linarith⟩
      have hle1 : θ (1 / 4 - δ) ≤ θ t := hmono h2
      have hle2 : θ t ≤ θ (1 / 4) := hmono h3
      refine cX1.timeChange cY1 ⟨⟨?_, ?_⟩, ?_⟩ ⟨?_, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 2 * t + 0 ≤ 1 / 2
        linarith
      · show 1 - ε₁ < 2 * 2 * t + (2 * 0 + 0)
        linarith
      · show θ t ≤ 1 / 2
        linarith
      · show 1 - ε₁ < 2 * θ t + 0
        linarith
    rcases lt_or_ge t (1 / 2 - δ) with h4' | h4'
    · -- the piece of `S₂`
      refine hX2.timeChange hY2 hθB ⟨h3, h4'⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (by norm_num) (by norm_num) x
      · show t ≤ 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * t + 0
        linarith
      · show 1 / 2 ≤ 1 * t + 1 / 4
        linarith
      · show 2 * (1 * t + 1 / 4) + -1 ≤ 1 / 2
        linarith
    rcases le_or_gt t (1 / 2) with h5 | h5
    · -- the collar over `L₂`
      have e1 : θ (1 / 2 - δ) = 1 * (1 / 2 - δ) + 1 / 4 := hθB _ ⟨by linarith, le_rfl⟩
      have e2 : θ (1 / 2) = 1 / 2 * (1 / 2) + 1 / 2 := hθC _ ⟨le_rfl, by linarith⟩
      have hle1 : θ (1 / 2 - δ) ≤ θ t := hmono h4'
      have hle2 : θ t ≤ θ (1 / 2) := hmono h5
      refine cX2.timeChange cY2 ⟨⟨?_, ?_⟩, ?_⟩ ⟨⟨?_, ?_⟩, ?_⟩ (hθ' t).ne' x
      · show t ≤ 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * t + 0
        linarith
      · show 1 - ε₂ < 2 * 2 * t + (2 * 0 + -1)
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 2 * θ t + -1 ≤ 1 / 2
        linarith
      · show 1 - ε₂ < 2 * 2 * θ t + (2 * -1 + 0)
        linarith
    rcases lt_or_ge t (1 - δ) with h6 | h6
    · -- the piece of `S₃`
      refine hX3.timeChange hY3 hθC ⟨h5, h6⟩ ?_ ⟨?_, ?_⟩ (by norm_num) (by norm_num) x
      · show 1 / 2 ≤ t
        linarith
      · show 1 / 2 ≤ 1 / 2 * t + 1 / 2
        linarith
      · show 1 / 2 ≤ 2 * (1 / 2 * t + 1 / 2) + -1
        linarith
    · -- the collar over `L₃`
      have e1 : θ (1 - δ) = 1 / 2 * (1 - δ) + 1 / 2 := hθC _ ⟨by linarith, le_rfl⟩
      have hle : θ (1 - δ) ≤ θ t := hmono h6
      refine cX3.timeChange cY3 ⟨?_, ?_⟩ ⟨⟨?_, ?_⟩, ?_⟩ (hθ' t).ne' x
      · show 1 / 2 ≤ t
        linarith
      · show 1 - ε₃ < 2 * t + -1
        linarith
      · show 1 / 2 ≤ θ t
        linarith
      · show 1 / 2 ≤ 2 * θ t + -1
        linarith
      · show 1 - ε₃ < 2 * 2 * θ t + (2 * -1 + -1)
        linarith
  exact isotopic_of_timeChange θ hθc hθ' hθ0 hθ1 (fun t x => (key t x).1)
    (fun t x => (key t x).2)

end LinkCobordism

end Knot


end
