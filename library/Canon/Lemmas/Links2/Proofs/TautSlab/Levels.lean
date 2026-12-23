import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CrossingBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Sheet

/-!
# The edges of thin slabs

The slab of width `δ` off the level one of a map `φ` to the circle consists of the points at which
the squared distance of `φ` from one is at least `δ`. For small `δ` it is a compact side and its
edge consists of two copies of the level.

## Main definitions

* `Published2.Links.TautSlab.IsThin φ δ`: the slab of width `δ` is thin.

## Main results

* `Published2.Links.TautSlab.exists_isThin`
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace Published2.Links.TautSlab

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {φ : N → ℂ} {δ : ℝ}

/-- The real and the imaginary part of a point of the circle at a given distance from one. -/
theorem re_eq_and_im_sq {z : ℂ} (hz : ‖z‖ = 1) (h : Complex.normSq (z - 1) = δ) :
    z.re = 1 - δ / 2 ∧ z.im ^ 2 = δ - δ ^ 2 / 4 := by
  have h1 := normSq_sub_one hz
  have h2 := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, one_pow] at h2
  have h3 : z.re = 1 - δ / 2 := by linarith
  exact ⟨h3, by rw [h3] at h2; linear_combination -h2⟩

/-- A point of the circle that is not far from one is real only if it is one. -/
theorem im_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (h : Complex.normSq (z - 1) = δ) (h0 : 0 < δ)
    (h1 : δ ≤ 1) : z.im ≠ 0 := fun hi => by
  have := (re_eq_and_im_sq hz h).2
  rw [hi] at this
  nlinarith

/-- Off the real points the real part of a map to the circle is regular where the imaginary part
is. -/
theorem mfderiv_re_ne_zero (hφ : IsCircleSheet φ) {y : N} (hi : (φ y).im ≠ 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).re) y ≠ 0 := fun h0 => hd <| by
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).re) y :=
    ((Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff) y).mdifferentiableAt (by simp)
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y :=
    ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) y).mdifferentiableAt (by simp)
  have hA := hre.hasMFDerivAt
  rw [h0] at hA
  have hB := him.hasMFDerivAt
  have h1 := (hA.mul' hA).add (hB.mul' hB)
  have hone : (((fun z => (φ z).re) * fun z => (φ z).re) +
      (fun z => (φ z).im) * fun z => (φ z).im) = fun _ => (1 : ℝ) := funext fun z => by
    have h := Complex.normSq_apply (φ z)
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one, one_pow] at h
    exact h.symm
  rw [hone] at h1
  have h2 := hasMFDerivAt_unique h1 (hasMFDerivAt_const (1 : ℝ) y)
  ext v
  let b : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y v
  have h3 : (φ y).re * (0 : ℝ) + 0 * (φ y).re + ((φ y).im * b + b * (φ y).im) = 0 :=
    congrArg (fun L => L v) h2
  have h4 : (φ y).im * b = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left hi

/-- The slab of width `δ` off the level one of `φ`, where the squared distance of `φ` from one is at
least `δ`, is thin: it is a compact side, and its edge consists of two copies of the level. -/
structure IsThin (φ : N → ℂ) (δ : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The width is less than one. -/
  lt_one : δ < 1
  /-- The slab is a compact side. -/
  isCompactSide : Canon.Chartwise.IsCompactSide fun y => Complex.normSq (φ y - 1) - δ
  /-- The edge consists of two copies of the level. -/
  exists_homeomorph : ∃ k : ↥{y | φ y = 1} × Bool ≃ₜ ↥{y | Complex.normSq (φ y - 1) = δ},
    ∀ p, (φ (k p)).im < 0 ↔ p.2 = true

/-- Slabs of small width are thin. -/
theorem exists_isThin [CompactSpace N] [IsManifold (𝓡 3) ∞ N] [T2Space N] (hφ : IsCircleSheet φ) :
    ∃ ε > 0, ∀ δ ∈ Ioc (0 : ℝ) ε, IsThin φ δ := by
  obtain ⟨e, r, hr, he, he0, hef⟩ := hφ.exists_box
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  obtain ⟨δ₀, hδ₀, hδ₀O⟩ := hφ.exists_width
    (he.isOpen_range.inter (Manifold.isOpen_setOf_mfderiv_ne_zero him))
    fun y hy => ⟨⟨_, he0 ⟨y, hy⟩⟩, hφ.regular y hy⟩
  refine ⟨min δ₀ (min (1 / 2) (r ^ 2 / 2)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 / 2 ∧ δ ≤ r ^ 2 / 2 :=
    ⟨hδ.1, hδ.2.trans (min_le_left _ _), hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hs : 0 < δ - δ ^ 2 / 4 := by nlinarith
  refine ⟨h0, by linarith, ?_, ?_⟩
  · have heq : (fun y => Complex.normSq (φ y - 1) - δ) = fun y => (2 - δ) - 2 * (φ y).re :=
      funext fun y => by rw [normSq_sub_one (hφ.norm_eq_one y)]; ring
    have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
      Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
    refine ⟨?_, fun y hy => ?_, ?_⟩
    · rw [heq]
      exact contMDiff_const.sub (contMDiff_const.mul hre)
    · have hy' : Complex.normSq (φ y - 1) = δ := sub_eq_zero.1 hy
      have hne := mfderiv_re_ne_zero hφ
        (im_ne_zero (hφ.norm_eq_one y) hy' h0 (h2.trans (by norm_num))) (hδ₀O y (hy'.le.trans h1)).2
      rw [heq]
      intro h
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).re) y :=
        (hre y).mdifferentiableAt (by simp)
      have h' := ((hasMFDerivAt_const (I := 𝓡 3) (2 - δ) y).sub
        (hd.hasMFDerivAt.const_smul (2 : ℝ))).mfderiv.symm.trans h
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      let b : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).re) y v
      have hb : 0 - 2 * b = 0 := congrArg (fun L => L v) h'
      exact show b = 0 by linarith
    · exact (isClosed_le continuous_const ((Complex.continuous_normSq.comp
        (hφ.contMDiff.continuous.sub continuous_const)).sub continuous_const)).isCompact
  · set s := √(δ - δ ^ 2 / 4) / r
    have hs0 : 0 < s := div_pos (Real.sqrt_pos.2 hs) hr
    have hs1 : s < 1 := by
      rw [div_lt_one hr, Real.sqrt_lt' hr]
      nlinarith
    have hss : (r * s) ^ 2 = δ - δ ^ 2 / 4 := by
      rw [mul_div_cancel₀ _ hr.ne', Real.sq_sqrt hs.le]
    let c : Bool → Ioo (-1 : ℝ) 1 := fun b =>
      if b then ⟨-s, by linarith, by linarith⟩ else ⟨s, by linarith, hs1⟩
    have hc : IsEmbedding c := (continuous_of_discreteTopology.isClosedEmbedding fun a b h => by
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;> simp [c] at h' ⊢ <;> linarith).isEmbedding
    have hk : IsEmbedding fun p : ↥{y | φ y = 1} × Bool => e (p.1, c p.2) :=
      he.isEmbedding.comp (IsEmbedding.id.prodMap hc)
    have him' : ∀ p : ↥{y | φ y = 1} × Bool,
        (φ (e (p.1, c p.2))).im = if p.2 then -(r * s) else r * s := fun p => by
      rw [(hef _).2]
      cases p.2 <;> simp [c]
    have hrange : range (fun p : ↥{y | φ y = 1} × Bool => e (p.1, c p.2)) =
        {y | Complex.normSq (φ y - 1) = δ} := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        have h := Complex.normSq_apply (φ (e (p.1, c p.2)))
        have hre := (hef (p.1, c p.2)).1
        have hi : (φ (e (p.1, c p.2))).im * (φ (e (p.1, c p.2))).im = δ - δ ^ 2 / 4 := by
          rw [him' p, ← hss]
          split_ifs <;> ring
        rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one, one_pow, hi] at h
        show Complex.normSq _ = δ
        rw [normSq_sub_one (hφ.norm_eq_one _)]
        nlinarith
      · intro hy
        obtain ⟨⟨p, rfl⟩, -⟩ := hδ₀O y ((show Complex.normSq _ = δ from hy).le.trans h1)
        have h := (re_eq_and_im_sq (hφ.norm_eq_one _) hy).2
        rw [(hef p).2, ← hss, sq_eq_sq_iff_eq_or_eq_neg, ← mul_neg, mul_right_inj' hr.ne',
          mul_right_inj' hr.ne'] at h
        rcases h with h | h
        · exact ⟨(p.1, false), congrArg e (Prod.ext rfl (Subtype.ext h.symm))⟩
        · exact ⟨(p.1, true), congrArg e (Prod.ext rfl (Subtype.ext h.symm))⟩
    refine ⟨hk.toHomeomorph.trans (Homeomorph.setCongr hrange), fun p => ?_⟩
    show (φ (e (p.1, c p.2))).im < 0 ↔ _
    rw [him' p]
    have := mul_pos hr hs0
    cases p.2 <;> simp [this, this.le]

end Published2.Links.TautSlab
