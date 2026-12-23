/-
The framing number of a framed link of the 3-sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Families
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Framing numbers

The framing number of an oriented framed link of the sphere is the sum of the linking numbers of
its components with all components pushed a short way along the framing.  It does not depend on
the parametrisation, every family of pushes with the velocity of the framing computes it, and
diffeomorphisms of positive orientation keep it.

## Main definitions

* `Lasagna.GlTwo.FramedLoops K`: a parametrisation of the link `K` with its field.
* `FramedLoops.push`: the components pushed along the field.
* `Lasagna.GlTwo.framingNumber`: the framing number.

## Main results

* `Lasagna.GlTwo.eventually_linkingSum_push_eq`: every parametrisation gives it.
* `Lasagna.GlTwo.eventually_linkingSum_eq_framingNumber`: every such family of pushes gives it.
* `Lasagna.GlTwo.framingNumber_mapped`: positive diffeomorphisms keep it.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Four-space. -/
private abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sum of the linking numbers of the curves `a i` with the curves `b j`. -/
def linkingSum {n : ℕ} (a b : Fin n → ℝ → S3) : ℤ := ∑ i, ∑ j, curvesLinking (a i) (b j)

/-- A parametrisation of a framed link of the sphere with its field. -/
structure FramedLoops (K : SphereLink) where
  /-- The number of components. -/
  n : ℕ
  /-- The parametrised link. -/
  link : Knot.Link (𝓡 3) S3 n
  /-- The field along it. -/
  field : Fin n → ℝ → TangentBundle (𝓡 3) S3
  /-- The field is smooth. -/
  contMDiff_field : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (field i)
  /-- The field is periodic. -/
  periodic_field : ∀ i, Periodic (field i) (2 * Real.pi)
  /-- The field lies over the link. -/
  proj_field : ∀ i t, (field i t).proj = link i t
  /-- The field is nowhere tangent. -/
  field_ne : ∀ i t (c : ℝ),
    field i t ≠ ⟨link i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (link i) t (1 : ℝ)⟩
  /-- The directions of the link. -/
  tangents_eq : K.tangents = RoundLink.tangents ⟨n, link⟩
  /-- The vectors of the framing. -/
  framing_eq : K.framing = {v | ∃ i t, v = field i t}

/-- A framed link has parametrisations. -/
theorem nonempty_framedLoops (K : SphereLink) : Nonempty (FramedLoops K) := by
  obtain ⟨n, L, ν, h1, h2, h3, h4, h5, h6⟩ := K.exists_parametrization'
  exact ⟨⟨n, L, ν, h1, h2, h3, h4, h5, h6⟩⟩

namespace FramedLoops

variable {K : SphereLink} (P : FramedLoops K)

/-- A component as a curve of four-space. -/
def curve (i : Fin P.n) (t : ℝ) : Vec4 := P.link i t

/-- The field as vectors of four-space. -/
def vec (i : Fin P.n) (t : ℝ) : Vec4 := sphereVec (P.field i t)

theorem isSphereLoop (i : Fin P.n) : IsSphereLoop (P.link i) :=
  ⟨P.link.contMDiff i, P.link.periodic i⟩

theorem contDiff_curve (i : Fin P.n) : ContDiff ℝ ∞ (P.curve i) :=
  (P.isSphereLoop i).contDiff_coe

theorem contDiff_vec (i : Fin P.n) : ContDiff ℝ ∞ (P.vec i) :=
  contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace
      (EuclideanSpace ℝ (Fin 4)) (𝓡 4)).comp
    ((((contMDiff_coe_sphere (m := ∞))).contMDiff_tangentMap (m := ∞) le_rfl).comp
      (P.contMDiff_field i)))

theorem periodic_vec (i : Fin P.n) : Periodic (P.vec i) (2 * Real.pi) := fun t =>
  congrArg sphereVec (P.periodic_field i t)

theorem periodic_curve (i : Fin P.n) : Periodic (P.curve i) (2 * Real.pi) := fun t =>
  congrArg Subtype.val (P.link.periodic i t)

theorem inner_curve_vec (i : Fin P.n) (t : ℝ) : ⟪P.curve i t, P.vec i t⟫ = 0 := by
  have h := inner_sphereVec (P.field i t)
  rwa [P.proj_field] at h

theorem sphereVec_velocity (i : Fin P.n) (t a : ℝ) :
    sphereVec ⟨P.link i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P.link i) t (1 : ℝ)⟩ =
      a • deriv (P.curve i) t :=
  mfderiv_coe_apply_mfderiv ((P.link.contMDiff i).mdifferentiableAt (by simp)) a

theorem inner_curve_deriv (i : Fin P.n) (t : ℝ) : ⟪P.curve i t, deriv (P.curve i) t⟫ = 0 := by
  have h := inner_sphereVec
    (⟨P.link i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P.link i) t (1 : ℝ)⟩ : TangentBundle (𝓡 3) S3)
  rw [P.sphereVec_velocity] at h
  simpa only [one_smul, curve] using h

theorem norm_curve (i : Fin P.n) (t : ℝ) : ‖P.curve i t‖ = 1 := norm_eq_of_mem_sphere _

/-- Tangent vectors of the sphere over one point with one vector of four-space are equal. -/
theorem eq_of_sphereVec_eq {v w : TangentBundle (𝓡 3) S3} (hp : v.proj = w.proj)
    (h : sphereVec v = sphereVec w) : v = w := by
  obtain ⟨x, ξ⟩ := v
  obtain ⟨y, η⟩ := w
  obtain rfl : x = y := hp
  exact congrArg _ (injective_mvfderiv_subtypeVal_sphere (n := 3) x h)

/-- A point, its velocity and any vector with a non-zero part along the field are independent. -/
theorem linearIndependent (i : Fin P.n) (t : ℝ) {a : ℝ} (ha : a ≠ 0) (m : ℝ) :
    LinearIndependent ℝ
      ![P.curve i t, deriv (P.curve i) t, a • P.vec i t + m • deriv (P.curve i) t] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_add, smul_smul] at hg
  have h0 : g 0 = 0 := by
    have := congrArg (fun x => ⟪P.curve i t, x⟫) hg
    simpa [inner_add_right, inner_smul_right, P.inner_curve_vec, P.inner_curve_deriv,
      real_inner_self_eq_norm_sq, P.norm_curve] using this
  have hne : deriv (P.curve i) t ≠ 0 :=
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((P.link.contMDiff i).mdifferentiableAt (by simp)) (P.link.mfderiv_ne_zero i t)
  have h2 : g 2 = 0 := by
    by_contra h2
    refine P.field_ne i t (-(g 1 + g 2 * m) / (g 2 * a)) (eq_of_sphereVec_eq (P.proj_field i t) ?_)
    rw [P.sphereVec_velocity]
    show P.vec i t = _
    rw [h0, zero_smul, zero_add] at hg
    have : (g 2 * a) • P.vec i t = (-(g 1 + g 2 * m)) • deriv (P.curve i) t := by
      rw [← sub_eq_zero, ← hg]
      module
    rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ (mul_ne_zero h2 ha)]
  have h1 : g 1 = 0 := by
    rw [h0, h2] at hg
    simpa [hne] using hg
  intro j
  fin_cases j
  exacts [h0, h1, h2]

theorem push_ne_zero (e : ℝ) (j : Fin P.n) (t : ℝ) : P.curve j t + e • P.vec j t ≠ 0 := fun h => by
  have := congrArg (fun x => ⟪P.curve j t, x⟫) h
  simp [inner_add_right, inner_smul_right, P.inner_curve_vec, P.norm_curve] at this

/-- A component pushed by `e` along the field. -/
def push (e : ℝ) (j : Fin P.n) (t : ℝ) : S3 :=
  ⟨‖P.curve j t + e • P.vec j t‖⁻¹ • (P.curve j t + e • P.vec j t),
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (P.push_ne_zero e j t))⟩

theorem coe_push (e : ℝ) (j : Fin P.n) (t : ℝ) :
    (P.push e j t : Vec4) = ‖P.curve j t + e • P.vec j t‖⁻¹ • (P.curve j t + e • P.vec j t) := rfl

/-- A family of pushes: it starts at the link with the velocity of the framing, up to positive
factors and multiples of the velocities of the link. -/
structure IsPush (b : Fin P.n → ℝ → ℝ → S3) : Prop where
  /-- It is smooth. -/
  contMDiff : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => b j p.1 p.2
  /-- It consists of closed curves. -/
  periodic : ∀ j e, Periodic (b j e) (2 * Real.pi)
  /-- It starts at the link. -/
  start : ∀ j t, b j 0 t = P.link j t
  /-- Its first velocity is the framing. -/
  velocity : ∀ j t, ∃ a : ℝ, 0 < a ∧ ∃ m : ℝ,
    deriv (fun e => (b j e t : Vec4)) 0 = a • P.vec j t + m • deriv (P.curve j) t

theorem deriv_push (j : Fin P.n) (t : ℝ) :
    deriv (fun e => (P.push e j t : Vec4)) 0 = P.vec j t := by
  have h : HasDerivAt (fun e : ℝ => P.curve j t + e • P.vec j t) (P.vec j t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (P.vec j t)).const_add (P.curve j t)
  have hd : DifferentiableAt ℝ (fun e : ℝ => ‖P.curve j t + e • P.vec j t‖) 0 :=
    h.differentiableAt.norm ℝ (P.push_ne_zero 0 j t)
  have hn : HasDerivAt (fun e : ℝ => ‖P.curve j t + e • P.vec j t‖) 0 0 := by
    have := h.norm_sq.unique (hd.hasDerivAt.fun_pow 2)
    simp [P.inner_curve_vec, P.norm_curve] at this
    have h0 := hd.hasDerivAt
    rwa [this] at h0
  have := ((hn.fun_inv (norm_ne_zero_iff.2 (P.push_ne_zero 0 j t))).fun_smul h).deriv
  simp only [coe_push]
  rw [this]
  simp [P.norm_curve]

theorem isPush_push : P.IsPush fun j e => P.push e j where
  contMDiff j := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.curve j p.2 + p.1 • P.vec j p.2 :=
      ((P.contDiff_curve j).comp contDiff_snd).add
        (contDiff_fst.smul ((P.contDiff_vec j).comp contDiff_snd))
    exact (((h.norm ℝ fun p => P.push_ne_zero p.1 j p.2).inv fun p =>
      norm_ne_zero_iff.2 (P.push_ne_zero p.1 j p.2)).smul h).contMDiff.codRestrict_sphere
        fun p => (P.push p.1 j p.2).2
  periodic j e t := Subtype.ext (by
    simp [coe_push, P.periodic_curve j t, P.periodic_vec j t])
  start j t := Subtype.ext (by
    rw [coe_push, zero_smul, add_zero, P.norm_curve, inv_one, one_smul]
    rfl)
  velocity j t := by
    refine ⟨1, one_pos, 0, ?_⟩
    simp [P.deriv_push]

variable {b : Fin P.n → ℝ → ℝ → S3}

theorem IsPush.contDiff_coe (hb : P.IsPush b) (j : Fin P.n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (b j p.1 p.2 : Vec4) :=
  ((contMDiff_coe_sphere (n := 3)).comp (hb.contMDiff j)).contDiff

theorem IsPush.isSphereLoop (hb : P.IsPush b) (j : Fin P.n) (e : ℝ) : IsSphereLoop (b j e) :=
  isSphereLoop_of_family (hb.contMDiff j) (hb.periodic j) e

theorem isSphereLoop_push (e : ℝ) (j : Fin P.n) : IsSphereLoop (P.push e j) :=
  P.isPush_push.isSphereLoop P j e

/-- The mixture of a family of pushes with the straight one. -/
def mix (b : Fin P.n → ℝ → ℝ → S3) (j : Fin P.n) (u e t : ℝ) : Vec4 :=
  (1 - u) • (P.curve j t + e • P.vec j t) + u • (b j e t : Vec4)

theorem contDiff_mix (hb : P.IsPush b) (j : Fin P.n) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => P.mix b j p.1 p.2.1 p.2.2 := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).smul (((P.contDiff_curve j).comp ht).add
    ((contDiff_fst.comp contDiff_snd).smul ((P.contDiff_vec j).comp ht)))).add
    (contDiff_fst.smul ((hb.contDiff_coe P j).comp contDiff_snd))

/-- For small `e > 0` the mixtures miss the link and can be normalised. -/
theorem eventually_mix_avoids (hb : P.IsPush b) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      P.mix b j u e t ≠ 0 ∧ ∀ i s, ‖P.mix b j u e t‖⁻¹ • P.mix b j u e t ≠ P.curve i s := by
  have hd : ∀ j u t e, deriv (fun e => P.mix b j u e t) e =
      (1 - u) • P.vec j t + u • deriv (fun e => (b j e t : Vec4)) e := fun j u t e => by
    have h1 : HasDerivAt (fun e : ℝ => P.curve j t + e • P.vec j t) (P.vec j t) e := by
      simpa using ((hasDerivAt_id e).smul_const (P.vec j t)).const_add (P.curve j t)
    have h2 : HasDerivAt (fun e => (b j e t : Vec4)) (deriv (fun e => (b j e t : Vec4)) e) e :=
      ((((hb.contDiff_coe P j).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)) e).hasDerivAt
    exact ((h1.const_smul (1 - u)).add (h2.const_smul u)).deriv
  refine eventually_push_avoids (fun i => (P.contDiff_curve i).of_le (by simp)) P.periodic_curve
    P.norm_curve (fun i j s t h => P.link.injective (Subtype.ext h))
    (fun j => (P.contDiff_mix hb j).continuous) (fun j u t => ?_) (fun j => ?_) (fun j u e t => ?_)
    (fun j u t => ?_) (fun j t u hu => ?_)
  · exact ((P.contDiff_mix hb j).comp (f := fun e : ℝ => (u, (e, t)))
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).of_le (by simp)
  · simp only [hd]
    have hbd : Continuous fun q : ℝ × ℝ => deriv (fun e => (b j e q.2 : Vec4)) q.1 := by
      have he : ∀ q : ℝ × ℝ, deriv (fun e => (b j e q.2 : Vec4)) q.1 =
          fderiv ℝ (fun p : ℝ × ℝ => (b j p.1 p.2 : Vec4)) q (1, 0) := fun q => by
        have hF : HasFDerivAt (fun p : ℝ × ℝ => (b j p.1 p.2 : Vec4))
            (fderiv ℝ (fun p : ℝ × ℝ => (b j p.1 p.2 : Vec4)) q) (q.1, q.2) :=
          (((hb.contDiff_coe P j).differentiable (by simp)) q).hasFDerivAt
        have hg : HasDerivAt (fun e : ℝ => (e, q.2)) ((1, 0) : ℝ × ℝ) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact (hF.comp_hasDerivAt q.1 hg).deriv
      simp only [he]
      exact ((hb.contDiff_coe P j).continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((continuous_const.sub (continuous_fst.comp continuous_fst)).smul
      ((P.contDiff_vec j).continuous.comp (continuous_snd.comp continuous_fst))).add
      ((continuous_fst.comp continuous_fst).smul (hbd.comp
        (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2)) (by fun_prop)))
  · simp [mix, P.periodic_curve j t, P.periodic_vec j t, hb.periodic j e t]
  · simp only [mix, hb.start, zero_smul, add_zero]
    show (1 - u) • P.curve j t + u • P.curve j t = P.curve j t
    module
  · obtain ⟨a, ha, m, hm⟩ := hb.velocity j t
    rw [hd, hm]
    have hc : (1 - u) + u * a ≠ 0 := by
      refine ne_of_gt ?_
      rcases hu.1.lt_or_eq with h | h
      · nlinarith [mul_pos h ha, hu.2]
      · simp [← h]
    convert P.linearIndependent j t hc (u * m) using 4
    module

/-- Short pushes miss the link. -/
theorem eventually_disjoint (hb : P.IsPush b) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i j s t, P.link i s ≠ b j e t := by
  filter_upwards [P.eventually_mix_avoids hb] with e he i j s t h
  refine (he j 1 ⟨zero_le_one, le_rfl⟩ t).2 i s ?_
  simp [mix, norm_eq_of_mem_sphere, curve, h]

/-- All families of pushes have, for small parameters, the linking numbers of the straight one. -/
theorem eventually_linkingSum_eq_push (hb : P.IsPush b) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), linkingSum P.link (fun j => b j e) = linkingSum P.link (P.push e) := by
  filter_upwards [P.eventually_mix_avoids hb] with e he
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hu : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let B : ℝ → ℝ → S3 := fun u t =>
    ⟨‖P.mix b j (Real.smoothTransition u) e t‖⁻¹ • P.mix b j (Real.smoothTransition u) e t,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (he j _ (hu u) t).1)⟩
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.mix b j (Real.smoothTransition p.1) e p.2 :=
    (P.contDiff_mix hb j).comp (f := fun p : ℝ × ℝ => (Real.smoothTransition p.1, (e, p.2)))
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.prodMk contDiff_snd))
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => B p.1 p.2 :=
    (((h.norm ℝ fun p => (he j _ (hu p.1) p.2).1).inv fun p =>
      norm_ne_zero_iff.2 (he j _ (hu p.1) p.2).1).smul h).contMDiff.codRestrict_sphere
        fun p => (B p.1 p.2).2
  have h01 := curvesLinking_eq_of_family (A := fun _ => P.link i) (B := B)
    ((P.link.contMDiff i).comp contDiff_snd.contMDiff) hB (fun _ => P.link.periodic i)
    (fun u t => Subtype.ext (by
      simp [B, mix, P.periodic_curve j t, P.periodic_vec j t, hb.periodic j e t]))
    (fun u s t hst => (he j _ (hu u) t).2 i s (congrArg Subtype.val hst).symm) 1 0
  have e1 : B 1 = b j e := funext fun t => Subtype.ext (by
    simp [B, mix, norm_eq_of_mem_sphere])
  have e0 : B 0 = P.push e j := funext fun t => Subtype.ext (by simp [B, mix, coe_push])
  rwa [e1, e0] at h01

/-- Straight pushes of lengths in an interval on which they miss the link have equal linking
numbers. -/
theorem curvesLinking_push_eq {δ : ℝ}
    (hd : ∀ x ∈ Ioo 0 δ, ∀ i j s t, P.link i s ≠ P.push x j t) (i j : Fin P.n) {a c : ℝ}
    (ha : a ∈ Ioo 0 δ) (hc : c ∈ Ioo 0 δ) :
    curvesLinking (P.link i) (P.push a j) = curvesLinking (P.link i) (P.push c j) := by
  let w : ℝ → ℝ := fun u => (1 - Real.smoothTransition u) * c + Real.smoothTransition u * a
  have hwd : ContDiff ℝ ∞ w :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have hw : ∀ u, w u ∈ Ioo 0 δ := fun u =>
    convex_Ioo 0 δ hc ha (sub_nonneg.2 (Real.smoothTransition.le_one u))
      (Real.smoothTransition.nonneg u) (sub_add_cancel _ _)
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => P.push (w p.1) j p.2 :=
    (P.isPush_push.contMDiff j).comp (f := fun p : ℝ × ℝ => (w p.1, p.2))
      ((hwd.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have h := curvesLinking_eq_of_family (A := fun _ => P.link i) (B := fun u => P.push (w u) j)
    ((P.link.contMDiff i).comp contDiff_snd.contMDiff) hB (fun _ => P.link.periodic i)
    (fun u => P.isPush_push.periodic j (w u)) (fun u s t => hd _ (hw u) i j s t) 1 0
  simpa [w] using h

/-- The sum over short straight pushes is eventually constant. -/
theorem exists_eventually_linkingSum_push :
    ∃ w : ℤ, ∀ᶠ e in 𝓝[>] (0 : ℝ), linkingSum P.link (P.push e) = w := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (P.eventually_disjoint P.isPush_push)
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨linkingSum P.link (P.push (δ / 2)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ'] with e he
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    P.curvesLinking_push_eq (δ := δ) (fun x hx => hsub hx) i j he ⟨half_pos hδ', half_lt_self hδ'⟩

end FramedLoops

/-- The framing number of a framed link of the sphere: the sum of the linking numbers of the
components with all components pushed a short way along the framing. -/
def framingNumber (K : SphereLink) : ℤ :=
  (nonempty_framedLoops K).some.exists_eventually_linkingSum_push.choose

variable {K K' : SphereLink}

/-- Two parametrisations have, for small pushes, the same sums. -/
theorem eventually_linkingSum_reparam (P Q : FramedLoops K) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), linkingSum P.link (P.push e) = linkingSum Q.link (Q.push e) := by
  have himage : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) ⟨P.n, P.link⟩ ⟨Q.n, Q.link⟩ := by
    refine RoundLink.isImage_of_tangents (fun v hv => ?_) ?_
    · rw [← Q.tangents_eq, P.tangents_eq]
      simpa [tangentMap_id] using hv
    · rw [← RoundLink.proj_image_tangents, ← Q.tangents_eq, P.tangents_eq,
        RoundLink.proj_image_tangents]
      simp
  obtain ⟨ρ, θ, hθ⟩ := himage
  have hpt : ∀ i t, Q.link (ρ i) (θ i t) = P.link i t := fun i t => ((hθ i).2.2.2 t).symm
  have hfield : ∀ i t, P.field i t = Q.field (ρ i) (θ i t) := by
    intro i t
    obtain ⟨j, s, hjs⟩ := (Q.framing_eq ▸ P.framing_eq.symm ▸ ⟨i, t, rfl⟩ :
      P.field i t ∈ {v | ∃ j s, v = Q.field j s})
    have hp := congrArg Bundle.TotalSpace.proj hjs
    rw [P.proj_field, Q.proj_field, ← hpt] at hp
    obtain ⟨rfl, k, hk⟩ := Q.link.injective hp
    rw [hjs, show s = θ i t - k * (2 * Real.pi) by linarith, (Q.periodic_field _).sub_int_mul_eq k]
  have hpush : ∀ e i t, Q.push e (ρ i) (θ i t) = P.push e i t := fun e i t => Subtype.ext (by
    simp only [FramedLoops.coe_push, FramedLoops.curve, FramedLoops.vec, hfield, hpt])
  filter_upwards [Q.eventually_disjoint Q.isPush_push] with e he
  rw [linkingSum, linkingSum, ← ρ.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ρ.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← curvesLinking_reparam (Q.isSphereLoop (ρ i)) (Q.isSphereLoop_push e (ρ j))
    (he (ρ i) (ρ j)) (hθ i).1 (hθ j).1 (hθ i).2.2.1 (hθ j).2.2.1]
  simp only [hpt, hpush]

/-- **Every parametrisation computes the framing number.** -/
theorem eventually_linkingSum_push_eq (P : FramedLoops K) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∀ i j s t, P.link i s ≠ P.push e j t) ∧ linkingSum P.link (P.push e) = framingNumber K := by
  filter_upwards [P.eventually_disjoint P.isPush_push,
    eventually_linkingSum_reparam P (nonempty_framedLoops K).some,
    (nonempty_framedLoops K).some.exists_eventually_linkingSum_push.choose_spec] with e h1 h2 h3
  exact ⟨h1, h2.trans h3⟩

/-- **Every family of pushes computes the framing number.** -/
theorem eventually_linkingSum_eq_framingNumber (P : FramedLoops K)
    {b : Fin P.n → ℝ → ℝ → S3} (hb : P.IsPush b) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∀ i j s t, P.link i s ≠ b j e t) ∧
        linkingSum P.link (fun j => b j e) = framingNumber K := by
  filter_upwards [P.eventually_disjoint hb, P.eventually_linkingSum_eq_push hb,
    eventually_linkingSum_push_eq P] with e h1 h2 h3
  exact ⟨h1, h2.trans h3.2⟩

namespace FramedLoops

variable (P : FramedLoops K) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hK : K.IsMappedTo g K')

include hK

/-- The image of a parametrisation. -/
def map : FramedLoops K' where
  n := P.n
  link := P.link.mapDiffeo g
  field i t := tangentMap (𝓡 3) (𝓡 3) g (P.field i t)
  contMDiff_field i := (g.contMDiff.contMDiff_tangentMap le_rfl).comp (P.contMDiff_field i)
  periodic_field i t := congrArg (tangentMap (𝓡 3) (𝓡 3) g) (P.periodic_field i t)
  proj_field i t := congrArg g (P.proj_field i t)
  field_ne i t c h := by
    have hv : tangentMap (𝓡 3) (𝓡 3) g
        ⟨P.link i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P.link i) t (1 : ℝ)⟩ =
        tangentMap (𝓡 3) (𝓡 3) g (P.field i t) :=
      (tangentMap_velocity g ((P.link.contMDiff i).mdifferentiableAt (by simp)) c).trans h.symm
    refine P.field_ne i t c ?_
    rcases hξ : P.field i t with ⟨x, ξ⟩
    obtain rfl : x = P.link i t := by rw [← P.proj_field i t, hξ]
    rw [hξ] at hv
    have := (g.mfderivToContinuousLinearEquiv (by simp) (P.link i t)).injective
      (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp hv).2)
    exact congrArg (Bundle.TotalSpace.mk (P.link i t)) this.symm
  tangents_eq := by
    rw [RoundLink.tangents_mapDiffeo, ← P.tangents_eq, hK.1]
  framing_eq := by
    rw [← hK.2, P.framing_eq]
    ext v
    exact ⟨fun ⟨_, ⟨i, t, rfl⟩, hv⟩ => ⟨i, t, hv.symm⟩, fun ⟨i, t, hv⟩ => ⟨_, ⟨i, t, rfl⟩, hv.symm⟩⟩

/-- The images of straight pushes are pushes of the image. -/
theorem isPush_map : (P.map hK).IsPush fun j e t => g (P.push e j t) where
  contMDiff j := g.contMDiff.comp (P.isPush_push.contMDiff j)
  periodic j e t := congrArg g (P.isPush_push.periodic j e t)
  start j t := congrArg g (P.isPush_push.start j t)
  velocity j t := by
    refine ⟨1, one_pos, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    set γ : ℝ → S3 := fun e => P.push e j t with hγdef
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
      ((P.isPush_push.contMDiff j).comp
        (contDiff_id.prodMk (contDiff_const (c := t))).contMDiff).mdifferentiableAt (by simp)
    have hfield : P.field j t = ⟨γ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)⟩ := by
      refine eq_of_sphereVec_eq ((P.proj_field j t).trans (P.isPush_push.start j t).symm) ?_
      refine Eq.trans ?_ (mfderiv_coe_apply_mfderiv hγ 1).symm
      simp only [hγdef, one_smul]
      exact (P.deriv_push j t).symm
    have hgγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (g ∘ γ) 0 :=
      (g.contMDiff.mdifferentiableAt (by simp)).comp 0 hγ
    refine Eq.trans ?_ (congrArg sphereVec
      ((tangentMap_velocity g hγ 1).symm.trans (congrArg _ hfield.symm)))
    refine (one_smul ℝ _).symm.trans ?_
    exact (mfderiv_coe_apply_mfderiv hgγ 1).symm

end FramedLoops

/-- **Orientation-preserving diffeomorphisms keep the framing number.** -/
theorem framingNumber_mapped {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hK : K.IsMappedTo g K') : framingNumber K = framingNumber K' := by
  let P := (nonempty_framedLoops K).some
  obtain ⟨e, ⟨hd, h1⟩, -, h2⟩ := ((eventually_linkingSum_push_eq P).and
    (eventually_linkingSum_eq_framingNumber (P.map hK) (P.isPush_map hK))).exists
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (curvesLinking_diffeo (P.isSphereLoop i) (P.isSphereLoop_push e j) (hd i j) g hg).symm

/-- A link without points has framing number zero. -/
theorem framingNumber_of_carrier_eq_empty (hK : K.carrier = ∅) : framingNumber K = 0 := by
  let P := (nonempty_framedLoops K).some
  obtain ⟨e, -, h⟩ := (eventually_linkingSum_push_eq P).exists
  rw [← h]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : P.link i 0 ∈ K.carrier :=
    ⟨⟨P.link i 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P.link i) 0 (1 : ℝ)⟩,
      P.tangents_eq ▸ RoundLink.mem_tangents ⟨P.n, P.link⟩ i 0, rfl⟩
  rw [hK] at this
  exact this.elim

end Lasagna.GlTwo

end
