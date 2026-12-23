/-
The trace of a level over the radius, and its patches where it stands still.
-/
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic
import Canon.Lemmas.Lasagna.Twist.Saddle.Cone
import Canon.Lemmas.Lasagna.Twist.Saddle.Patches
import Canon.Lemmas.Lasagna.UnitBall.LinkField
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Models.LasagnaBall.Radial

/-!
# Traces over the radius

The trace of a function `H` of a point `w` of the plane of a chart and a radius `t` consists of
the segments over the points of a link off the chart and of the points `t • q (w, 0)` with
`H (w, t) = 0`.  Near a point where `H` does not depend on the radius and is the function of a
planar level, the trace is the cone over that link.

## Main definitions and results

* `Lasagna.Saddle.traceCarrier`, `traceBoundary`, `traceFrames`, `traceNormal`: the trace.
* `Lasagna.Saddle.exists_stationaryPatch`: its patches where it is a cone.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Metric
open Lasagna.LevelSheet (Slice lift liftVec fieldVec levelFrames sliceDet sliceDet_apply gradient
  fderiv_gradient_pos sliceDet_pos_iff)

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- The tangent bundle of `ℂ × ℂ`. -/
private abbrev TC2 : Type := TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)

variable (K : SphereLink) (q : Slice → S3) (V : Set Slice) (r : ℝ) (H : Slice → ℝ)

/-- The segments over the points of the link off the chart. -/
def offCone : Set E4 :=
  {x | ∃ p ∈ K.carrier, p ∉ q '' V ∧ ∃ t ∈ Icc r 1, x = t • (p : E4)}

/-- The zeros of the level in the domain, between the radii. -/
def traceLevel : Set Slice :=
  {s | ((s.1, 0) : Slice) ∈ V ∧ s.2 ∈ Icc r 1 ∧ H s = 0}

/-- The points of the trace. -/
def traceCarrier : Set E4 :=
  offCone K q V r ∪ (fun s => coneChart q (lift s)) '' traceLevel V r H

/-- The boundary points of the trace. -/
def traceBoundary : Set E4 :=
  {x ∈ traceCarrier K q V r H | ‖x‖ = r ∨ ‖x‖ = 1}

/-- The positive bases of the trace. -/
def traceFrames : Set (TE4 × TE4) :=
  {p | p ∈ K.coneFrames r ∧ p.1.proj ∈ offCone K q V r} ∪
    Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q))
      (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q)) '' levelFrames H (traceLevel V r H)

/-- The framing of the trace. -/
def traceNormal : Set TE4 :=
  {v | v ∈ K.coneFraming r ∧ v.proj ∈ offCone K q V r} ∪
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) '' (fieldVec '' traceLevel V r H)

variable {K q V r H}

/-- A point of a cone determines the point of the sphere and the radius. -/
theorem smul_coe_inj {t t' : ℝ} {p p' : S3} (ht : 0 < t) (ht' : 0 < t')
    (h : t • (p : E4) = t' • (p' : E4)) : t = t' ∧ p = p' := by
  have e : t = t' := by
    have := congrArg norm h
    simpa [norm_smul, norm_eq_of_mem_sphere, abs_of_pos ht, abs_of_pos ht'] using this
  subst e
  exact ⟨rfl, Subtype.ext (smul_right_injective E4 ht.ne' h)⟩

/-- The coordinates on a tangent vector of the slice. -/
theorem tangentMap_coneChart_liftVec (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    {s : Slice} (hs : ((s.1, 0) : Slice) ∈ V) (ht : 0 < s.2) (u : Slice) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (liftVec s u) =
      ⟨s.2 • (q (s.1, 0) : E4),
        u.2 • (q (s.1, 0) : E4) + s.2 • chartDiff q (s.1, 0) (u.1, 0)⟩ := by
  refine Bundle.TotalSpace.ext (coneChart_lift s.1 s.2) (heq_of_eq ?_)
  show (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (lift s) (lift u) : E4) = _
  rw [mfderiv_eq_fderiv]
  exact (fderiv_coneChart hV hq (p := lift s) ⟨by simpa [LevelSheet.lift_apply] using hs,
    by simpa [LevelSheet.lift_apply] using ht⟩ (lift u)).trans
    (by simp [LevelSheet.lift_apply])

/-- The coordinates on the framing vector of the slice. -/
theorem tangentMap_coneChart_fieldVec (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    {s : Slice} (hs : ((s.1, 0) : Slice) ∈ V) (ht : 0 < s.2) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (fieldVec s) =
      ⟨s.2 • (q (s.1, 0) : E4), s.2 • chartDiff q (s.1, 0) (0, 1)⟩ := by
  refine Bundle.TotalSpace.ext (coneChart_lift s.1 s.2) (heq_of_eq ?_)
  show (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q) (lift s) ((0 : ℂ), Complex.I) : E4) = _
  rw [mfderiv_eq_fderiv]
  exact (fderiv_coneChart hV hq (p := lift s) ⟨by simpa [LevelSheet.lift_apply] using hs,
    by simpa [LevelSheet.lift_apply] using ht⟩ ((0 : ℂ), Complex.I)).trans
    (by simp [LevelSheet.lift_apply])

/-- The vector of the image of a tangent vector of the chart. -/
theorem sphereVec_tangentMap (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    {s : Slice} (hs : s ∈ V) (u : Slice) :
    sphereVec (tangentMap 𝓘(ℝ, Slice) (𝓡 3) q (⟨s, u⟩ : TangentBundle 𝓘(ℝ, Slice) Slice)) =
      chartDiff q s u :=
  (chartDiff_apply hV hq hs u).symm

/-- The direction along which a function of the plane increases to the left. -/
theorem exists_leftVector {A : ℂ →L[ℝ] ℝ} (hA : A ≠ 0) : ∃ u₀ : ℂ, A u₀ = 0 ∧
    0 < A (Complex.I * u₀) ∧ ∀ a, A a = 0 → ∃ k : ℝ, a = k • u₀ := by
  have key : ∀ v : ℂ, A v = v.re * A 1 + v.im * A Complex.I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hne : 0 < A 1 * A 1 + A Complex.I * A Complex.I := by
    by_contra h
    have h0 := mul_self_add_mul_self_eq_zero.1 (le_antisymm (not_lt.1 h)
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
    exact hA (ContinuousLinearMap.ext fun v => by rw [key, h0.1, h0.2]; simp)
  refine ⟨⟨A Complex.I, -A 1⟩, ?_, ?_, fun a ha => ?_⟩
  · rw [key]
    ring
  · rw [key]
    simpa using hne
  · refine ⟨(a.re * A Complex.I - a.im * A 1) / (A 1 * A 1 + A Complex.I * A Complex.I), ?_⟩
    rw [key] at ha
    apply Complex.ext
    · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne.ne']
      linear_combination A 1 * ha
    · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne.ne']
      linear_combination A Complex.I * ha

/-- The tangent bases of a level which does not depend on the radius. -/
theorem levelFrames_stationary {f : ℂ → ℝ} {s : Slice}
    (hev : H =ᶠ[𝓝 s] fun x => f x.1) (hf : DifferentiableAt ℝ f s.1)
    {u₀ : ℂ} (h₀ : fderiv ℝ f s.1 u₀ = 0) (h₁ : 0 < fderiv ℝ f s.1 (Complex.I * u₀))
    (hk : ∀ a, fderiv ℝ f s.1 a = 0 → ∃ k : ℝ, a = k • u₀) (u v : Slice) :
    (fderiv ℝ H s u = 0 ∧ fderiv ℝ H s v = 0 ∧
        ∀ n, 0 < fderiv ℝ H s n → 0 < sliceDet n u v) ↔
      ∃ k l : ℝ, u.1 = k • u₀ ∧ v.1 = l • u₀ ∧ 0 < u.2 * l - k * v.2 := by
  have hd : ∀ x : Slice, fderiv ℝ H s x = fderiv ℝ f s.1 x.1 := fun x => by
    rw [hev.fderiv_eq, show (fun x : Slice => f x.1) = f ∘ Prod.fst from rfl,
      fderiv_comp s hf differentiableAt_fst, fderiv_fst]
    rfl
  have hn : 0 < fderiv ℝ H s (Complex.I * u₀, 0) := by rw [hd]; exact h₁
  have key : ∀ k l b c : ℝ,
      sliceDet (Complex.I * u₀, 0) (k • u₀, b) (l • u₀, c) =
        (u₀.re ^ 2 + u₀.im ^ 2) * (b * l - k * c) := fun k l b c => by
    rw [sliceDet_apply]
    simp
    ring
  have hu₀ : 0 < u₀.re ^ 2 + u₀.im ^ 2 := by
    by_contra h
    have h' : u₀ = 0 := Complex.ext
      (by rw [Complex.zero_re]; nlinarith [sq_nonneg u₀.im, sq_nonneg u₀.re])
      (by rw [Complex.zero_im]; nlinarith [sq_nonneg u₀.im, sq_nonneg u₀.re])
    simp [h'] at h₁
  constructor
  · rintro ⟨hu, hv, hpos⟩
    obtain ⟨k, hk'⟩ := hk _ ((hd u).symm.trans hu)
    obtain ⟨l, hl'⟩ := hk _ ((hd v).symm.trans hv)
    refine ⟨k, l, hk', hl', pos_of_mul_pos_right ?_ hu₀.le⟩
    have := hpos _ hn
    rwa [← Prod.mk.eta (p := u), ← Prod.mk.eta (p := v), hk', hl', key] at this
  · rintro ⟨k, l, hk', hl', hpos⟩
    have hu : fderiv ℝ H s u = 0 := by rw [hd, hk', map_smul, h₀, smul_zero]
    have hv : fderiv ℝ H s v = 0 := by rw [hd, hl', map_smul, h₀, smul_zero]
    refine ⟨hu, hv, (sliceDet_pos_iff hn hu hv).2 ?_⟩
    rw [← Prod.mk.eta (p := u), ← Prod.mk.eta (p := v), hk', hl', key]
    exact mul_pos hu₀ hpos

/-- **The frames over a stationary point of the chart are those of the cone.** -/
theorem traceFrames_iff (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (hr : 0 < r) {L : SphereLink} {f : ℂ → ℝ} (hL : L.IsPlanarLevel q V f)
    (hf : ContDiff ℝ ∞ f) {w : ℂ} {t : ℝ} (hw : ((w, 0) : Slice) ∈ V) (ht : t ∈ Icc r 1)
    (hf0 : f w = 0) (hev : H =ᶠ[𝓝 (w, t)] fun x => f x.1) {p : TE4 × TE4}
    (hp : p.1.proj = t • (q (w, 0) : E4)) :
    p ∈ traceFrames K q V r H ↔ p ∈ L.coneFrames r := by
  obtain ⟨u₀, h₀, h₁, hk⟩ := exists_leftVector (hL.fderiv_ne_zero hinj hw hf0)
  have ht0 : 0 < t := hr.trans_le ht.1
  have hH : H (w, t) = 0 := (show H (w, t) = f w from hev.eq_of_nhds).trans hf0
  have hfd : DifferentiableAt ℝ f w := hf.differentiable (by simp) w
  constructor
  · rintro (⟨-, x, -, hpx, t', ht', e⟩ | ⟨_, ⟨s, u, v, hs, -, hu, hv, hpos, rfl⟩, rfl⟩)
    · exact absurd ((smul_coe_inj ht0 (hr.trans_le ht'.1) (hp.symm.trans e)).2 ▸
        mem_image_of_mem q hw) hpx
    · obtain ⟨hsV, hst, hs0⟩ := hs
      rw [Prod.map_apply, tangentMap_coneChart_liftVec hV hq hsV (hr.trans_le hst.1),
        tangentMap_coneChart_liftVec hV hq hsV (hr.trans_le hst.1)]
      rw [Prod.map_apply, tangentMap_coneChart_liftVec hV hq hsV (hr.trans_le hst.1)] at hp
      obtain ⟨e2, e1⟩ := smul_coe_inj (hr.trans_le hst.1) ht0 hp
      obtain rfl : s = (w, t) := Prod.ext (congrArg Prod.fst (hinj hsV hw e1) :) e2
      obtain ⟨k, l, hu', hv', hkl⟩ :=
        (levelFrames_stationary hev hfd h₀ h₁ hk u v).1 ⟨hu, hv, hpos⟩
      refine ⟨tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), (u₀, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice),
        (hL.mem_tangents _ ⟨(w, 0), hw, rfl⟩).2 ⟨w, u₀, hw, hf0, h₀, h₁, rfl⟩, t, ht,
        u.2, t * k, v.2, t * l, ?_, ?_⟩
      · nlinarith
      · rw [sphereVec_tangentMap hV hq hw]
        have e : ∀ c : ℝ, ((c • u₀, 0) : Slice) = c • ((u₀, 0) : Slice) := fun c => by simp
        simp only [hu', hv', e, map_smul, smul_smul]
        rfl
  · rintro ⟨v, hv, t', ht', α, β, γ, δ, hdet, rfl⟩
    obtain ⟨e2, e1⟩ := smul_coe_inj (hr.trans_le ht'.1) ht0 hp
    subst e2
    obtain ⟨w', u, hw', -, hu, hu', rfl⟩ :=
      (hL.mem_tangents v ⟨(w, 0), hw, e1.symm⟩).1 hv
    obtain rfl : w' = w := (congrArg Prod.fst (hinj hw' hw e1) :)
    obtain ⟨c, rfl⟩ := hk u hu
    have hc : 0 < c := by
      rw [mul_smul_comm, map_smul, smul_eq_mul] at hu'
      exact pos_of_mul_pos_left hu' h₁.le
    let x : Slice := ((β * c / t') • u₀, α)
    let y : Slice := ((δ * c / t') • u₀, γ)
    refine Or.inr ⟨(liftVec (w', t') x, liftVec (w', t') y),
      ⟨(w', t'), x, y, ⟨hw, ht', hH⟩, hH, ?_⟩, ?_⟩
    · refine (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨h, rfl⟩, And.left⟩).1
        ((levelFrames_stationary hev hfd h₀ h₁ hk x y).2 ⟨_, _, rfl, rfl, ?_⟩)
      have : α * (δ * c / t') - β * c / t' * γ = c / t' * (α * δ - β * γ) := by ring
      exact this ▸ mul_pos (div_pos hc ht0) hdet
    · rw [Prod.map_apply, tangentMap_coneChart_liftVec hV hq hw ht0,
        tangentMap_coneChart_liftVec hV hq hw ht0, sphereVec_tangentMap hV hq hw]
      have e : ∀ c : ℝ, ((c • u₀, 0) : Slice) = c • ((u₀, 0) : Slice) := fun c => by simp
      simp only [x, y, e, map_smul, smul_smul, mul_div_cancel₀ _ ht0.ne']
      rfl

/-- **The cone over a link.**  Near each point it has patches with a smooth field. -/
theorem exists_conePatch (L : SphereLink) (hr : 0 < r) (hr1 : r < 1) {p₀ : S3}
    (hp₀ : p₀ ∈ L.carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc r 1) :
    ∃ U Φ n, t₀ • (p₀ : E4) ∈ U ∧
      IsPatch (L.cone r) {x ∈ L.cone r | ‖x‖ = r ∨ ‖x‖ = 1} (L.coneFrames r) (L.coneFraming r)
        U Φ n := by
  obtain ⟨D, hD, hball⟩ := Diagram.exists_isRadial L hr hr1
  obtain ⟨r', hs, hball'⟩ := hD.exists_isStraight
  obtain rfl : r' = r := by
    have e := (hball' _ (sphere_subset_closedBall p₀.2)).symm.trans
      (hball _ (sphere_subset_closedBall p₀.2))
    exact (smul_coe_inj hs.pos hr e).1
  obtain ⟨r'', h0'', -, hb'', hcar, -⟩ := id hD
  obtain rfl : r'' = r' := (smul_coe_inj h0'' hr
    ((hb'' _ (sphere_subset_closedBall p₀.2)).symm.trans
      (hball _ (sphere_subset_closedBall p₀.2)))).1
  have hcar' : D.surface.carrier = L.cone r'' := hcar
  have hnorm : ∀ x ∈ L.cone r'', r'' ≤ ‖x‖ := by
    rintro _ ⟨p, -, t, ht, rfl⟩
    simpa [norm_smul, abs_of_pos (hr.trans_le ht.1)] using ht.1
  have hfr : D.surface.frames = L.coneFrames r'' := by
    rw [← hs.frames_inter]
    refine (inter_eq_left.2 fun w hw => hnorm _ ?_).symm
    obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, hc, -, hf, -⟩ :=
      D.surface.exists_parametrization'
    rw [hf] at hw
    obtain ⟨σ, b, -, rfl⟩ := hw
    rw [← hcar', hc]
    exact mem_range_self σ
  have hno : D.surface.normal = L.coneFraming r'' := by
    rw [← hs.normal_inter]
    refine (inter_eq_left.2 fun w hw => hnorm _ ?_).symm
    obtain ⟨N, -, hNp, hN, -⟩ := D.surface.exists_continuousOn_field
    rw [hN] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [hNp x hx, ← hcar']
    exact hx
  have hbd : D.surface.boundary = {x ∈ L.cone r'' | ‖x‖ = r'' ∨ ‖x‖ = 1} := by
    have hu : ∀ f : Unit → Set E4, ⋃ i, f i = f () := fun f => iSup_unique f
    rw [D.boundary_eq', hu, show (D.ball ()).sphereMap =
        fun p : S3 => r'' • (p : E4) from funext fun p => hball _ (sphere_subset_closedBall p.2)]
    ext x
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨⟨p, hp, 1, ⟨hr1.le, le_rfl⟩, (one_smul _ _).symm⟩,
          Or.inr (norm_eq_of_mem_sphere p)⟩
      · exact ⟨⟨p, hp, r'', ⟨le_rfl, hr1.le⟩, rfl⟩,
          Or.inl (by simp [norm_smul, abs_of_pos hr])⟩
    · rintro ⟨⟨p, hp, t, ht, rfl⟩, h⟩
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans ht.1)] at h
      rcases h with rfl | rfl
      · exact Or.inr ⟨p, hp, rfl⟩
      · exact Or.inl ⟨p, hp, (one_smul _ _).symm⟩
  obtain ⟨UL, R, Vl, hUL, hsub, -, hVl, hval, hfix⟩ := L.exists_linkField
  let ν : E4 → E4 := fun y => ‖y‖⁻¹ • y
  let O : Set E4 := {y | y ≠ 0} ∩ ν ⁻¹' UL
  have hν : ContDiffOn ℝ ∞ ν {y | y ≠ 0} := fun y hy =>
    ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy) |>.smul contDiffAt_id).contDiffWithinAt
  have hO : IsOpen O := hν.continuousOn.isOpen_inter_preimage isOpen_ne hUL
  have hνp : ∀ (t : ℝ) (p : S3), 0 < t → ν (t • (p : E4)) = p := fun t p ht => by
    simp [ν, norm_smul, abs_of_pos ht, smul_smul, inv_mul_cancel₀ ht.ne']
  have hfield : ∀ p ∈ L.carrier, ∃ v ∈ L.framing, v.proj = p := by
    obtain ⟨n, Kl, μ, -, -, hproj, -, htan, hfra⟩ := L.exists_parametrization'
    rintro p ⟨v, hv, rfl⟩
    rw [htan] at hv
    obtain ⟨i, s, a, -, rfl⟩ := hv
    exact ⟨μ i s, hfra ▸ ⟨i, s, rfl⟩, hproj i s⟩
  have hxO : t₀ • (p₀ : E4) ∈ O := by
    refine ⟨smul_ne_zero (hr.trans_le ht₀.1).ne' (ne_zero_of_mem_unit_sphere p₀), ?_⟩
    rw [mem_preimage, hνp _ _ (hr.trans_le ht₀.1)]
    exact hsub (mem_image_of_mem _ hp₀)
  obtain ⟨U, Φ, hxU, -, hP⟩ := D.surface.exists_isPatch hO
    (hcar' ▸ ⟨p₀, hp₀, t₀, ht₀, rfl⟩) hxO (n := fun y => ‖y‖ • Vl (ν y))
    (((contDiffOn_id.norm ℝ fun y (hy : y ∈ O) => hy.1)).smul
      (hVl.comp (hν.mono inter_subset_left) fun y hy => hy.2)) (by
      rintro y ⟨hy, hyO⟩
      rw [hcar'] at hy
      obtain ⟨p, hp, t, ht, rfl⟩ := hy
      have ht' : 0 < t := hr.trans_le ht.1
      obtain ⟨v, hv, hRv, hVv⟩ := hval _ (hsub (mem_image_of_mem _ hp))
      obtain ⟨w, hw, hwp⟩ := hfield p hp
      have e : (v.proj : E4) = p := by rw [← hRv, ← hwp, hfix w hw]
      rw [hno]
      refine ⟨v, hv, t, ht, ?_⟩
      simp only [hνp _ _ ht', norm_smul, Real.norm_of_nonneg ht'.le, norm_eq_of_mem_sphere,
        mul_one, hVv]
      rw [show v.proj = p from Subtype.ext e])
  rw [hcar', hbd, hfr, hno] at hP
  exact ⟨U, Φ, _, hxU, hP⟩

/-- A vector of a link is off the chart or of the planar level. -/
theorem carrier_iff_off {L : SphereLink}
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {p : S3} (hp : p ∉ q '' V) : p ∈ L.carrier ↔ p ∈ K.carrier := by
  constructor <;> rintro ⟨v, hv, rfl⟩
  exacts [⟨v, (hoff v hp).1.1 hv, rfl⟩, ⟨v, (hoff v hp).1.2 hv, rfl⟩]

/-- Over a radius at which the level is the function of a planar level the trace has the points of
that link. -/
theorem smul_mem_traceCarrier_iff (hr : 0 < r) {L : SphereLink} {f : ℂ → ℝ}
    (hL : L.IsPlanarLevel q V f)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {p : S3} {t : ℝ} (ht : t ∈ Icc r 1)
    (hH : ∀ w, ((w, 0) : Slice) ∈ V → q (w, 0) = p → (H (w, t) = 0 ↔ f w = 0)) :
    t • (p : E4) ∈ traceCarrier K q V r H ↔ p ∈ L.carrier := by
  constructor
  · rintro (⟨p', hp', hpV, t', ht', e⟩ | ⟨⟨w, t'⟩, ⟨hw, ht', h0⟩, e⟩)
    · obtain ⟨-, rfl⟩ := smul_coe_inj (hr.trans_le ht.1) (hr.trans_le ht'.1) e
      exact (carrier_iff_off hoff hpV).2 hp'
    · simp only [LevelSheet.lift_apply, coneChart_lift] at e
      obtain ⟨rfl, rfl⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) e
      exact (hL.mem_carrier _ hw).2 ⟨rfl, (hH w hw rfl).1 h0⟩
  · intro hp
    by_cases hpV : p ∈ q '' V
    · obtain ⟨⟨w, z⟩, hw, rfl⟩ := hpV
      obtain ⟨hz, h0⟩ := (hL.mem_carrier _ hw).1 hp
      obtain rfl : z = 0 := hz
      exact Or.inr ⟨(w, t), ⟨hw, ht, (hH w hw rfl).2 h0⟩, coneChart_lift w t⟩
    · exact Or.inl ⟨p, (carrier_iff_off hoff hpV).1 hp, hpV, t, ht, rfl⟩

/-- A point of the trace is over a point of the sphere at a radius between `r` and `1`. -/
theorem exists_smul_of_mem_traceCarrier {x : E4} (hx : x ∈ traceCarrier K q V r H) :
    ∃ (p : S3) (t : ℝ), t ∈ Icc r 1 ∧ x = t • (p : E4) := by
  rcases hx with ⟨p, -, -, t, ht, rfl⟩ | ⟨⟨w, t⟩, ⟨-, ht, -⟩, rfl⟩
  · exact ⟨p, t, ht, rfl⟩
  · exact ⟨q (w, 0), t, ht, coneChart_lift w t⟩

/-- **Where the level stands still the trace is a cone.** -/
theorem exists_stationaryPatch (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (hr : 0 < r) (hr1 : r < 1) {L : SphereLink} {f : ℂ → ℝ}
    (hL : L.IsPlanarLevel q V f) (hf : ContDiff ℝ ∞ f)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {W : Set E4} (hW : IsOpen W)
    (hWH : ∀ w t, ((w, 0) : Slice) ∈ V → t ∈ Icc r 1 → t • (q (w, 0) : E4) ∈ W →
      (H (w, t) = 0 ↔ f w = 0) ∧ (f w = 0 → H =ᶠ[𝓝 (w, t)] fun x => f x.1))
    {p₀ : S3} (hp₀ : p₀ ∈ L.carrier) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc r 1) (hxW : t₀ • (p₀ : E4) ∈ W) :
    ∃ U Φ n, t₀ • (p₀ : E4) ∈ U ∧ IsPatch (traceCarrier K q V r H) (traceBoundary K q V r H)
      (traceFrames K q V r H) (traceNormal K q V r H) U Φ n := by
  obtain ⟨U, Φ, n, hxU, hP⟩ := exists_conePatch L hr hr1 hp₀ ht₀
  have hC : ∀ y ∈ U ∩ W, y ∈ traceCarrier K q V r H ↔ y ∈ L.cone r := by
    intro y hy
    constructor
    · intro hyC
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hyC
      exact ⟨p, (smul_mem_traceCarrier_iff hr hL hoff ht
        fun w hw e => (hWH w t hw ht (e ▸ hy.2)).1).1 hyC, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact (smul_mem_traceCarrier_iff hr hL hoff ht
        fun w hw e => (hWH w t hw ht (e ▸ hy.2)).1).2 hp
  refine ⟨U ∩ W, Φ, n, ⟨hxU, hxW⟩, hP.congr (hP.isOpen.inter hW) inter_subset_left hC
    (fun y hy => and_congr_left fun _ => hC y hy) (fun p hp => ?_) (fun v hv => ?_)⟩
  · obtain ⟨p', hp', t, ht, hpy⟩ := (hC _ hp.2).1 hp.1
    by_cases hpV : p' ∈ q '' V
    · obtain ⟨⟨w, z⟩, hw, rfl⟩ := hpV
      obtain ⟨hz, h0⟩ := (hL.mem_carrier _ hw).1 hp'
      obtain rfl : z = 0 := hz
      exact traceFrames_iff hV hq hinj hr hL hf hw ht h0 ((hWH w t hw ht (hpy ▸ hp.2.2)).2 h0) hpy
    constructor
    · rintro (⟨⟨v, hv, t', ht', α, β, γ, δ, hdet, e⟩, -⟩ |
        ⟨_, ⟨s, u, u', hs, -, -, -, -, rfl⟩, e⟩)
      · refine ⟨v, ?_, t', ht', α, β, γ, δ, hdet, e⟩
        rw [e] at hpy
        obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) hpy
        exact (hoff v (by rw [e1]; exact hpV)).1.2 hv
      · rw [← e, Prod.map_apply, tangentMap_coneChart_liftVec hV hq hs.1
          (hr.trans_le hs.2.1.1)] at hpy
        obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le hs.2.1.1) (hr.trans_le ht.1) hpy
        exact absurd (e1 ▸ mem_image_of_mem q hs.1) hpV
    · rintro ⟨v, hv, t', ht', α, β, γ, δ, hdet, e⟩
      rw [e] at hpy
      obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) hpy
      refine Or.inl ⟨⟨v, (hoff v (by rw [e1]; exact hpV)).1.1 hv, t', ht', α, β, γ, δ, hdet, e⟩,
        p', (carrier_iff_off hoff hpV).1 hp', hpV, t', ht', ?_⟩
      rw [e]
      exact congrArg (fun x : S3 => t' • (x : E4)) e1
  · obtain ⟨p', hp', t, ht, hpy⟩ := (hC _ hv.2).1 hv.1
    by_cases hpV : p' ∈ q '' V
    · obtain ⟨⟨w, z⟩, hw, rfl⟩ := hpV
      obtain ⟨hz, h0⟩ := (hL.mem_carrier _ hw).1 hp'
      obtain rfl : z = 0 := hz
      have ht' : 0 < t := hr.trans_le ht.1
      constructor
      · rintro (⟨-, x, -, hx, t', ht'', e⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
        · exact absurd ((smul_coe_inj ht' (hr.trans_le ht''.1) (hpy.symm.trans e)).2 ▸
            mem_image_of_mem q hw) hx
        · rw [tangentMap_coneChart_fieldVec hV hq hs.1 (hr.trans_le hs.2.1.1)] at hpy ⊢
          obtain ⟨e2, e1⟩ := smul_coe_inj (hr.trans_le hs.2.1.1) ht' hpy
          obtain rfl : s.1 = w := (congrArg Prod.fst (hinj hs.1 hw e1) :)
          refine ⟨tangentMap 𝓘(ℝ, Slice) (𝓡 3) q (⟨(s.1, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ :
              TangentBundle 𝓘(ℝ, Slice) Slice),
            (hL.mem_framing _ ⟨_, hw, rfl⟩).2 ⟨s.1, hw, h0, rfl⟩, s.2, hs.2.1, ?_⟩
          rw [sphereVec_tangentMap hV hq hw]
          rfl
      · rintro ⟨u, hu, t', ht'', rfl⟩
        obtain ⟨e2, e1⟩ := smul_coe_inj (hr.trans_le ht''.1) ht' hpy
        subst e2
        obtain ⟨w', hw', -, rfl⟩ := (hL.mem_framing u ⟨(w, 0), hw, e1.symm⟩).1 hu
        obtain rfl : w' = w := (congrArg Prod.fst (hinj hw' hw e1) :)
        refine Or.inr ⟨fieldVec (w', t'), ⟨(w', t'),
          ⟨hw, ht, (hWH w' t' hw ht (hpy ▸ hv.2.2)).1.2 h0⟩, rfl⟩, ?_⟩
        rw [tangentMap_coneChart_fieldVec hV hq (s := (w', t')) hw ht',
          sphereVec_tangentMap hV hq hw]
        rfl
    · constructor
      · rintro (⟨⟨u, hu, t', ht', rfl⟩, -⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
        · obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) hpy
          exact ⟨u, (hoff u (by rw [e1]; exact hpV)).2.2 hu, t', ht', rfl⟩
        · rw [tangentMap_coneChart_fieldVec hV hq hs.1 (hr.trans_le hs.2.1.1)] at hpy
          obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le hs.2.1.1) (hr.trans_le ht.1) hpy
          exact absurd (e1 ▸ mem_image_of_mem q hs.1) hpV
      · rintro ⟨u, hu, t', ht', rfl⟩
        obtain ⟨-, e1⟩ := smul_coe_inj (hr.trans_le ht'.1) (hr.trans_le ht.1) hpy
        exact Or.inl ⟨⟨u, (hoff u (by rw [e1]; exact hpV)).2.1 hu, t', ht', rfl⟩,
          p', (carrier_iff_off hoff hpV).1 hp', hpV, t', ht', by rw [← e1]⟩

end Lasagna.Saddle

end
