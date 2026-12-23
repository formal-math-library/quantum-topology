/-
Small cubes in the middle of the windows of disks.
-/
import Canon.Lemmas.Kirby.DiskValue.Ringed
import Canon.Lemmas.Kirby.DiskValue.Separation

/-!
# Cores of windows

A tangle passes through a disk in a row of vertical strands, which is seen through a window.  A core
of the window is a thin cube round the part of the disk with these strands.  A motion of the cube
that carries the disk to a disk with a window, and keeps the upper side of it, carries a thin core
to a core.

## Main definitions

* `Kirby.DiskValue.IsCore`: cores of windows.

## Main results

* `Kirby.DiskValue.exists_core`: a core that a motion carries to a core.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB FurtherNotions.CubeReplace
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

section Figures

variable {C : Type u} [Category.{v} C] {T U E : Figure C} {Ω Φ Θ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- What a figure is in a cube inside a window, read in the window. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.inner (hΩ : Differentiable ℝ Ω)
    (hΦ : Differentiable ℝ Φ) (hΘ : Differentiable ℝ Θ)
    (h : MeetsIn T Ω U) (h' : MeetsIn T Φ E) (hsub : Φ '' Icc 0 1 ⊆ Ω '' Icc 0 1)
    (hinv : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x, Θ (Ω z) = z)
    (hU : (∀ z ∈ U.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ U.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    MeetsIn U (Θ ∘ Φ) E := by
  have hpt : ∀ {z e : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, z ∈ U.1 →
      (Φ e.1, fderiv ℝ Φ e.1 e.2.1, fderiv ℝ Φ e.1 e.2.2.1, e.2.2.2) =
        (Ω z.1, fderiv ℝ Ω z.1 z.2.1, fderiv ℝ Ω z.1 z.2.2.1, z.2.2.2) →
      ((Θ ∘ Φ) e.1, fderiv ℝ (Θ ∘ Φ) e.1 e.2.1, fderiv ℝ (Θ ∘ Φ) e.1 e.2.2.1, e.2.2.2) = z := by
    intro z e hz he
    simp only [Prod.mk.injEq] at he
    have h1 : fderiv ℝ (Θ ∘ Ω) z.1 = ContinuousLinearMap.id ℝ _ :=
      (EventuallyEq.fderiv_eq (f₁ := Θ ∘ Ω) (f := id) (hinv z.1 (hU.1 z hz))).trans fderiv_id
    have h2 : ∀ v, fderiv ℝ Θ (Ω z.1) (fderiv ℝ Ω z.1 v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp z.1 (hΘ _) (hΩ _), h1]
      rfl
    rw [fderiv_comp e.1 (hΘ _) (hΦ _)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, he, h2,
      (hinv z.1 (hU.1 z hz)).self_of_nhds]
  have hsq : ∀ {w e : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}, w ∈ U.2 →
      (Φ ∘ e.1, e.2) = (Ω ∘ w.1, w.2) → ((Θ ∘ Φ) ∘ e.1, e.2) = w := by
    intro w e hw he
    simp only [Prod.mk.injEq] at he
    refine Prod.ext (funext fun q => ?_) he.2
    show Θ (Φ (e.1 q)) = w.1 q
    rw [show Φ (e.1 q) = Ω (w.1 q) from congrFun he.1 q]
    exact (hinv _ (hU.2 w hw q)).self_of_nhds
  have hmeet : ∀ {x p}, x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 → p = Θ (Φ x) →
      Ω p ∈ Φ '' Icc 0 1 := by
    rintro x p hx hp rfl
    obtain ⟨y, hy, hxy⟩ := hsub ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [← hxy, (hinv y hy).self_of_nhds]
  constructor
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨hz, x, hx, hxz⟩
      have h1 : (Ω z.1, fderiv ℝ Ω z.1 z.2.1, fderiv ℝ Ω z.1 z.2.2.1, z.2.2.2) ∈ (E.map Φ).1 := by
        rw [← h'.1]
        refine ⟨(h.1.ge ⟨z, hz, rfl⟩).1, hmeet hx (hU.1 z hz) hxz.symm⟩
      obtain ⟨e, he, hez⟩ := h1
      exact ⟨e, he, hpt hz hez⟩
    · rintro ⟨e, he, rfl⟩
      have h1 := h'.1.ge ⟨e, he, rfl⟩
      obtain ⟨z, hz, hez⟩ := h.1.le ⟨h1.1, hsub h1.2⟩
      obtain ⟨x, hx, hxe⟩ := h1.2
      refine ⟨?_, x, hx, congrArg Θ hxe⟩
      exact Eq.mpr (congrArg (· ∈ U.1) (hpt hz hez.symm)) hz
  · refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨hw, _, ⟨q, rfl⟩, x, hx, hxw⟩
      have h1 : (Ω ∘ w.1, w.2) ∈ (E.map Φ).2 := by
        rw [← h'.2]
        exact ⟨(h.2.ge ⟨w, hw, rfl⟩).1, _, ⟨q, rfl⟩, hmeet hx (hU.2 w hw q) hxw.symm⟩
      obtain ⟨e, he, hew⟩ := h1
      exact ⟨e, he, hsq hw hew⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h1, _, ⟨q, rfl⟩, h2⟩ := h'.2.ge ⟨e, he, rfl⟩
      obtain ⟨w, hw, hew⟩ := h.2.le ⟨h1, _, ⟨q, rfl⟩, hsub h2⟩
      obtain ⟨x, hx, hxe⟩ := h2
      exact ⟨Eq.mpr (congrArg (· ∈ U.2) (hsq hw hew.symm)) hw, _, ⟨q, rfl⟩, x, hx, congrArg Θ hxe⟩

/-- What a figure is in a cube inside a window. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.comp (h : MeetsIn T Ω U) (h' : MeetsIn U Ψ E)
    (hΩ : Differentiable ℝ Ω) (hΨ : Differentiable ℝ Ψ) (hinj : InjOn Ω (Icc 0 1))
    (hsub : Ψ '' Icc 0 1 ⊆ Icc 0 1)
    (hU : (∀ z ∈ U.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ U.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : MeetsIn T (Ω ∘ Ψ) E := by
  have hsub' : (Ω ∘ Ψ) '' Icc 0 1 ⊆ Ω '' Icc 0 1 := by
    rw [image_comp]
    exact image_mono hsub
  rw [MeetsIn, ← Figure.map_map hΨ hΩ, image_comp]
  rw [image_comp] at hsub'
  constructor
  · show _ = _ '' (E.map Ψ).1
    rw [← h'.1]
    refine Set.ext fun z => ⟨fun ⟨hz, hz'⟩ => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := h.1.le ⟨hz, hsub' hz'⟩
      exact ⟨u, ⟨hu, (hinj.mem_image_iff hsub (hU.1 u hu)).1 hz'⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨(h.1.ge ⟨u, hu, rfl⟩).1, mem_image_of_mem _ hu'⟩
  · show _ = _ '' (E.map Ψ).2
    rw [← h'.2]
    refine Set.ext fun w => ⟨fun ⟨hw, p, hp, hp'⟩ => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := h.2.le ⟨hw, p, hp, hsub' hp'⟩
      obtain ⟨q, rfl⟩ := hp
      exact ⟨u, ⟨hu, _, ⟨q, rfl⟩, (hinj.mem_image_iff hsub (hU.2 u hu q)).1 hp'⟩, rfl⟩
    · rintro ⟨u, ⟨hu, _, ⟨q, rfl⟩, hu'⟩, rfl⟩
      exact ⟨(h.2.ge ⟨u, hu, rfl⟩).1, _, ⟨q, rfl⟩, mem_image_of_mem _ hu'⟩

/-- Where the heights of one map are affine functions of those of another one, so are their
derivatives. -/
theorem fderiv_height {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → ℝ × ℝ × ℝ} {q : F} {h r : ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (e : ∀ᶠ p in 𝓝 q, (f p).2.2 = h + r * (g p).2.2) (v : F) :
    (fderiv ℝ f q v).2.2 = r * (fderiv ℝ g q v).2.2 := by
  have h1 : HasFDerivAt (fun p => (f p).2.2) (height.comp (fderiv ℝ f q)) q :=
    height.hasFDerivAt.comp q hf.hasFDerivAt
  have h2 : HasFDerivAt (fun p => (f p).2.2) (r • height.comp (fderiv ℝ g q)) q :=
    (((height.hasFDerivAt.comp q hg.hasFDerivAt).const_smul r).const_add h).congr_of_eventuallyEq e
  exact congrArg (fun L : F →L[ℝ] ℝ => L v) (h1.unique h2)

end Figures

/-- The box with the half sides `a`, `b` and `c` in the middle of the cube. -/
def midBox (a b c : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 2 * a * (x.1 - 1 / 2), 1 / 2 + 2 * b * (x.2.1 - 1 / 2), 1 / 2 + 2 * c * (x.2.2 - 1 / 2))

theorem contDiff_midBox (a b c : ℝ) : ContDiff ℝ ∞ (midBox a b c) := by
  unfold midBox
  fun_prop

theorem hasFDerivAt_midBox (a b c : ℝ) (x : ℝ × ℝ × ℝ) : ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
    HasFDerivAt (midBox a b c) L x ∧ ∀ v, L v = (2 * a * v.1, 2 * b * v.2.1, 2 * c * v.2.2) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2) height x := height.hasFDerivAt
  exact ⟨_, (((hasFDerivAt_fst.sub_const _).const_mul (2 * a)).const_add _).prodMk
    ((((h1.sub_const _).const_mul (2 * b)).const_add _).prodMk
      (((h2.sub_const _).const_mul (2 * c)).const_add _)), fun v => rfl⟩

theorem fderiv_midBox (a b c : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (midBox a b c) x v = (2 * a * v.1, 2 * b * v.2.1, 2 * c * v.2.2) := by
  obtain ⟨L, hL, hv⟩ := hasFDerivAt_midBox a b c x
  rw [hL.fderiv, hv]

section Box

variable {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hb : b ∈ Ioo (0 : ℝ) (1 / 2))
  (hc : c ∈ Ioo (0 : ℝ) (1 / 2))

include ha hb hc

theorem midBox_mem {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    midBox a b c x ∈ openCube := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hx
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hc, hc'⟩ := hc
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [midBox] <;> nlinarith

theorem injective_midBox : Function.Injective (midBox a b c) := fun x y h => by
  simp only [midBox, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj, mul_eq_zero,
    OfNat.ofNat_ne_zero, ha.1.ne', hb.1.ne', hc.1.ne', or_false] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem det3_midBox_pos (x : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (midBox a b c) x (1, 0, 0))
    (fderiv ℝ (midBox a b c) x (0, 1, 0)) (fderiv ℝ (midBox a b c) x (0, 0, 1)) := by
  simp only [fderiv_midBox, det3]
  have := mul_pos (mul_pos ha.1 hb.1) hc.1
  nlinarith

end Box

variable {V : Type u} [Category.{v} V] {X : Boundary V}

/-- In a box in the middle of the cube, a row of vertical strands is a row of vertical strands. -/
theorem exists_row_midBox (hX : X.IsCentred) {b : ℝ} (hb : 0 < b)
    (hXb : ∀ p ∈ X.pts, |p.1.2 - 1 / 2| < b) : ∃ Y : Boundary V, Y.IsCentred ∧
      Y.pts = (fun p => ((1 / 2, 1 / 2 + (p.1.2 - 1 / 2) / (2 * b)), (1, 0), p.2.2)) '' X.pts ∧
      ∀ a > 0, ∀ c ∈ Ioo (0 : ℝ) (1 / 2), MeetsIn X.cylinder (midBox a b c) Y.cylinder ∧
        ∀ p ∈ X.pts, (p.1.1, p.1.2, 1 / 2) ∈ midBox a b c '' openCube := by
  have hs : ∀ p ∈ X.pts, 1 / 2 + (p.1.2 - 1 / 2) / (2 * b) ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hXb p hp)
    have h3 : (p.1.2 - 1 / 2) / (2 * b) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h4 : -(1 / 2) < (p.1.2 - 1 / 2) / (2 * b) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    constructor <;> linarith
  let Y : Boundary V :=
    { pts := (fun p => ((1 / 2, 1 / 2 + (p.1.2 - 1 / 2) / (2 * b)), (1, 0), p.2.2)) '' X.pts
      finite := X.finite.image _
      mem_openSquare := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨by norm_num, hs p hp⟩
      framing_ne_zero := by
        rintro _ ⟨p, hp, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
        have h1 : p.1.2 = q.1.2 := by
          have := (Prod.mk.inj h).2
          field_simp at this
          linarith
        rw [X.position_injective p hp q hq (Prod.ext ((hX p hp).1.trans (hX q hq).1.symm) h1)] }
  refine ⟨Y, ?_, rfl, fun a ha c hc => ⟨⟨?_, ?_⟩, fun p hp => ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨rfl, rfl⟩
  · refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩, q, hq, hqp⟩
      simp only [midBox, Prod.mk.injEq] at hqp
      obtain ⟨h1, h2⟩ := hX p hp
      refine ⟨_, ⟨_, ⟨p, hp, rfl⟩, q.2.2, ⟨hq.1.2.2, hq.2.2.2⟩, x / (2 * c), by
        have := hc.1; positivity, y / (2 * a), by positivity, w / (2 * c), rfl⟩, ?_⟩
      have hc0 := hc.1.ne'
      simp only [fderiv_midBox, midBox, Prod.mk.injEq, h1, h2, and_true]
      refine ⟨⟨by ring, ?_, hqp.2.2⟩, ⟨by ring, by ring, ?_⟩, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hX p hp
      have hc0 := hc.1
      refine ⟨⟨p, hp, 1 / 2 + 2 * c * (t - 1 / 2), ⟨by nlinarith [ht.1, hc.2], by
        nlinarith [ht.2, hc.2]⟩, 2 * c * x, by positivity, 2 * a * y, by positivity, 2 * c * w, ?_⟩,
        _, ⟨⟨by norm_num, (hs p hp).1.le, ht.1⟩, by norm_num, (hs p hp).2.le, ht.2⟩, rfl⟩
      simp only [fderiv_midBox, midBox, Prod.mk.injEq, h1, h2, and_true]
      refine ⟨⟨by ring, ?_⟩, ⟨by ring, by ring, by ring⟩, by ring, by ring⟩
      field_simp
      ring
  · refine Eq.trans ?_ (image_empty _).symm
    exact eq_empty_of_forall_notMem fun w hw => hw.1
  · refine ⟨(1 / 2, 1 / 2 + (p.1.2 - 1 / 2) / (2 * b), 1 / 2),
    ⟨⟨by norm_num, hs p hp⟩, by norm_num⟩,
      ?_⟩
    simp only [midBox, Prod.mk.injEq, (hX p hp).1]
    refine ⟨by ring, ?_, by ring⟩
    field_simp
    ring

/-- **A core** of the window `Ω` of a row `X` is an embedded cube inside the window which keeps the
middle level and its upper side and contains the points of the row at this level.  In it the figure
`T` is the row of vertical strands over `Y`. -/
structure IsCore {V : Type u} [Category.{v} V] (T : Figure V) (Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (X : Boundary V) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Y : Boundary V) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  injOn : InjOn Φ (Icc 0 1)
  mem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ Ω '' openCube
  det_pos : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))
  level : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = (Ω middle).2.2 ↔ x.2.2 = 1 / 2
  up : 0 < (fderiv ℝ Φ middle (0, 0, 1)).2.2
  isCentred : Y.IsCentred
  meetsIn : MeetsIn T Φ Y.cylinder
  row : ∀ a ∈ X.pts, Ω (a.1.1, a.1.2, 1 / 2) ∈ Φ '' openCube

/-- The composite with a box of a map that preserves the orientation does so. -/
theorem det3_comp_pos {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (h : 0 < det3 (fderiv ℝ f x (1, 0, 0))
      (fderiv ℝ f x (0, 1, 0)) (fderiv ℝ f x (0, 0, 1)))
    (h' : 0 < det3 (fderiv ℝ g (f x) (1, 0, 0)) (fderiv ℝ g (f x) (0, 1, 0))
      (fderiv ℝ g (f x) (0, 0, 1))) : 0 < det3 (fderiv ℝ (g ∘ f) x (1, 0, 0))
      (fderiv ℝ (g ∘ f) x (0, 1, 0)) (fderiv ℝ (g ∘ f) x (0, 0, 1)) := by
  simp only [fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos h' h

/-- A round disk in the middle level lies in the open cube. -/
theorem mem_openCube_of_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) {x : ℝ × ℝ × ℝ}
    (hx : (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r ^ 2) (hx2 : x.2.2 = 1 / 2) :
    x ∈ openCube := by
  obtain ⟨h1, h2⟩ := hr
  have h3 : |x.1 - 1 / 2| < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [sq_abs]
    nlinarith [sq_nonneg (x.2.1 - 1 / 2)]
  have h4 : |x.2.1 - 1 / 2| < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [sq_abs]
    nlinarith [sq_nonneg (x.1 - 1 / 2)]
  rw [abs_lt] at h3 h4
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The disk of a window is at one level. -/
theorem IsWindow.height_eq {T : Figure V} {Δ : Set (ℝ × ℝ × ℝ)} {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΩ : IsWindow T Δ Ω X) {p : ℝ × ℝ × ℝ} (hp : p ∈ Δ) : p.2.2 = (Ω middle).2.2 := by
  obtain ⟨l, r, -, hl⟩ := hΩ.level
  obtain ⟨s, -, rfl, -⟩ := hΩ.disk
  obtain ⟨x, hx, rfl⟩ := hp
  rw [hl, hl, hx.2, middle]

/-- A map that carries the disk of a window to such a disk carries horizontal vectors at the disk to
horizontal ones. -/
theorem IsWindow.height_fderiv {T T' : Figure V} {Δ : Set (ℝ × ℝ × ℝ)} {X' : Boundary V}
    {Ω Ω' g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΩ : IsWindow T Δ Ω X) (hΩ' : IsWindow T' (g '' Δ) Ω' X')
    (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ × ℝ} (hp : p ∈ Δ) (v : ℝ × ℝ × ℝ) :
    (fderiv ℝ g p v).2.2 = v.2.2 * (fderiv ℝ g p (0, 0, 1)).2.2 := by
  have hconst : ∀ q ∈ Δ, (g q).2.2 = (Ω' middle).2.2 := fun q hq =>
    hΩ'.height_eq (mem_image_of_mem g hq)
  obtain ⟨l, r₀, hr₀, hl⟩ := hΩ.level
  obtain ⟨r, hr, hΔ, -⟩ := hΩ.disk
  have hgd := hg.differentiable (by simp)
  have hΩd := hΩ.contDiff.differentiable (by simp)
  rw [hΔ] at hp
  obtain ⟨x, ⟨hx, hx2⟩, rfl⟩ := hp
  -- the round disk is convex and so has unique derivatives
  let K : Set (ℝ × ℝ) := {y | (y.1 - 1 / 2) ^ 2 + (y.2 - 1 / 2) ^ 2 ≤ r ^ 2}
  have hK : UniqueDiffOn ℝ K := by
    refine uniqueDiffOn_convex (fun y hy z hz a b ha hb hab => ?_) ⟨(1 / 2, 1 / 2),
      mem_interior.2 ⟨{y | (y.1 - 1 / 2) ^ 2 + (y.2 - 1 / 2) ^ 2 < r ^ 2}, fun y hy => hy.le,
        isOpen_lt (by fun_prop) continuous_const, by simpa using pow_pos hr.1 2⟩⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [K, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hy hz ⊢
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y.1 - z.1)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y.2 - z.2))]
  have hflat (w : ℝ × ℝ) : (fderiv ℝ (g ∘ Ω) x (w.1, w.2, 0)).2.2 = 0 := by
    obtain ⟨x1, x2, x3⟩ := x
    obtain rfl : x3 = 1 / 2 := hx2
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => (y.1, y.2, (1 / 2 : ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
        (x1, x2) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have h2 := (height.hasFDerivAt.comp (x1, x2) (HasFDerivAt.comp
      (f := fun y : ℝ × ℝ => (y.1, y.2, (1 / 2 : ℝ))) (x1, x2)
        ((hgd.comp hΩd) (x1, x2, 1 / 2)).hasFDerivAt h1)).hasFDerivWithinAt (s := K)
    have h3 (y : ℝ × ℝ) (hy : y ∈ K) : (g (Ω (y.1, y.2, 1 / 2))).2.2 = (Ω' middle).2.2 :=
      hconst _ (hΔ ▸ ⟨(y.1, y.2, 1 / 2), ⟨hy, rfl⟩, rfl⟩)
    exact DFunLike.congr_fun ((hK (x1, x2) hx).eq h2
      ((hasFDerivWithinAt_const _ _ _).congr h3 (h3 _ hx))) w
  have key (v : ℝ × ℝ × ℝ) : r₀ * (fderiv ℝ g (Ω x) v).2.2 =
      v.2.2 * (fderiv ℝ (g ∘ Ω) x (0, 0, 1)).2.2 := by
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ Ω x).toLinearMap)).1 (injective_of_det3_pos _
        (hΩ.det_pos x (openCube_subset_Icc (mem_openCube_of_disk hr hx hx2)))) v
    have h1 : (fderiv ℝ Ω x u).2.2 = r₀ * u.2.2 := by
      rw [fderiv_height (f := Ω) (g := id) (hΩd x) differentiableAt_id
        (Eventually.of_forall fun p => hl p) u, fderiv_id]
      rfl
    have h2 : u = (u.1, u.2.1, 0) + u.2.2 • (0, 0, 1) := by ext <;> simp
    have h3 : (fderiv ℝ (g ∘ Ω) x u).2.2 = u.2.2 * (fderiv ℝ (g ∘ Ω) x (0, 0, 1)).2.2 := by
      rw [h2, map_add, map_smul, Prod.snd_add, Prod.snd_add, hflat (u.1, u.2.1)]
      simp
    rw [fderiv_comp x (hgd _) (hΩd x)] at h3 ⊢
    show r₀ * (fderiv ℝ g (Ω x) (fderiv ℝ Ω x u)).2.2 = (fderiv ℝ Ω x u).2.2 * _
    rw [h1, mul_assoc, ← h3]
    rfl
  have h1 := key (0, 0, 1)
  rw [one_mul] at h1
  refine mul_left_cancel₀ hr₀.ne' ?_
  rw [key v, ← h1]
  ring

/-- **Cores exist**, and a motion that keeps the upper side of the disk carries them to cores. -/
theorem exists_core {T : Figure V} {Δ : Set (ℝ × ℝ × ℝ)} {X' : Boundary V}
    {Ω Ω' g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΩ : IsWindow T Δ Ω X)
    (hΩ' : IsWindow (T.map g) (g '' Δ) Ω' X') (hg : ContDiff ℝ ∞ g) (hgi : Function.Injective g)
    (hgd : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0)) (fderiv ℝ g p (0, 0, 1)))
    (hup : ∀ p ∈ Δ, 0 < (fderiv ℝ g p (0, 0, 1)).2.2) :
    ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Y : Boundary V), IsCore T Ω X Φ Y ∧
      IsCore (T.map g) Ω' X' (g ∘ Φ) Y ∧ ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        0 < (fderiv ℝ Φ x (0, 0, 1)).2.2 ∧ 0 < (fderiv ℝ (g ∘ Φ) x (0, 0, 1)).2.2 := by
  obtain ⟨l, r₀, hr₀, hlr⟩ := hΩ.level
  obtain ⟨l', r₀', -, hlr'⟩ := hΩ'.level
  obtain ⟨r, hr, hΔ, hXr⟩ := hΩ.disk
  obtain ⟨r', hr', hΔ', hXr'⟩ := hΩ'.disk
  have hgd' := hg.differentiable (by simp)
  have hΩd := hΩ.contDiff.differentiable (by simp)
  have hF : ContDiff ℝ ∞ (g ∘ Ω) := hg.comp hΩ.contDiff
  have hFd : Differentiable ℝ (g ∘ Ω) := hgd'.comp hΩd
  obtain ⟨Θ', hΘ', hleft', hright'⟩ := exists_inverse hΩ'.contDiff hΩ'.injOn hΩ'.mem_openCube
    hΩ'.det_pos
  -- the sides of the box
  obtain ⟨b, hXb, hb0, hbr⟩ : ∃ b, (∀ p ∈ X.pts, |p.1.2 - 1 / 2| < b) ∧ 0 < b ∧ b < r := by
    have h : ∀ p ∈ X.pts, ∀ᶠ b in 𝓝[<] r, |p.1.2 - 1 / 2| < b := fun p hp =>
      (eventually_gt_nhds (hXr p hp)).filter_mono nhdsWithin_le_nhds
    exact ((eventually_all_finite X.finite).2 h |>.and (Ioo_mem_nhdsLT hr.1)).exists
  obtain ⟨a, ha, hab⟩ : ∃ a > 0, a ^ 2 + b ^ 2 < r ^ 2 :=
    ⟨(r - b) / 2, by linarith, by nlinarith⟩
  obtain ⟨Y, hY, -, hbox⟩ := exists_row_midBox hΩ.isCentred hb0 hXb
  -- the good points of the window
  set P : ℝ × ℝ × ℝ → Prop := fun z => (g ∘ Ω) z ∈ Ω' '' openCube ∧
    0 < (fderiv ℝ (g ∘ Ω) z (0, 0, 1)).2.2 ∧
      (z.1 - 1 / 2) ^ 2 + (z.2.1 - 1 / 2) ^ 2 < r ^ 2 with hPd
  have hP : ∀ x : ℝ × ℝ × ℝ, (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 < r ^ 2 → x.2.2 = 1 / 2 →
      ∀ᶠ z in 𝓝 x, P z := fun x hx hx2 => by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · have h : g (Ω x) ∈ g '' Δ := ⟨_, hΔ ▸ ⟨x, ⟨hx.le, hx2⟩, rfl⟩, rfl⟩
      rw [hΔ'] at h
      obtain ⟨y, hy, hyx⟩ := h
      have hym := mem_openCube_of_disk hr' hy.1 hy.2
      have h1 := hright' y (openCube_subset_Icc hym)
      have h2 : ∀ᶠ q in 𝓝 (Ω' y), Θ' q ∈ openCube := by
        refine hΘ'.continuous.continuousAt.eventually (isOpen_openCube'.mem_nhds ?_)
        rwa [(hleft' y (openCube_subset_Icc hym)).self_of_nhds]
      rw [hyx] at h1 h2
      filter_upwards [hF.continuous.continuousAt.eventually (h1.and h2)] with z hz
      exact ⟨_, hz.2, hz.1⟩
    · have h1 : Continuous fun z => (fderiv ℝ (g ∘ Ω) z (0, 0, 1)).2.2 :=
        height.continuous.comp ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
      refine (isOpen_lt continuous_const h1).mem_nhds ?_
      have h2 : Ω x ∈ Δ := hΔ ▸ ⟨x, ⟨hx.le, hx2⟩, rfl⟩
      show 0 < (fderiv ℝ (g ∘ Ω) x (0, 0, 1)).2.2
      rw [fderiv_comp x (hgd' _) (hΩd x), ContinuousLinearMap.comp_apply,
        hΩ.height_fderiv hΩ' hg h2, fderiv_height (f := Ω) (g := id) (hΩd x) differentiableAt_id
          (Eventually.of_forall fun p => hlr p), fderiv_id]
      exact mul_pos (mul_pos hr₀ one_pos) (hup _ h2)
    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx
  -- a thin box
  obtain ⟨c, hc, hthin⟩ : ∃ c ∈ Ioo (0 : ℝ) (1 / 2), ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1),
      ∀ t ∈ Icc (0 : ℝ) 1, P (midBox a b c (x.1, x.2.1, 1 / 2 + t * (x.2.2 - 1 / 2))) := by
    have hB : Continuous fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        midBox a b q.1.1 (q.1.2.1, q.1.2.2.1, 1 / 2 + q.2 * (q.1.2.2.2 - 1 / 2)) := by
      unfold midBox
      fun_prop
    have h1 : ∀ p ∈ ({(0 : ℝ)} : Set ℝ) ×ˢ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ q in 𝓝 p,
        ∀ t ∈ Icc (0 : ℝ) 1,
          P (midBox a b q.1 (q.2.1, q.2.2.1, 1 / 2 + t * (q.2.2.2 - 1 / 2))) := by
      rintro ⟨_, x⟩ ⟨rfl, hx⟩
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        hB.continuousAt.eventually (hP _ ?_ (by simp [midBox]))
      obtain ⟨⟨h1, h2, -⟩, h3, h4, -⟩ := hx
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
      simp only [midBox]
      have h5 : (2 * (x.1 - 1 / 2)) ^ 2 ≤ 1 := by nlinarith
      have h6 : (2 * (x.2.1 - 1 / 2)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 := eventually_nhdsSet_iff_forall.2 h1
    rw [isCompact_singleton.nhdsSet_prod_eq isCompact_Icc, nhdsSet_singleton] at h2
    obtain ⟨c, hc, hc'⟩ := ((h2.curry.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨c, hc', hc⟩
  obtain ⟨hc0, hc1⟩ := hc
  have ha1 : a < 1 / 2 := by nlinarith [hr.1, hr.2]
  have hb1 : b < 1 / 2 := by linarith [hr.2]
  have hβs := contDiff_midBox a b c
  have hβd := hβs.differentiable (by simp)
  have hβm : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, midBox a b c x ∈ openCube := fun x =>
    midBox_mem ⟨ha, ha1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have hβi : Function.Injective (midBox a b c) :=
    injective_midBox ⟨ha, ha1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have hβdet := det3_midBox_pos ⟨ha, ha1⟩ ⟨hb0, hb1⟩ ⟨hc0, hc1⟩
  have hΦs : ContDiff ℝ ∞ (Ω ∘ midBox a b c) := hΩ.contDiff.comp hβs
  have hΦd := hΦs.differentiable (by simp)
  have hsub : midBox a b c '' Icc 0 1 ⊆ Icc 0 1 :=
    image_subset_iff.2 fun x hx => openCube_subset_Icc (hβm x hx)
  have hΦi : InjOn (Ω ∘ midBox a b c) (Icc 0 1) :=
    hΩ.injOn.comp hβi.injOn (mapsTo_iff_image_subset.2 hsub)
  have hΦdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (Ω ∘ midBox a b c) x (1, 0, 0))
      (fderiv ℝ (Ω ∘ midBox a b c) x (0, 1, 0)) (fderiv ℝ (Ω ∘ midBox a b c) x (0, 0, 1)) :=
    fun x hx => det3_comp_pos (hβd x) (hΩd _) (hβdet x)
      (hΩ.det_pos _ (openCube_subset_Icc (hβm x hx)))
  have hcyl : (∀ z ∈ X.cylinder.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ X.cylinder.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    refine ⟨?_, fun w hw => hw.elim⟩
    rintro _ ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := X.mem_openSquare p hp
    exact ⟨⟨h1.1.le, h2.1.le, ht.1⟩, h1.2.le, h2.2.le, ht.2⟩
  have hin := hΩ.meetsIn.comp (hbox a ha c ⟨hc0, hc1⟩).1 hΩd hβd hΩ.injOn hsub hcyl
  have hrow : ∀ p ∈ X.pts, Ω (p.1.1, p.1.2, 1 / 2) ∈ (Ω ∘ midBox a b c) '' openCube :=
    fun p hp => by
    rw [image_comp]
    exact mem_image_of_mem Ω ((hbox a ha c ⟨hc0, hc1⟩).2 p hp)
  have hupΦ : ∀ x, 0 < (fderiv ℝ (Ω ∘ midBox a b c) x (0, 0, 1)).2.2 := fun x => by
    rw [fderiv_height (f := Ω ∘ midBox a b c) (g := midBox a b c) (hΦd x) (hβd x)
      (Eventually.of_forall fun p => hlr _), fderiv_midBox]
    positivity
  have hthin1 : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, P (midBox a b c x) := fun x hx => by
    have h := (eventually_nhdsSet_iff_forall.1 hthin x hx).self_of_nhds 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul, add_sub_cancel] at h
  have hupg : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < (fderiv ℝ (g ∘ Ω ∘ midBox a b c) x (0, 0, 1)).2.2 := fun x hx => by
    have h := (hthin1 x hx).2.1
    rw [← Function.comp_assoc, fderiv_comp x (hFd _) (hβd x), ContinuousLinearMap.comp_apply,
      fderiv_midBox]
    have e : ((2 * a * ((0 : ℝ), (0 : ℝ), (1 : ℝ)).1, 2 * b * ((0 : ℝ), (0 : ℝ), (1 : ℝ)).2.1,
        2 * c * ((0 : ℝ), (0 : ℝ), (1 : ℝ)).2.2) : ℝ × ℝ × ℝ) = (2 * c) • (0, 0, 1) := by simp
    rw [e, map_smul]
    exact mul_pos (by positivity) h
  refine ⟨Ω ∘ midBox a b c, Y, ⟨hΦs, hΦi, fun x hx => mem_image_of_mem _ (hβm x hx), hΦdet,
    Eventually.of_forall fun x => ?_, hupΦ _, hY, hin, hrow⟩,
      ⟨hg.comp hΦs, ?_, ?_, ?_, ?_, ?_, hY, ?_,
    ?_⟩, fun x hx => ⟨hupΦ x, hupg x hx⟩⟩
  · rw [Function.comp_apply, hlr, hlr]
    simp only [midBox, middle, add_right_inj, mul_eq_mul_left_iff, hr₀.ne', or_false, add_eq_left,
      mul_eq_zero, OfNat.ofNat_ne_zero, hc0.ne', false_or, sub_eq_zero]
  · exact (hgi.injOn (s := univ)).comp hΦi (mapsTo_univ _ _)
  · exact fun x hx => (hthin1 x hx).1
  · exact fun x hx => det3_comp_pos (hΦd x) (hgd' _) (hΦdet x hx) (hgd _)
  · filter_upwards [hthin] with x hx
    set ψ : ℝ → ℝ × ℝ × ℝ := fun t => midBox a b c (x.1, x.2.1, 1 / 2 + t * (x.2.2 - 1 / 2)) with hψ
    have hψd : ∀ t, HasDerivAt ψ ((2 * c * (x.2.2 - 1 / 2)) • (0, 0, 1)) t := fun t => by
      have h1 := (((((hasDerivAt_id t).mul_const (x.2.2 - 1 / 2)).const_add (1 / 2)).sub_const
        (1 / 2)).const_mul (2 * c)).const_add (1 / 2)
      have h2 := (hasDerivAt_const t (1 / 2 + 2 * a * (x.1 - 1 / 2))).prodMk
        ((hasDerivAt_const t (1 / 2 + 2 * b * (x.2.1 - 1 / 2))).prodMk h1)
      exact HasDerivAt.congr_deriv h2 (by simp)
    have hd : ∀ t, HasDerivAt (fun t => ((g ∘ Ω) (ψ t)).2.2)
        (2 * c * (x.2.2 - 1 / 2) * (fderiv ℝ (g ∘ Ω) (ψ t) (0, 0, 1)).2.2) t := fun t => by
      have h1 := height.hasFDerivAt.comp_hasDerivAt t
        ((hFd (ψ t)).hasFDerivAt.comp_hasDerivAt t (hψd t))
      rw [map_smul, map_smul] at h1
      exact h1
    have h0 : ((g ∘ Ω) (ψ 0)).2.2 = (Ω' middle).2.2 := by
      have h1 := (hx 0 ⟨le_rfl, zero_le_one⟩).2.2
      have h2 : (ψ 0).2.2 = 1 / 2 := by simp [hψ, midBox]
      have h3 : g (Ω (ψ 0)) ∈ g '' Δ := ⟨_, hΔ ▸ ⟨ψ 0, ⟨h1.le, h2⟩, rfl⟩, rfl⟩
      rw [hΔ'] at h3
      obtain ⟨y, hy, hyz⟩ := h3
      rw [Function.comp_apply, ← hyz, hlr', hlr', hy.2, middle]
    have h1 : ((g ∘ Ω ∘ midBox a b c) x).2.2 = ((g ∘ Ω) (ψ 1)).2.2 := by
      simp only [hψ, one_mul, add_sub_cancel]
      rfl
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
    rw [sub_zero, div_one] at hslope
    rw [h1, ← h0, ← sub_eq_zero, ← hslope]
    have h2 : 0 < (fderiv ℝ (g ∘ Ω) (ψ t) (0, 0, 1)).2.2 := (hx t (Ioo_subset_Icc_self ht)).2.1
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, hc0.ne', false_or, sub_eq_zero, h2.ne', or_false]
  · exact hupg _ middle_mem
  · exact hin.map hΦd hgd' hgi
  · intro p' hp'
    have h1 := hXr' p' hp'
    obtain ⟨h2, h3⟩ := hΩ'.isCentred p' hp'
    have h4 : Ω' (p'.1.1, p'.1.2, 1 / 2) ∈ g '' Δ := by
      rw [hΔ']
      refine ⟨_, ⟨?_, rfl⟩, rfl⟩
      simp only [h2, sub_self]
      rw [← sq_abs (p'.1.2 - 1 / 2)]
      nlinarith [abs_nonneg (p'.1.2 - 1 / 2)]
    obtain ⟨z, hz, hzp⟩ : ∃ z ∈ T.1, g z.1 = Ω' (p'.1.1, p'.1.2, 1 / 2) := by
      have h5 := (hΩ'.meetsIn.1.ge
        ⟨_, ⟨p', hp', 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩,
        rfl⟩).1
      obtain ⟨z, hz, hzp⟩ := h5
      exact ⟨z, hz, congrArg Prod.fst hzp⟩
    rw [← hzp, image_comp]
    refine mem_image_of_mem g ?_
    rw [← hzp, hgi.mem_set_image, hΔ] at h4
    obtain ⟨y, hy, hyz⟩ := h4
    obtain ⟨_, ⟨p, hp, t, ht, _, _, _, _, _, rfl⟩, hpz⟩ := hΩ.meetsIn.1.le ⟨hz, y,
      openCube_subset_Icc (mem_openCube_of_disk hr hy.1 hy.2), hyz⟩
    have h5 : Ω (p.1.1, p.1.2, t) = z.1 := congrArg Prod.fst hpz
    have h6 := X.mem_openSquare p hp
    have h7 := hΩ.injOn ⟨⟨h6.1.1.le, h6.2.1.le, ht.1⟩, h6.1.2.le, h6.2.2.le, ht.2⟩
      (openCube_subset_Icc (mem_openCube_of_disk hr hy.1 hy.2)) (h5.trans hyz.symm)
    obtain rfl : t = 1 / 2 := (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h7).trans hy.2
    rw [← h5]
    exact hrow p hp

end Kirby.DiskValue

end
