/-
Changes of the heights of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Family

/-!
# Changing the heights of framed tangles

The heights of a family of framed tangles may be changed by any smooth function that keeps the
faces in order, even by one that is constant where the curves are vertical.

## Main definitions

* `FurtherTheorems.FramedCurves.raise`, `FurtherTheorems.FramedCurves.raiseFrame`

## Main statements

* `FurtherTheorems.FramedCurves.IsFamily.raise`
* `FurtherTheorems.FramedCurves.IsFamily.mirror`: families may be turned upside down.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

section Ray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set (E × ℝ)}

/-- The velocity of a curve that stays in `T` for a while is tangent. -/
theorem isTangent_of_hasDerivAt {γ : ℝ → E} {v : E} {t u : ℝ} (hγ : HasDerivAt γ v t)
    (ht : (γ t, u) ∈ T) (hr : ∀ᶠ s in 𝓝[>] t, (γ s, u) ∈ T) : IsTangent T (γ t, u) (v, 0) :=
  fun c F hF => by
  have h1 : HasDerivAt (fun s => F (γ s, u)) (fderiv ℝ F (γ t, u) (v, 0)) t :=
    (hF.1.differentiable (by simp) (γ t, u)).hasFDerivAt.comp_hasDerivAt t
      (hγ.prodMk (hasDerivAt_const t u))
  have h2 : Tendsto (fun s => (γ s, u)) (𝓝[>] t) (𝓝 (γ t, u)) :=
    (hγ.continuousAt.prodMk continuousAt_const).continuousWithinAt
  exact (uniqueDiffWithinAt_Ioi t).eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const t (Ioi t) (0 : Fin c → ℝ)).congr_of_eventuallyEq
      (hF.eventually_eq_zero h2 hr) (hF.apply_eq_zero ht))

/-- The direction of a ray in a curve is tangent. -/
theorem isTangent_of_ray {x e : E} {u : ℝ} (hx : (x, u) ∈ T)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), (x + s • e, u) ∈ T) : IsTangent T (x, u) (e, 0) := by
  have h := isTangent_of_hasDerivAt (γ := fun s : ℝ => x + s • e) (t := 0) (u := u) (v := e)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x) (by simpa using hx) hr
  simpa using h

end Ray

namespace FramedCurves

variable {k : ℕ} {a b : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The vertical unit vector. -/
def up (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single height 1

/-- Changing the heights. -/
def raise (ψ : ℝ × ℝ → ℝ) (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  y.1 + (ψ (y.1 height, y.2) - y.1 height) • up k

variable {ψ : ℝ × ℝ → ℝ}

@[simp]
theorem raise_height (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :
    raise ψ y height = ψ (y.1 height, y.2) := by
  simp [raise, up]

@[simp]
theorem raise_castSucc (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) (i : Fin (k + 1)) :
    raise ψ y i.castSucc = y.1 i.castSucc := by
  simp [raise, up, height, Fin.castSucc_ne_last]

theorem raise_eq_place {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} {r : ℝ} :
    raise ψ y = place r (raise ψ y height) ↔ y.1 = place r (y.1 height) := by
  constructor <;> intro h
  · refine ext_coords (by simp) ?_ fun j => ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z row) h
      simpa [row, place] using this
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z (depth j)) h
      simpa [depth, place] using this
  · refine ext_coords (by simp) ?_ fun j => ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z row) h
      simpa [row, place] using this
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z (depth j)) h
      simpa [depth, place] using this

theorem contDiff_raise (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (raise ψ : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → _) := by
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height :=
    (EuclideanSpace.proj (𝕜 := ℝ) height).contDiff.comp contDiff_fst
  exact contDiff_fst.add (((hψ.comp (h1.prodMk contDiff_snd)).sub h1).smul contDiff_const)

theorem fderiv_raise (hψ : ContDiff ℝ ∞ ψ) (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ)
    (w : EuclideanSpace ℝ (Fin (k + 2))) : fderiv ℝ (raise ψ) y (w, 0) =
      w + ((fderiv ℝ ψ (y.1 height, y.2) (1, 0) - 1) * w height) • up k := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height)
      ((EuclideanSpace.proj (𝕜 := ℝ) height).comp (ContinuousLinearMap.fst ℝ _ ℝ)) y :=
    (EuclideanSpace.proj height : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp y
      hasFDerivAt_fst
  have h2 := ((hψ.differentiable (by simp) (y.1 height, y.2)).hasFDerivAt.comp y
    (h1.prodMk hasFDerivAt_snd))
  have h3 := hasFDerivAt_fst.add ((h2.sub h1).smul_const (up k))
  have h4 : fderiv ℝ (raise ψ) y = _ := h3.fderiv
  rw [h4]
  have h5 : fderiv ℝ ψ (y.1 height, y.2) (w height, 0) =
      fderiv ℝ ψ (y.1 height, y.2) (1, 0) * w height := by
    rw [show ((w height, 0) : ℝ × ℝ) = w height • (1, 0) by simp, map_smul, smul_eq_mul, mul_comm]
  change w + (fderiv ℝ ψ (y.1 height, y.2) (w height, 0) - w height) • up k = _
  rw [h5, sub_mul, one_mul]

/-- The vectors of a frame after a change of the heights. -/
def raiseFrame (ψ : ℝ × ℝ → ℝ) (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ)
    (g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  g j + ((fderiv ℝ ψ (y.1 height, y.2) (1, 0) - 1) * g j height) • up k

theorem adjoint_fderiv_raise (hψ : ContDiff ℝ ∞ ψ) (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ)
    (g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (j : Fin (k + 1)) :
    ContinuousLinearMap.adjoint ((fderiv ℝ (raise ψ) y).comp (ContinuousLinearMap.inl ℝ _ ℝ))
      (g j) =
      raiseFrame ψ y g j := by
  refine ext_inner_left ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪fderiv ℝ (raise ψ) y (w, 0), g j⟫ = _
  rw [fderiv_raise hψ, raiseFrame, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [up, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul]
  simp
  ring

theorem _root_.FurtherTheorems.coordReflection_apply {k : ℕ} (i : Fin k)
    (x : EuclideanSpace ℝ (Fin k)) :
    coordReflection i x = x - (2 * x i) • EuclideanSpace.single i 1 := by
  rw [coordReflection, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [EuclideanSpace.inner_single_left]
  rw [two_smul, two_mul, add_smul]

theorem signFrame_depth (s : Bool) (j : Fin k) :
    signFrame s j.castSucc = EuclideanSpace.single (depth j) 1 := by
  have h : (row : Fin (k + 2)) ≠ depth j := fun h =>
    (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
  cases s
  · simp [signFrame, coordReflection_apply, h]
  · rfl

theorem signFrame_row (s : Bool) :
    signFrame s (Fin.last k) = (bif s then 1 else -1 : ℝ) • EuclideanSpace.single row 1 := by
  cases s
  · simp only [signFrame, coordReflection_apply, cond_false, PiLp.single_apply, if_true, neg_smul,
      one_smul]
    rw [mul_one, two_smul]
    abel
  · simp [signFrame]

theorem signFrame_height (s : Bool) (j : Fin (k + 1)) :
    (signFrame s j : EuclideanSpace ℝ (Fin (k + 2))) height = 0 := by
  induction j using Fin.lastCases with
  | last => simp [signFrame_row, height, row, (Fin.castSucc_lt_last (Fin.last k)).ne']
  | cast j => simp [signFrame_depth, height, depth, (Fin.castSucc_lt_last j.castSucc).ne']

/-- Standard curves after a change of the heights. -/
theorem IsStandard.raise {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s s' : Set ℝ}
    {w : List Bool} (h : IsStandard S g s w) {u : ℝ} (hs : ∀ t ∈ s', ψ (t, u) ∈ s) :
    IsStandard {x | FramedCurves.raise ψ (x, u) ∈ S}
      (fun x => raiseFrame ψ (x, u) (g (FramedCurves.raise ψ (x, u)))) s' w := by
  obtain ⟨l, hl, hp, hx⟩ := h
  refine ⟨l, hl, hp, fun x hxs => ?_⟩
  obtain ⟨h2, h3⟩ := hx (FramedCurves.raise ψ (x, u)) (by simpa using hs _ hxs)
  refine ⟨h2.trans (exists_congr fun p => and_congr_right fun _ => raise_eq_place (y := (x, u))),
    fun p hp e => ?_⟩
  have h4 := h3 p hp (raise_eq_place.2 e)
  funext j
  simp only [raiseFrame, h4, signFrame_height, mul_zero, zero_smul, add_zero]

/-- Framed curves after a change of the heights, which need not be injective where the curves are
vertical. -/
theorem isFramedAt_raise (hψ : ContDiff ℝ ∞ ψ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (h : IsFramedAt T f (raise ψ y, σ y.2))
    (hv : fderiv ℝ ψ (y.1 height, y.2) (1, 0) = 0 → IsTangent T (raise ψ y, σ y.2) (up k, 0)) :
    IsFramedAt {y | (raise ψ y, σ y.2) ∈ T} (fun y => raiseFrame ψ y (f (raise ψ y, σ y.2))) y := by
  have h2 := h.preimage (contDiff_raise hψ) hσ fun w => ?_
  · simpa only [adjoint_fderiv_raise hψ] using h2
  set c := fderiv ℝ ψ (y.1 height, y.2) (1, 0)
  by_cases hc0 : c = 0
  · refine ⟨w, (w height) • up k, ?_, ?_⟩
    · intro d F hF
      have h3 := hv hc0 d F hF
      rw [show ((w height • up k, 0) : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) = w height • (up k, 0) by
        simp,
        map_smul, h3, smul_zero]
    · rw [fderiv_raise hψ]
      change w = w + ((c - 1) * w height) • up k + w height • up k
      rw [hc0, add_assoc, ← add_smul]
      simp
  · refine ⟨w + ((c⁻¹ - 1) * w height) • up k, 0, fun d F _ => by
    rw [Prod.mk_zero_zero, map_zero], ?_⟩
    rw [fderiv_raise hψ]
    change w = w + ((c⁻¹ - 1) * w height) • up k +
      ((c - 1) * (w + ((c⁻¹ - 1) * w height) • up k) height) • up k + 0
    have h3 : (w + ((c⁻¹ - 1) * w height) • up k) height = c⁻¹ * w height := by
      simp [up]
      ring
    rw [h3, add_zero, add_assoc, ← add_smul]
    have h4 : (c⁻¹ - 1) * w height + (c - 1) * (c⁻¹ * w height) = 0 := by
      field_simp
      ring
    rw [h4, zero_smul, add_zero]

/-- **Changing the heights.** -/
theorem IsFamily.raise (h : IsFamily a b T f) (hψ : ContDiff ℝ ∞ ψ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ)
    (h0 : ∀ t ≤ 0, ∀ u, ψ (t, u) ≤ 0) (h1 : ∀ t ≥ 1, ∀ u, 1 ≤ ψ (t, u))
    (hv : ∀ y, (raise ψ y, σ y.2) ∈ T → fderiv ℝ ψ (y.1 height, y.2) (1, 0) = 0 →
      IsTangent T (raise ψ y, σ y.2) (up k, 0)) :
    IsFamily a b {y | (FramedCurves.raise ψ y, σ y.2) ∈ T}
      fun y => raiseFrame ψ y (f (FramedCurves.raise ψ y, σ y.2)) where
  isClosed := h.isClosed.preimage
    ((contDiff_raise hψ).continuous.prodMk (hσ.continuous.comp continuous_snd))
  mem_Ioo y hy i := by simpa using h.mem_Ioo _ hy i
  framed y hy := isFramedAt_raise hψ hσ (h.framed _ hy) (hv y hy)
  bottom u := (h.bottom (σ u)).raise fun t ht => h0 t ht u
  top u := (h.top (σ u)).raise fun t ht => h1 t ht u

section Mirror

theorem raise_one_sub (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :
    FramedCurves.raise (fun q => 1 - q.1) y = mapCoord height (1 - ·) y.1 := PiLp.ext fun i => by
  induction i using Fin.lastCases with
  | last => exact (raise_height y).trans (mapCoord_self (φ := (1 - ·)) y.1).symm
  | cast i => exact (raise_castSucc y i).trans (mapCoord_of_ne (Fin.castSucc_ne_last i) _).symm

theorem fderiv_one_sub (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => 1 - q.1) q (1, 0) = -1 := by
  have h1 : fderiv ℝ (fun q : ℝ × ℝ => 1 - q.1) q = _ := (hasFDerivAt_fst.const_sub 1).fderiv
  rw [h1]
  simp

theorem raiseFrame_one_sub (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ)
    (g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) :
    raiseFrame (fun q => 1 - q.1) y g = fun j => coordReflection height (g j) := funext fun j => by
  rw [coordReflection_apply, raiseFrame, fderiv_one_sub, up]
  module

/-- Turning framed curves upside down. -/
theorem isFramedAt_mirror {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    (h : IsFramedAt T f (mapCoord height (1 - ·) y.1, y.2)) :
    IsFramedAt {y | (mapCoord height (1 - ·) y.1, y.2) ∈ T}
      (fun y j => coordReflection height (f (mapCoord height (1 - ·) y.1, y.2) j)) y := by
  have h1 := isFramedAt_raise (T := T) (f := f) (y := y) (ψ := fun q => 1 - q.1) (σ := id)
    (contDiff_const.sub contDiff_fst) contDiff_id (by rwa [raise_one_sub]) fun h => by
      rw [fderiv_one_sub] at h
      norm_num at h
  simpa only [raise_one_sub, raiseFrame_one_sub, id_eq] using h1

theorem IsStandard.mirror {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s s' : Set ℝ} {w : List Bool} (h : IsStandard S g s w) (hs : ∀ t ∈ s', 1 - t ∈ s) :
    IsStandard {x | mapCoord height (1 - ·) x ∈ S}
      (fun x j => coordReflection height (g (mapCoord height (1 - ·) x) j)) s' w := by
  simpa only [raise_one_sub, raiseFrame_one_sub] using h.raise (ψ := fun q => 1 - q.1) (u := 0) hs

/-- Turning a family upside down. -/
theorem IsFamily.mirror (h : IsFamily a b T f) :
    IsFamily b a {y | (mapCoord height (1 - ·) y.1, y.2) ∈ T}
      fun y j => coordReflection height (f (mapCoord height (1 - ·) y.1, y.2) j) where
  isClosed := h.isClosed.preimage
    (((continuous_mapCoord (by fun_prop)).comp continuous_fst).prodMk continuous_snd)
  mem_Ioo y hy i := by simpa [mapCoord_of_ne (Fin.castSucc_ne_last i)] using h.mem_Ioo _ hy i
  framed y hy := isFramedAt_mirror (h.framed _ hy)
  bottom u := (h.top u).mirror fun t ht => by
    simp only [mem_Iic, mem_Ici] at ht ⊢
    linarith
  top u := (h.bottom u).mirror fun t ht => by
    simp only [mem_Iic, mem_Ici] at ht ⊢
    linarith

end Mirror

end FramedCurves

end FurtherTheorems
