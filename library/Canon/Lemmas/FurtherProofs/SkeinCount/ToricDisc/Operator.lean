/-
The normal equation of the disc on the toric brane, and its orientation.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Model
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Solver
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Surface

/-!
# The normal equation of the disc on the toric brane

The normal fields of the disc are pairs of functions `w₁`, `w₂` with `w₂ = conj (z w₁)` on the
circle.  For `t ≥ 0` the equation `∂̄ w₁ - t w₂ = f₁`, `∂̄ w₂ = f₂` has exactly one solution, unless
`t = 1`.  With one unknown and one equation more it has exactly one solution for all `t ≥ 0`, and
this gives the sign by which the orientation is carried from `t = c` to `t = 0`.

## Main definitions and results

* `SkeinCount.ToricDisc.sections`, `SkeinCount.ToricDisc.forms`: the normal fields and the
  right-hand sides.
* `SkeinCount.ToricDisc.IsNormalEquation`: the operators of the equation.
* `SkeinCount.ToricDisc.transportSign_disc`: the sign is that of `1 - c`.
-/

open Metric Set Filter SkeinsOnBranes Canon.Models.CayleyDisc SingularInstanton
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The disc is smooth. -/
theorem contMDiff_disc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ disc :=
  Disc.contMDiff_val.prodMk_space contMDiff_const

/-- The points of the disc lie in the closed unit ball. -/
theorem mem_closedBall_val (p : Surface) : val p ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_val_le p)

/-! ### Normal fields -/

/-- The normal fields of the disc with the boundary condition of the brane. -/
def sections : Submodule ℝ (Surface → ℂ × ℂ × ℂ) where
  carrier := {w | ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w ∧ (∀ p, (w p).1 = 0) ∧
    ∀ p ∈ (𝓡∂ 2).boundary Surface, (w p).2.2 = conj (val p * (w p).2.1)}
  zero_mem' := ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  add_mem' {v w} hv hw := by
    refine ⟨hv.1.add hw.1, fun p => ?_, fun p hp => ?_⟩
    · simp [hv.2.1, hw.2.1]
    · simp [hv.2.2 p hp, hw.2.2 p hp, mul_add]
  smul_mem' r w hw := by
    refine ⟨(r • ContinuousLinearMap.id ℝ (ℂ × ℂ × ℂ)).contDiff.contMDiff.comp hw.1, fun p => ?_,
      fun p hp => ?_⟩
    · simp [hw.2.1]
    · simp [hw.2.2 p hp, mul_left_comm]

/-- The derivative of a field along the disc. -/
def fieldDeriv (w : Surface → ℂ × ℂ × ℂ) (p : Surface) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) w p

/-- On smooth fields `D` is the operator `(w₁, w₂) ↦ (∂̄ w₁ - t w₂, ∂̄ w₂)`, up to a factor. -/
def IsNormalEquation (t : ℝ)
    (D : (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ) : Prop :=
  ∀ w, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ w → ∀ p v, D w p v =
    (0, (fieldDeriv w p v).2.1 + Complex.I * (fieldDeriv w p !₂[v 1, -v 0]).2.1 -
        2 * t * (w p).2.2 * conj (velocity p v),
      (fieldDeriv w p v).2.2 + Complex.I * (fieldDeriv w p !₂[v 1, -v 0]).2.2)

/-- The normal operator is linear on the normal fields. -/
theorem IsNormalEquation.isLinearMap {t : ℝ}
    {D : (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
    (hD : IsNormalEquation t D) : IsLinearMap ℝ fun w : sections => D w := by
  have hd : ∀ (w : sections) p, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) w.1 p := fun w p =>
    w.2.1.mdifferentiable (by simp) p
  constructor
  · intro v w
    funext p
    ext1 x
    have h : ∀ y, fieldDeriv (v.1 + w.1) p y = fieldDeriv v.1 p y + fieldDeriv w.1 p y := fun y =>
      DFunLike.congr_fun (mfderiv_add (hd v p) (hd w p)) y
    show D (v.1 + w.1) p x = D v.1 p x + D w.1 p x
    rw [hD _ (v.2.1.add w.2.1), hD _ v.2.1, hD _ w.2.1, h, h]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp
      ring
    · simp
      ring
  · intro a w
    funext p
    ext1 x
    have h : ∀ y, fieldDeriv (a • w.1) p y = a • fieldDeriv w.1 p y := fun y =>
      DFunLike.congr_fun (const_smul_mfderiv (hd w p) a) y
    show D (a • w.1) p x = a • D w.1 p x
    rw [hD (a • w.1) (a • w).2.1, hD _ w.2.1, h, h]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp
      ring
    · simp
      ring

/-! ### Functions of the plane -/

/-- The antilinear part of a real linear map of the plane. -/
theorem apply_add_I_mul (L : ℂ →L[ℝ] ℂ) (x : ℂ) :
    L x + Complex.I * L (Complex.I * x) = (L 1 + Complex.I * L Complex.I) * conj x := by
  have key : ∀ y : ℂ, L y = y.re * L 1 + y.im * L Complex.I := fun y => by
    conv_lhs => rw [show y = y.re • (1 : ℂ) + y.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hx : conj x = x.re - x.im * Complex.I := by apply Complex.ext <;> simp
  rw [key x, key (Complex.I * x), hx, Complex.I_mul_re, Complex.I_mul_im]
  push_cast
  linear_combination (x.im * L Complex.I) * Complex.I_mul_I

/-- The normal field of the disc with given components. -/
def onDisc (W₁ W₂ : ℂ → ℂ) (p : Surface) : ℂ × ℂ × ℂ := (0, W₁ (val p), W₂ (val p))

/-- The antilinear form on the disc with given components. -/
def formOf (F₁ F₂ : ℂ → ℂ) (p : Surface) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ :=
  (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).prod
    (((mulL (F₁ (val p))).comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (velocity p))).prod
      ((mulL (F₂ (val p))).comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (velocity p))))

/-- The values of the antilinear form with given components. -/
theorem formOf_apply (F₁ F₂ : ℂ → ℂ) (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    formOf F₁ F₂ p v =
      (0, F₁ (val p) * conj (velocity p v), F₂ (val p) * conj (velocity p v)) := rfl

/-- The derivative of the normal field with given components. -/
theorem fieldDeriv_onDisc {W₁ W₂ : ℂ → ℂ} {p : Surface} (h₁ : DifferentiableAt ℝ W₁ (val p))
    (h₂ : DifferentiableAt ℝ W₂ (val p)) (v : EuclideanSpace ℝ (Fin 2)) :
    fieldDeriv (onDisc W₁ W₂) p v =
      (0, fderiv ℝ W₁ (val p) (velocity p v), fderiv ℝ W₂ (val p) (velocity p v)) := by
  have h : HasFDerivAt (fun z : ℂ => ((0 : ℂ), W₁ z, W₂ z))
      ((0 : ℂ →L[ℝ] ℂ).prod ((fderiv ℝ W₁ (val p)).prod (fderiv ℝ W₂ (val p)))) (val p) :=
    (hasFDerivAt_const _ _).prodMk (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt)
  refine (mfderiv_comp_val h.differentiableAt v).trans ?_
  rw [h.fderiv]
  rfl

/-- The normal equation on fields given by functions of the plane. -/
theorem IsNormalEquation.onDisc {t : ℝ}
    {D : (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
    (hD : IsNormalEquation t D) {W₁ W₂ : ℂ → ℂ}
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (onDisc W₁ W₂)) {p : Surface}
    (h₁ : DifferentiableAt ℝ W₁ (val p)) (h₂ : DifferentiableAt ℝ W₂ (val p)) :
    D (onDisc W₁ W₂) p = formOf (fun z => dbar W₁ z - 2 * t * W₂ z) (dbar W₂) p := by
  ext1 v
  rw [hD _ hs, fieldDeriv_onDisc h₁ h₂, fieldDeriv_onDisc h₁ h₂, formOf_apply, velocity_turned]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show fderiv ℝ W₁ (val p) (velocity p v) + Complex.I * fderiv ℝ W₁ (val p)
      (Complex.I * velocity p v) - _ = _
    rw [apply_add_I_mul, dbar, ToricDisc.onDisc]
    ring
  · exact apply_add_I_mul _ _

/-! ### Right-hand sides -/

/-- A pair of smooth functions with compact support in the open disc. -/
structure IsSource (F₁ F₂ : ℂ → ℂ) : Prop where
  contDiff_fst : ContDiff ℝ ∞ F₁
  contDiff_snd : ContDiff ℝ ∞ F₂
  tsupport_fst : tsupport F₁ ⊆ ball 0 1
  tsupport_snd : tsupport F₂ ⊆ ball 0 1

/-- The pair of zero functions is a source. -/
theorem isSource_zero : IsSource 0 0 :=
  ⟨contDiff_const, contDiff_const, by simp [tsupport], by simp [tsupport]⟩

/-- The antilinear forms with values in the normal planes that vanish near the boundary. -/
def forms : Submodule ℝ (Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ) where
  carrier := {f | ∃ F₁ F₂, IsSource F₁ F₂ ∧ f = formOf F₁ F₂}
  zero_mem' := by
    refine ⟨0, 0, isSource_zero, funext fun p => ?_⟩
    ext1 v
    rw [formOf_apply]
    simp
    rfl
  add_mem' {f g} := by
    rintro ⟨F₁, F₂, hF, rfl⟩ ⟨G₁, G₂, hG, rfl⟩
    refine ⟨F₁ + G₁, F₂ + G₂, ⟨hF.contDiff_fst.add hG.contDiff_fst,
      hF.contDiff_snd.add hG.contDiff_snd,
      (tsupport_add _ _).trans (union_subset hF.tsupport_fst hG.tsupport_fst),
      (tsupport_add _ _).trans (union_subset hF.tsupport_snd hG.tsupport_snd)⟩, funext fun p => ?_⟩
    ext1 v
    simp [formOf_apply, add_mul]
  smul_mem' r f := by
    rintro ⟨F₁, F₂, hF, rfl⟩
    refine ⟨fun z => r * F₁ z, fun z => r * F₂ z, ⟨contDiff_const.mul hF.contDiff_fst,
      contDiff_const.mul hF.contDiff_snd,
      (closure_mono (Function.support_mul_subset_right _ _)).trans hF.tsupport_fst,
      (closure_mono (Function.support_mul_subset_right _ _)).trans hF.tsupport_snd⟩,
      funext fun p => ?_⟩
    ext1 v
    simp [formOf_apply, mul_assoc]

/-- A function that is smooth inside the disc and vanishes outside a compact part of it is smooth
with compact support. -/
theorem contDiff_of_compact {G : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hKb : K ⊆ ball 0 1)
    (hG : ContDiffOn ℝ ∞ G (ball 0 1)) (h0 : ∀ z ∉ K, G z = 0) :
    ContDiff ℝ ∞ G ∧ tsupport G ⊆ ball 0 1 := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, (closure_minimal (fun z hz => ?_)
    hK.isClosed).trans hKb⟩
  · by_cases hz : z ∈ K
    · exact hG.contDiffAt (isOpen_ball.mem_nhds (hKb hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw using h0 w hw
  · by_contra h
    exact hz (h0 z h)

open Classical in
/-- The right-hand sides are the smooth antilinear forms with values in the normal planes that
vanish near the boundary. -/
theorem mem_forms_iff {f : Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ} :
    f ∈ forms ↔ ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℂ × ℂ × ℂ).tangent ∞
        (fun v : TangentBundle (𝓡∂ 2) Surface =>
          (⟨disc v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ × ℂ) (ℂ × ℂ × ℂ))) ∧
      (∀ p v, (f p v).1 = 0 ∧ f p !₂[v 1, -v 0] = -(Complex.I • f p v)) ∧
      ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary Surface), f p = 0 := by
  constructor
  · rintro ⟨F₁, F₂, h, rfl⟩
    refine ⟨?_, fun p v => ⟨rfl, ?_⟩, ?_⟩
    · rw [← contMDiffOn_univ, contMDiffOn_tangent_iff, contMDiffOn_univ, contMDiffOn_univ]
      have h1 : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun v : TangentBundle (𝓡∂ 2) Surface => v.1 :=
        Bundle.contMDiff_proj _
      have h2 := Disc.contMDiff_val.contMDiff_tangentMap (m := ∞) (by simp)
      rw [← contMDiffOn_univ] at h2
      have h3 : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℂ) ∞
          fun v : TangentBundle (𝓡∂ 2) Surface => velocity v.1 v.2 :=
        contMDiffOn_univ.1 (contMDiffOn_tangent_iff.1 h2).2
      have h4 : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℂ) ∞
          fun v : TangentBundle (𝓡∂ 2) Surface => conj (velocity v.1 v.2) :=
        Complex.conjCLE.contDiff.contMDiff.comp h3
      have h5 : ∀ {G : ℂ → ℂ}, ContDiff ℝ ∞ G → ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, ℂ) ∞
          fun v : TangentBundle (𝓡∂ 2) Surface => G (val v.1) * conj (velocity v.1 v.2) := fun hG =>
        (contDiff_mul (𝕜 := ℝ)).contMDiff.comp
          (((hG.contMDiff.comp Disc.contMDiff_val).comp h1).prodMk_space h4)
      exact ⟨contMDiff_disc.comp h1, contMDiff_const.prodMk_space
        ((h5 h.contDiff_fst).prodMk_space (h5 h.contDiff_snd))⟩
    · rw [formOf_apply, formOf_apply, velocity_turned]
      refine Prod.ext (by simp) (Prod.ext ?_ ?_)
      · simp
        ring
      · simp
        ring
    · have h1 : IsOpen (val ⁻¹' (tsupport F₁ ∪ tsupport F₂)ᶜ) :=
        ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl.preimage continuous_val
      refine Filter.mem_of_superset (h1.mem_nhdsSet.2 fun p hp hq => ?_) fun p hp => ?_
      · have h2 : ‖val p‖ < 1 :=
          mem_ball_zero_iff.1 (hq.elim (fun h' => h.tsupport_fst h') fun h' => h.tsupport_snd h')
        exact h2.ne ((mem_boundary_iff p).1 hp)
      · have h2 : F₁ (val p) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (Or.inl h')
        have h3 : F₂ (val p) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hp (Or.inr h')
        show formOf F₁ F₂ p = 0
        ext1 v
        rw [formOf_apply, h2, h3]
        simp
  rintro ⟨hs, hi, h0⟩
  obtain ⟨V, hV, hVb, hV0⟩ := eventually_nhdsSet_iff_exists.1 h0
  set K : Set ℂ := val '' Vᶜ with hK
  have hKc : IsCompact K := hV.isClosed_compl.isCompact.image continuous_val
  have hKb : K ⊆ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_ball_zero_iff.2 ((norm_val_le p).lt_of_ne fun h => hp (hVb ?_))
    exact (mem_boundary_iff p).2 h
  set G : ℂ → ℂ × ℂ × ℂ := fun z => f (ofPlane z) (vectorOf (ofPlane z) 1) with hG
  have hGs : ContDiffOn ℝ ∞ G (ball 0 1) := by
    rw [← contMDiffOn_univ] at hs
    have h1 := hs.comp contMDiffOn_unitField fun _ _ => mem_univ _
    exact contMDiffOn_iff_contDiffOn.1 (contMDiffOn_tangent_iff.1 h1).2
  set F : ℂ → ℂ × ℂ × ℂ := fun z => if z ∈ K then G z else 0 with hF
  have hFG : EqOn F G (ball 0 1) := fun z hz => by
    by_cases h : z ∈ K
    · simp [hF, h]
    · have h1 : ofPlane z ∈ V := by
        by_contra h2
        exact h ⟨_, h2, val_ofPlane (ball_subset_closedBall hz)⟩
      simp [hF, h, hG, hV0 _ h1]
  have hFs : ContDiffOn ℝ ∞ F (ball 0 1) := hGs.congr hFG
  have h1 := contDiff_of_compact hKc hKb (G := fun z => (F z).2.1)
    (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hFs)) fun z hz => by simp [hF, hz]
  have h2 := contDiff_of_compact hKc hKb (G := fun z => (F z).2.2)
    (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hFs)) fun z hz => by simp [hF, hz]
  refine ⟨_, _, ⟨h1.1, h2.1, h1.2, h2.2⟩, funext fun p => ?_⟩
  ext1 v
  rw [formOf_apply]
  by_cases hp : p ∈ V
  · have h3 : val p ∉ K := by
      rintro ⟨q, hq, hqp⟩
      exact hq (val_injective hqp ▸ hp)
    simp only [hF, if_neg h3, hV0 _ hp]
    simp
    rfl
  · have h3 : F (val p) = f p (vectorOf p 1) := by
      have h4 : val p ∈ K := ⟨p, hp, rfl⟩
      simp only [hF, hG, if_pos h4]
      rw [ofPlane_val]
    set e := vectorOf p 1 with he
    have h4 : v = (velocity p v).re • e + (velocity p v).im • !₂[e 1, -e 0] := by
      rw [← vectorOf_velocity p v]
      conv_rhs => rw [← vectorOf_velocity p
        ((velocity p _).re • e + (velocity p _).im • !₂[e 1, -e 0])]
      congr 1
      rw [map_add, map_smul, map_smul, velocity_turned, he, velocity_vectorOf, velocity_vectorOf]
      apply Complex.ext <;> simp
    have h7 : conj (velocity p v) = (velocity p v).re - (velocity p v).im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h3, h7]
    conv_lhs => rw [h4]
    rw [map_add, map_smul, map_smul, (hi p e).2]
    refine Prod.ext (by simp [(hi p e).1]) (Prod.ext ?_ ?_)
    · simp
      ring
    · simp
      ring

/-! ### Solutions -/

/-- A form vanishes only where its components vanish. -/
theorem formOf_eq_iff {F₁ F₂ G₁ G₂ : ℂ → ℂ} {p : Surface} :
    formOf F₁ F₂ p = formOf G₁ G₂ p ↔ F₁ (val p) = G₁ (val p) ∧ F₂ (val p) = G₂ (val p) := by
  constructor
  · intro h
    have h1 := congrArg (fun L => L (vectorOf p 1)) h
    simp only [formOf_apply, velocity_vectorOf, map_one, mul_one, Prod.mk.injEq, true_and] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    ext1 v
    rw [formOf_apply, formOf_apply, h1, h2]

variable {t : ℝ} {D : (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
  {F₁ F₂ : ℂ → ℂ}

/-- The solutions of the normal equation. -/
theorem IsNormalEquation.solves_iff (hE : IsNormalEquation t D) (P : Potentials F₁ F₂)
    {w : Surface → ℂ × ℂ × ℂ} :
    w ∈ sections ∧ D w = formOf F₁ F₂ ↔
      ∃ B, B = P.α 0 - t * P.β 0 + t * conj B ∧
        w = ToricDisc.onDisc (P.first t B) (P.second t B) := by
  constructor
  · rintro ⟨⟨hs, h0, hb⟩, hD⟩
    set W : ℂ → ℂ × ℂ × ℂ := fun z => w (ofPlane z) with hW
    have hwW : w = ToricDisc.onDisc (fun z => (W z).2.1) fun z => (W z).2.2 := funext fun p => by
      simp only [ToricDisc.onDisc, hW, ofPlane_val]
      exact Prod.ext (h0 p) rfl
    have hWc : ContinuousOn W (closedBall 0 1) :=
      hs.continuous.comp_continuousOn continuousOn_ofPlane
    have hWd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ W z := fun z hz =>
      mdifferentiableAt_iff_differentiableAt.1
        (((hs _).comp z (contMDiffAt_ofPlane hz)).mdifferentiableAt (by simp))
    set B := (W 0).2.2 - P.c 0 with hB
    obtain ⟨R, hR, s₁, s₂, he⟩ := P.exists_radius t B
    have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
    have hd₁ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (fun z => (W z).2.1) z := fun z hz =>
      (hWd z hz).snd.fst
    have hd₂ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (fun z => (W z).2.2) z := fun z hz =>
      (hWd z hz).snd.snd
    have hf₁ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (P.first t B) z := fun z hz =>
      (s₁.contDiffAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz)))).differentiableAt
        (by simp)
    have hf₂ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (P.second t B) z := fun z hz =>
      (s₂.contDiffAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz)))).differentiableAt
        (by simp)
    have heq : ∀ z ∈ ball (0 : ℂ) 1, dbar (fun z => (W z).2.1) z - 2 * t * (W z).2.2 = F₁ z ∧
        dbar (fun z => (W z).2.2) z = F₂ z := fun z hz => by
      have hz' := val_ofPlane (ball_subset_closedBall hz)
      have h1 := congrFun hD (ofPlane z)
      rw [hwW] at h1 hs
      rw [hE.onDisc hs (by rw [hz']; exact hd₁ z hz) (by rw [hz']; exact hd₂ z hz), formOf_eq_iff,
        hz'] at h1
      exact h1
    obtain ⟨h1, h2⟩ := homogeneous_solution (c := t)
      (δ := -(B - (P.α 0 - t * P.β 0 + t * conj B)))
      (w₁ := fun z => (W z).2.1 - P.first t B z) (w₂ := fun z => (W z).2.2 - P.second t B z)
      ((continuous_fst.comp continuous_snd).comp_continuousOn hWc |>.sub
        (s₁.continuousOn.mono hsub))
      ((continuous_snd.comp continuous_snd).comp_continuousOn hWc |>.sub
        (s₂.continuousOn.mono hsub))
      (fun z hz => (hd₁ z hz).sub (hf₁ z hz)) (fun z hz => (hd₂ z hz).sub (hf₂ z hz))
      (fun z hz => by
        rw [dbar_sub (hd₁ z hz) (hf₁ z hz), (he z (hsub (ball_subset_closedBall hz))).2]
        linear_combination (heq z hz).1)
      (fun z hz => by
        rw [dbar_sub (hd₂ z hz) (hf₂ z hz), (he z (hsub (ball_subset_closedBall hz))).1,
          (heq z hz).2, sub_self])
      (fun z hz => by
        have hz' := val_ofPlane (sphere_subset_closedBall hz)
        have h1 := hb (ofPlane z) ((mem_boundary_iff _).2 (by
          rw [hz']
          exact mem_sphere_zero_iff_norm.1 hz))
        rw [hz'] at h1
        have h2 := P.second_eq t B hz
        simp only [hW, h1, mul_sub, map_sub]
        rw [h2]
        ring)
    have h0' : (W 0).2.2 - P.second t B 0 = 0 := by
      rw [P.second_zero, hB]
      ring
    simp only [h0', map_zero, mul_zero, zero_add] at h1 h2
    refine ⟨B, by linear_combination h1, hwW.trans (funext fun p => ?_)⟩
    obtain ⟨h3, h4⟩ := h2 (val p) (mem_closedBall_val p)
    exact Prod.ext rfl (Prod.ext (sub_eq_zero.1 h4) (sub_eq_zero.1 h3))
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨R, hR, s₁, s₂, he⟩ := P.exists_radius t B
    have hsub : ∀ p, val p ∈ ball (0 : ℂ) R := fun p =>
      closedBall_subset_ball hR (mem_closedBall_val p)
    have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (ToricDisc.onDisc (P.first t B) (P.second t B)) :=
      contMDiff_const.prodMk_space
        ((s₁.contMDiffOn.comp_contMDiff Disc.contMDiff_val hsub).prodMk_space
          (s₂.contMDiffOn.comp_contMDiff Disc.contMDiff_val hsub))
    refine ⟨⟨hs, fun p => rfl, fun p hp => ?_⟩, funext fun p => ?_⟩
    · have h1 := P.second_eq t B (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))
      rw [← hB, sub_self, add_zero] at h1
      exact h1
    · have hn := isOpen_ball.mem_nhds (hsub p)
      rw [hE.onDisc hs ((s₁.contDiffAt hn).differentiableAt (by simp))
        ((s₂.contDiffAt hn).differentiableAt (by simp)), formOf_eq_iff]
      obtain ⟨h1, h2⟩ := he _ (hsub p)
      exact ⟨by rw [h2]; ring, h1⟩

/-! ### The bordered equation -/

/-- The linear forms on fields that depend on the value at one point. -/
def valueForms : Set ((Surface → ℂ × ℂ × ℂ) → ℝ) :=
  {l | ∃ (p : Surface) (a : ℂ × ℂ × ℂ →L[ℝ] ℝ), l = fun w => a (w p)}

/-- The real part of the second component at the middle of the disc. -/
def height (w : Surface → ℂ × ℂ × ℂ) : ℝ := (w (ofPlane 0)).2.2.re

/-- The height is a linear form that depends on the value at one point. -/
theorem height_mem : height ∈ valueForms :=
  ⟨ofPlane 0, Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))), rfl⟩

/-- The height of the normal field with given components. -/
theorem height_onDisc (W₁ W₂ : ℂ → ℂ) : height (onDisc W₁ W₂) = (W₂ 0).re := by
  rw [height, onDisc, val_ofPlane (mem_closedBall_self zero_le_one)]

/-- The solutions of `B = e + t conj B`, by real and imaginary parts. -/
theorem eq_add_conj_iff {e B : ℂ} :
    B = e + t * conj B ↔ (1 - t) * B.re = e.re ∧ (1 + t) * B.im = e.im := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.conj_re, Complex.conj_im]
  exact and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

section Bordered

variable (P : Potentials F₁ F₂) (t y : ℝ)

/-- The added unknown of the bordered equation. -/
def unknown : ℝ := (P.α 0 - t * P.β 0).re - (1 - t) * (y - (P.c 0).re)

/-- The constant of the solution. -/
def constant : ℂ := ⟨y - (P.c 0).re, (P.α 0 - t * P.β 0).im / (1 + t)⟩

/-- The solution of the bordered equation. -/
def solution (p : Surface) : ℂ × ℂ × ℂ :=
  onDisc ((P.sub isPotential_pole (unknown P t y)).first t (constant P t y))
    ((P.sub isPotential_pole (unknown P t y)).second t (constant P t y)) p

/-- A constant does not change the difference quotient. -/
theorem dslope_sub_const (f : ℂ → ℂ) (a z : ℂ) :
    dslope (fun x => f x - a) 0 z = dslope f 0 z := by
  by_cases hz : z = 0
  · rw [hz, dslope_same, dslope_same, deriv_sub_const]
  · rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field, slope_def_field,
      sub_sub_sub_cancel_right]

/-- The added unknown depends continuously on the parameter. -/
theorem continuous_unknown : Continuous fun t => unknown P t y := by
  unfold unknown
  fun_prop

/-- The solution depends continuously on the parameter `t ≥ 0`. -/
theorem continuousOn_solution (p : Surface) :
    ContinuousOn (fun t => solution P t y p) (Ici 0) := by
  have h1 : ContinuousOn (fun t : ℝ => constant P t y) (Ici 0) := by
    have h : ContinuousOn (fun t : ℝ => (P.α 0 - t * P.β 0).im / (1 + t)) (Ici 0) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
        have : (0 : ℝ) ≤ t := ht
        positivity
    simp only [constant, Complex.mk_eq_add_mul_I]
    exact continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn h).mul continuousOn_const)
  have h2 : ContinuousOn (fun t : ℝ => (unknown P t y : ℂ)) (Ici 0) :=
    (Complex.continuous_ofReal.comp (continuous_unknown P y)).continuousOn
  have h3 : ContinuousOn (fun t : ℝ => (t : ℂ)) (Ici 0) := Complex.continuous_ofReal.continuousOn
  refine continuousOn_const.prodMk (ContinuousOn.prodMk ?_ ?_)
  · simp only [Potentials.first, Potentials.second, Potentials.sub, dslope_sub_const]
    fun_prop
  · simp only [Potentials.second, Potentials.sub]
    fun_prop

end Bordered

/-- The bordered equation has exactly one solution. -/
theorem IsNormalEquation.bordered_iff (hE : IsNormalEquation t D) (ht : 0 ≤ t)
    (P : Potentials F₁ F₂) (y : ℝ) {w : Surface → ℂ × ℂ × ℂ} {q : ℝ} :
    (w ∈ sections ∧ D w + q • formOf (dbar pole) 0 = formOf F₁ F₂ ∧ height w = y) ↔
      w = solution P t y ∧ q = unknown P t y := by
  have h1 : ∀ q : ℝ, formOf F₁ F₂ - q • formOf (dbar pole) 0 =
      formOf (fun z => F₁ z - q * dbar pole z) F₂ := fun q => by
    funext p
    ext1 v
    simp [formOf_apply]
    ring
  have h2 : 1 + t ≠ 0 := by positivity
  have h3 : ∀ (q : ℝ) (B : ℂ), (B = (P.sub isPotential_pole q).α 0 -
      (t : ℝ) * (P.sub isPotential_pole q).β 0 + (t : ℝ) * conj B ∧ (P.c 0 + B).re = y) ↔
        q = unknown P t y ∧ B = constant P t y := fun q B => by
    rw [eq_add_conj_iff, unknown, constant, Complex.ext_iff]
    simp only [Potentials.sub, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, sub_zero, eq_div_iff h2]
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      have h7 : B.re = y - (P.c 0).re := by linear_combination h6
      rw [h7] at h4
      exact ⟨by linear_combination h4, h7, by linear_combination h5⟩
    · rintro ⟨h4, h5, h6⟩
      rw [h5]
      exact ⟨⟨by linear_combination h4, by linear_combination h6⟩, by ring⟩
  rw [← and_assoc, ← eq_sub_iff_add_eq, h1, hE.solves_iff (P.sub isPotential_pole q)]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, h4⟩
    rw [height_onDisc, Potentials.second_zero] at h4
    obtain ⟨rfl, rfl⟩ := (h3 q B).1 ⟨hB, h4⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨h4, h5⟩ := (h3 _ _).2 ⟨rfl, rfl⟩
    exact ⟨⟨_, h4, rfl⟩,
      (height_onDisc _ _).trans ((congrArg Complex.re (Potentials.second_zero _ _ _)).trans h5)⟩

/-- The border of the normal equations. -/
def border : Border (Surface → ℂ × ℂ × ℂ) (Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ) :=
  singleBorder (formOf (dbar pole) 0) height

/-- The vector of the border is one of the forms. -/
theorem formOf_pole_mem : formOf (dbar pole) 0 ∈ forms :=
  ⟨_, _, ⟨contDiff_dbar_pole, contDiff_const, tsupport_dbar_pole, isSource_zero.tsupport_snd⟩, rfl⟩

/-- Every form has potentials. -/
theorem exists_potentials {f : Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
    (hf : f ∈ forms) : ∃ (F₁ F₂ : ℂ → ℂ) (_ : Potentials F₁ F₂), f = formOf F₁ F₂ := by
  obtain ⟨F₁, F₂, hF, rfl⟩ := hf
  obtain ⟨P⟩ := nonempty_potentials hF.contDiff_fst hF.tsupport_fst hF.contDiff_snd hF.tsupport_snd
  exact ⟨F₁, F₂, P, rfl⟩

/-- For `t ≥ 0` the border is a framing of the normal operator. -/
theorem IsNormalEquation.isFraming_border (hE : IsNormalEquation t D) (ht : 0 ≤ t) :
    border.IsFraming D (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms := by
  refine isFraming_singleBorder formOf_pole_mem height_mem
    ⟨fun _ _ => Complex.add_re _ _, fun _ _ => Complex.smul_re _ _⟩ fun f hf y => ?_
  obtain ⟨F₁, F₂, P, rfl⟩ := exists_potentials hf
  exact ⟨(solution P t y, unknown P t y), (hE.bordered_iff ht P y).2 ⟨rfl, rfl⟩, fun x hx =>
    Prod.ext ((hE.bordered_iff ht P y).1 hx).1 ((hE.bordered_iff ht P y).1 hx).2⟩

/-- The normal equation without border has exactly one solution, unless `t = 1`. -/
theorem IsNormalEquation.isFraming_noBorder (hE : IsNormalEquation t D) (ht : 0 ≤ t) (h1 : t ≠ 1) :
    noBorder.IsFraming D (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms := by
  refine isFraming_noBorder_iff.2 fun f hf => ?_
  obtain ⟨F₁, F₂, P, rfl⟩ := exists_potentials hf
  have h2 : 1 - t ≠ 0 := sub_ne_zero.2 h1.symm
  have h3 : 1 + t ≠ 0 := by positivity
  set B : ℂ := ⟨(P.α 0 - t * P.β 0).re / (1 - t), (P.α 0 - t * P.β 0).im / (1 + t)⟩ with hB
  have h4 : ∀ B' : ℂ, B' = P.α 0 - t * P.β 0 + t * conj B' ↔ B' = B := fun B' => by
    rw [eq_add_conj_iff, Complex.ext_iff, hB, eq_div_iff h2, eq_div_iff h3, mul_comm,
      mul_comm (1 + t)]
  refine ⟨_, (hE.solves_iff P).2 ⟨B, (h4 B).2 rfl, rfl⟩, fun w hw => ?_⟩
  obtain ⟨B', h5, rfl⟩ := (hE.solves_iff P).1 hw
  rw [(h4 B').1 h5]

/-- Zero is a potential of zero. -/
theorem isPotential_zero {g : ℂ → ℂ} (hg : ∀ z, g z = 0) : IsPotential g 0 0 := by
  refine ⟨contDiff_const, fun z => ?_, ⟨2, one_lt_two, differentiableOn_const _⟩, fun z _ => ?_⟩
  · simp [dbar, hg]
  · simp

/-- The potentials of the vector of the border. -/
def polePotentials : Potentials (dbar pole) 0 where
  a := pole
  α := fun _ => 1
  b := 0
  β := 0
  c := 0
  γ := 0
  isPotential_a := isPotential_pole
  isPotential_b := isPotential_zero fun _ => mul_zero _
  isPotential_c := isPotential_zero fun _ => rfl

/-- The relative sign of the border and of the border without unknowns and equations. -/
theorem IsNormalEquation.relSign_border (hE : IsNormalEquation t D) (ht : 0 ≤ t) (h1 : t ≠ 1) :
    relSign D (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms border noBorder =
      -(SignType.sign (1 - t) : ℤ) := by
  have h2 : 1 - t ≠ 0 := sub_ne_zero.2 h1.symm
  have h3 : ((1 - t)⁻¹ : ℝ) = polePotentials.α 0 - t * polePotentials.β 0 +
      t * conj (((1 - t)⁻¹ : ℝ) : ℂ) := by
    rw [eq_add_conj_iff, Complex.ofReal_re, Complex.ofReal_im, mul_inv_cancel₀ h2]
    simp [polePotentials]
  obtain ⟨h4, h5⟩ := (hE.solves_iff polePotentials).2 ⟨_, h3, rfl⟩
  rw [border, relSign_singleBorder hE.isLinearMap (hE.isFraming_border ht)
    (hE.isFraming_noBorder ht h1) h4 h5, height_onDisc, Potentials.second_zero]
  have h6 : (polePotentials.c 0 + (((1 - t)⁻¹ : ℝ) : ℂ)).re = (1 - t)⁻¹ := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact zero_add _
  rw [h6]
  rcases lt_or_gt_of_ne h2 with h | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

/-- Along the normal equations with `t` from `c` to `0` orientations are compared by the border. -/
theorem transportSign_equations {c : ℝ} (hc : 0 ≤ c)
    {D : ℝ → (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
    (hE : ∀ r ∈ Icc (0 : ℝ) 1, IsNormalEquation (c * (1 - r)) (D r))
    (f₀ f₁ : Border (Surface → ℂ × ℂ × ℂ) (Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ)) :
    TransportSign D (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms f₀ f₁
      (relSign (D 0) (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms f₀ border *
        relSign (D 1) (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms border f₁) := by
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ c * (1 - r) := fun r hr => mul_nonneg hc (sub_nonneg.2 hr.2)
  refine transportSign_singleBorder (fun r hr' => (hE r hr').isLinearMap)
    (fun r hr' => (hE r hr').isFraming_border (hr r hr')) (fun f hf y => ?_) f₀ f₁
  obtain ⟨F₁, F₂, P, rfl⟩ := exists_potentials hf
  have h2 : ContinuousOn (fun r => c * (1 - r)) (Icc 0 1) := by fun_prop
  refine ⟨fun r => solution P (c * (1 - r)) y, fun r => unknown P (c * (1 - r)) y,
    fun r hr' => ((hE r hr').bordered_iff (hr r hr') P y).2 ⟨rfl, rfl⟩,
    (continuous_unknown P y).comp_continuousOn h2, ?_⟩
  rintro _ ⟨p, a, rfl⟩
  exact a.continuous.comp_continuousOn ((continuousOn_solution P y p).comp h2 hr)

/-- Along the normal equations with `t` from `c` to `0` the orientation `1` is carried to the sign
of `1 - c`. -/
theorem transportSign_disc {c : ℝ} (hc : 0 ≤ c) (h1 : c ≠ 1)
    {D : ℝ → (Surface → ℂ × ℂ × ℂ) → Surface → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ × ℂ}
    (hE : ∀ r ∈ Icc (0 : ℝ) 1, IsNormalEquation (c * (1 - r)) (D r)) :
    TransportSign D (sections : Set (Surface → ℂ × ℂ × ℂ)) forms valueForms noBorder noBorder
      (SignType.sign (1 - c) : ℤ) := by
  have h := transportSign_equations hc hE noBorder noBorder
  have e0 := hE 0 ⟨le_rfl, zero_le_one⟩
  have e1 := hE 1 ⟨zero_le_one, le_rfl⟩
  rw [relSign_comm e0.isLinearMap, e0.relSign_border (by simpa) (by simpa),
    e1.relSign_border (by simp) (by simp)] at h
  simp only [sub_zero, mul_one, sub_self, mul_zero, sign_one, SignType.coe_one, mul_neg,
    neg_neg] at h
  exact h

end SkeinCount.ToricDisc
