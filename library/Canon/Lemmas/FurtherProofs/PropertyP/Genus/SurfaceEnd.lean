/-
Products of a torus and a surface with cylindrical ends.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# Products of a torus and a surface

The product of the torus `ℝ² / ℤ²` and a framed surface is a framed four-manifold; the frame of the
torus may turn along it.  The coordinates of the torus have square roots on a covering of the
product, and the cylindrical ends of the surface become torus ends of the covering.

## Main definitions

* `FurtherProofs.PropertyP.torusTangent n`: frames of the torus.
* `FurtherProofs.PropertyP.torusPiece n hv`: the covering of the product.
* `FurtherProofs.PropertyP.SurfaceEnd v`: cylindrical ends of a framed surface.
* `FurtherProofs.PropertyP.SurfaceEnd.torusEnd`: the torus ends.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Module
open Manifold.FlatTorus (torusPhase torusFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Frames of the torus -/

/-- The normal parts of a frame of the torus and a line. -/
def torusNormal (i : Fin 3) (_ : FlatTorus 2) : ℝ := (![1, 0, 0] : Fin 3 → ℝ) i

/-- A frame of the torus which turns `n i` times in the direction `i`, as the tangent parts of a
frame of the torus and a line. -/
def torusTangent (n : Fin 2 → ℤ) (i : Fin 3) (q : FlatTorus 2) : TangentSpace (𝓡 2) q :=
  (![!₂[0, 0], !₂[2 * (torusPhase n q).re, 2 * (torusPhase n q).im],
    !₂[-2 * (torusPhase n q).im, 2 * (torusPhase n q).re]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) i

theorem contMDiff_torusPhase (n : Fin 2 → ℤ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (torusPhase n) :=
  (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
    (Manifold.FlatTorus.contDiff_torusPhase n)

theorem re_sq_add_im_sq_torusPhase (n : Fin 2 → ℤ) (q : FlatTorus 2) :
    (torusPhase n q).re ^ 2 + (torusPhase n q).im ^ 2 = 1 := by
  have h := Complex.sq_norm (torusPhase n q)
  rw [Manifold.FlatTorus.norm_torusPhase, Complex.normSq_apply] at h
  linarith

/-- Combinations of the fields of the frame. -/
theorem sum_smul_torusTangent (n : Fin 2 → ℤ) (c : Fin 3 → ℝ) (q : FlatTorus 2) :
    ∑ i, c i • torusTangent n i q =
      (!₂[2 * (c 1 * (torusPhase n q).re - c 2 * (torusPhase n q).im),
        2 * (c 1 * (torusPhase n q).im + c 2 * (torusPhase n q).re)] :
          EuclideanSpace ℝ (Fin 2)) := by
  have h : ∀ v w : EuclideanSpace ℝ (Fin 2), ∑ i, c i • (![!₂[0, 0], v, w] : Fin 3 → _) i =
      !₂[c 1 * v 0 + c 2 * w 0, c 1 * v 1 + c 2 * w 1] := fun v w => PiLp.ext fun k => by
    fin_cases k <;> simp [Fin.sum_univ_three]
  refine (h _ _).trans (PiLp.ext fun k => ?_)
  fin_cases k <;> simp <;> ring

theorem isStableFrame_torusTangent (n : Fin 2 → ℤ) :
    IsStableFrame (𝓡 2) torusNormal (torusTangent n) where
  contMDiff_normal i := contMDiff_const
  contMDiff_tangent i := by
    have h1 : ∀ a b : FlatTorus 2 → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ a → ContMDiff (𝓡 2) 𝓘(ℝ) ∞ b →
        ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun q =>
          (⟨q, (!₂[a q, b q] : EuclideanSpace ℝ (Fin 2))⟩ : TangentBundle (𝓡 2) (FlatTorus 2)) :=
      fun a b ha hb => by
        have h : ∀ x y : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
            x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := fun x y =>
          PiLp.ext fun k => by fin_cases k <;> simp
        exact ((ha.smul_section (Manifold.FlatTorus.contMDiff_torusFrame 0)).add_section
          (hb.smul_section (Manifold.FlatTorus.contMDiff_torusFrame 1))).congr fun q =>
            congrArg (Bundle.TotalSpace.mk q) (h _ _)
    have h2 := Complex.reCLM.contDiff.contMDiff.comp (contMDiff_torusPhase n)
    have h3 := Complex.imCLM.contDiff.contMDiff.comp (contMDiff_torusPhase n)
    fin_cases i
    · exact h1 _ _ contMDiff_const contMDiff_const
    · exact h1 _ _ (contMDiff_const.mul h2) (contMDiff_const.mul h3)
    · exact h1 _ _ (contMDiff_const.mul h3) (contMDiff_const.mul h2)
  sum_mul_self q := by simp [Fin.sum_univ_three, torusNormal]
  sum_smul q := by
    have h : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := PiLp.ext fun k => by
      fin_cases k <;> simp
    refine (sum_smul_torusTangent n (fun i => torusNormal i q) q).trans (Eq.trans ?_ h)
    simp only [torusNormal, Matrix.cons_val, zero_mul, sub_zero, add_zero, mul_zero]
    rfl
  eq_zero q c h h' := by
    have h1 : (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) = 0 :=
      (sum_smul_torusTangent n c q).symm.trans h'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    have h4 := re_sq_add_im_sq_torusPhase n q
    simp [Fin.sum_univ_three, torusNormal] at h h2 h3
    funext i
    fin_cases i
    · exact h
    · show c 1 = 0
      linear_combination (torusPhase n q).re * h2 + (torusPhase n q).im * h3 - c 1 * h4
    · show c 2 = 0
      linear_combination (torusPhase n q).re * h3 - (torusPhase n q).im * h2 - c 2 * h4
  exists_eq q v := by
    let w : EuclideanSpace ℝ (Fin 2) := v
    have h := re_sq_add_im_sq_torusPhase n q
    refine ⟨![0, ((torusPhase n q).re * w 0 + (torusPhase n q).im * w 1) / 2,
      ((torusPhase n q).re * w 1 - (torusPhase n q).im * w 0) / 2],
      (sum_smul_torusTangent n _ q).trans (PiLp.ext fun k => ?_ : _ = w)⟩
    fin_cases k
    · simp
      linear_combination w 0 * h
    · simp
      linear_combination w 1 * h

/-! ### The product -/

variable {P : Type} [TopologicalSpace P]

variable (P) in
/-- The coordinates of the torus as functions on the product. -/
def torusRoots : RootData (Fin 2) (P × FlatTorus 2) where
  toFun i w := torusPhase (Pi.single i 1) w.2
  continuous_toFun i := (contMDiff_torusPhase _).continuous.comp continuous_snd
  ne_zero i w := norm_ne_zero_iff.1 (by simp [Manifold.FlatTorus.norm_torusPhase])

/-- The point over `(p, s)` whose roots have half the angles. -/
def torusLift (p : P) (s : EuclideanSpace ℝ (Fin 2)) : (torusRoots P).Cover :=
  ⟨((p, FlatTorus.proj s), fun i => Complex.exp (Real.pi * Complex.I * s i)), fun i => by
    refine Eq.trans ?_ (Manifold.FlatTorus.torusPhase_proj (Pi.single i 1) s).symm
    rw [← Complex.exp_nat_mul]
    congr 1
    fin_cases i <;> simp <;> ring⟩

theorem proj_torusLift (p : P) (s : EuclideanSpace ℝ (Fin 2)) :
    (torusRoots P).proj (torusLift p s) = (p, FlatTorus.proj s) := rfl

theorem root_torusLift (p : P) (s : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (torusRoots P).root i (torusLift p s) = Complex.exp (Real.pi * Complex.I * s i) := rfl

theorem torusLift_eq_iff {p p' : P} {s s' : EuclideanSpace ℝ (Fin 2)} :
    torusLift p s = torusLift p' s' ↔ p = p' ∧ ∀ i, ∃ m : ℤ, s i = s' i + 2 * m := by
  have h1 : ∀ x y : ℝ, Complex.exp (Real.pi * Complex.I * x) =
      Complex.exp (Real.pi * Complex.I * y) ↔ ∃ m : ℤ, x = y + 2 * m := fun x y => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : (Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h3 := mul_left_cancel₀ h2 (h.trans (by ring : _ = Real.pi * Complex.I * (y + 2 * m)))
      exact_mod_cast h3
    · rw [h]
      push_cast
      ring
  refine ⟨fun h => ⟨congrArg (fun q => ((torusRoots P).proj q).1) h, fun i => (h1 _ _).1
    (congrArg ((torusRoots P).root i) h)⟩, fun ⟨h, h'⟩ => RootData.Cover.ext (Prod.ext h ?_)
      fun i => (h1 _ _).2 (h' i)⟩
  choose m hm using h'
  exact Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ⟨-(2 * m i), by
    rw [hm]
    push_cast
    ring⟩

/-- The group acts by translations of the torus. -/
theorem smul_torusLift (g : Fin 2 → ℤˣ) (p : P) {s s' : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, s' i = s i + if g i = 1 then 0 else 1) : g • torusLift p s = torusLift p s' := by
  refine RootData.Cover.ext (Prod.ext rfl ?_) fun i => ?_
  · refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if g i = 1 then 0 else 1, ?_⟩
    rw [h, add_sub_cancel_left]
    split_ifs <;> simp
  · rw [RootData.root_smul, root_torusLift, root_torusLift, h]
    rcases Int.units_eq_one_or (g i) with h | h
    · simp [h]
    · rw [h, if_neg (by decide)]
      push_cast
      rw [mul_add, Complex.exp_add, mul_one, Complex.exp_pi_mul_I, mul_comm]

variable [ChartedSpace ℂ P] {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p}

/-- Combinations of the fields of the frame of the product. -/
theorem sum_smul_stableFrame_torusTangent (n : Fin 2 → ℤ) (c : Fin 4 → ℝ) (w : P × FlatTorus 2) :
    ∑ k, c k • stableFrame v torusNormal (torusTangent n) k w =
      ((c 0 • v 0 w.1 + c 1 • v 1 w.1,
        !₂[2 * (c 2 * (torusPhase n w.2).re - c 3 * (torusPhase n w.2).im),
          2 * (c 2 * (torusPhase n w.2).im + c 3 * (torusPhase n w.2).re)]) :
        ℂ × EuclideanSpace ℝ (Fin 2)) := by
  refine (sum_smul_stableFrame c w).trans (Prod.ext ?_ (sum_smul_torusTangent n (c ·.succ) w.2))
  have h : ∑ i : Fin 3, c i.succ * torusNormal i w.2 = c 1 := by
    simp [Fin.sum_univ_three, torusNormal]
  exact congrArg (fun a : ℝ => (c 0 • v 0 w.1 + a • v 1 w.1 : ℂ)) h

/-- The coordinates of an end of a framed surface which is a half cylinder.  The point `t + i θ` has
the time `t` and the angle `θ`, and the frame of these coordinates turns in the frame of the surface
by a rotation which does not depend on the time. -/
structure SurfaceEnd (v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p) where
  /-- The coordinate map. -/
  toFun : ℂ → P
  /-- The direction of the time. -/
  direction : ℝ → ℂ
  contDiff_direction : ContDiff ℝ ∞ direction
  norm_direction (θ : ℝ) : ‖direction θ‖ = 1
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ toFun {s | 0 < s.re}
  mfderiv_toFun (s w : ℂ) : 0 < s.re → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) toFun s w =
    (direction s.im * w).re • v 0 (toFun s) + (direction s.im * w).im • v 1 (toFun s)
  toFun_eq_iff (s s' : ℂ) : 0 < s.re → 0 < s'.re →
    (toFun s = toFun s' ↔ ∃ m : ℤ, s = s' + m * Complex.I)

/-! ### The torus ends -/

/-- The rotation of the frame of a torus end of the product. -/
def ringTurn (c a : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c.re, c.im, 0, 0; 0, 0, a.re, -a.im; 0, 0, a.im, a.re; -c.im, c.re, 0, 0]

theorem ringTurn_mem {c a : ℂ} (hc : ‖c‖ = 1) (ha : ‖a‖ = 1) :
    ringTurn c a ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h : ∀ z : ℂ, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 := fun z hz => by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have h1 := h c hc
  have h2 := h a ha
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ringTurn, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  · simp [ringTurn, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination h1 * (a.re * a.re + a.im * a.im) + h2

theorem contDiff_ringTurn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c a : F → ℂ}
    (hc : ContDiff ℝ ∞ c) (ha : ContDiff ℝ ∞ a) (i j : Fin 4) :
    ContDiff ℝ ∞ fun x => ringTurn (c x) (a x) i j := by
  have h1 := Complex.reCLM.contDiff.comp hc
  have h2 := Complex.imCLM.contDiff.comp hc
  have h3 := Complex.reCLM.contDiff.comp ha
  have h4 := Complex.imCLM.contDiff.comp ha
  fin_cases i <;> fin_cases j <;> first
    | exact contDiff_const | exact h1 | exact h2 | exact h3 | exact h4 | exact h2.neg | exact h4.neg

/-- The half translations of the torus by which the changes of the signs of two roots act. -/
def halfShift (g : Fin 2 → ℤˣ) : Fin 3 → ℝ :=
  ![if g 0 = 1 then 0 else 1 / 2, if g 1 = 1 then 0 else 1 / 2, 0]

theorem halfShift_castSucc (g : Fin 2 → ℤˣ) (i : Fin 2) :
    halfShift g i.castSucc = if g i = 1 then 0 else 1 / 2 := by
  fin_cases i <;> rfl

/-- The coordinate of the surface on a torus end. -/
def endPlane : ℝ × (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
      (ContinuousLinearMap.proj 2 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))

/-- The coordinates of the torus on a torus end. -/
def endTorus : ℝ × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i =>
    (2 : ℝ) • ContinuousLinearMap.proj i.castSucc ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)

theorem endPlane_apply (p : ℝ × (Fin 3 → ℝ)) : endPlane p = ⟨p.1, p.2 2⟩ := rfl

theorem endTorus_apply (p : ℝ × (Fin 3 → ℝ)) (i : Fin 2) : endTorus p i = 2 * p.2 i.castSucc := rfl

/-- The coordinate fields of a torus end. -/
theorem ringTurn_endBasis (c : ℂ) {a : ℂ} (ha : a.re ^ 2 + a.im ^ 2 = 1) (i : Fin 4) :
    (c * endPlane (endBasis i)).re = ringTurn c a i 0 ∧
      (c * endPlane (endBasis i)).im = ringTurn c a i 1 ∧
      endTorus (endBasis i) = !₂[2 * (ringTurn c a i 2 * a.re - ringTurn c a i 3 * a.im),
        2 * (ringTurn c a i 2 * a.im + ringTurn c a i 3 * a.re)] := by
  have h0 : endBasis 0 = (1, 0) := rfl
  have h1 : endBasis 1 = (0, Pi.single 0 1) := rfl
  have h2 : endBasis 2 = (0, Pi.single 1 1) := rfl
  have h3 : endBasis 3 = (0, Pi.single 2 1) := rfl
  refine ⟨?_, ?_, PiLp.ext fun k => ?_⟩
  · fin_cases i <;> simp [endPlane_apply, h0, h1, h2, h3, ringTurn]
  · fin_cases i <;> simp [endPlane_apply, h0, h1, h2, h3, ringTurn]
  · fin_cases i <;> fin_cases k <;> simp [endTorus_apply, h0, h1, h2, h3, ringTurn] <;> linarith

namespace SurfaceEnd

variable (E : SurfaceEnd v)

/-- The coordinates of the end on the covering of the product. -/
def lift (p : ℝ × (Fin 3 → ℝ)) : (torusRoots P).Cover :=
  torusLift (E.toFun (endPlane p)) (endTorus p)

theorem contMDiffAt_proj_lift {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (fun p => (E.toFun (endPlane p), FlatTorus.proj (endTorus p))) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E.toFun (endPlane p) :=
    E.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp)
  exact (h1.comp p endPlane.contDiff.contMDiff.contMDiffAt).prodMk
    ((Manifold.FlatTorus.contMDiff_proj ∞).comp endTorus.contDiff.contMDiff).contMDiffAt

/-- The differential of the coordinates. -/
theorem mfderiv_proj_lift {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) (w : ℝ × (Fin 3 → ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (fun p => (E.toFun (endPlane p), FlatTorus.proj (endTorus p))) p w =
    ((E.direction (p.2 2) * endPlane w).re • v 0 (E.toFun (endPlane p)) +
      (E.direction (p.2 2) * endPlane w).im • v 1 (E.toFun (endPlane p)), endTorus w) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E.toFun (endPlane p) :=
    (E.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 := h1.hasMFDerivAt.comp p endPlane.hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 2) (𝓡 2) FlatTorus.proj (endTorus p)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Manifold.FlatTorus.mfderiv_proj]
    exact ((Manifold.FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := h3.comp p endTorus.hasFDerivAt.hasMFDerivAt
  exact (DFunLike.congr_fun (h2.prodMk h4).mfderiv w).trans
    (Prod.ext (E.mfderiv_toFun (endPlane p) (endPlane w) hp) rfl)

theorem lift_eq_iff {p p' : ℝ × (Fin 3 → ℝ)} : E.lift p = E.lift p' ↔
    E.toFun (endPlane p) = E.toFun (endPlane p') ∧
      ∀ i : Fin 2, ∃ m : ℤ, p.2 i.castSucc = p'.2 i.castSucc + m := by
  refine torusLift_eq_iff.trans (and_congr_right fun _ => forall_congr' fun i =>
    exists_congr fun m => ?_)
  rw [endTorus_apply, endTorus_apply, ← mul_add]
  exact mul_right_inj' two_ne_zero

/-- The group acts by half translations of the torus. -/
theorem smul_lift (g : Fin 2 → ℤˣ) (t : ℝ) (x : Fin 3 → ℝ) :
    g • E.lift (t, x) = E.lift (t, fun i => x i + halfShift g i) := by
  have h : endPlane (t, fun i => x i + halfShift g i) = endPlane (t, x) := by
    simp [endPlane_apply, halfShift]
  rw [lift, lift, h]
  refine smul_torusLift g _ fun i => ?_
  show 2 * (x i.castSucc + halfShift g i.castSucc) = 2 * x i.castSucc + _
  rw [halfShift_castSucc]
  split_ifs <;> ring

variable [IsManifold 𝓘(ℝ, ℂ) ∞ P]

theorem contMDiffAt_lift {p : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ E.lift p := by
  refine (RootData.isLocalDiffeomorph_proj (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ _).contMDiffAt_lift
    (RootData.isClosedEmbedding_val.isInducing.continuousAt_iff.2
      ((E.contMDiffAt_proj_lift hp).continuousAt.prodMk ?_)) (E.contMDiffAt_proj_lift hp)
  exact continuousAt_pi.2 fun i => by fun_prop

end SurfaceEnd

variable [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P] [SigmaCompactSpace P]

theorem finrank_complex_prod : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) = 4 := by simp

/-- **The product of a framed surface and a torus**, or rather the covering on which the coordinates
of the torus have square roots. -/
def torusPiece (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ) :
    Piece (Fin 2 → ℤˣ) pairTwist :=
  (torusRoots P).piece finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n))

/-- The projection of the covering to the product. -/
def torusBase (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ) :
    torusPiece n hv → P × FlatTorus 2 :=
  (torusRoots P).base finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n))

namespace SurfaceEnd

variable (E : SurfaceEnd v) (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- **The end of the product** with the torus is a torus end. -/
def torusEnd : TorusEnd (torusPiece n hv).frame (Fin 2 → ℤˣ) where
  toFun p := (torusRoots P).toPiece finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n)) (E.lift p)
  length _ := 1
  turn x := ringTurn (E.direction (x 2)) (torusPhase n (FlatTorus.proj (endTorus (0, x))))
  shift := halfShift
  length_pos _ := one_pos
  contDiff_turn := contDiff_ringTurn (E.contDiff_direction.comp (contDiff_apply ℝ ℝ 2))
    ((Manifold.FlatTorus.contDiff_torusPhase n).comp
      (endTorus.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  turn_mem x := ringTurn_mem (E.norm_direction _) (Manifold.FlatTorus.norm_torusPhase _ _)
  contMDiffOn_toFun p hp := ((RootData.toPiece _ _ _).contMDiff.contMDiffAt.comp p
    (E.contMDiffAt_lift hp)).contMDiffWithinAt
  mfderiv_toFun t x i ht := by
    have h1 := mfderiv_eq_sum_of_comp (w := endBasis i)
      (c := ringTurn (E.direction (x 2)) (torusPhase n (FlatTorus.proj (endTorus (0, x)))) i)
      (RootData.isLocalDiffeomorph_base _) (fun k => RootData.mfderiv_base_frame k _)
      (((RootData.toPiece (torusRoots P) finrank_complex_prod (isLocalFrameOn_stableFrame hv
        (isStableFrame_torusTangent n))).contMDiff.contMDiffAt.comp (t, x)
          (E.contMDiffAt_lift (p := (t, x)) ht)).mdifferentiableAt (by simp))
      (.of_forall fun p => RootData.base_toPiece _) ((E.mfderiv_proj_lift (p := (t, x)) ht _).trans ?_)
    · have h2 : (Fin.cons 1 fun _ => 1 : Fin 4 → ℝ) i = 1 := Fin.cases rfl (fun _ => rfl) i
      refine h1.trans ?_
      rw [h2, one_smul]
      rfl
    · rw [Function.comp_apply, RootData.base_toPiece]
      refine Eq.trans ?_ (sum_smul_stableFrame_torusTangent n _ _).symm
      obtain ⟨h2, h3, h4⟩ := ringTurn_endBasis (E.direction (x 2))
        (re_sq_add_im_sq_torusPhase n (FlatTorus.proj (endTorus (0, x)))) i
      exact Prod.ext (congrArg₂ (fun r s : ℝ => (r • v 0 _ + s • v 1 _ : ℂ)) h2 h3) h4
  toFun_eq_iff t t' x y ht ht' := by
    refine (RootData.toPiece _ _ _).injective.eq_iff.trans (E.lift_eq_iff.trans ?_)
    rw [E.toFun_eq_iff _ _ ht ht']
    refine ⟨fun ⟨⟨m, hm⟩, h⟩ => ?_, fun ⟨h, m, hm⟩ => ⟨⟨m 2, ?_⟩, fun i => ⟨m i.castSucc, hm _⟩⟩⟩
    · choose k hk using h
      refine ⟨by simpa [endPlane_apply] using congrArg Complex.re hm, ![k 0, k 1, m], fun i => ?_⟩
      fin_cases i
      exacts [hk 0, hk 1, by simpa [endPlane_apply] using congrArg Complex.im hm]
    · simp [endPlane_apply, Complex.ext_iff, h, hm 2]
  smul_toFun g t x ht :=
    ((torusRoots P).toPiece_smul _ _ g _).symm.trans (congrArg _ (E.smul_lift g t x))

theorem torusBase_torusEnd (p : ℝ × (Fin 3 → ℝ)) : torusBase n hv ((E.torusEnd n hv).toFun p) =
    (E.toFun (endPlane p), FlatTorus.proj (endTorus p)) :=
  RootData.base_toPiece _

end SurfaceEnd

/-- The ends `E k` of a surface are disjoint and make up the part of the surface where `τ` is
positive, and `τ` is the time on them. -/
structure IsSurfaceTime {κ : Type*} (τ : P → ℝ) (E : κ → SurfaceEnd v) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ τ
  height (k : κ) (s : ℂ) : 0 < s.re → τ ((E k).toFun s) = s.re
  exists_eq (p : P) : 0 < τ p → ∃ k s, s.re = τ p ∧ (E k).toFun s = p
  disjoint (k l : κ) (s s' : ℂ) : 0 < s.re → 0 < s'.re → (E k).toFun s = (E l).toFun s' → k = l

/-- **The ends of the product.** -/
theorem IsSurfaceTime.isTorusTime {κ : Type*} {τ : P → ℝ} {E : κ → SurfaceEnd v}
    (h : IsSurfaceTime τ E) (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ) :
    IsTorusTime (fun x => τ (torusBase n hv x).1) fun k => (E k).torusEnd n hv where
  contMDiff := h.contMDiff.comp (contMDiff_fst.comp RootData.contMDiff_base)
  smul g x := congrArg (fun w : P × FlatTorus 2 => τ w.1) (RootData.base_smul g x)
  height k t x ht :=
    (congrArg (fun w => τ w.1) ((E k).torusBase_torusEnd n hv (t, x))).trans (h.height k _ ht)
  exists_eq x hx := by
    obtain ⟨k, s, hs, hs'⟩ := h.exists_eq _ hx
    obtain ⟨y, hy⟩ := Manifold.FlatTorus.proj_surjective (torusBase n hv x).2
    have hs0 : 0 < s.re := hx.trans_eq hs.symm
    obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ℤˣ,
        g • ((E k).torusEnd n hv).toFun (s.re, ![y 0 / 2, y 1 / 2, s.im]) = x := by
      refine RootData.base_eq_iff.1 (((E k).torusBase_torusEnd n hv _).trans (Prod.ext hs'
        (Eq.trans (congrArg FlatTorus.proj (PiLp.ext fun i => ?_)) hy)))
      fin_cases i <;> simp [endTorus_apply] <;> ring
    rw [TorusEnd.smul_toFun _ _ _ _ hs0, hs] at hg
    exact ⟨k, _, hg⟩
  disjoint k l t x y ht hxy := h.disjoint k l (endPlane (t, x)) (endPlane (t, y)) ht ht
    (congrArg Prod.fst (((E k).torusBase_torusEnd n hv (t, x)).symm.trans
      ((congrArg (torusBase n hv) hxy).trans ((E l).torusBase_torusEnd n hv (t, y)))))

end FurtherProofs.PropertyP
