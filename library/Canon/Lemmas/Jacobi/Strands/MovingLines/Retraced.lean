/-
The iterated integrals of pieces on lines carried back and forth by a path of rotations.
-/
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Invariance.LineForm
import Canon.Lemmas.Jacobi.Strands.MovingLines.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lines on a retraced path of rotations

Let lines move rigidly by rotations `Q (φ u)`, up to the positive speed of their parameters.  In
the coordinates that move along, the form of a piece is linear in the angular velocity
`φ' (u) • Q⁻¹ Q'`, so its integral over the other coordinates is `φ' (u)` times a continuous
function of `φ u`.  An iterated integral is then a function of `φ` at the ends, and vanishes on a
nonempty list when `φ` returns.

## Main results

* `Jacobi.Strands.iterated_eq_zero_of_retraced`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.Strands

open Invariance (configVec)

section

variable {t s : ℕ}

/-- A rotation does not change the value of the direction forms. -/
theorem directionFormValue_rotation (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s)))
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : LinearMap.det R.toLinearMap = 1) (q : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3)) :
    D.directionFormValue T (fun v => R (q v)) (fun a v => R (w a v)) =
      D.directionFormValue T q w := by
  have hS : ∀ X A B, Manifold.solidAngleForm (R X) ![R A, R B] =
      Manifold.solidAngleForm X ![A, B] := fun X A B => by
    rw [Convergence.solidAngleForm_eq, Convergence.solidAngleForm_eq, R.norm_map]
    congr 1
    exact (Invariance.tripleDet_map R.toLinearMap X A B).trans (by rw [hR, one_mul])
  simp only [Diagram.directionFormValue, ← map_sub, hS]

/-- The value of the direction forms on the images of a basis is the determinant times that on the
basis. -/
theorem directionFormValue_comp (D : Diagram (Fin t) (Fin s))
    (q : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (P : Coord t s →ₗ[ℝ] Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (f : Coord t s →ₗ[ℝ] Coord t s) :
    D.directionFormValue D.edgeTails q (fun a => P (f (Pi.single a 1))) =
      LinearMap.det f * D.directionFormValue D.edgeTails q (fun a => P (Pi.single a 1)) := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  rw [Convergence.directionFormValue_eq_pairForm D hT, Convergence.directionFormValue_eq_pairForm D hT]
  set b := Pi.basisFun ℝ (HalfEdge (Fin t) (Fin s))
  set F := ((Convergence.pairForm (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT)
    (fun h => q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h))
      (Convergence.edgeVelocity D)).compLinearMap P) with hF
  have h1 : F (f ∘ b) = LinearMap.det f * F b := by
    conv_lhs => rw [F.eq_smul_basis_det b]
    rw [AlternatingMap.smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul, mul_comm]
  simp only [hF, AlternatingMap.compLinearMap_apply, b, Pi.basisFun_apply,
    Function.comp_def] at h1
  rw [h1]
  ring

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin 3)) (pos : Fin n → EuclideanSpace ℝ (Fin 3))
  (col : Fin s → Fin n) (root : Fin s)

/-- The points in the coordinates that move along. -/
def framePoint (z : Coord t s) : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  movingPoint (fun _ => e) (fun i _ => pos i) col root z

/-- The form at an angular velocity. -/
def frameForm (D : Diagram (Fin t) (Fin s))
    (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (z : Coord t s) : ℝ :=
  D.directionFormValue D.edgeTails (framePoint e pos col root z)
    (Function.update (fun a => fderiv ℝ (framePoint e pos col root) z (Pi.single a 1))
      (Sum.inr root) fun v => M (framePoint e pos col root z v))

theorem frameForm_add_smul (D : Diagram (Fin t) (Fin s))
    (M M' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (r : ℝ) (z : Coord t s) :
    frameForm e pos col root D (r • M + M') z =
      r * frameForm e pos col root D M z + frameForm e pos col root D M' z := by
  set q := framePoint e pos col root z
  have hT := Invariance.isEdgeDirection_edgeTails D
  simp only [frameForm, Convergence.directionFormValue_eq_pairForm D hT]
  have h : (fun v => (r • M + M') (q v)) = r • (fun v => M (q v)) + fun v => M' (q v) :=
    funext fun v => by simp
  rw [h, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, smul_eq_mul]
  ring

theorem framePoint_add_root (z : Coord t s) (r : ℝ) :
    framePoint e pos col root (z + r • Pi.single (Sum.inr root) 1) =
      framePoint e pos col root z := by
  funext v
  rcases v with i | l
  · ext k
    simp [framePoint, movingPoint]
  · rcases eq_or_ne l root with rfl | h
    · simp [framePoint, movingPoint, height]
    · simp [framePoint, movingPoint, height, coordinate, h]

theorem differentiable_height (l : Fin s) :
    Differentiable ℝ fun z : Coord t s => height root l z := by
  rcases eq_or_ne l root with rfl | h
  · simp [height]
  · simp only [height, if_neg h, coordinate]
    exact differentiable_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (Sum.inr l)

theorem differentiable_vertexPoint (i : Fin t) :
    Differentiable ℝ fun z : Coord t s =>
      (WithLp.toLp 2 fun k => z (Sum.inl (i, k)) : EuclideanSpace ℝ (Fin 3)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.differentiable.comp
    (differentiable_pi.2 fun k => differentiable_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (Sum.inl (i, k)))

theorem differentiable_framePoint :
    Differentiable ℝ (framePoint (t := t) e pos col root) := by
  refine differentiable_pi.2 fun v => ?_
  rcases v with i | l
  · exact differentiable_vertexPoint i
  · exact (differentiable_const _).add ((differentiable_height root l).smul_const e)

/-- Along the parameter the frame stands still. -/
theorem fderiv_framePoint_root (z : Coord t s) :
    fderiv ℝ (framePoint e pos col root) z (Pi.single (Sum.inr root) 1) = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => z + r • (Pi.single (Sum.inr root) 1 : Coord t s))
      (Pi.single (Sum.inr root) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z
  refine ((differentiable_framePoint e pos col root z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (f := fun r : ℝ => z + r • (Pi.single (Sum.inr root) 1 : Coord t s)) h1 (by simp)).unique ?_
  refine (hasDerivAt_const (0 : ℝ) (framePoint e pos col root z)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun r => framePoint_add_root e pos col root z r

theorem frameForm_update_root (D : Diagram (Fin t) (Fin s))
    (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (z : Coord t s) (r : ℝ) :
    frameForm e pos col root D M (Function.update z (Sum.inr root) r) =
      frameForm e pos col root D M z := by
  set k : HalfEdge (Fin t) (Fin s) := Sum.inr root with hk
  have hz : Function.update z k r = z + (r - z k) • (Pi.single k 1 : Coord t s) := by
    funext a
    rcases eq_or_ne a (Sum.inr root) with rfl | h <;> simp [*]
  have hd : fderiv ℝ (framePoint e pos col root) (z + (r - z k) • (Pi.single k 1 : Coord t s)) =
      fderiv ℝ (framePoint e pos col root) z := by
    rw [← fderiv_comp_add_right]
    congr 1
    exact funext fun y => framePoint_add_root e pos col root y _
  unfold frameForm
  rw [← hk, hz, hd, framePoint_add_root]

variable (Q : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ g : ℝ → ℝ)

/-- The configuration with given coordinates that move along. -/
def frameChart (z : Coord t s) : Coord t s :=
  configVec
    (fun l => if l = root then z (Sum.inr l) else z (Sum.inr l) / g (z (Sum.inr root)),
      fun i => Q (φ (z (Sum.inr root))) (WithLp.toLp 2 fun k => z (Sum.inl (i, k))))

theorem frameChart_root (z : Coord t s) :
    frameChart root Q φ g z (Sum.inr root) = z (Sum.inr root) := by
  simp [frameChart, Invariance.configVec_inr]

theorem height_frameChart (z : Coord t s) (l : Fin s) :
    height root l (frameChart root Q φ g z) = height root l z / g (z (Sum.inr root)) := by
  rcases eq_or_ne l root with rfl | h
  · simp [height]
  · simp [height, coordinate, frameChart, Invariance.configVec_inr, h]

variable {T : ℝ → EuclideanSpace ℝ (Fin 3)} {A : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The points of the configuration are the frame's points carried by the rotation. -/
theorem movingPoint_frameChart (z : Coord t s) (hg : g (z (Sum.inr root)) ≠ 0)
    (hT : T (z (Sum.inr root)) = g (z (Sum.inr root)) • Q (φ (z (Sum.inr root))) e)
    (hA : ∀ i, A i (z (Sum.inr root)) = Q (φ (z (Sum.inr root))) (pos i)) :
    movingPoint T A col root (frameChart root Q φ g z) =
      fun v => Q (φ (z (Sum.inr root))) (framePoint e pos col root z v) := by
  funext v
  rcases v with i | l
  · refine PiLp.ext fun k => ?_
    simp [movingPoint, framePoint, frameChart, Invariance.configVec_inl]
  · simp only [movingPoint, framePoint, Sum.elim_inr, height_frameChart, frameChart_root, hA, hT,
      map_add, map_smul, smul_smul, div_mul_cancel₀ _ hg]

theorem frameChart_invFun (x : Coord t s) (hg : g (x (Sum.inr root)) ≠ 0) :
    frameChart root Q φ g (configVec
      (fun l => if l = root then x (Sum.inr l) else x (Sum.inr l) * g (x (Sum.inr root)),
        fun i => (Q (φ (x (Sum.inr root)))).symm (WithLp.toLp 2 fun k => x (Sum.inl (i, k))))) =
      x := by
  funext a
  rcases a with ⟨i, k⟩ | l
  · simp [frameChart, Invariance.configVec_inl, Invariance.configVec_inr]
  · rcases eq_or_ne l root with rfl | h <;>
      simp [frameChart, Invariance.configVec_inr, *]

/-- The chart is injective where the speed is not zero. -/
theorem injOn_frameChart {U : Set ℝ} (hg : ∀ u ∈ U, g u ≠ 0) :
    InjOn (frameChart (t := t) root Q φ g) {z | z (Sum.inr root) ∈ U} := by
  intro z hz z' _ h
  have hu : z' (Sum.inr root) = z (Sum.inr root) := by
    simpa [frameChart_root] using (congrFun h (Sum.inr root)).symm
  funext a
  rcases a with ⟨i, k⟩ | l
  · have h' := congrArg (fun x : Coord t s =>
      (WithLp.toLp 2 fun m => x (Sum.inl (i, m)) : EuclideanSpace ℝ (Fin 3))) h
    simp only [frameChart, Invariance.configVec_inl, WithLp.toLp_ofLp, hu] at h'
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p k) ((Q _).injective h')
  · have h' := congrFun h (Sum.inr l)
    rcases eq_or_ne l root with rfl | hl
    · exact hu.symm
    · simpa [frameChart, Invariance.configVec_inr, hl, hu, hg _ hz] using h'

variable {Q φ g}

/-- **The form in the coordinates that move along.** -/
theorem exists_hasFDerivAt_frameChart (D : Diagram (Fin t) (Fin s))
    (hQ : ContDiff ℝ 1 fun c =>
      (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hdet : ∀ c, LinearMap.det (Q c).toLinearMap = 1) {z : Coord t s} {U : Set ℝ} (hU : IsOpen U)
    (hz : z (Sum.inr root) ∈ U) (hφ : DifferentiableOn ℝ φ U) (hg : DifferentiableOn ℝ g U)
    (hg0 : ∀ u ∈ U, 0 < g u) (hT : ∀ u ∈ U, T u = g u • Q (φ u) e)
    (hA : ∀ i, ∀ u ∈ U, A i u = Q (φ u) (pos i)) :
    ∃ Γ' : Coord t s →L[ℝ] Coord t s, HasFDerivAt (frameChart root Q φ g) Γ' z ∧ 0 < Γ'.det ∧
      Γ'.det * movingDensity T A col root D (frameChart root Q φ g z) =
        frameForm e pos col root D (deriv φ (z (Sum.inr root)) •
          ((Q (φ (z (Sum.inr root)))).symm :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
            (deriv (fun c => (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
              (φ (z (Sum.inr root))))) z := by
  set k : HalfEdge (Fin t) (Fin s) := Sum.inr root with hk
  set u := z k with hu
  set Qf := fun c => (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with hQf
  have hφu : DifferentiableAt ℝ φ u := (hφ u hz).differentiableAt (hU.mem_nhds hz)
  have hgu : DifferentiableAt ℝ g u := (hg u hz).differentiableAt (hU.mem_nhds hz)
  have hg0u : 0 < g u := hg0 u hz
  have hproj : DifferentiableAt ℝ (fun z : Coord t s => z k) z :=
    differentiableAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) k z
  have hrot : DifferentiableAt ℝ (fun z : Coord t s => Qf (φ (z k))) z :=
    ((hQ.differentiable one_ne_zero) _).comp z (hφu.comp z hproj)
  have hdiff : DifferentiableAt ℝ (frameChart root Q φ g) z := by
    refine configVec.differentiableAt.comp z (DifferentiableAt.prodMk
      (differentiableAt_pi.2 fun l => ?_) (differentiableAt_pi.2 fun i => ?_))
    · split_ifs
      · exact differentiableAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (Sum.inr l) z
      · have hgz : DifferentiableAt ℝ (fun w : Coord t s => g (w k)) z := hgu.comp z hproj
        simp only [div_eq_mul_inv]
        exact (differentiableAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (Sum.inr l) z).mul
          (hgz.inv hg0u.ne')
    · exact hrot.clm_apply (differentiable_vertexPoint i z)
  set Γ' := fderiv ℝ (frameChart root Q φ g) z with hΓ'
  have hΓ : HasFDerivAt (frameChart root Q φ g) Γ' z := hdiff.hasFDerivAt
  -- off the parameter the chart is linear
  set S₀ : Convergence.Config t s →ₗ[ℝ] Convergence.Config t s :=
    (LinearMap.pi fun l => ((if l = root then 1 else (g u)⁻¹) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp
      (LinearMap.proj l)).prodMap
      (LinearMap.pi fun i => (Q (φ u)).toLinearMap.comp (LinearMap.proj i))
  set ev : Convergence.Config t s ≃ₗ[ℝ] Coord t s := configVec.toLinearEquiv
  set S : Coord t s →ₗ[ℝ] Coord t s := ev.toLinearMap ∘ₗ S₀ ∘ₗ ev.symm.toLinearMap
  have hSdet : 0 < LinearMap.det S := by
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
    refine mul_pos (Finset.prod_pos fun l _ => ?_) (Finset.prod_pos fun i _ => by
      rw [hdet]; exact one_pos)
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
    split_ifs <;> positivity
  have hSk : ∀ ξ, S ξ k = ξ k := fun ξ => by
    simp [S, S₀, ev, hk, Invariance.configVec, Invariance.configVecLinear]
  have hline : ∀ ξ : Coord t s, ξ k = 0 → Γ' ξ = S ξ := fun ξ hξ => by
    have h1 : HasDerivAt (fun r : ℝ => z + r • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add z
    refine (hΓ.comp_hasDerivAt_of_eq (0 : ℝ) (f := fun r : ℝ => z + r • ξ) h1 (by simp)).unique ?_
    have e1 : ∀ r : ℝ, frameChart root Q φ g (z + r • ξ) =
        frameChart root Q φ g z + r • S ξ := fun r => by
      have hzr : (z + r • ξ) (Sum.inr root) = u := by simp [← hk, hξ, hu]
      funext a
      rcases a with ⟨i, m⟩ | l
      · have hsplit : (WithLp.toLp 2 fun m => (z + r • ξ) (Sum.inl (i, m)) :
            EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (fun m => z (Sum.inl (i, m))) +
            r • WithLp.toLp 2 (fun m => ξ (Sum.inl (i, m))) := by
          ext m; simp
        have hSi : S ξ (Sum.inl (i, m)) =
            Q (φ u) (WithLp.toLp 2 fun m => ξ (Sum.inl (i, m))) m := by
          simp [S, S₀, ev, Invariance.configVec, Invariance.configVecLinear]
        simp only [frameChart, Invariance.configVec_inl, Pi.add_apply, Pi.smul_apply, hSi, smul_eq_mul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsplit hzr
        rw [hsplit, hzr, map_add, map_smul]
        simp [hu, hk]
      · rcases eq_or_ne l root with rfl | hl
        · simp [frameChart, S, S₀, ev, Invariance.configVec,
            Invariance.configVecLinear]
        · simp [frameChart, hzr, hl, S, S₀, ev, Invariance.configVec,
            Invariance.configVecLinear, hu, hk]
          field_simp
    have h2 : HasDerivAt (fun r : ℝ => frameChart root Q φ g z + r • S ξ) (S ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (S ξ)).const_add (frameChart root Q φ g z)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall e1)
  set v := Γ' (Pi.single k 1) - S (Pi.single k 1)
  have hfac : Γ'.toLinearMap = LinearMap.transvection (LinearMap.proj k) v ∘ₗ S := by
    refine LinearMap.ext fun ξ => ?_
    have h := hline (ξ - ξ k • Pi.single k 1) (by simp)
    simp only [map_sub, map_smul] at h
    simp only [LinearMap.comp_apply, LinearMap.transvection.apply, LinearMap.proj_apply, hSk, v,
      ContinuousLinearMap.coe_coe]
    rw [sub_eq_iff_eq_add.1 h, smul_sub]
    abel
  have hvk : v k = 0 := by
    have h1 : HasDerivAt (fun r : ℝ => z + r • (Pi.single k 1 : Coord t s)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z
    have h2 := hasDerivAt_pi.1 (hΓ.comp_hasDerivAt_of_eq (0 : ℝ)
      (f := fun r : ℝ => z + r • (Pi.single k 1 : Coord t s)) h1 (by simp)) k
    have h3 : HasDerivAt (fun r : ℝ => frameChart root Q φ g (z + r • Pi.single k 1) k) 1 0 := by
      simpa [hk, frameChart_root] using (hasDerivAt_id (0 : ℝ)).const_add (z k)
    simp [v, h2.unique h3, hSk]
  have hpos : 0 < Γ'.det := by
    change 0 < LinearMap.det Γ'.toLinearMap
    rw [hfac, LinearMap.det_comp, LinearMap.transvection.det, LinearMap.proj_apply, hvk, add_zero,
      one_mul]
    exact hSdet
  refine ⟨Γ', hΓ, hpos, ?_⟩
  -- the velocities
  set x := frameChart root Q φ g z with hx
  set q := framePoint e pos col root z with hq
  have hpoint : ∀ᶠ w in 𝓝 z, movingPoint T A col root (frameChart root Q φ g w) =
      fun v => Qf (φ (w k)) (framePoint e pos col root w v) := by
    filter_upwards [(continuous_apply k).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)] with w hw
    exact movingPoint_frameChart e pos col root Q φ g w (hg0 _ hw).ne' (hT _ hw) fun i => hA i _ hw
  have hmov : DifferentiableAt ℝ (movingPoint (t := t) T A col root) x := by
    have hxk : x k = u := frameChart_root root Q φ g z
    have hTu : DifferentiableAt ℝ T u :=
      (hgu.smul (((hQ.differentiable one_ne_zero _).comp u hφu).clm_apply
        (differentiableAt_const e))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hz) fun w hw => hT w hw)
    have hAu : ∀ i, DifferentiableAt ℝ (A i) u := fun i =>
      (((hQ.differentiable one_ne_zero _).comp u hφu).clm_apply
        (differentiableAt_const (pos i))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hz) fun w hw => hA i w hw)
    have hev : DifferentiableAt ℝ (fun y : Coord t s => y k) x :=
      differentiableAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) k x
    refine differentiableAt_pi.2 fun v => ?_
    rcases v with i | l
    · exact differentiable_vertexPoint i x
    · exact ((hxk ▸ hAu (col l)).comp x hev).add
        ((differentiable_height root l x).smul ((hxk ▸ hTu).comp x hev))
  set P' := fderiv ℝ (movingPoint T A col root) x
  have hchain := (hmov.hasFDerivAt.comp z hΓ).congr_of_eventuallyEq
    (hpoint.mono fun w hw => hw.symm)
  have hvel : (fun a => P' (Γ' (Pi.single a 1))) = fun a v => Q (φ u)
      (Function.update (fun a => fderiv ℝ (framePoint e pos col root) z (Pi.single a 1)) k
        (fun v => (deriv φ u • ((Q (φ u)).symm :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
            (deriv Qf (φ u))) (q v)) a v) := by
    funext a v
    have hc : HasFDerivAt (fun w : Coord t s => Qf (φ (w k)))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).smulRight
          (deriv φ u • deriv Qf (φ u))) z := by
      have h1 := ((hQ.differentiable one_ne_zero _).hasDerivAt.scomp u hφu.hasDerivAt)
      have h2 := h1.hasFDerivAt.comp z
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) k z)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
      simp
    have hq' := hasFDerivAt_pi'.1 (differentiable_framePoint e pos col root z).hasFDerivAt v
    have hR := hc.clm_apply hq'
    have h := DFunLike.congr_fun ((hasFDerivAt_pi'.1 hchain v).unique hR) (Pi.single a 1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply] at h
    rw [h]
    rcases eq_or_ne a k with rfl | ha
    · simp [Qf, hq, hk, fderiv_framePoint_root]
    · simp [Qf, ha, hu]
  have key := directionFormValue_comp D (movingPoint T A col root x) P'.toLinearMap Γ'.toLinearMap
  simp only [ContinuousLinearMap.coe_coe, hvel] at key
  rw [movingDensity, frameForm]
  refine key.symm.trans ?_
  rw [hx, hpoint.self_of_nhds]
  exact directionFormValue_rotation D D.edgeTails (Q (φ u)) (hdet _) q _

end

/-- The value of the integral over the coordinates other than the parameter. -/
theorem exists_movingPiece_value {n : ℕ} {T : ℝ → EuclideanSpace ℝ (Fin 3)}
    {A : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {J : Set ℝ} {a b : ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {φ g : ℝ → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} {pos : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hQ : ContDiff ℝ 1 fun c =>
      (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hdet : ∀ c, LinearMap.det (Q c).toLinearMap = 1) (hφ : DifferentiableOn ℝ φ (Ioo a b))
    (hg : DifferentiableOn ℝ g (Ioo a b)) (hg0 : ∀ u ∈ Ioo a b, 0 < g u)
    (hT : ∀ u ∈ Ioo a b, T u = g u • Q (φ u) e)
    (hA : ∀ i, ∀ u ∈ Ioo a b, A i u = Q (φ u) (pos i)) (hJ : Ioo a b ⊆ J)
    (P : Piece n) (hint : Integrable (movingPieceDensity T A J P)) :
    ∃ G : ℝ → ℝ, Continuous G ∧
      IntegrableOn (fun u => deriv φ u * G (φ u)) (Ioo a b) ∧
      ∀ ψ : ℝ → ℝ, Continuous ψ → (∃ C, ∀ u, |ψ u| ≤ C) → ∀ c, a ≤ c →
        ∫ x in {x | movingPieceParameter P x ∈ Ioo c b},
            movingPieceDensity T A J P x * ψ (movingPieceParameter P x) =
          ∫ u in Ioo c b, deriv φ u * G (φ u) * ψ u := by
  set k : HalfEdge (Fin P.t) (Fin (P.s + 1)) := Sum.inr 0 with hk
  set Ω : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun c =>
    ((Q c).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (deriv (fun c => (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) c) with hΩ
  have hΩc : Continuous Ω := by
    have h1 : Continuous fun c =>
        ((Q c).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      have h := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 3))).continuous.comp hQ.continuous
      simpa [Function.comp_def] using h
    exact h1.clm_comp (hQ.continuous_deriv le_rfl)
  -- the parameter and the other coordinates
  set R := {h : HalfEdge (Fin P.t) (Fin (P.s + 1)) // ¬h = k} → ℝ
  set E : Coord P.t (P.s + 1) ≃ᵐ ℝ × R :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : HalfEdge (Fin P.t) (Fin (P.s + 1)) => ℝ)
      (· = k)).trans
      ((MeasurableEquiv.funUnique {h // h = k} ℝ).prodCongr (MeasurableEquiv.refl _)) with hE
  have hEmp : MeasurePreserving E := by
    rw [hE, MeasurableEquiv.coe_trans]
    refine MeasurePreserving.comp ?_ (volume_preserving_piEquivPiSubtypeProd
      (fun _ : HalfEdge (Fin P.t) (Fin (P.s + 1)) => ℝ) fun h => h = k)
    convert (volume_preserving_funUnique {h // h = k} ℝ).prod
      (MeasurePreserving.id (volume : Measure R)) using 1
    · funext x
      rfl
    · rw [Measure.volume_eq_prod]
      congr 3
      exact Subsingleton.elim _ _
    · rfl
  have hE1 : ∀ x, (E x).1 = x k := fun x => rfl
  have hEs : ∀ y : R, ∀ x, (E x).2 = y → Function.update x k 0 = E.symm (0, y) := fun y x hy => by
    apply E.injective
    rw [E.apply_symm_apply]
    refine Prod.ext ?_ (funext fun h => ?_)
    · rw [hE1, Function.update_self]
    · rw [← hy]
      exact Function.update_of_ne h.2 _ _
  set F := fun (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (y : R) =>
    frameForm e pos P.col 0 P.graph M (E.symm (0, y)) with hF
  set D' : Set R := {y | ∀ l l', P.col l = P.col l' → l < l' →
    height 0 l (E.symm (0, y)) < height 0 l' (E.symm (0, y))} with hD'
  have hD'm : MeasurableSet D' := by
    have h : D' = (fun y : R => E.symm (0, y)) ⁻¹'
        movingDomain (t := P.t) P.col 0 univ := by
      ext y; simp [hD', movingDomain]
    rw [h]
    exact (measurableSet_movingDomain _ _ MeasurableSet.univ).preimage
      (E.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hheight : ∀ (x : Coord P.t (P.s + 1)) r l,
      height 0 l (Function.update x k r) = height 0 l x := fun x r l => by
    rcases eq_or_ne l 0 with rfl | h
    · simp [height]
    · simp [height, coordinate, h, hk]
  set s : ℝ → Set (Coord P.t (P.s + 1)) := fun c =>
    {z | z k ∈ Ioo c b ∧ ∀ l l', P.col l = P.col l' → l < l' →
      height 0 l z < height 0 l' z} with hs
  have hsE : ∀ c, s c = E ⁻¹' (Ioo c b ×ˢ D') := fun c => by
    ext x
    simp [hs, hD', hE1, ← hEs _ x rfl, hheight]
  have hsm : ∀ c, MeasurableSet (s c) := fun c => by
    rw [hsE]; exact (measurableSet_Ioo.prod hD'm).preimage E.measurable
  -- the form on the coordinates that move along
  have hkey : ∀ c, a ≤ c → ∀ z ∈ s c, ∃ Γ' : Coord P.t (P.s + 1) →L[ℝ] Coord P.t (P.s + 1),
      HasFDerivAt (frameChart 0 Q φ g) Γ' z ∧
        |Γ'.det| * movingPieceDensity T A J P (frameChart 0 Q φ g z) =
          F (deriv φ (z k) • Ω (φ (z k))) (E z).2 := by
    intro c hc z hz
    have hzab : z k ∈ Ioo a b := ⟨hc.trans_lt hz.1.1, hz.1.2⟩
    obtain ⟨Γ', h1, h2, h3⟩ := exists_hasFDerivAt_frameChart e pos P.col 0 P.graph hQ hdet
      isOpen_Ioo hzab hφ hg hg0 hT hA (z := z) (T := T) (A := A)
    refine ⟨Γ', h1, ?_⟩
    have hdom : frameChart 0 Q φ g z ∈ movingDomain P.col 0 J := by
      refine ⟨by rw [frameChart_root]; exact hJ hzab, fun l l' hl hll' => ?_⟩
      rw [height_frameChart, height_frameChart]
      exact div_lt_div_of_pos_right (hz.2 l l' hl hll') (hg0 _ hzab)
    rw [movingPieceDensity, indicator_of_mem hdom, abs_of_pos h2, h3, hF]
    dsimp only
    rw [← hEs _ z rfl, frameForm_update_root]
  have himage : ∀ c, a ≤ c → frameChart 0 Q φ g '' s c = s c := fun c hc => by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun x hx => ?_
    · refine ⟨by rw [frameChart_root]; exact hz.1, fun l l' hl hll' => ?_⟩
      rw [height_frameChart, height_frameChart]
      exact div_lt_div_of_pos_right (hz.2 l l' hl hll') (hg0 _ ⟨hc.trans_lt hz.1.1, hz.1.2⟩)
    · have hg' := hg0 _ ⟨hc.trans_lt hx.1.1, hx.1.2⟩
      refine ⟨_, ⟨?_, fun l l' hl hll' => ?_⟩, frameChart_invFun 0 Q φ g x hg'.ne'⟩
      · simpa [hk, Invariance.configVec_inr] using hx.1
      · have hh : ∀ i, height 0 i (configVec
            (fun l => if l = 0 then x (Sum.inr l) else x (Sum.inr l) * g (x (Sum.inr 0)),
              fun i => (Q (φ (x (Sum.inr 0)))).symm
                (WithLp.toLp 2 fun m => x (Sum.inl (i, m))))) =
            height 0 i x * g (x (Sum.inr 0)) := fun i => by
          rcases eq_or_ne i 0 with rfl | h <;>
            simp [height, coordinate, Invariance.configVec_inr, *]
        rw [hh, hh]
        exact mul_lt_mul_of_pos_right (hx.2 l l' hl hll') hg'
  have hinj : ∀ c, a ≤ c → InjOn (frameChart 0 Q φ g) (s c) := fun c hc =>
    (injOn_frameChart 0 Q φ g (U := Ioo a b) fun u hu => (hg0 u hu).ne').mono
      fun z hz => (⟨hc.trans_lt hz.1.1, hz.1.2⟩ : z k ∈ Ioo a b)
  have hcov : ∀ ψ : ℝ → ℝ, ∀ c, a ≤ c →
      (IntegrableOn (fun x => movingPieceDensity T A J P x * ψ (x k)) (s c) →
        IntegrableOn (fun q : ℝ × R => F (deriv φ q.1 • Ω (φ q.1)) q.2 * ψ q.1)
          (Ioo c b ×ˢ D')) ∧
      ∫ x in s c, movingPieceDensity T A J P x * ψ (x k) =
        ∫ q in Ioo c b ×ˢ D', F (deriv φ q.1 • Ω (φ q.1)) q.2 * ψ q.1 := by
    intro ψ c hc
    choose Γ' hΓ' hden using hkey c hc
    classical
    set f' : Coord P.t (P.s + 1) → (Coord P.t (P.s + 1) →L[ℝ] Coord P.t (P.s + 1)) :=
      fun z => if h : z ∈ s c then Γ' z h else 0 with hf'
    have hd : ∀ z ∈ s c, HasFDerivWithinAt (frameChart 0 Q φ g) (f' z) (s c) z := fun z hz => by
      simp only [hf', dif_pos hz]
      exact (hΓ' z hz).hasFDerivWithinAt
    have hval : EqOn (fun z => |(f' z).det| •
        (movingPieceDensity T A J P (frameChart 0 Q φ g z) * ψ (frameChart 0 Q φ g z k)))
        ((fun q : ℝ × R => F (deriv φ q.1 • Ω (φ q.1)) q.2 * ψ q.1) ∘ E) (s c) := fun z hz => by
      have e : frameChart 0 Q φ g z k = z k := frameChart_root 0 Q φ g z
      simp only [hf', dif_pos hz, smul_eq_mul, ← mul_assoc, hden z hz, Function.comp_apply, hE1, e]
    refine ⟨fun hi => ?_, ?_⟩
    · rw [← hEmp.integrableOn_comp_preimage E.measurableEmbedding, ← hsE]
      refine (IntegrableOn.congr_fun ?_ hval (hsm c))
      refine (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hsm c) hd (hinj c hc)
        fun x => movingPieceDensity T A J P x * ψ (x k)).1 ?_
      rwa [himage c hc]
    · conv_lhs => rw [← himage c hc]
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hsm c) hd (hinj c hc),
        setIntegral_congr_fun (hsm c) hval, hsE]
      exact hEmp.setIntegral_preimage_emb E.measurableEmbedding
        (fun q : ℝ × R => F (deriv φ q.1 • Ω (φ q.1)) q.2 * ψ q.1) (Ioo c b ×ˢ D')
  -- the integral over the other coordinates is linear in the angular velocity
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {M | IntegrableOn (F M) D'}
      zero_mem' := by
        have h : F 0 = 0 := funext fun y => by
          have := frameForm_add_smul e pos P.col 0 P.graph 0 0 1 (E.symm (0, y))
          simp only [one_smul, add_zero, one_mul] at this
          simp only [hF, Pi.zero_apply]
          linarith
        show IntegrableOn (F 0) D'
        rw [h]
        exact integrableOn_zero
      add_mem' := fun {M M'} hM hM' => by
        have h : F (M + M') = F M + F M' := funext fun y => by
          have := frameForm_add_smul e pos P.col 0 P.graph M M' 1 (E.symm (0, y))
          simpa [hF] using this
        show IntegrableOn (F (M + M')) D'
        rw [h]
        exact hM.add hM'
      smul_mem' := fun r M hM => by
        have h : F (r • M) = r • F M := funext fun y => by
          have h0 := frameForm_add_smul e pos P.col 0 P.graph 0 0 1 (E.symm (0, y))
          simp only [one_smul, add_zero, one_mul] at h0
          have := frameForm_add_smul e pos P.col 0 P.graph M 0 r (E.symm (0, y))
          simp only [add_zero] at this
          simp only [hF, Pi.smul_apply, smul_eq_mul]
          linarith
        show IntegrableOn (F (r • M)) D'
        rw [h]
        exact hM.smul r }
  let ℓ₀ : W →ₗ[ℝ] ℝ :=
    { toFun := fun M => ∫ y in D', F M.1 y
      map_add' := fun M M' => by
        rw [← integral_add M.2 M'.2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simpa [hF] using frameForm_add_smul e pos P.col 0 P.graph M.1 M'.1 1 (E.symm (0, y))
      map_smul' := fun r M => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have h0 := frameForm_add_smul e pos P.col 0 P.graph 0 0 1 (E.symm (0, y))
        simp only [one_smul, add_zero, one_mul] at h0
        have h := frameForm_add_smul e pos P.col 0 P.graph M.1 0 r (E.symm (0, y))
        simp only [add_zero] at h
        simp only [hF, Submodule.coe_smul]
        linarith }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend ℓ₀
  refine ⟨fun c => ℓ (Ω c), (ℓ.continuous_of_finiteDimensional).comp hΩc, ?_⟩
  -- the set of integration of the density
  have hbody : ∀ ψ : ℝ → ℝ, ∀ c, a ≤ c →
      ∫ x in {x | movingPieceParameter P x ∈ Ioo c b},
          movingPieceDensity T A J P x * ψ (movingPieceParameter P x) =
        ∫ x in s c, movingPieceDensity T A J P x * ψ (x k) := by
    intro ψ c hc
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((measurable_pi_apply k) measurableSet_Ioo) (fun x hx => hx.1) fun x hx => ?_
    rw [movingPieceDensity, indicator_of_notMem fun h => hx.2 ⟨hx.1, h.2⟩, zero_mul]
  have hfib : ∀ᵐ u ∂volume.restrict (Ioo a b),
      IntegrableOn (F (deriv φ u • Ω (φ u))) D' ∧
        ∫ y in D', F (deriv φ u • Ω (φ u)) y = deriv φ u * ℓ (Ω (φ u)) := by
    have hi := (hcov (fun _ => 1) a le_rfl).1 (by simpa using hint.integrableOn)
    simp only [mul_one, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    filter_upwards [hi.prod_right_ae] with u hu
    refine ⟨hu, ?_⟩
    have h := DFunLike.congr_fun hℓ (⟨deriv φ u • Ω (φ u), hu⟩ : W)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_smul, smul_eq_mul] at h
    exact h.symm
  refine ⟨?_, fun ψ hψ hψb c hc => ?_⟩
  · have hi := (hcov (fun _ => 1) a le_rfl).1 (by simpa using hint.integrableOn)
    simp only [mul_one, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left.congr (hfib.mono fun u hu => hu.2)
  · obtain ⟨C, hC⟩ := hψb
    have hi : IntegrableOn (fun x => movingPieceDensity T A J P x * ψ (x k)) (s c) :=
      (hint.mul_bdd (c := C) ((hψ.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable)
        (Eventually.of_forall fun x => by simpa using hC (x k))).integrableOn
    have hi' := (hcov ψ c hc).1 hi
    rw [hbody ψ c hc, (hcov ψ c hc).2, Measure.volume_eq_prod, setIntegral_prod _ hi']
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hfib] with u hu huc
    rw [integral_mul_const, (hu ⟨hc.trans_lt huc.1, huc.2⟩).2]

/-- **Nothing remains on a retraced path.**  If lines are carried by the rotations `Q (φ u)`, up to
the speed `g u` of their parameters, and `φ` takes one value at both ends of an interval, the
iterated integrals of nonempty lists of pieces over the interval vanish. -/
theorem iterated_eq_zero_of_retraced {n : ℕ} {T : ℝ → EuclideanSpace ℝ (Fin 3)}
    {A : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {J : Set ℝ} {a b : ℝ}
    {Q : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {φ g : ℝ → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} {pos : Fin n → EuclideanSpace ℝ (Fin 3)} (hab : a ≤ b)
    (hQ : ContDiff ℝ 1 fun c =>
      (Q c : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hdet : ∀ c, LinearMap.det (Q c).toLinearMap = 1) (hφc : ContinuousOn φ (Icc a b))
    (hφ : DifferentiableOn ℝ φ (Ioo a b)) (hφab : φ a = φ b)
    (hg : DifferentiableOn ℝ g (Ioo a b)) (hg0 : ∀ u ∈ Ioo a b, 0 < g u)
    (hT : ∀ u ∈ Ioo a b, T u = g u • Q (φ u) e)
    (hA : ∀ i, ∀ u ∈ Ioo a b, A i u = Q (φ u) (pos i)) (hJ : Ioo a b ⊆ J)
    (h : IsDensityFamily (movingPieceDensity T A J) movingPieceParameter)
    {L : List (Piece n)} (hL : L ≠ []) :
    iterated (movingPieceDensity T A J) movingPieceParameter L a b = 0 := by
  suffices hind : ∀ L : List (Piece n), ∃ H : ℝ → ℝ, Continuous H ∧ (L ≠ [] → H (φ b) = 0) ∧
      ∀ c ∈ Icc a b, iterated (movingPieceDensity T A J) movingPieceParameter L c b = H (φ c) by
    obtain ⟨H, -, h0, hH⟩ := hind L
    rw [hH a ⟨le_rfl, hab⟩, hφab, h0 hL]
  intro L
  induction L with
  | nil => exact ⟨fun _ => 1, continuous_const, fun h' => absurd rfl h', fun c _ => rfl⟩
  | cons P L ih =>
    obtain ⟨H, hH, -, hHv⟩ := ih
    obtain ⟨G, hG, hGi, hGv⟩ :=
      exists_movingPiece_value hQ hdet hφ hg hg0 hT hA hJ P (h.integrable P)
    set ψ := fun u => iterated (movingPieceDensity T A J) movingPieceParameter L u b
    have hψ : Continuous ψ :=
      (continuous_iterated h L).comp (continuous_id.prodMk continuous_const)
    have hGH : Continuous fun x => G x * H x := hG.mul hH
    refine ⟨fun x => -∫ y in (φ b)..x, G y * H y,
      (intervalIntegral.continuous_primitive (fun _ _ => hGH.intervalIntegrable _ _) _).neg,
      fun _ => by simp, fun c hc => ?_⟩
    rw [iterated, hGv ψ hψ ⟨_, fun u => abs_iterated_le h L u b⟩ c hc.1]
    have hset : ∫ u in Ioo c b, deriv φ u * G (φ u) * ψ u =
        ∫ u in c..b, deriv φ u * (G (φ u) * H (φ u)) := by
      rw [intervalIntegral.integral_of_le hc.2, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      simp only [ψ, hHv u ⟨hc.1.trans hu.1.le, hu.2.le⟩, mul_assoc]
    have hder : ∀ u ∈ Ioo c b, HasDerivAt (fun u => ∫ y in (φ b)..φ u, G y * H y)
        (deriv φ u * (G (φ u) * H (φ u))) u := fun u hu => by
      have hu' : u ∈ Ioo a b := ⟨hc.1.trans_lt hu.1, hu.2⟩
      have h1 := (hGH.integral_hasStrictDerivAt (φ b) (φ u)).hasDerivAt
      rw [mul_comm]
      exact h1.comp u ((hφ u hu').differentiableAt (isOpen_Ioo.mem_nhds hu')).hasDerivAt
    have hii : IntervalIntegrable (fun u => deriv φ u * (G (φ u) * H (φ u))) volume c b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2]
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        (hH.comp_continuousOn hφc)
      have hm : AEStronglyMeasurable (fun u => H (φ u)) (volume.restrict (Ioo c b)) :=
        ((hH.comp_continuousOn hφc).mono fun u hu =>
          ⟨hc.1.trans hu.1.le, hu.2.le⟩).aestronglyMeasurable measurableSet_Ioo
      refine IntegrableOn.congr_fun (Integrable.mul_bdd (c := C)
        (hGi.mono_set (Ioo_subset_Ioo_left hc.1)) hm
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
          hC u ⟨hc.1.trans hu.1.le, hu.2.le⟩)) (fun u _ => by ring) measurableSet_Ioo
    rw [hset, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 ?_ hder hii]
    · simp
    · exact ((intervalIntegral.continuous_primitive
        (fun _ _ => hGH.intervalIntegrable _ _) _).comp_continuousOn hφc).mono
          (Icc_subset_Icc_left hc.1)

end Jacobi.Strands

end
