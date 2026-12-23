/-
The derivative of a thickened slice.
-/
import Canon.Lemmas.Goldman.Ergodicity.MassBound.Counting
import Canon.Lemmas.Goldman.Symplectic.HomChart
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The derivative of a thickened slice

A family `σ` of representations is thickened by `y (q, w) = param (origin + s w) * σ q` on the
generators and by conjugation with a transversal to the centre.  At `w = 0` the variation of the
generators is the frame of the coboundaries of the transversal, the velocities of `σ` and `s`, and
that of the relator is the relator differential of `s`.

## Main results

* `Goldman.thickTuple`, `Goldman.thickMap`: the thickened family.
* `Goldman.thickFrame`: the frame.
* `Goldman.rightLogDeriv_thickMap`: the variation of the generators.
* `Goldman.rightLogDeriv_lift_thickTuple`: the variation of the relator.
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {C : Submodule ℝ E}
  {π : Type*} [Group π] {g : ℕ}

/-- The values of the family `σ` on the generators, translated from the left by the inverse chart
at `origin + s w`. -/
def thickTuple (e : π ≃* SurfaceGroup g) (σ : Q → (π →* G)) (s : C →L[ℝ] (Fin g ⊕ Fin g → E))
    (p : Q × C) : Fin g ⊕ Fin g → G :=
  fun i => param 𝓘(ℝ, E) G (origin 𝓘(ℝ, E) G + s p.2 i) * genValues e (σ p.1) i

/-- The thickened tuples conjugated by the transversal. -/
def thickMap (e : π ≃* SurfaceGroup g) (σ : Q → (π →* G)) (s : C →L[ℝ] (Fin g ⊕ Fin g → E))
    (p : C × (Q × C)) : Fin g ⊕ Fin g → G :=
  conjTuple (transversal E C p.1) (thickTuple e σ s p.2)

/-- The frame of the thickened family at the parameter `q`: coboundaries of the transversal,
velocities of the family, and the values of `s`. -/
def thickFrame (e : π ≃* SurfaceGroup g) (σ : Q → (π →* G)) (q : Q)
    (s : C →L[ℝ] (Fin g ⊕ Fin g → E)) : C × (Q × C) →L[ℝ] (Fin g ⊕ Fin g → E) :=
  ContinuousLinearMap.pi fun i =>
    (C.subtypeL - chartAd 𝓘(ℝ, E) (genValues e (σ q) i) ∘L C.subtypeL) ∘L
        ContinuousLinearMap.fst ℝ C (Q × C) +
      (rightLogDeriv 𝓘(ℝ, E) (fun z => σ z (e.symm (PresentedGroup.of i))) q ∘L
          ContinuousLinearMap.fst ℝ Q C +
        (ContinuousLinearMap.proj i ∘L s) ∘L ContinuousLinearMap.snd ℝ Q C) ∘L
          ContinuousLinearMap.snd ℝ C (Q × C)

variable (e : π ≃* SurfaceGroup g) {σ : Q → (π →* G)} {q : Q}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- At `w = 0` the thickened tuple is the tuple of the family. -/
@[simp] theorem thickTuple_zero (s : C →L[ℝ] (Fin g ⊕ Fin g → E)) (q : Q) :
    thickTuple e σ s (q, 0) = genValues e (σ q) := by
  funext i
  simp [thickTuple]

variable [LieGroup 𝓘(ℝ, E) ∞ G] (hσ : ∀ γ, ContMDiffAt 𝓘(ℝ, Q) 𝓘(ℝ, E) ∞ (fun z => σ z γ) q)
  (s : C →L[ℝ] (Fin g ⊕ Fin g → E))

include hσ in
/-- The thickened tuple is smooth at `w = 0`. -/
theorem contMDiffAt_thickTuple (i : Fin g ⊕ Fin g) :
    ContMDiffAt 𝓘(ℝ, Q × C) 𝓘(ℝ, E) ∞ (fun p => thickTuple e σ s p i) (q, 0) := by
  have h : ContDiff ℝ ∞ fun p : Q × C => origin 𝓘(ℝ, E) G + s p.2 i :=
    contDiff_const.add (((ContinuousLinearMap.proj i).comp s).contDiff.comp contDiff_snd)
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (q, (0 : C)) (g := param 𝓘(ℝ, E) G)
    (f := fun p : Q × C => origin 𝓘(ℝ, E) G + s p.2 i) ?_ h.contDiffAt.contMDiffAt).mul
    ((hσ _).comp (q, (0 : C)) (f := Prod.fst) contDiff_fst.contDiffAt.contMDiffAt)
  simp only [map_zero, Pi.zero_apply, add_zero]
  exact contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G))

include hσ in
/-- The variation of the thickened tuple at `w = 0`. -/
theorem rightLogDeriv_thickTuple (i : Fin g ⊕ Fin g) :
    rightLogDeriv 𝓘(ℝ, E) (fun p => thickTuple e σ s p i) (q, 0) =
      rightLogDeriv 𝓘(ℝ, E) (fun z => σ z (e.symm (PresentedGroup.of i))) q ∘L
          ContinuousLinearMap.fst ℝ Q C +
        (ContinuousLinearMap.proj i ∘L s) ∘L ContinuousLinearMap.snd ℝ Q C := by
  set o := origin 𝓘(ℝ, E) G
  have hd : HasFDerivAt (fun p : Q × C => o + s p.2 i)
      ((ContinuousLinearMap.proj i ∘L s) ∘L ContinuousLinearMap.snd ℝ Q C) (q, 0) :=
    ((ContinuousLinearMap.proj i ∘L s) ∘L ContinuousLinearMap.snd ℝ Q C).hasFDerivAt.const_add o
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) (o + s (q, (0 : C)).2 i) := by
    simp only [map_zero, Pi.zero_apply, add_zero]
    exact contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G))
  have h1 : ContMDiffAt 𝓘(ℝ, Q × C) 𝓘(ℝ, E) ∞ (fun p : Q × C => param 𝓘(ℝ, E) G (o + s p.2 i))
      (q, 0) :=
    hp.comp (q, (0 : C)) (f := fun p : Q × C => o + s p.2 i) (contDiff_const.add
      (((ContinuousLinearMap.proj i).comp s).contDiff.comp contDiff_snd)).contDiffAt.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, Q × C) 𝓘(ℝ, E) ∞
      (fun p : Q × C => σ p.1 (e.symm (PresentedGroup.of i))) (q, 0) :=
    (hσ _).comp (q, (0 : C)) (f := Prod.fst) contDiff_fst.contDiffAt.contMDiffAt
  show rightLogDeriv 𝓘(ℝ, E)
    (fun p : Q × C => param 𝓘(ℝ, E) G (o + s p.2 i) * σ p.1 (e.symm (PresentedGroup.of i))) _ = _
  rw [rightLogDeriv_mul 𝓘(ℝ, E) h1 h2,
    rightLogDeriv_comp 𝓘(ℝ, E) (y := param 𝓘(ℝ, E) G) (f := fun p : Q × C => o + s p.2 i) hp
      hd.differentiableAt,
    rightLogDeriv_comp 𝓘(ℝ, E) (y := fun z => σ z (e.symm (PresentedGroup.of i))) (f := Prod.fst)
      (q := (q, (0 : C))) (hσ _) differentiableAt_fst, hd.fderiv, fderiv_fst]
  have ho : rightLogDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) o = ContinuousLinearMap.id ℝ E := by
    show chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G o) ∘L chartLogDeriv 𝓘(ℝ, E) G o = _
    simp [o, chartLogDeriv_origin]
  simp only [map_zero, Pi.zero_apply, add_zero, ho, ContinuousLinearMap.id_comp]
  rw [show param 𝓘(ℝ, E) G o = 1 from param_origin _, chartAd_one, ContinuousLinearMap.id_comp,
    add_comm]

variable [FiniteDimensional ℝ E]

include hσ in
/-- The thickened family is smooth at `(0, q, 0)`. -/
theorem contMDiffAt_thickMap (i : Fin g ⊕ Fin g) :
    ContMDiffAt 𝓘(ℝ, C × (Q × C)) 𝓘(ℝ, E) ∞ (fun p => thickMap e σ s p i) (0, q, 0) := by
  have h1 : ContMDiffAt 𝓘(ℝ, C × (Q × C)) 𝓘(ℝ, E) ∞
      (fun p : C × (Q × C) => transversal E (G := G) C p.1) (0, q, 0) :=
    ContMDiffAt.comp ((0 : C), (q, (0 : C))) (g := transversal E (G := G) C) (f := Prod.fst)
      (rightLogDeriv_transversal (G := G) C).1.self_of_nhds
      contDiff_fst.contDiffAt.contMDiffAt
  exact (h1.mul ((contMDiffAt_thickTuple e hσ s i).comp ((0 : C), (q, (0 : C)))
    (f := Prod.snd) contDiff_snd.contDiffAt.contMDiffAt)).mul h1.inv

include hσ in
/-- **The variation of the generators** at `(0, q, 0)` is the frame. -/
theorem rightLogDeriv_thickMap (i : Fin g ⊕ Fin g) :
    rightLogDeriv 𝓘(ℝ, E) (fun p => thickMap e σ s p i) (0, q, 0) =
      ContinuousLinearMap.proj i ∘L thickFrame e σ q s := by
  obtain ⟨hts, ht0, htd⟩ := rightLogDeriv_transversal (G := G) C
  have hρ : ∀ w : FreeGroup (Fin g ⊕ Fin g), ContMDiffAt 𝓘(ℝ, C × (Q × C)) 𝓘(ℝ, E) ∞
      (fun p : C × (Q × C) => FreeGroup.lift (thickTuple e σ s p.2) w) (0, q, 0) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using contMDiffAt_const
    | of j =>
      simp only [FreeGroup.lift_apply_of]
      exact (contMDiffAt_thickTuple e hσ s j).comp ((0 : C), (q, (0 : C))) (f := Prod.snd)
        contDiff_snd.contDiffAt.contMDiffAt
    | inv_of j h =>
      simp only [map_inv]
      exact h.inv
    | mul a b ha hb =>
      simp only [map_mul]
      exact ha.mul hb
  have h1 : ContMDiffAt 𝓘(ℝ, C × (Q × C)) 𝓘(ℝ, E) ∞
      (fun p : C × (Q × C) => transversal E (G := G) C p.1) (0, q, 0) :=
    ContMDiffAt.comp ((0 : C), (q, (0 : C))) (g := transversal E (G := G) C) (f := Prod.fst)
      hts.self_of_nhds contDiff_fst.contDiffAt.contMDiffAt
  refine ContinuousLinearMap.ext fun v => ?_
  have h := rightLogDeriv_conjHom h1 hρ (FreeGroup.of i) v
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    FreeGroup.lift_apply_of, ht0, one_mul, inv_one, mul_one, chartAd_one,
    ContinuousLinearMap.id_apply] at h
  refine h.trans ?_
  have hd1 : rightLogDeriv 𝓘(ℝ, E) (fun p : C × (Q × C) => transversal E (G := G) C p.1)
      (0, q, 0) v = v.1 := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := transversal E (G := G) C) (f := Prod.fst)
      (q := ((0 : C), (q, (0 : C)))) hts.self_of_nhds differentiableAt_fst]
    simp [fderiv_fst, htd]
  have hd2 : rightLogDeriv 𝓘(ℝ, E) (fun p : C × (Q × C) => thickTuple e σ s p.2 i) (0, q, 0) v =
      rightLogDeriv 𝓘(ℝ, E) (fun z => σ z (e.symm (PresentedGroup.of i))) q v.2.1 +
        s v.2.2 i := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun p => thickTuple e σ s p i) (f := Prod.snd)
      (q := ((0 : C), (q, (0 : C)))) (contMDiffAt_thickTuple e hσ s i) differentiableAt_snd,
      fderiv_snd, ContinuousLinearMap.comp_apply, rightLogDeriv_thickTuple e hσ s i]
    simp
  rw [hd1, hd2, thickTuple_zero]
  simp [thickFrame]
  abel

omit [FiniteDimensional ℝ E] in
include hσ in
/-- The thickened relator is smooth at `w = 0`. -/
theorem contMDiffAt_lift_thickTuple (w : FreeGroup (Fin g ⊕ Fin g)) :
    ContMDiffAt 𝓘(ℝ, Q × C) 𝓘(ℝ, E) ∞
      (fun p => FreeGroup.lift (thickTuple e σ s p) w) (q, 0) := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiffAt_const
  | of j =>
    simp only [FreeGroup.lift_apply_of]
    exact contMDiffAt_thickTuple e hσ s j
  | inv_of j h =>
    simp only [map_inv]
    exact h.inv
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb

omit [FiniteDimensional ℝ E] in
include hσ in
/-- **The variation of the relator** in the direction of `w` is the relator differential of
`s w`. -/
theorem rightLogDeriv_lift_thickTuple (w : C) :
    rightLogDeriv 𝓘(ℝ, E) (fun p => FreeGroup.lift (thickTuple e σ s p) (freeRelator g)) (q, 0)
        (0, w) =
      relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp
          (translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G)))
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
        (fun i => s w (Sum.inl i), fun i => s w (Sum.inr i)) := by
  refine (relatorDifferential_apply_cocycle
    (ρ := (chartAdRep 𝓘(ℝ, E)).comp
      (translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G)))
    (a := fun i => FreeGroup.of (Sum.inl i)) (b := fun i => FreeGroup.of (Sum.inr i))
    (u := fun v => rightLogDeriv 𝓘(ℝ, E) (fun p => FreeGroup.lift (thickTuple e σ s p) v) (q, 0)
      (0, w)) fun a b => ?_).trans ?_
  · simp [rightLogDeriv_map_mul 𝓘(ℝ, E) (contMDiffAt_lift_thickTuple e hσ s), translatedFamily,
      -map_mul]
  · refine congrArg _ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    all_goals
      simp only [comp_apply, FreeGroup.lift_apply_of, rightLogDeriv_thickTuple e hσ s]
      simp

end Goldman

end
