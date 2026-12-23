/-
The linearised equation of the constants along an irreducible trajectory on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Rates
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossingBorders

/-!
# The equation of the constants along an irreducible trajectory

With a positive radius the gauge fixing and the gauge direction form a system of two equations,
which a solution of a Riccati equation splits.  All other equations are scalar.

## Main definition

* `RadialCube.radialHessian`: the extended Hessian on constant variations.

## Main result

* `RadialCube.existsUnique_constants`: the solutions on slow paths.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube

noncomputable section

namespace FurtherTheory.RadialCube

/-- The extended Hessian on variations that are constant in space, at the constant data `m`, `p`
with the radius `r`. -/
def radialHessian (b r : ℝ) (m : Fin 3 → ℝ) (p : ℍ[ℝ]) (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    ℝ × (Fin 3 → ℝ) × ℍ[ℝ] :=
  constantHessian 0 b m p x + (-(r ^ 2 * ⟪p * unitI, x.2.2⟫), 0)

/-- A scalar equation without unknowns. -/
theorem existsUnique_of_isSolved {c : ℝ → ℝ} {E : Prop} (h : IsSolved c (![] : Fin 0 → ℝ → ℝ) E)
    {f : ℝ → ℝ} (hf : IsSlow f) (y : ℝ) : ∃! x : ℝ → ℝ, IsSlow x ∧
      (∀ t, HasDerivAt x (f t - c t * x t) t) ∧ (E → x 0 = y) := by
  obtain ⟨x, hx, hx'⟩ := h f hf y
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hx hx'
  exact ⟨x.1, hx, fun z hz => congrArg Prod.fst (hx' (z, x.2) hz)⟩

variable {m : Fin 3 → ℝ} {s : ℝ} {p n : ℍ[ℝ]}
  (F : IsMovingFrame (fun _ => p) (fun _ => n) (fun _ => s) fun _ => 0)
include F

/-- **The equation of the constants** has one slow solution. -/
theorem existsUnique_constants {b r ρ : ℝ → ℝ} {E : Prop} {K : ℝ}
    (h1 : ∀ k, IsSolved (fun _ => 4 * m k) (![] : Fin 0 → ℝ → ℝ) False)
    (h2 : IsSolved (fun _ => -2 * s) (![] : Fin 0 → ℝ → ℝ) False)
    (h3 : IsSolved (fun t => s + b t) (![] : Fin 0 → ℝ → ℝ) E)
    (h4 : IsSolved ρ (![] : Fin 0 → ℝ → ℝ) False)
    (h5 : IsSolved (fun t => -ρ t) (![] : Fin 0 → ℝ → ℝ) False)
    (sρ : ContDiff ℝ ∞ ρ) (hρ : ∀ t, HasDerivAt ρ (1 + r t ^ 2 - ρ t ^ 2) t)
    (bρ : ∀ t, |ρ t| ≤ K) {f : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hf : IsSlow f) (y : ℝ) :
    ∃! x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ], IsSlow x ∧
      (∀ t, deriv x t + radialHessian (b t) (r t) m p (x t) = f t) ∧
        (E → ⟪p, (x 0).2.2⟫ = y) := by
  have hI : ‖unitI‖ = 1 := norm_imQ_single 0
  obtain ⟨np, nn⟩ := F.norm_eq_one 0
  have npi : ‖p * unitI‖ = 1 := by rw [norm_mul, np, hI, one_mul]
  have nni : ‖n * unitI‖ = 1 := by rw [norm_mul, nn, hI, one_mul]
  have hs1 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) : IsSlow fun t => (x t).1 :=
    hx.of_le (contDiff_fst.comp hx.contDiff) 1 fun t => (norm_fst_le _).trans_eq (one_mul _).symm
  have hs2 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) (k : Fin 3) :
      IsSlow fun t => (x t).2.1 k :=
    hx.of_le (contDiff_pi.1 (contDiff_fst.comp (contDiff_snd.comp hx.contDiff)) k) 1 fun t =>
      (norm_le_pi_norm _ k).trans (((norm_fst_le _).trans (norm_snd_le _)).trans_eq
        (one_mul _).symm)
  have hs3 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
      IsSlow fun t => ⟪q, (x t).2.2⟫ := isSlow_inner hx contDiff_const fun _ => hq
  have hsq {b : ℝ → ℝ} (q : ℍ[ℝ]) (hb : IsSlow b) : IsSlow fun t => b t • q :=
    hb.of_le (hb.contDiff.smul contDiff_const) ‖q‖ fun t => by rw [norm_smul, mul_comm]
  -- the scalar solutions
  choose X hX hX' using fun k => existsUnique_of_isSolved (h1 k) (hs2 hf k) 0
  obtain ⟨a, ha, ha'⟩ := existsUnique_of_isSolved h3 (hs3 hf np) y
  obtain ⟨c, hc, hc'⟩ := existsUnique_of_isSolved h2 (hs3 hf nn) 0
  obtain ⟨d, hd, hd'⟩ := existsUnique_of_isSolved h2 (hs3 hf nni) 0
  obtain ⟨z, hz, hz'⟩ := existsUnique_of_isSolved h4
    ((hs1 hf).sub ((hs3 hf npi).smul sρ bρ)) 0
  obtain ⟨w, hw, hw'⟩ := existsUnique_of_isSolved h5 ((hs3 hf npi).add hz.1) 0
  set x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := fun t => (z t + ρ t • w t, fun k => X k t,
    a t • p + w t • (p * unitI) + c t • n + d t • (n * unitI)) with hx
  have hxs : IsSlow x := (hz.1.add (hw.1.smul sρ bρ)).prodMk ((isSlow_pi fun k => (hX k).1).prodMk
    ((((hsq p ha.1).add (hsq (p * unitI) hw.1)).add (hsq n hc.1)).add (hsq (n * unitI) hd.1)))
  have o := orthonormal_iff_ite.1 (F.orthonormal 0)
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one] at o
  simp [np, nn, hI] at o
  have ho (t : ℝ) : ⟪p, (x t).2.2⟫ = a t ∧ ⟪p * unitI, (x t).2.2⟫ = w t ∧
      ⟪n, (x t).2.2⟫ = c t ∧ ⟪n * unitI, (x t).2.2⟫ = d t := by
    simp [hx, inner_add_right, real_inner_smul_right, np, nn, hI, o]
  -- the scalar equations of any path
  have key {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) {g : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} {t : ℝ}
      (h : deriv x t + radialHessian (b t) (r t) m p (x t) = g) :
      (∀ k, HasDerivAt (fun t => (x t).2.1 k) (g.2.1 k - 4 * m k * (x t).2.1 k) t) ∧
      HasDerivAt (fun t => ⟪p, (x t).2.2⟫) (⟪p, g.2.2⟫ - (s + b t) * ⟪p, (x t).2.2⟫) t ∧
      HasDerivAt (fun t => ⟪n, (x t).2.2⟫) (⟪n, g.2.2⟫ - -2 * s * ⟪n, (x t).2.2⟫) t ∧
      HasDerivAt (fun t => ⟪n * unitI, (x t).2.2⟫)
        (⟪n * unitI, g.2.2⟫ - -2 * s * ⟪n * unitI, (x t).2.2⟫) t ∧
      HasDerivAt (fun t => (x t).1) (g.1 + (1 + r t ^ 2) * ⟪p * unitI, (x t).2.2⟫) t ∧
      HasDerivAt (fun t => ⟪p * unitI, (x t).2.2⟫) (⟪p * unitI, g.2.2⟫ + (x t).1) t := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := F.hasDerivAt_coordinates (ν := 0) (β := b t)
      (m := fun _ => m) (hx.contDiff.differentiable (by simp) t).hasDerivAt
      (g := g + (r t ^ 2 * ⟪p * unitI, (x t).2.2⟫, 0)) (by
        rw [← h, radialHessian]
        exact Prod.ext (by simp [add_assoc]) (by simp))
    simp only [Prod.snd_add, Prod.fst_add, add_zero, zero_dotProduct, mul_zero, zero_mul,
      sub_zero] at k1 k2 k3 k4 k5 k6
    refine ⟨k1, k2, k3, k4, ?_, ?_⟩
    · refine (((k5.fun_add k6).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
      · ring
      · ring
    · refine (((k5.fun_sub k6).div_const 2).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
      · ring
      · ring
  refine ⟨x, ⟨hxs, fun t => ?_, fun h => (ho 0).1.trans (ha.2.2 h)⟩, fun v ⟨hv, hv', v0⟩ => ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key hxs (t := t) rfl
    simp only [ho] at k2 k3 k4 k5 k6
    set g := deriv x t + radialHessian (b t) (r t) m p (x t)
    have e1 (k : Fin 3) := (k1 k).unique ((hX k).2.1 t)
    have e2 := k2.unique (ha.2.1 t)
    have e3 := k3.unique (hc.2.1 t)
    have e4 := k4.unique (hd.2.1 t)
    have e5 := k5.unique ((hz.2.1 t).fun_add ((hρ t).fun_smul (hw.2.1 t)))
    have e6 := k6.unique (hw.2.1 t)
    simp [hx] at e1 e2 e3 e4 e5 e6
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (F.ext t fun i => ?_))
    · linarith
    · simp [e1]
    · fin_cases i
      · simp [e2]
      · simp
        linarith
      · simp [e3]
      · simp [e4]
  · have h (t : ℝ) := key hv (hv' t)
    have hvi := hs3 hv npi
    have u1 (k : Fin 3) : (fun t => (v t).2.1 k) = X k :=
      hX' k _ ⟨hs2 hv k, fun t => (h t).1 k, False.elim⟩
    have u2 := ha' _ ⟨hs3 hv np, fun t => (h t).2.1, v0⟩
    have u3 := hc' _ ⟨hs3 hv nn, fun t => (h t).2.2.1, False.elim⟩
    have u4 := hd' _ ⟨hs3 hv nni, fun t => (h t).2.2.2.1, False.elim⟩
    have u5 := hz' (fun t => (v t).1 - ρ t • ⟪p * unitI, (v t).2.2⟫)
      ⟨(hs1 hv).sub (hvi.smul sρ bρ), fun t => ((h t).2.2.2.2.1.fun_sub
        ((hρ t).fun_smul (h t).2.2.2.2.2)).congr_deriv (by simp only [smul_eq_mul]; ring),
          False.elim⟩
    have u6 := hw' _ ⟨hvi, fun t => (h t).2.2.2.2.2.congr_deriv (by
      rw [← u5]
      simp only [smul_eq_mul]
      ring), False.elim⟩
    refine funext fun t => ?_
    obtain ⟨o1, o2, o3, o4⟩ := ho t
    refine Prod.ext ?_ (Prod.ext (funext fun k => congrFun (u1 k) t) (F.ext t fun i => ?_))
    · show (v t).1 = z t + ρ t • w t
      rw [← u5, ← u6, sub_add_cancel]
    · fin_cases i
      exacts [(congrFun u2 t).trans o1.symm, (congrFun u6 t).trans o2.symm,
        (congrFun u3 t).trans o3.symm, (congrFun u4 t).trans o4.symm]

end FurtherTheory.RadialCube
