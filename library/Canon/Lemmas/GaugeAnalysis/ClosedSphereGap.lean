/-
The low eigenvalues of the extended Hessian at the trivial connection of the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.FullHessian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.StereographicDegree

/-!
# The gap at the trivial connection of the three-sphere

A smooth pair with an eigenvalue of absolute value at most one half at the trivial connection of
the three-sphere in its quaternion frame has form zero and constant function, and it vanishes
unless the eigenvalue is zero.  The gradient of the function and the form separately give
eigenfunctions of mean zero of the operator of Dirac type, which has none this near to one.

* `GaugeAnalysis.SphereGrade.eq_const_of_extendedHessian_zero`: the gap.
-/

open Set MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace GaugeAnalysis.SphereGrade

/-- Derivatives have mean zero. -/
theorem integral_inner_deriv_sphere (a : Fin 3) {f : RoundThree → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (q : ℍ[ℝ]) :
    ∫ p, ⟪q, sphereModel.deriv a f p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0 := by
  have h := integral_inner_frameDeriv_sphereModel (F := ℍ[ℝ]) a hf
    (contMDiff_const (c := q))
  simp only [Manifold.frameDeriv_fun_const, inner_zero_right, integral_zero, neg_zero] at h
  simpa only [real_inner_comm, OrientedFrame.deriv] using h

/-- The term of the brackets in the curl is twice the component. -/
theorem sum_structureFunction_sphere (p : RoundThree) (c : Fin 3 → ℍ[ℝ]) (a : Fin 3) :
    ∑ k, Manifold.structureFunction sphereModel.isFrame (a + 1) (a + 2) k p • c k =
      (2 : ℝ) • c a := by
  have hs : ∀ k, Manifold.structureFunction sphereModel.isFrame (a + 1) (a + 2) k p =
      2 * Manifold.epsVec (a + 2) k (a + 1) := fun k =>
    Manifold.structureFunction_quatFrame (a + 1) (a + 2) k p
  simp only [hs, Fin.sum_univ_three]
  fin_cases a <;> simp [Manifold.epsVec]

/-- At the trivial connection the part of order zero is minus twice the form. -/
theorem orderZeroAt_zero_sphere (p : RoundThree) (v : PairSpace) (a : Fin 3) :
    orderZeroAt sphereModel 0 p v 0 = 0 ∧
      orderZeroAt sphereModel 0 p v a.succ = (-2 : ℝ) • v a.succ := by
  refine ⟨?_, ?_⟩
  · simp [orderZeroAt_apply_zero, Ring.lie_def]
  · rw [orderZeroAt_apply_succ]
    simp [sum_structureFunction_sphere p (fun k => v k.succ) a, Ring.lie_def, neg_smul]

/-- The symbol applied to the derivatives of a pair is the extended Hessian at the trivial
connection plus twice the form. -/
theorem sum_symbol_pairVec {u : Pair RoundThree} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a)) (p : RoundThree) :
    ∑ i, hessianSymbol i (Manifold.frameDeriv sphereModel.toFun i (pairVec u) p) =
      pairVec (extendedHessian sphereModel 0 u +
        ((0 : RoundThree → ℍ[ℝ]), (2 : ℝ) • u.2)) p := by
  have h := fullHessian_pairVec sphereModel 0 h1 h2 p
  rw [fullHessian, ← eq_sub_iff_add_eq] at h
  rw [h]
  ext k : 1
  refine Fin.cases ?_ (fun a => ?_) k
  · simp [pairVec, (orderZeroAt_zero_sphere p (WithLp.toLp 2 ![u.1 p, u.2 0 p, u.2 1 p, u.2 2 p]) 0).1]
  · rw [PiLp.sub_apply, (orderZeroAt_zero_sphere p _ a).2]
    fin_cases a <;> simp [pairVec, sub_eq_add_neg]

/-- A pair whose components have mean zero has mean zero as a vector field. -/
theorem integral_inner_pairVec_eq_zero {u : Pair RoundThree}
    (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a))
    (m1 : ∀ q, ∫ p, ⟪q, u.1 p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0)
    (m2 : ∀ a q, ∫ p, ⟪q, u.2 a p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0) (c : PairSpace) :
    ∫ p, ⟪c, pairVec u p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0 := by
  have hi : ∀ {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ q,
      Integrable (fun p => ⟪q, f p⟫) (Manifold.frameVolume sphereModel.toFun) := fun hf q =>
    integrable_sphereModel (continuous_const.inner hf.continuous)
  have he : ∀ p, ⟪c, pairVec u p⟫ =
      ⟪c 0, u.1 p⟫ + (⟪c 1, u.2 0 p⟫ + (⟪c 2, u.2 1 p⟫ + ⟪c 3, u.2 2 p⟫)) := fun p => by
    simp [PiLp.inner_apply, pairVec, Fin.sum_univ_four]
    ring
  simp only [he]
  rw [integral_add (hi h1 _) ((hi (h2 0) _).fun_add ((hi (h2 1) _).fun_add (hi (h2 2) _))),
    integral_add (hi (h2 0) _) ((hi (h2 1) _).fun_add (hi (h2 2) _)),
    integral_add (hi (h2 1) _) (hi (h2 2) _)]
  simp [m1, m2]

/-- An eigenfunction of mean zero for an eigenvalue nearer to one than two vanishes. -/
theorem eq_zero_of_gap {φ : RoundThree → PairSpace}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, PairSpace) ∞ φ) {ν : ℝ} (hν : |ν - 1| < 2)
    (hD : ∀ p, ∑ a, hessianSymbol a (Manifold.frameDeriv sphereModel.toFun a φ p) = ν • φ p)
    (hmean : ∀ c : PairSpace, ∫ p, ⟪c, φ p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0) :
    ∀ p, φ p = 0 := by
  have hc : Continuous fun p => ⟪φ p, φ p⟫ := hφ.continuous.inner hφ.continuous
  have h0 : ∫ p, ⟪φ p, φ p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0 := by
    refine le_antisymm (not_lt.1 fun h => hν.not_ge (two_le_abs_sub_one hφ hD hmean h))
      (integral_nonneg fun p => real_inner_self_nonneg)
  have := Manifold.isOpenPosMeasure_frameVolume sphereModel.isFrame
  have h := (hc.ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun p => real_inner_self_nonneg)
      (integrable_sphereModel hc)).1 h0)
  exact fun p => inner_self_eq_zero.1 (congrFun h p)

/-- **The gap at the trivial connection.**  An eigenpair for an eigenvalue of absolute value at
most one half has form zero and constant function, and vanishes unless the eigenvalue is zero. -/
theorem eq_const_of_extendedHessian_zero {u : Pair RoundThree} (hu : IsSmoothPair u) {μ : ℝ}
    (hμ : |μ| ≤ 1 / 2) (h : extendedHessian sphereModel 0 u = μ • u) :
    u.2 = 0 ∧ (∀ p p', u.1 p = u.1 p') ∧ (μ ≠ 0 → u = 0) := by
  obtain ⟨hμ1, hμ2⟩ := abs_le.1 hμ
  set V := Manifold.frameVolume sphereModel.toFun
  set γ := u.1 with hγdef
  set b := u.2 with hbdef
  have hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ := hu.1
  have hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a) := fun a => (hu.2.2 a).1
  have hX : ∀ a {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (sphereModel.deriv a f) := fun a _ hf => sphereModel.contMDiff_deriv a hf
  have hcomm : ∀ a {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ p,
      sphereModel.deriv a (sphereModel.deriv (a + 1) f) p - sphereModel.deriv (a + 1) (sphereModel.deriv a f) p = (2 : ℝ) • sphereModel.deriv (a + 2) f p := fun a _ hf p =>
    frameDeriv_sphereModel_comm a hf p
  -- the equations
  have h0 : ∀ p, sphereModel.deriv 0 (b 0) p + sphereModel.deriv 1 (b 1) p + sphereModel.deriv 2 (b 2) p = (-μ) • γ p := fun p => by
    have h' := congrFun (congrArg Prod.fst h) p
    simp [extendedHessian, covAdjoint, Fin.sum_univ_three, Ring.lie_def, γ, b] at h' ⊢
    rw [← h']
    abel
  have h1 : ∀ a p, sphereModel.deriv a γ p + (sphereModel.deriv (a + 1) (b (a + 2)) p - sphereModel.deriv (a + 2) (b (a + 1)) p) =
      (μ + 2) • b a p := fun a p => by
    have h' := congrFun (congrFun (congrArg Prod.snd h) a) p
    simp only [extendedHessian, covDeriv, starCovCurl,
      sum_structureFunction_sphere p (fun k => u.2 k p) a] at h'
    rw [add_smul]
    simp [Ring.lie_def, γ, b] at h' ⊢
    rw [← h']
    abel
  -- the Laplace equation of the function
  have hlap : ∀ p, sphereModel.deriv 0 (sphereModel.deriv 0 γ) p + sphereModel.deriv 1 (sphereModel.deriv 1 γ) p + sphereModel.deriv 2 (sphereModel.deriv 2 γ) p = (-(μ * μ)) • γ p := fun p => by
    have hd : ∀ a, sphereModel.deriv a (sphereModel.deriv a γ) p + (sphereModel.deriv a (sphereModel.deriv (a + 1) (b (a + 2))) p -
        sphereModel.deriv a (sphereModel.deriv (a + 2) (b (a + 1))) p) = (μ + 2) • sphereModel.deriv a (b a) p := fun a => by
      have hf : (fun y => sphereModel.deriv a γ y + (sphereModel.deriv (a + 1) (b (a + 2)) y - sphereModel.deriv (a + 2) (b (a + 1)) y)) =
          fun y => (μ + 2) • b a y := funext (h1 a)
      have e1 := congrArg (fun f => sphereModel.deriv a f p) hf
      have md : ∀ {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f p := fun hf => hf.mdifferentiableAt (by simp)
      have c2 := hX (a + 1) (hb (a + 2))
      have c3 := hX (a + 2) (hb (a + 1))
      rw [sphereModel.deriv_fun_add a (md (hX a hγ)) (md (c2.sub c3))] at e1
      have e2 : sphereModel.deriv a (fun y => sphereModel.deriv (a + 1) (b (a + 2)) y - sphereModel.deriv (a + 2) (b (a + 1)) y) p =
          sphereModel.deriv a (sphereModel.deriv (a + 1) (b (a + 2))) p - sphereModel.deriv a (sphereModel.deriv (a + 2) (b (a + 1))) p := by
        have e3 : (fun y => sphereModel.deriv (a + 1) (b (a + 2)) y - sphereModel.deriv (a + 2) (b (a + 1)) y) =
            fun y => sphereModel.deriv (a + 1) (b (a + 2)) y + ((-1 : ℝ) • sphereModel.deriv (a + 2) (b (a + 1))) y := by
          funext y
          simp [sub_eq_add_neg]
        have c4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
            ((-1 : ℝ) • sphereModel.deriv (a + 2) (b (a + 1))) :=
          ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp c3
        rw [e3, sphereModel.deriv_fun_add a (md c2) (md c4),
          sphereModel.deriv_const_smul a _ (md c3), neg_one_smul, sub_eq_add_neg]
      rw [show (fun y => (μ + 2) • b a y) = (μ + 2) • b a from rfl,
        sphereModel.deriv_const_smul a _ (md (hb a))] at e1
      rw [← e2]
      exact e1
    have d0 : sphereModel.deriv 0 (sphereModel.deriv 0 γ) p + (sphereModel.deriv 0 (sphereModel.deriv 1 (b 2)) p - sphereModel.deriv 0 (sphereModel.deriv 2 (b 1)) p) = (μ + 2) • sphereModel.deriv 0 (b 0) p :=
      hd 0
    have d1 : sphereModel.deriv 1 (sphereModel.deriv 1 γ) p + (sphereModel.deriv 1 (sphereModel.deriv 2 (b 0)) p - sphereModel.deriv 1 (sphereModel.deriv 0 (b 2)) p) = (μ + 2) • sphereModel.deriv 1 (b 1) p :=
      hd 1
    have d2 : sphereModel.deriv 2 (sphereModel.deriv 2 γ) p + (sphereModel.deriv 2 (sphereModel.deriv 0 (b 1)) p - sphereModel.deriv 2 (sphereModel.deriv 1 (b 0)) p) = (μ + 2) • sphereModel.deriv 2 (b 2) p :=
      hd 2
    have c01 : sphereModel.deriv 0 (sphereModel.deriv 1 (b 2)) p - sphereModel.deriv 1 (sphereModel.deriv 0 (b 2)) p = (2 : ℝ) • sphereModel.deriv 2 (b 2) p := hcomm 0 (hb 2) p
    have c12 : sphereModel.deriv 1 (sphereModel.deriv 2 (b 0)) p - sphereModel.deriv 2 (sphereModel.deriv 1 (b 0)) p = (2 : ℝ) • sphereModel.deriv 0 (b 0) p := hcomm 1 (hb 0) p
    have c20 : sphereModel.deriv 2 (sphereModel.deriv 0 (b 1)) p - sphereModel.deriv 0 (sphereModel.deriv 2 (b 1)) p = (2 : ℝ) • sphereModel.deriv 1 (b 1) p := hcomm 2 (hb 1) p
    linear_combination (norm := module) d0 + d1 + d2 - c01 - c12 - c20 + μ • h0 p
  -- the means
  have hmX : ∀ a {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ q,
      ∫ p, ⟪q, sphereModel.deriv a f p⟫ ∂V = 0 := fun a _ hf q => integral_inner_deriv_sphere a hf q
  have hi : ∀ {f : RoundThree → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ q,
      Integrable (fun p => ⟪q, f p⟫) V := fun hf q =>
    integrable_sphereModel (continuous_const.inner hf.continuous)
  have hmγ : μ ≠ 0 → ∀ q, ∫ p, ⟪q, γ p⟫ ∂V = 0 := fun hμ0 q => by
    have e : ∀ p, (-μ) * ⟪q, γ p⟫ =
        ⟪q, sphereModel.deriv 0 (b 0) p⟫ + (⟪q, sphereModel.deriv 1 (b 1) p⟫ + ⟪q, sphereModel.deriv 2 (b 2) p⟫) := fun p => by
      rw [← real_inner_smul_right, ← h0 p, inner_add_right, inner_add_right, add_assoc]
    have e' : ∫ p, (-μ) * ⟪q, γ p⟫ ∂V = 0 := by
      simp only [e]
      rw [integral_add (hi (hX 0 (hb 0)) q) ((hi (hX 1 (hb 1)) q).fun_add (hi (hX 2 (hb 2)) q)),
        integral_add (hi (hX 1 (hb 1)) q) (hi (hX 2 (hb 2)) q), hmX 0 (hb 0), hmX 1 (hb 1),
        hmX 2 (hb 2)]
      simp
    rw [integral_const_mul] at e'
    exact (mul_eq_zero.1 e').resolve_left (neg_ne_zero.2 hμ0)
  -- the function is constant
  set r := 1 + √(1 + μ * μ) with hr
  have hr0 : (0 : ℝ) ≤ 1 + μ * μ := by nlinarith [mul_self_nonneg μ]
  have hrr : r * (r - 2) = μ * μ := by
    rw [hr]
    nlinarith [Real.mul_self_sqrt hr0]
  have hr2 : |r - 1| < 2 := by
    rw [hr, add_sub_cancel_left, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.mul_self_sqrt hr0, Real.sqrt_nonneg (1 + μ * μ)]
  set w : Pair RoundThree := ((r - 2) • γ, fun a => sphereModel.deriv a γ) with hw
  have hw1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w.1 :=
    ((r - 2) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hγ
  have hw2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w.2 a) := fun a => hX a hγ
  have hds : ∀ a p, sphereModel.deriv a ((r - 2) • γ) p = (r - 2) • sphereModel.deriv a γ p := fun a p =>
    Manifold.frameDeriv_clm_apply _ a ((r - 2) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hγ.mdifferentiableAt (by simp))
  have hwD : ∀ p, ∑ a, hessianSymbol a (Manifold.frameDeriv sphereModel.toFun a (pairVec w) p) =
      r • pairVec w p := fun p => by
    rw [sum_symbol_pairVec hw1 hw2]
    have hl := hlap p
    have d01 : sphereModel.deriv 0 (sphereModel.deriv 1 γ) p - sphereModel.deriv 1 (sphereModel.deriv 0 γ) p = (2 : ℝ) • sphereModel.deriv 2 γ p := hcomm 0 hγ p
    have d12 : sphereModel.deriv 1 (sphereModel.deriv 2 γ) p - sphereModel.deriv 2 (sphereModel.deriv 1 γ) p = (2 : ℝ) • sphereModel.deriv 0 γ p := hcomm 1 hγ p
    have d20 : sphereModel.deriv 2 (sphereModel.deriv 0 γ) p - sphereModel.deriv 0 (sphereModel.deriv 2 γ) p = (2 : ℝ) • sphereModel.deriv 1 γ p := hcomm 2 hγ p
    ext k : 1
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three, Ring.lie_def, hw]
      linear_combination (norm := module) -hl - congrArg (fun t : ℝ => t • γ p) hrr
    · have hc := sum_structureFunction_sphere p (fun k => w.2 k p) a
      fin_cases a <;>
        simp [pairVec, extendedHessian, covDeriv, starCovCurl, Ring.lie_def, hw, hds] at hc ⊢ <;>
        rw [hc] <;>
        first
          | linear_combination (norm := module) d12
          | linear_combination (norm := module) d20
          | linear_combination (norm := module) d01
  have hwm : ∀ c : PairSpace, ∫ p, ⟪c, pairVec w p⟫ ∂V = 0 := by
    refine integral_inner_pairVec_eq_zero hw1 hw2 (fun q => ?_) fun a q => hmX a hγ q
    simp only [hw, Pi.smul_apply, real_inner_smul_right, integral_const_mul]
    rcases eq_or_ne μ 0 with h0' | h0'
    · rw [hr, h0', mul_zero, add_zero, Real.sqrt_one]
      norm_num
    · rw [show ∫ p, ⟪q, γ p⟫ ∂Manifold.frameVolume sphereModel.toFun = 0 from hmγ h0' q, mul_zero]
  have hw0 := eq_zero_of_gap (contMDiff_pairVec hw1 hw2) hr2 hwD hwm
  have hXγ : ∀ a p, sphereModel.deriv a γ p = 0 := fun a p => by
    have := congrArg (fun v : PairSpace => v a.succ) (hw0 p)
    fin_cases a <;> simpa [pairVec, hw] using this
  have : PreconnectedSpace RoundThree := Subtype.preconnectedSpace
    (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have hconst : ∀ p p', γ p = γ p' := Manifold.eq_of_frameDeriv_eq_zero sphereModel.isFrame
    (fun p => hγ.mdifferentiableAt (by simp)) fun a p => hXγ a p
  -- the form
  have hγ0 : ∀ p, μ • γ p = 0 := fun p => by
    rcases eq_or_ne μ 0 with h0' | h0'
    · rw [h0', zero_smul]
    · have h2 := hmγ h0' (γ p)
      rw [show (fun y => ⟪γ p, γ y⟫) = fun _ => ⟪γ p, γ p⟫ from funext fun y => by
        rw [hconst y p]] at h2
      have := SeibergWitten.isFiniteMeasure_frameVolume sphereModel.isFrame
      have := Manifold.isOpenPosMeasure_frameVolume sphereModel.isFrame
      rw [integral_const, smul_eq_mul, mul_eq_zero] at h2
      have hV : V.real univ ≠ 0 := by
        rw [measureReal_def, ENNReal.toReal_ne_zero]
        exact ⟨(isOpen_univ.measure_pos V ⟨p, trivial⟩).ne', measure_ne_top _ _⟩
      rw [inner_self_eq_zero.1 (h2.resolve_left hV), smul_zero]
  set z : Pair RoundThree := ((0 : RoundThree → ℍ[ℝ]), b) with hz
  have hX0 : ∀ a p, sphereModel.deriv a (0 : RoundThree → ℍ[ℝ]) p = 0 := fun a p =>
    Manifold.frameDeriv_fun_const (e := sphereModel.toFun) (i := a) 0 p
  have hzD : ∀ p, ∑ a, hessianSymbol a (Manifold.frameDeriv sphereModel.toFun a (pairVec z) p) =
      (μ + 2) • pairVec z p := fun p => by
    rw [sum_symbol_pairVec (u := z) contMDiff_const hb]
    have g0 := h0 p
    rw [neg_smul, hγ0, neg_zero] at g0
    have g1 : ∀ a, sphereModel.deriv (a + 1) (b (a + 2)) p - sphereModel.deriv (a + 2) (b (a + 1)) p = (μ + 2) • b a p :=
      fun a => by rw [← h1 a p, hXγ, zero_add]
    have k0 : sphereModel.deriv 1 (b 2) p - sphereModel.deriv 2 (b 1) p = (μ + 2) • b 0 p := g1 0
    have k1 : sphereModel.deriv 2 (b 0) p - sphereModel.deriv 0 (b 2) p = (μ + 2) • b 1 p := g1 1
    have k2 : sphereModel.deriv 0 (b 1) p - sphereModel.deriv 1 (b 0) p = (μ + 2) • b 2 p := g1 2
    ext k : 1
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three, Ring.lie_def, hz]
      linear_combination (norm := module) -g0
    · have hc := sum_structureFunction_sphere p (fun k => z.2 k p) a
      fin_cases a <;>
        simp [pairVec, extendedHessian, covDeriv, starCovCurl, Ring.lie_def, hz, hX0] at hc ⊢ <;>
        rw [hc] <;>
        first
          | linear_combination (norm := module) k0
          | linear_combination (norm := module) k1
          | linear_combination (norm := module) k2
  have hmb : ∀ a q, ∫ p, ⟪q, b a p⟫ ∂V = 0 := fun a q => by
    have e : ∀ p, (μ + 2) * ⟪q, b a p⟫ = ⟪q, sphereModel.deriv a γ p⟫ +
        (⟪q, sphereModel.deriv (a + 1) (b (a + 2)) p⟫ - ⟪q, sphereModel.deriv (a + 2) (b (a + 1)) p⟫) := fun p => by
      rw [← real_inner_smul_right, ← h1 a p, inner_add_right, inner_sub_right]
    have e' : ∫ p, (μ + 2) * ⟪q, b a p⟫ ∂V = 0 := by
      simp only [e]
      rw [integral_add (hi (hX a hγ) q)
          ((hi (hX (a + 1) (hb (a + 2))) q).sub' (hi (hX (a + 2) (hb (a + 1))) q)),
        integral_sub (hi (hX (a + 1) (hb (a + 2))) q) (hi (hX (a + 2) (hb (a + 1))) q),
        hmX a hγ, hmX (a + 1) (hb (a + 2)), hmX (a + 2) (hb (a + 1))]
      simp
    rw [integral_const_mul] at e'
    exact (mul_eq_zero.1 e').resolve_left (by linarith)
  have hz0 := eq_zero_of_gap (contMDiff_pairVec (u := z) contMDiff_const hb)
    (abs_lt.2 ⟨by linarith, by linarith⟩) hzD
    (integral_inner_pairVec_eq_zero (u := z) contMDiff_const hb (fun q => by simp [hz]) hmb)
  have hb0 : b = 0 := funext fun a => funext fun p => by
    have := congrArg (fun v : PairSpace => v a.succ) (hz0 p)
    fin_cases a <;> simpa [pairVec, hz] using this
  refine ⟨hb0, hconst, fun hμ0 => Prod.ext (funext fun p => ?_) hb0⟩
  exact (smul_eq_zero.1 (hγ0 p)).resolve_left hμ0

end GaugeAnalysis.SphereGrade
