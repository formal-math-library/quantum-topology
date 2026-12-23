/-
The equation of monopole trajectories in Coulomb gauge as a quadratic equation of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The elliptic system of a monopole trajectory

The time component of a connection, its one-form and the spinor make a function on the cylinder with
values in `PairSpace`.  The left sides of the Coulomb condition and of the flow equation without
perturbation are one equation for it: a constant symbol of Dirac type applied to the derivatives
along the frame, a linear term, a quadratic term and a source, all with smooth coefficients.

The forms are quaternions too.  So the symbol multiplies the form from the right and the spinor from
the left by `1`, `-i`, `-j` and `-k`.

## Main definitions

* `FurtherProofs.MonopoleKnot.slabSymbol`: the symbol.
* `FurtherProofs.MonopoleKnot.slabPotential he u`: the linear term.
* `FurtherProofs.MonopoleKnot.slabQuadratic he u`: the quadratic term.

## Main results

* `FurtherProofs.MonopoleKnot.isDiracSymbol_slabSymbol`: the symbol is of Dirac type.
* `FurtherProofs.MonopoleKnot.slabSystem_slabField`: the equation.
* `FurtherProofs.MonopoleKnot.exists_diracSystem`: the equation has smooth coefficients.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer SeibergWitten Quaternion
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The quaternions `1`, `-i`, `-j` and `-k`. -/
def starUnit : Fin 4 → ℍ[ℝ] := Fin.cons 1 fun j => -imQ (Pi.single j 1)

/-- The multiplication of quaternions is orthogonal, in polarised form. -/
private theorem inner_mul_add_inner_mul (a b x y : ℍ[ℝ]) :
    ⟪a * x, b * y⟫ + ⟪a * y, b * x⟫ = 2 * (⟪a, b⟫ * ⟪x, y⟫) := by
  simp only [Quaternion.inner_def, re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star,
    imK_star]
  ring

/-- The four quaternions are orthonormal. -/
theorem inner_starUnit (i j : Fin 4) :
    ⟪starUnit i, starUnit j⟫ = if i = j then (1 : ℝ) else 0 := by
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · simp [starUnit]
  · simp [starUnit, Quaternion.inner_def, imQ_re, (Fin.succ_ne_zero j).symm]
  · simp [starUnit, Quaternion.inner_def, imQ_re]
  · simp only [starUnit, Fin.cons_succ, Fin.succ_inj, Quaternion.inner_def, re_mul, re_neg, imI_neg,
      imJ_neg, imK_neg, re_star, imI_star, imJ_star, imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    fin_cases i <;> fin_cases j <;> simp

/-- The symbol of the system: right multiplication of the form and left multiplication of the spinor
with `FurtherProofs.MonopoleKnot.starUnit i`. -/
def slabSymbol (i : Fin 4) : PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (linearIsometryEquivTuple
        (linearIsometryEquivTuple.symm v.fst * starUnit i), starUnit i * v.snd)
      map_add' := fun a b => by
        simp only [WithLp.add_fst, WithLp.add_snd, map_add, add_mul, mul_add]
        rfl
      map_smul' := fun c a => by
        simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_mul_assoc, mul_smul_comm]
        rfl }

/-- The symbol of the system is of Dirac type. -/
theorem isDiracSymbol_slabSymbol : IsDiracSymbol slabSymbol := by
  have h : ∀ i j p q, ⟪slabSymbol i p, slabSymbol j q⟫ + ⟪slabSymbol j p, slabSymbol i q⟫ =
      if i = j then 2 * ⟪p, q⟫ else 0 := by
    intro i j p q
    have h1 : ∀ i j, ⟪slabSymbol i p, slabSymbol j q⟫ =
        ⟪linearIsometryEquivTuple.symm p.fst * starUnit i,
          linearIsometryEquivTuple.symm q.fst * starUnit j⟫ +
            ⟪starUnit i * p.snd, starUnit j * q.snd⟫ := fun i j => by
      rw [WithLp.prod_inner_apply]
      exact congrArg (· + _) (LinearIsometryEquiv.inner_map_map _ _ _)
    have h2 := inner_mul_add_inner_mul (starUnit i) (starUnit j) p.snd q.snd
    have h3 := inner_mul_add_inner_mul (linearIsometryEquivTuple.symm p.fst)
      (linearIsometryEquivTuple.symm q.fst) (starUnit i) (starUnit j)
    rw [inner_starUnit] at h2 h3
    rw [LinearIsometryEquiv.inner_map_map] at h3
    rw [h1, h1, real_inner_comm (starUnit i * q.snd), add_add_add_comm, h2, h3,
      WithLp.prod_inner_apply]
    split_ifs
    · show _ = 2 * (⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫)
      ring
    · ring
  refine ⟨h, fun i => ?_⟩
  have hi : Function.Injective (slabSymbol i) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := h i i v v
    rw [hv] at h1
    simpa using h1
  exact LinearMap.surjective_of_injective (f := (slabSymbol i).toLinearMap) hi

/-- The symbol applied to derivatives `D i`: the divergence; the time derivative of the one-form
less the gradient of the time component, plus the curl; and the time derivative of the spinor less
the Dirac operator of the frame. -/
theorem sum_slabSymbol (D : Fin 4 → PairSpace) : ∑ i, slabSymbol i (D i) =
    WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (∑ i, (D i).fst i) fun k => (D 0).fst k.succ -
      (D k.succ).fst 0 + ((D (k + 1).succ).fst (k + 2).succ - (D (k + 2).succ).fst (k + 1).succ)),
        (D 0).snd - ∑ j : Fin 3, imQ (Pi.single j 1) * (D j.succ).snd) := by
  have h0 : ∀ v, slabSymbol 0 v = v := fun v => by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (one_mul _))
    exact (congrArg linearIsometryEquivTuple (mul_one _)).trans
      (linearIsometryEquivTuple.apply_symm_apply _)
  have h1 : ∀ (j : Fin 3) v, slabSymbol j.succ v = WithLp.toLp 2 (linearIsometryEquivTuple
      (linearIsometryEquivTuple.symm v.fst * -imQ (Pi.single j 1)),
        -(imQ (Pi.single j 1) * v.snd)) := fun j v =>
    WithLp.ofLp_injective 2 (Prod.ext rfl (neg_mul _ _))
  have q0 : ∀ v, (linearIsometryEquivTuple.symm v).re = v 0 := fun _ => rfl
  have q1 : ∀ v, (linearIsometryEquivTuple.symm v).imI = v 1 := fun _ => rfl
  have q2 : ∀ v, (linearIsometryEquivTuple.symm v).imJ = v 2 := fun _ => rfl
  have q3 : ∀ v, (linearIsometryEquivTuple.symm v).imK = v 3 := fun _ => rfl
  rw [Fin.sum_univ_succ]
  simp only [h0, h1, Fin.sum_univ_three]
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp [Fin.sum_univ_four, imQ_re, imQ_imI, imQ_imJ, imQ_imK, q0, q1, q2, q3,
        -linearIsometryEquivTuple_symm_apply]
      ring
    · show _ = (D 0).fst k.succ - (D k.succ).fst 0 +
        ((D (k + 1).succ).fst (k + 2).succ - (D (k + 2).succ).fst (k + 1).succ)
      fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, q0, q1, q2, q3,
        -linearIsometryEquivTuple_symm_apply] <;> ring
  · show (_ : PairSpace).snd = _
    simp
    abel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The linear term: the divergences and the brackets of the frame and the base connection on the
spinors. -/
def slabPotential (p : ℝ × Y) : PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons
        (∑ i, frameDivergence (isLocalFrameOn_cylinderFrame he) i p * v.fst i)
          fun k => -∑ l, structureFunction he (k + 1) (k + 2) l p.2 * v.fst l.succ),
        -∑ i, imQ (Pi.single i 1) * ((1 / 2 : ℝ) • (spinCoeff he i p.2 * v.snd) -
          (1 / 2 : ℝ) • (v.snd * frameDeriv e i (fun y => imQ (direction he u y)) p.2 *
            imQ (direction he u p.2))))
      map_add' := fun a b => by
        refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
        · refine Fin.cases ?_ (fun i => ?_) i
          · simp [mul_add, Finset.sum_add_distrib]
          · simp [mul_add, Finset.sum_add_distrib]
            ring
        · simp [mul_add, add_mul, Finset.sum_add_distrib, Fin.sum_univ_succ, mul_sub]
          module
      map_smul' := fun c a => by
        refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
        · refine Fin.cases ?_ (fun i => ?_) i
          · simp [Finset.mul_sum, mul_left_comm]
          · simp [Finset.mul_sum, mul_left_comm]
        · simp [Fin.sum_univ_succ, mul_sub]
          module }

/-- The quadratic term: the square of the spinor and the Clifford multiplication of the spinor with
the form. -/
def slabQuadratic (p : ℝ × Y) : PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace :=
  (LinearMap.mk₂ ℝ (fun v w => (WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0
      fun k => cliffordCLM k v.snd (w.snd * imQ (direction he u p.2))),
        (-(v.fst 0 / 2)) • (w.snd * imQ (direction he u p.2)) +
          ∑ i : Fin 3, (v.fst i.succ / 2) • (imQ (Pi.single i 1) *
            (w.snd * imQ (direction he u p.2)))) : PairSpace))
    (fun a b w => by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · simp [Fin.sum_univ_succ]
        module)
    (fun c a w => by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · simp [Fin.sum_univ_succ]
        module)
    (fun a v w => by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [add_mul]
      · simp [Fin.sum_univ_succ, add_mul, mul_add]
        module)
    fun c a w => by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp
      · simp [Fin.sum_univ_succ]
        module).toContinuousBilinearMap

variable {c : ℝ → Y → ℝ} {w : ℝ → MonopoleFloer.Field Y}

/-- **The Coulomb condition and the flow equation are one equation of Dirac type.** -/
theorem slabSystem_slabField
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (hw : IsSmoothFamily w) (p : ℝ × Y) :
    ∑ i, slabSymbol i (frameDeriv (cylinderFrame e) i (slabField c w) p) +
        slabPotential he u p (slabField c w p) +
          slabQuadratic he u p (slabField c w p) (slabField c w p) +
            slabField 0 (fun _ => gradient he u (fun _ => 0) 0) p =
      slabField (fun t y => slabDivergence he c w (t, y))
        (fun t => gaugeVelocity he u c w t + gradient he u (fun _ => 0) (w t)) p := by
  have hF := (contMDiff_slabField hc hw).mdifferentiableAt (x := p) (by simp)
  have h1 : ∀ i l, (frameDeriv (cylinderFrame e) i (slabField c w) p).fst l =
      frameDeriv (cylinderFrame e) i (fun x => (slabField c w x).fst l) p := fun i l =>
    (frameDeriv_clm_apply (cylinderFrame e) i ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) l).comp
      (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ])) hF).symm
  have h2 : ∀ i, (frameDeriv (cylinderFrame e) i (slabField c w) p).snd =
      frameDeriv (cylinderFrame e) i (fun x => (w x.1).2 x.2) p := fun i =>
    (frameDeriv_clm_apply (cylinderFrame e) i (WithLp.sndL 2 ℝ _ _) hF).symm
  have ha := hw.1.mdifferentiableAt (x := p) (by simp)
  have hφ := hw.2.mdifferentiableAt (x := p) (by simp)
  have hat : ∀ k, (frameDeriv (cylinderFrame e) 0 (slabField c w) p).fst (Fin.succ k) =
      iteratedDeriv 1 (fun s => (w s).1 p.2) p.1 k := fun k => by
    rw [h1, iteratedDeriv_one]
    exact (frameDeriv_clm_apply (cylinderFrame e) 0 (ContinuousLinearMap.proj k) ha).trans
      (congrFun (PropertyP.frameDeriv_cylinderFrame_zero ha) k)
  have hay : ∀ i k : Fin 3, (frameDeriv (cylinderFrame e) i.succ (slabField c w) p).fst k.succ =
      frameDeriv e i (fun y => (w p.1).1 y k) p.2 := fun i k =>
    (h1 _ _).trans (PropertyP.frameDeriv_cylinderFrame_succ
      ((contMDiff_pi_space.1 hw.1 k).mdifferentiableAt (by simp)) i)
  have hφt : frameDeriv (cylinderFrame e) 0 (fun x : ℝ × Y => (w x.1).2 x.2) p =
      iteratedDeriv 1 (fun s => (w s).2 p.2) p.1 :=
    (PropertyP.frameDeriv_cylinderFrame_zero hφ).trans (congrFun iteratedDeriv_one.symm _)
  have hφy : ∀ i : Fin 3, frameDeriv (cylinderFrame e) i.succ (fun x : ℝ × Y => (w x.1).2 x.2) p =
      frameDeriv e i (w p.1).2 p.2 := PropertyP.frameDeriv_cylinderFrame_succ hφ
  have hcy : ∀ i : Fin 3, (frameDeriv (cylinderFrame e) i.succ (slabField c w) p).fst 0 =
      2 * frameDeriv e i (fun y => c p.1 y / 2) p.2 := fun i => by
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => c p.1 y / 2 :=
      (hc.comp (contMDiff_const.prodMk contMDiff_id)).div_const 2
    rw [h1]
    refine (PropertyP.frameDeriv_cylinderFrame_succ (hc.mdifferentiableAt (by simp)) i).trans
      (Eq.trans (congrArg (frameDeriv e i · p.2) (funext fun y => ?_)) (frameDeriv_clm_apply e i
        ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (h3.mdifferentiableAt (x := p.2) (by simp))))
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  have h0 : ∀ i, frameDeriv e i (fun _ => (0 : ℝ)) p.2 = 0 := (frameDeriv_fun_const e · 0 p.2)
  have h0' : ∀ i, frameDeriv e i (0 : Y → ℍ[ℝ]) p.2 = 0 := (frameDeriv_fun_const e · 0 p.2)
  rw [sum_slabSymbol]
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases ?_ (fun k => ?_) i
    · show ∑ i, (frameDeriv (cylinderFrame e) i (slabField c w) p).fst i +
        ∑ i, frameDivergence (isLocalFrameOn_cylinderFrame he) i p * (slabField c w p).fst i +
          0 + 0 = slabDivergence he c w p
      simp only [h1, slabDivergence, Finset.sum_add_distrib, add_zero]
    · show (frameDeriv (cylinderFrame e) 0 (slabField c w) p).fst k.succ -
          (frameDeriv (cylinderFrame e) k.succ (slabField c w) p).fst 0 +
            ((frameDeriv (cylinderFrame e) (k + 1).succ (slabField c w) p).fst (k + 2).succ -
              (frameDeriv (cylinderFrame e) (k + 2).succ (slabField c w) p).fst (k + 1).succ) +
          -∑ l, structureFunction he (k + 1) (k + 2) l p.2 * (w p.1).1 p.2 l +
          cliffordCLM k ((w p.1).2 p.2) ((w p.1).2 p.2 * imQ (direction he u p.2)) +
          (gradient he u (fun _ => 0) 0).1 p.2 k =
        iteratedDeriv 1 (fun s => (w s).1 p.2) p.1 k +
          -2 * frameDeriv e k (fun y => c p.1 y / 2) p.2 +
          (gradient he u (fun _ => 0) (w p.1)).1 p.2 k
      rw [hat, hcy, hay, hay]
      simp only [gradient, im_quadratic_eq_cliffordCLM, starCurvature, curvature, Prod.fst_zero,
        Prod.snd_zero, Pi.zero_apply, h0, map_zero, zero_mul, mul_zero, Finset.sum_const_zero]
      ring
  · show (frameDeriv (cylinderFrame e) 0 (slabField c w) p).snd - ∑ j : Fin 3,
          imQ (Pi.single j 1) * (frameDeriv (cylinderFrame e) j.succ (slabField c w) p).snd +
        -∑ i, imQ (Pi.single i 1) * ((1 / 2 : ℝ) • (spinCoeff he i p.2 * (w p.1).2 p.2) -
          (1 / 2 : ℝ) • ((w p.1).2 p.2 * frameDeriv e i (fun y => imQ (direction he u y)) p.2 *
            imQ (direction he u p.2))) +
        ((-(c p.1 p.2 / 2)) • ((w p.1).2 p.2 * imQ (direction he u p.2)) +
          ∑ i : Fin 3, ((w p.1).1 p.2 i / 2) • (imQ (Pi.single i 1) *
            ((w p.1).2 p.2 * imQ (direction he u p.2)))) +
        (gradient he u (fun _ => 0) 0).2 p.2 =
      iteratedDeriv 1 (fun s => (w s).2 p.2) p.1 +
        (c p.1 p.2 / 2) • spinorSMul (direction he u p.2) Complex.I ((w p.1).2 p.2) +
        (gradient he u (fun _ => 0) (w p.1)).2 p.2
    simp only [h2, hφt, hφy, gradient, diracOperator, dirac, SeibergWitten.clifford, spinorDeriv,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, h0', spinorSMul, Complex.I_re, Complex.I_im,
      Fin.sum_univ_three, mul_zero, zero_mul, smul_zero, add_zero, sub_zero, neg_zero, mul_add,
      mul_sub, mul_smul_comm, Quaternion.coe_zero]
    module

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Pairs with smooth components are smooth. -/
private theorem contMDiff_toLp_cons {f : ℝ × Y → ℝ} {g : ℝ × Y → Fin 3 → ℝ} {h : ℝ × Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ g)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ h) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ fun p =>
      (WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (f p) (g p)), h p) : PairSpace) :=
  contMDiff_slabField (c := fun t y => f (t, y))
    (w := fun t => (fun y => g (t, y), fun y => h (t, y))) hf ⟨hg, hh⟩

/-- The linear term has smooth coefficients. -/
theorem contMDiff_slabPotential (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ (slabPotential he u) := by
  have hn' := contMDiff_imQ hn
  have hm : ∀ {f g : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x * g x :=
    fun hf hg => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hg
  have hs : ∀ {f : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (1 / 2 : ℝ) • f x := fun hf =>
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  refine contMDiff_clm_of_apply fun v => contMDiff_toLp_cons
    (ContMDiff.sum fun i _ => (contMDiff_frameDivergence _ i).mul contMDiff_const)
    (contMDiff_pi_space.2 fun k => (ContMDiff.sum fun l _ =>
      ((contMDiff_structureFunction he _ _ l).comp contMDiff_snd).mul contMDiff_const).neg) ?_
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ i, imQ (Pi.single i 1) *
      ((1 / 2 : ℝ) • (spinCoeff he i y * v.snd) - (1 / 2 : ℝ) • (v.snd *
        frameDeriv e i (fun y => imQ (direction he u y)) y * imQ (direction he u y))) :=
    ContMDiff.sum fun i _ => hm contMDiff_const ((hs (hm (contMDiff_spinCoeff i)
      contMDiff_const)).sub (hs (hm (hm contMDiff_const (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) hn')) hn')))
  exact (h.comp contMDiff_snd).neg

set_option maxSynthPendingDepth 3 in
/-- The quadratic term has smooth coefficients. -/
theorem contMDiff_slabQuadratic (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace) ∞
      (slabQuadratic he u) := by
  refine contMDiff_clm_of_apply fun v => contMDiff_clm_of_apply fun v' => ?_
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => v'.snd * imQ (direction he u p.2) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] v'.snd).contMDiff.comp ((contMDiff_imQ hn).comp contMDiff_snd)
  have h2 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q => (-(v.fst 0 / 2)) • q +
      ∑ i : Fin 3, (v.fst i.succ / 2) • (imQ (Pi.single i 1) * q) := by
    refine ContDiff.contMDiff ?_
    fun_prop
  exact contMDiff_toLp_cons contMDiff_const
    (contMDiff_pi_space.2 fun k => (cliffordCLM k v.snd).contMDiff.comp h) (h2.comp h)

set_option maxSynthPendingDepth 3 in
/-- **The equation of monopole trajectories in Coulomb gauge is elliptic**: the left sides of the
Coulomb condition and of the flow equation are an operator of the first order with a symbol of Dirac
type, a quadratic term and a source, all with smooth coefficients. -/
theorem exists_diracSystem
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ x, u x ≠ 0) : ∃ (γ : Fin 4 → PairSpace →L[ℝ] PairSpace)
    (Z : ℝ × Y → PairSpace →L[ℝ] PairSpace) (q : ℝ × Y → PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace)
    (s : ℝ × Y → PairSpace), IsDiracSymbol γ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞ Z ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace) ∞ q ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ s ∧
      ∀ (c : ℝ → Y → ℝ) (w : ℝ → MonopoleFloer.Field Y),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
        IsSmoothFamily w → ∀ p,
          ∑ i, γ i (frameDeriv (cylinderFrame e) i (slabField c w) p) + Z p (slabField c w p) +
              q p (slabField c w p) (slabField c w p) + s p =
            slabField (fun t y => slabDivergence he c w (t, y))
              (fun t => gaugeVelocity he u c w t + gradient he u (fun _ => 0) (w t)) p := by
  have hn := contMDiff_direction he u hu hu0
  exact ⟨slabSymbol, slabPotential he u, slabQuadratic he u,
    slabField 0 fun _ => gradient he u (fun _ => 0) 0, isDiracSymbol_slabSymbol,
    contMDiff_slabPotential he u hn, contMDiff_slabQuadratic he u hn,
    contMDiff_slabField contMDiff_const
      (isSmoothFamily_gradient he hn (P := ℝ) ⟨contMDiff_const, contMDiff_const⟩),
    fun c w hc hw => slabSystem_slabField he u hc hw⟩

end FurtherProofs.MonopoleKnot

end
