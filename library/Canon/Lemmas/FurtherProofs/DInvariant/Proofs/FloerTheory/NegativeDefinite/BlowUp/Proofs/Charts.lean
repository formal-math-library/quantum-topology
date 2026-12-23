import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Sum

/-!
# Multiplication by `i` in the charts of a blow-up

The change between the two charts about the exceptional sphere is `(u, z) ↦ (1 / u, u z)`, and
off the sphere a chart is the collapse followed by the ball.  Both are complex differentiable.
So to be multiplication by `i` in a chart at a point does not depend on the chart, and off the
sphere it is to be carried from multiplication by `i` in the ball.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsComplexAt`: being multiplication
  by `i` in a chart.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.chartMap_transition`: the
  change of charts.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.isComplexAt_transition`:
  the independence.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.mfderiv_chartMap`: the
  charts off the sphere. -/

open scoped Manifold ContDiff Topology ComplexConjugate

open Set Function Filter BordismB Kirby Kirby.ProjectivePlane
  FurtherProofs.DInvariant.Kirby.ProjectivePlane

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart collapseAt collapseA
  collapseB affineCoord)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The change from the chart `1` to the chart `0` on the points of the plane. -/
theorem planeChart_transition {q : C2} (hq : q.1 ≠ 0) :
    planeChart 1 q = planeChart 0 (q.1⁻¹, q.1 * q.2) := by
  simp only [planeChart, chartInv, HandleCalculus.Wall.BlowUp.affineCoord_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  refine mk_eq_mk_iff.2 ⟨q.1, funext fun k => ?_⟩
  obtain ⟨u, z⟩ := q
  have hq' : (u : ℂ) ≠ 0 := hq
  have hn : (Complex.normSq u : ℂ) = u * conj u := (Complex.mul_conj u).symm
  have hc : conj u ≠ 0 := (map_ne_zero _).2 hq'
  fin_cases k <;> simp [vec_zero, vec_one, hn] <;> field_simp
  ring

/-- Only the points off the first axis of the chart `1` lie in the chart `0`. -/
theorem fst_ne_zero_of_planeChart_eq {q q' : C2} (e : planeChart 1 q = planeChart 0 q') :
    q.1 ≠ 0 := fun h => by
  simp only [planeChart, chartInv, HandleCalculus.Wall.BlowUp.affineCoord_apply,
    ContinuousLinearEquiv.symm_apply_apply] at e
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e.symm
  simpa [vec_zero, vec_one, h] using congrFun ha 0

/-- The complex differential of the change of charts. -/
theorem hasFDerivAt_transition {q : C2} (hq : q.1 ≠ 0) :
    HasFDerivAt (fun p : C2 => ((p.1⁻¹, p.1 * p.2) : C2))
      (((-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)) q :=
  ((hasDerivAt_inv hq).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
    (hasFDerivAt_fst.mul hasFDerivAt_snd)

/-- The differential of the change of charts is onto. -/
theorem surjective_fderiv_transition {q : C2} (hq : q.1 ≠ 0) :
    Surjective (((-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (q.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)) := fun b =>
  ⟨(-(q.1 ^ 2) * b.1, q.1⁻¹ * (b.2 + q.2 * (q.1 ^ 2 * b.1))), by
    ext <;> simp <;> field_simp <;> ring⟩

/-- The differentials of the collapses commute with multiplication by `i`. -/
theorem fderiv_collapseAt_smul (k : Fin 3) (q a : C2) :
    fderiv ℝ (collapseAt k) q (Complex.I • a) = Complex.I • fderiv ℝ (collapseAt k) q a := by
  rw [collapseAt]
  split_ifs <;>
    simp [HandleCalculus.Wall.BlowUp.fderiv_collapseA, HandleCalculus.Wall.BlowUp.fderiv_collapseB,
      mul_add, mul_left_comm]

/-- The collapses are smooth. -/
theorem contDiff_collapseAt (k : Fin 3) : ContDiff ℝ ∞ (collapseAt k) := by
  rw [collapseAt]
  split_ifs
  · exact (contDiff_fst.mul contDiff_snd).prodMk contDiff_snd
  · exact contDiff_snd.prodMk (contDiff_fst.mul contDiff_snd)

/-- The collapse of a point of the sphere is the origin. -/
theorem collapseAt_eq_zero (k : Fin 3) {q : C2} (hq : q.2 = 0) : collapseAt k q = 0 := by
  rw [collapseAt]
  split_ifs <;> simp [collapseA, collapseB, hq]

section Transition

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : C2 → X} {τ : C2 → C2} {q : C2}

/-- The differentials of two parametrisations related by a change of parameters. -/
theorem mfderiv_of_transition {L : C2 →L[ℝ] C2} (he : f =ᶠ[𝓝 q] g ∘ τ)
    (hg : MDifferentiableAt 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q)) (hL : HasFDerivAt τ L q) (a : C2) :
    (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q a : R4) = mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) (L a) := by
  rw [he.mfderiv_eq, mfderiv_comp q hg hL.hasMFDerivAt.mdifferentiableAt, hL.hasMFDerivAt.mfderiv]
  rfl

/-- A function of tangent vectors has the same values along both parametrisations. -/
theorem apply_of_transition {β : Sort*} {L : C2 →L[ℝ] C2} (he : f =ᶠ[𝓝 q] g ∘ τ)
    (hg : MDifferentiableAt 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q)) (hL : HasFDerivAt τ L q)
    (Φ : ∀ x : X, TangentSpace (𝓡∂ 4) x → β) (a : C2) :
    Φ (f q) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q a) =
      Φ (g (τ q)) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) (L a)) := by
  have key : ∀ (x : X) (v : R4), x = g (τ q) → Φ x v = Φ (g (τ q)) v :=
    fun x v hx => by subst hx; rfl
  exact (key (f q) _ he.eq_of_nhds).trans
    (congrArg (fun w : R4 => Φ (g (τ q)) w) (mfderiv_of_transition he hg hL a))

/-- A change of parameters with surjective complex linear differential keeps commuting with `i`. -/
theorem forall_smul_iff_of_transition {L : C2 →L[ℂ] C2} (he : f =ᶠ[𝓝 q] g ∘ τ)
    (hg : MDifferentiableAt 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q))
    (hL : HasFDerivAt τ (L.restrictScalars ℝ) q) (hsurj : Surjective L)
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :
    (∀ a : C2, J (f q) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q a) =
        mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q (Complex.I • a)) ↔
      ∀ b : C2, J (g (τ q)) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) b) =
        mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) (Complex.I • b) := by
  have hJd : ∀ a : C2, (J (f q) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q a) : R4) =
      J (g (τ q)) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) (L a)) :=
    apply_of_transition he hg hL (β := R4) fun x v => J x v
  have hd : ∀ a : C2, (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) f q (Complex.I • a) : R4) =
      mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) (Complex.I • L a) := fun a =>
    (mfderiv_of_transition he hg hL _).trans
      (congrArg (fun v : C2 => (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) g (τ q) v : R4)) (L.map_smul _ a))
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := hsurj b
    exact (hJd a).symm.trans ((h a).trans (hd a))
  · intro h a
    exact (hJd a).trans ((h (L a)).trans (hd a).symm)

end Transition

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- The endomorphisms `J` are multiplication by `i` in the chart of index `k` at `q`. -/
def IsComplexAt (j₂ : reversedPlane.carrier → W'.carrier)
    (J : ∀ x : W'.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (k : Fin 3)
    (q : C2) : Prop :=
  ∀ a : C2, J (chartMap j₂ k q) (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) q a) =
    mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) q (Complex.I • a)

namespace IsBlowUp

/-- The change of charts in the blow-up. -/
theorem chartMap_transition {q : C2} (hq : q.1 ≠ 0) :
    chartMap j₂ 1 q = chartMap j₂ 0 (q.1⁻¹, q.1 * q.2) :=
  congrArg (planeMap j₂) (planeChart_transition hq)

/-- A common value of the two charts is related by the change of charts. -/
theorem eq_transition (h : IsBlowUp W W' i j₁ j₂) {q q' : C2}
    (e : chartMap j₂ 1 q = chartMap j₂ 0 q') : q.1 ≠ 0 ∧ q' = (q.1⁻¹, q.1 * q.2) := by
  have hq := fst_ne_zero_of_planeChart_eq (h.injOn_planeMap
    (HandleCalculus.Wall.BlowUp.planeChart_ne (by decide) q)
    (HandleCalculus.Wall.BlowUp.planeChart_ne (by decide) q') e)
  exact ⟨hq, h.injective_chartMap (by decide) (e.symm.trans (chartMap_transition hq))⟩

/-- **Multiplication by `i` in one chart is multiplication by `i` in the other.** -/
theorem isComplexAt_transition (h : IsBlowUp W W' i j₁ j₂)
    {J : ∀ x : W'.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {q : C2}
    (hq : q.1 ≠ 0) :
    IsComplexAt j₂ J 1 q ↔ IsComplexAt j₂ J 0 (q.1⁻¹, q.1 * q.2) := by
  have hL := (hasFDerivAt_transition hq).restrictScalars ℝ
  have he : chartMap j₂ 1 =ᶠ[𝓝 q] chartMap j₂ 0 ∘ fun p : C2 => (p.1⁻¹, p.1 * p.2) := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hq] with p hp
    exact chartMap_transition hp
  exact forall_smul_iff_of_transition he
    ((h.isLocalDiffeomorph_chartMap (by decide) _).mdifferentiableAt (by simp)) hL
    (surjective_fderiv_transition hq) J

/-- The charts off the sphere lie in the bordism less the point. -/
theorem collapseAt_ne {k : Fin 3} (hk : k ≠ 2) {q : C2} (hq : q.2 ≠ 0) :
    toR4 (collapseAt k q) ≠ 0 :=
  (HandleCalculus.Wall.BlowUp.planeChart_eq_inversion hk hq).1

/-- The ball less its centre misses the centre. -/
theorem ball_ne (h : IsBlowUp W W' i j₁ j₂) {v : R4} (hv : v ≠ 0) : i v ≠ i 0 :=
  fun e => hv (h.left_inj e)

/-- The points of the exceptional sphere do not come from the bordism. -/
theorem notMem_image_left (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) {q : C2}
    (hq : q.2 = 0) : chartMap j₂ k q ∉ j₁ '' {i 0}ᶜ := fun hmem => by
  have hn : toPlane.symm (planeChart k q) ≠ planeBall 0 :=
    toPlane_symm_ne (HandleCalculus.Wall.BlowUp.planeChart_ne hk q)
  obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ :=
    h.inter.subset ⟨hmem, ⟨_, hn, show j₂ (toPlane.symm (planeChart k q)) = _ from rfl⟩⟩
  rw [h.glue v hv] at e
  have hv' : EuclideanGeometry.inversion (0 : R4) 1 v ≠ 0 := fun e' =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e')
  have e' : planeBall (EuclideanGeometry.inversion 0 1 v) = toPlane.symm (planeChart k q) :=
    h.injOn₂ (toPlane_symm_ne fun e'' =>
      hv' ((LeftInverse.injective (chartFun_chartInv 2)) e'')) hn e
  exact HandleCalculus.Wall.BlowUp.planeChart_ne_inversion hk hq _
    (toPlane.symm.injective e').symm

/-- **The differential of a chart off the sphere** is that of the collapse followed by those of
the ball and of the gluing map. -/
theorem mfderiv_chartMap (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) {q : C2}
    (hq : q.2 ≠ 0) (a : C2) :
    (mfderiv 𝓘(ℝ, C2) (𝓡∂ 4) (chartMap j₂ k) q a : R4) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (i (toR4 (collapseAt k q)))
        (mfderiv (𝓡 4) (𝓡∂ 4) i (toR4 (collapseAt k q))
          (toR4 (fderiv ℝ (collapseAt k) q a))) := by
  have hne := collapseAt_ne hk hq
  have he : chartMap j₂ k =ᶠ[𝓝 q] (j₁ ∘ i) ∘ fun p : C2 => toR4 (collapseAt k p) := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with p hp
    exact h.chartMap_eq hk hp
  have hd : HasFDerivAt (fun p : C2 => toR4 (collapseAt k p))
      ((toR4 : C2 →L[ℝ] R4).comp (fderiv ℝ (collapseAt k) q)) q :=
    toR4.hasFDerivAt.comp q
      ((contDiff_collapseAt k).differentiable (by simp) q).hasFDerivAt
  have h1 : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j₁ (i (toR4 (collapseAt k q))) :=
    (h.smooth₁ ⟨_, h.ball_ne hne⟩).mdifferentiableAt (by simp)
  have h2 := (h.left (toR4 (collapseAt k q))).mdifferentiableAt (by simp)
  rw [he.mfderiv_eq, mfderiv_comp q (h1.comp (toR4 (collapseAt k q)) h2) hd.hasMFDerivAt.mdifferentiableAt,
    mfderiv_comp _ h1 h2, hd.hasMFDerivAt.mfderiv]
  rfl

end IsBlowUp

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
