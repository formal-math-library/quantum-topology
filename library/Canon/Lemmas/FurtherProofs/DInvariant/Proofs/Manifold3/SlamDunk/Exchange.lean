import Canon.Lemmas.Manifold3.SlamDunk.Move
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Dunk
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Squash

/-!
# The slam dunk

Surgery with the coefficient `(a c - d) / c` on a component is surgery with the integral
coefficient `a / 1` on it and `c / d` on a meridian of it: regluing the solid torus by the
coefficient `a / 1` turns its core into a circle isotopic to the meridian.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.exists_slamDunk`: the slam dunk, with
  the new link and tube given by formulas on the old tube. -/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The slam dunk.**  Let the coefficient of the component `j` be `(a c - d) / c` and let `L'`
be the link with the meridian `t ↦ T j (0, e^{it} / 2)` added.  Then the same manifold is the
surgery along a tube of `L'` with `a / 1` at `j`, `c / d` at the meridian and the other
coefficients unchanged; the tube is the old one, squeezed at `j`, and the parallel of the
meridian runs in one disc of the old tube. -/
theorem IsOrientedDehnSurgery.exists_slamDunk (h : IsOrientedDehnSurgery oY T p q oM) (j : Fin n)
    {a c d : ℤ} (hp : p j = a * c - d) (hq : q j = c) {L' : Knot.Link (𝓡 3) Y (n + 1)}
    (hL : ∀ i t, L' (Fin.castSucc i) t = L i t)
    (hm : ∀ t : ℝ, L' (Fin.last n) t = T j (0, Complex.exp (t * Complex.I) / 2)) :
    ∃ T' : Knot.Tube L',
      (∀ i t w, T' (Fin.castSucc i) (t, w) =
        T i (t, Knot.radialShrink (Pi.single (M := fun _ => ℝ) j 16 i) w)) ∧
      (∃ (θ₀ : ℝ) (z₀ : ℂ), z₀ ≠ 0 ∧ ∀ σ : ℝ,
        T' (Fin.last n) (σ, 1) = T j (θ₀, z₀ * Complex.exp (σ * Complex.I))) ∧
      IsOrientedDehnSurgery oY T' (Fin.snoc (Function.update p j a) c)
        (Fin.snoc (Function.update q j 1) d) oM := by
  classical
  obtain ⟨hM2, hTo, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := id h
  obtain ⟨g, k, hg, hginj, hks, hko, hcov, hglue, -, -⟩ := h.exists_data_of_det hdet
  obtain ⟨ψ, hψhalf, hψR, hψdet⟩ := Complex.exists_diffeomorph_half
  obtain ⟨Φ, hΦT, hΦR, hΦo⟩ := T.exists_diffeomorph_disc j ψ hψR hψdet hTo
  have hψs : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψ's : ContDiff ℝ ∞ ψ.symm := contMDiff_iff_contDiff.1 ψ.symm.contMDiff
  have hψ0 : ψ.symm 0 = 1 / 2 := by rw [← hψhalf, ψ.symm_apply_apply]
  -- the radius of the tube of the meridian
  obtain ⟨ρ, hρ, hρψ⟩ : ∃ ρ > 0, ∀ z : ℂ, ‖z‖ < ρ → 1 / 4 < ‖ψ.symm z‖ := by
    have hc : ContinuousAt (fun z => ‖ψ.symm z‖) 0 := (ψ.symm.continuous.norm).continuousAt
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_const_lt (u := 1 / 4) (by simp only [hψ0]; norm_num))
    exact ⟨ρ, hρ, fun z hz => hb (by simpa using hz)⟩
  set Sm : ℝ := ρ⁻¹ ^ 2
  have hSm : 0 ≤ Sm := by positivity
  have hS : ∀ i, 0 ≤ Pi.single (M := fun _ => ℝ) j 16 i := fun i => by
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  set σ := dunk T j a with hσ
  set σ' := undunk T j a with hσ'
  -- the move
  set Ψ : Y → Y := fun y => σ (Φ (σ' y)) with hΨ
  set C : Set Y := {y | ∃ t z, ‖z‖ ≤ 1 ∧ T j (t, z) = y} with hC
  have hΨout : ∀ y ∉ C, Ψ y = y := fun y hy => by
    simp only [hΨ, hσ, hσ']
    rw [hΦR _ (undunk_ne_of_forall_ne T j a fun t z hz e => hy ⟨t, z, hz, e⟩), dunk_undunk]
  have hΨT : ∀ t z, Ψ (σ (T j (t, z))) = σ (T j (t, ψ z)) := fun t z => by
    simp only [hΨ, hσ, hσ', undunk_dunk, hΦT]
  have hΨinj : Function.Injective Ψ := fun y y' hyy => by
    have h1 := Φ.injective ((Function.LeftInverse.injective (undunk_dunk T j a)) hyy)
    exact Function.LeftInverse.injective (dunk_undunk T j a) h1
  -- the map into the tube of the meridian
  set ν : ℝ × ℂ → ℝ × ℂ := fun x =>
    (-x.1, ψ.symm ((starRingEnd ℂ) (Knot.radialShrink Sm x.2))) with hν
  have hνnorm : ∀ x, 1 / 4 < ‖(ν x).2‖ := fun x => hρψ _ (by
    rw [Complex.norm_conj]
    exact Knot.norm_radialShrink_lt hρ le_rfl _)
  have hν0 : ∀ x, (ν x).2 ≠ 0 := fun x h0 => by
    have := hνnorm x
    rw [h0, norm_zero] at this
    linarith
  have hνinj : ∀ x x', (ν x).2 = (ν x').2 → x.2 = x'.2 := fun x x' e =>
    Knot.radialShrink_injective hSm ((starRingEnd ℂ).injective (ψ.symm.injective e))
  have hνs : ContDiff ℝ ∞ ν :=
    (contDiff_fst.neg).prodMk (hψ's.comp (Complex.conjCLE.contDiff.comp
      (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => hSm)))
  set μ : ℝ × ℂ → Y := fun x => σ (T j (ν x)) with hμ
  have hμs : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ μ x := fun x =>
    (contMDiffAt_dunk T j a (t := (ν x).1) (hν0 x)).comp x
      ((T.contMDiff_self j).comp hνs.contMDiff x)
  have hνo : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex) ν x := by
    intro x
    have h1 : HasFDerivAt (fun w => (starRingEnd ℂ) (Knot.radialShrink Sm w))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (Knot.radialShrink Sm) x.2)) x.2 :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x.2
        ((((Knot.contDiff_radialShrink (g := fun _ : ℂ => Sm) contDiff_const contDiff_id
          fun _ => hSm)).differentiable (by simp)) x.2).hasFDerivAt
    set v := (starRingEnd ℂ) (Knot.radialShrink Sm x.2)
    have h2 := ((hψ's.differentiable (by simp)) v).hasFDerivAt.comp x.2 h1
    have h3 : HasFDerivAt (Prod.map (fun t : ℝ => -t)
        (ψ.symm ∘ fun w => (starRingEnd ℂ) (Knot.radialShrink Sm w)))
        (((-ContinuousLinearMap.id ℝ ℝ)).prodMap
          ((fderiv ℝ ψ.symm v).comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
            (fderiv ℝ (Knot.radialShrink Sm) x.2)))) x :=
      (hasFDerivAt_id x.1).neg.prodMap x h2
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show ν = Prod.map (fun t : ℝ => -t)
      (ψ.symm ∘ fun w => (starRingEnd ℂ) (Knot.radialShrink Sm w)) from rfl, h3.fderiv]
    have hneg : LinearMap.det (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = -1 := by
      rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id]
      simp
    change 0 < LinearMap.det ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      ((fderiv ℝ ψ.symm v).toLinearMap ∘ₗ (Complex.conjAe.toLinearMap ∘ₗ
        (fderiv ℝ (Knot.radialShrink Sm) x.2).toLinearMap)))
    rw [LinearMap.det_prodMap, LinearMap.det_comp, LinearMap.det_comp, hneg,
      Complex.det_conjAe]
    have hψd : 0 < LinearMap.det (fderiv ℝ ψ.symm v).toLinearMap := by
      have h4 := ((hψs.differentiable (by simp)) (ψ.symm v)).hasFDerivAt.comp v
        ((hψ's.differentiable (by simp)) v).hasFDerivAt
      rw [show (ψ ∘ ψ.symm : ℂ → ℂ) = id from funext ψ.apply_symm_apply] at h4
      have h5 : (fderiv ℝ ψ (ψ.symm v)).toLinearMap ∘ₗ (fderiv ℝ ψ.symm v).toLinearMap =
          LinearMap.id := congrArg ContinuousLinearMap.toLinearMap (h4.unique (hasFDerivAt_id v))
      have h6 := congrArg LinearMap.det h5
      rw [LinearMap.det_comp, LinearMap.det_id] at h6
      exact (pos_iff_pos_of_mul_pos (by rw [h6]; exact one_pos)).1 (hψdet _)
    have hrd : 0 < LinearMap.det (fderiv ℝ (Knot.radialShrink Sm) x.2).toLinearMap :=
      Knot.det_fderiv_radialShrink_pos hSm x.2
    nlinarith [mul_pos hψd hrd]
  have hμo : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).PreservesAt oY μ x := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := σ) (f := T j ∘ ν)
      (preservesAt_dunk T j a hTo (t := (ν x).1) (hν0 x))
      ((hTo j (ν x)).comp (hνo x) ((T.contMDiff_self j).mdifferentiableAt (by simp))
        (hνs.differentiable (by simp) x).mdifferentiableAt)
      ((contMDiffAt_dunk T j a (t := (ν x).1) (hν0 x)).mdifferentiableAt (by simp))
      (((T.contMDiff_self j).comp hνs.contMDiff).mdifferentiableAt (by simp))
  -- the tube
  have hμcore : ∀ t, μ (t, 0) = L' (Fin.last n) t := by
    intro t
    have e1 : ν (t, 0) = (-t, Complex.exp ((Real.log (1 / 2) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
      simp only [hν, Knot.radialShrink_zero, map_zero, hψ0]
      refine Prod.ext rfl ?_
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      simp
    simp only [hμ]
    rw [e1, hσ, dunk_apply_exp, hm]
    congr 2
    rw [mul_zero, zero_sub, neg_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num)]
    push_cast
    ring
  set W : Fin (n + 1) → ℝ × ℂ → Y :=
    Fin.snoc (fun i => (T.squash (Pi.single j 16) hS i : ℝ × ℂ → Y)) μ with hW
  have hWc : ∀ i, W (Fin.castSucc i) = T.squash (Pi.single j 16) hS i := fun i =>
    Fin.snoc_castSucc (α := fun _ => ℝ × ℂ → Y) _ _ i
  have hWl : W (Fin.last n) = μ := Fin.snoc_last (α := fun _ => ℝ × ℂ → Y) _ _
  have hdisj : ∀ i x x', T.squash (Pi.single j 16) hS i x ≠ μ x' := by
    rintro i ⟨t, w⟩ x' e
    obtain ⟨t', w', h1, h2⟩ := exists_dunk_apply_eq T j a (ν x').1 (ν x').2
    simp only [hμ, hσ] at e
    rw [Knot.Tube.squash_apply, h1] at e
    obtain ⟨rfl, hw, -⟩ := T.injective e
    have h3 : ‖Knot.radialShrink (Pi.single (M := fun _ => ℝ) i 16 i) w‖ < 1 / 4 := by
      rw [Pi.single_eq_same]
      exact Knot.norm_radialShrink_lt (by norm_num) (by norm_num) w
    rw [hw, h2] at h3
    linarith [hνnorm x']
  let T' : Knot.Tube L' :=
    { toFun := W
      contMDiff' := fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hWl, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact fun x => hμs x
        · rw [hWc]; exact (T.squash (Pi.single j 16) hS).contMDiff i
      periodic' := fun i t w => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hWl]
          simp only [hμ, hν]
          congr 1
          rw [show -(t + 2 * Real.pi) = -t + ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            T.apply_add_int_mul]
        · rw [hWc]; exact (T.squash (Pi.single j 16) hS).periodic i t w
      mfderiv_injective' := fun i x => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hWl, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (SurgeryData.bijective_mfderiv_of_preservesAt (hμo x)).1
        · rw [hWc]; exact (T.squash (Pi.single j 16) hS).mfderiv_injective i x
      injective' := fun i i' t t' w w' => by
        refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun i' => ?_) i' <;>
          simp only [hWl, hWc] <;> intro e
        · obtain ⟨-, hw, l, hl⟩ :=
            T.injective (Function.LeftInverse.injective (undunk_dunk T j a) e)
          refine ⟨trivial, hνinj (t, w) (t', w') hw, -l, ?_⟩
          simp only at hl
          push_cast
          linarith
        · exact absurd e.symm (hdisj _ _ _)
        · exact absurd e (hdisj _ _ _)
        · obtain ⟨rfl, hh⟩ := (T.squash (Pi.single j 16) hS).injective e
          exact ⟨rfl, hh⟩
      core' := fun i t => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hWl]; exact hμcore t
        · rw [hWc, (T.squash (Pi.single j 16) hS).core, hL] }
  have hTc : ∀ i x, T' (Fin.castSucc i) x = T.squash (Pi.single j 16) hS i x := fun i x =>
    congrFun (hWc i) x
  have hTl : ∀ x, T' (Fin.last n) x = μ x := congrFun hWl
  refine ⟨T', fun i t w => (hTc i (t, w)).trans (T.squash_apply _ hS i t w), ?_, ?_⟩
  · obtain ⟨u₀, θ₀, hz⟩ := SurgeryData.exists_exp_eq (hν0 (0, 1))
    refine ⟨θ₀, Complex.exp ((u₀ : ℂ) + ((a * θ₀ : ℝ) : ℂ) * Complex.I), Complex.exp_ne_zero _,
      fun t => ?_⟩
    rw [hTl]
    simp only [hμ]
    rw [show ν (t, 1) = (-t, Complex.exp ((u₀ : ℂ) + (θ₀ : ℂ) * Complex.I)) from
      Prod.ext rfl hz.symm, hσ, dunk_apply_exp, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have hTo' : T'.PreservesOrientation oY := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro x
      rw [show (T' (Fin.last n) : ℝ × ℂ → Y) = μ from hWl]
      exact hμo x
    · rw [show (T' (Fin.castSucc i) : ℝ × ℂ → Y) = T.squash (Pi.single j 16) hS i from hWc i]
      exact Knot.Tube.squash_preservesOrientation hTo _ hS i
  -- the complement of the new link under the move
  have hcomp : ∀ y ∈ L'.complement, y ∈ L.complement ∧ Φ (σ' y) ∈ L.complement ∧
      Ψ y ∈ L.complement := by
    intro y hy
    rw [Knot.Link.mem_complement] at hy
    have hyL : y ∈ L.complement := by
      rw [Knot.Link.mem_complement]
      intro i t e
      exact hy _ t ((hL i t).trans e)
    have hσy := undunk_mem_complement T j a hyL
    have h2 : Φ (σ' y) ∈ L.complement := by
      rw [Knot.Link.mem_complement] at hσy ⊢
      intro i t e
      rw [← T.core i t] at e
      rcases eq_or_ne i j with rfl | hij
      · have e1 : Φ (T i (t, 1 / 2)) = Φ (σ' y) := by rw [hΦT, hψhalf, e]
        apply hy (Fin.last n) (-t)
        rw [← hμcore, ← dunk_undunk T i a y]
        simp only [hμ, hν, Knot.radialShrink_zero, map_zero, hψ0, neg_neg]
        exact congrArg σ (Φ.injective e1)
      · have e1 : Φ (T i (t, 0)) = T i (t, 0) := hΦR _ fun t' z _ e2 => hij (T.injective e2).1.symm
        rw [← e1] at e
        exact hσy i t ((T.core i t).symm.trans (Φ.injective e))
    exact ⟨hyL, h2, dunk_mem_complement T j a h2⟩
  have hΨd : ∀ y ∈ L'.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ oY.PreservesAt oY Ψ y := by
    intro y hy
    by_cases hyC : y ∈ C
    · obtain ⟨t, z, -, rfl⟩ := hyC
      obtain ⟨hyL, h2, -⟩ := hcomp _ hy
      have hz : z ≠ 0 := fun e => by
        subst e
        exact ((Knot.Link.mem_complement _ _).1 hyL) j t (T.core j t).symm
      have hσt : ∃ t' z', σ' (T j (t, z)) = T j (t', z') := by
        obtain ⟨t', z', e, -⟩ :=
          exists_surgeryMap_apply_eq T (Function.update (1 : Fin n → ℤ) j a)
            (-Function.update (0 : Fin n → ℤ) j 1) (-Function.update (0 : Fin n → ℤ) j (-1))
            (Function.update (1 : Fin n → ℤ) j 0) j t z
        exact ⟨t', z', e⟩
      obtain ⟨t', z', e'⟩ := hσt
      have hψz : ψ z' ≠ 0 := fun e => by
        rw [e', hΦT, e] at h2
        exact ((Knot.Link.mem_complement _ _).1 h2) j t' (T.core j t').symm
      have d1 := contMDiffAt_undunk T j a (t := t) hz
      have d3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ σ (Φ (σ' (T j (t, z)))) := by
        rw [e', hΦT]
        exact contMDiffAt_dunk T j a hψz
      have p3 : oY.PreservesAt oY σ (Φ (σ' (T j (t, z)))) := by
        rw [e', hΦT]
        exact preservesAt_dunk T j a hTo hψz
      exact ⟨ContMDiffAt.comp (g := σ) (f := Φ ∘ σ') (T j (t, z)) d3
          ((Φ.contMDiff _).comp (T j (t, z)) d1),
        Manifold.Orientation.PreservesAt.comp (g := σ) (f := Φ ∘ σ') p3
          ((hΦo _).comp (preservesAt_undunk T j a hTo (t := t) hz)
            (Φ.contMDiff.mdifferentiableAt (by simp)) (d1.mdifferentiableAt (by simp)))
          (d3.mdifferentiableAt (by simp))
          (((Φ.contMDiff _).comp _ d1).mdifferentiableAt (by simp))⟩
    · have hev : Ψ =ᶠ[𝓝 y] id := by
        filter_upwards [(T.isClosed_image_disc j 1).isOpen_compl.mem_nhds hyC] with y' hy'
        exact hΨout y' hy'
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq hev,
        (oY.preservesAt_id y).congr_of_eventuallyEq hev.symm⟩
  set E : L'.complement → M := fun y => g (Ψ y) with hE
  have hgd : ∀ y ∈ L'.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (g ∘ Ψ) y ∧
      oY.PreservesAt oM (g ∘ Ψ) y := fun y hy =>
    ⟨(hg _ (hcomp y hy).2.2).1.comp y (hΨd y hy).1,
      (hg _ (hcomp y hy).2.2).2.comp (hΨd y hy).2
        ((hg _ (hcomp y hy).2.2).1.mdifferentiableAt (by simp))
        ((hΨd y hy).1.mdifferentiableAt (by simp))⟩
  have hEs : ContMDiff (𝓡 3) (𝓡 3) ∞ E := fun y =>
    (hgd _ y.2).1.comp y (contMDiff_subtype_val y)
  have hEo : ∀ y : L'.complement, (oY.restrictOpens L'.complement).PreservesAt oM E y := fun y =>
    Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : L'.complement → Y)) (g := g ∘ Ψ)
      (hgd _ y.2).2 (oY.restrictOpens_preserves L'.complement y)
      ((hgd _ y.2).1.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
  have hEinj : Function.Injective E := fun y y' e => Subtype.ext (hΨinj
    (hginj (hcomp _ y.2).2.2 (hcomp _ y'.2).2.2 e))
  -- the parametrizations of the new solid tori
  set φ₁ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, ψ (Knot.radialShrink 16 x.2)) with hφ₁
  have hφ0 : ∀ x, (φ₁ x).2 ≠ 0 := fun x e => by
    have h1 : Knot.radialShrink 16 x.2 = 1 / 2 := ψ.injective (e.trans hψhalf.symm)
    have h2 := Knot.norm_radialShrink_lt (s := 16) (r := 1 / 4) (by norm_num) (by norm_num) x.2
    rw [h1] at h2
    norm_num at h2
  set κ : ℝ × ℂ → M := fun x => g (σ (T j (φ₁ x))) with hκ
  set κm : ℝ × ℂ → M := fun x => k j (-x.1, (starRingEnd ℂ) (Knot.radialShrink Sm x.2)) with hκm
  have hκd : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ x ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oM κ x := by
    intro x
    have hz : T j (φ₁ x) ∈ L.complement := T.mem_complement j _ (hφ0 x)
    have d0 : ContDiff ℝ ∞ φ₁ := contDiff_fst.prodMk (hψs.comp
      (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => by norm_num))
    have d1 := contMDiffAt_dunk T j a (t := (φ₁ x).1) (hφ0 x)
    have dg := hg _ (dunk_mem_complement T j a hz)
    refine ⟨dg.1.comp x (d1.comp x ((T.contMDiff_self j).comp d0.contMDiff x)), ?_⟩
    refine Manifold.Orientation.PreservesAt.comp (g := g) (f := σ ∘ (T j ∘ φ₁)) dg.2
      (Manifold.Orientation.PreservesAt.comp (g := σ) (f := T j ∘ φ₁)
        (preservesAt_dunk T j a hTo (t := (φ₁ x).1) (hφ0 x))
        ((hTo j _).comp ?_ ((T.contMDiff_self j).mdifferentiableAt (by simp))
          (d0.differentiable (by simp) x).mdifferentiableAt)
        (d1.mdifferentiableAt (by simp))
        (((T.contMDiff_self j).comp d0.contMDiff).mdifferentiableAt (by simp)))
      (dg.1.mdifferentiableAt (by simp))
      ((d1.comp x ((T.contMDiff_self j).comp d0.contMDiff x)).mdifferentiableAt (by simp))
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have hr := (((Knot.contDiff_radialShrink (g := fun _ : ℂ => (16 : ℝ)) contDiff_const
      contDiff_id fun _ => by norm_num)).differentiable (by simp) x.2).hasFDerivAt
    have h3 : HasFDerivAt (Prod.map (id : ℝ → ℝ) (ψ ∘ Knot.radialShrink 16))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap ((fderiv ℝ ψ (Knot.radialShrink 16 x.2)).comp
          (fderiv ℝ (Knot.radialShrink 16) x.2))) x :=
      (hasFDerivAt_id x.1).prodMap x
        (((hψs.differentiable (by simp)) _).hasFDerivAt.comp x.2 hr)
    rw [show φ₁ = Prod.map (id : ℝ → ℝ) (ψ ∘ Knot.radialShrink 16) from rfl, h3.fderiv]
    change 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      ((fderiv ℝ ψ (Knot.radialShrink 16 x.2)).toLinearMap ∘ₗ
        (fderiv ℝ (Knot.radialShrink 16) x.2).toLinearMap))
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_comp]
    exact mul_pos (hψdet _) (Knot.det_fderiv_radialShrink_pos (by norm_num) x.2)
  have hκms : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κm :=
    (hks j).comp ((contDiff_fst.neg).prodMk (Complex.conjCLE.contDiff.comp
      (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => hSm))).contMDiff
  have hκmo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oM κm := by
    intro x
    have hd : ContDiff ℝ ∞ fun y : ℝ × ℂ => (y.1, Knot.radialShrink Sm y.2) :=
      contDiff_fst.prodMk (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => hSm)
    have he : κm = k j ∘ (angleChange (-1) 0 0 (-1) ∘
        fun y : ℝ × ℂ => (y.1, Knot.radialShrink Sm y.2)) := by
      funext y
      simp only [hκm, Function.comp_apply, angleChange_neg_one_neg_one]
    rw [he]
    refine Manifold.Orientation.PreservesAt.comp (g := k j) (hko j _)
      ((preservesAt_angleChange (by norm_num) _).comp ?_
        (angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt
        (hd.differentiable (by simp) x).mdifferentiableAt)
      ((hks j).mdifferentiableAt (by simp))
      (((angleChange (-1) 0 0 (-1)).differentiableAt.comp x
        (hd.differentiable (by simp) x)).mdifferentiableAt)
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have h3 : HasFDerivAt (Prod.map (id : ℝ → ℝ) (Knot.radialShrink Sm))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (Knot.radialShrink Sm) x.2)) x :=
      (hasFDerivAt_id x.1).prodMap x (((Knot.contDiff_radialShrink (g := fun _ : ℂ => Sm)
        contDiff_const contDiff_id fun _ => hSm).differentiable (by simp)) x.2).hasFDerivAt
    rw [show (fun y : ℝ × ℂ => (y.1, Knot.radialShrink Sm y.2)) =
      Prod.map (id : ℝ → ℝ) (Knot.radialShrink Sm) from rfl, h3.fderiv]
    change 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      (fderiv ℝ (Knot.radialShrink Sm) x.2).toLinearMap)
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact Knot.det_fderiv_radialShrink_pos hSm x.2
  set K : Fin (n + 1) → ℝ × ℂ → M := Fin.snoc (Function.update k j κ) κm with hK
  have hKc : ∀ i, K (Fin.castSucc i) = Function.update k j κ i := fun i =>
    Fin.snoc_castSucc (α := fun _ => ℝ × ℂ → M) _ _ i
  have hKl : K (Fin.last n) = κm := Fin.snoc_last (α := fun _ => ℝ × ℂ → M) _ _
  refine ⟨hM2, hTo', E, K,
    (Fin.snoc (Function.update r j (-1)) (s j) : Fin (n + 1) → ℤ),
    (Fin.snoc (Function.update s j 0) (a * s j - r j) : Fin (n + 1) → ℤ),
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hEs.continuous hEinj
      (Manifold.isOpenMap_of_bijective_mfderiv (hEs.of_le (by simp))
        fun y => SurgeryData.bijective_mfderiv_of_preservesAt (hEo y)),
    hEs, ⟨oY.restrictOpens L'.complement, oY.restrictOpens_preserves L'.complement, hEo⟩,
    fun i => ?_, fun i => ?_, ?_, fun i => ?_, fun i y t u θ hy => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hKl]; exact hκms
    · rw [hKc]
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]; exact fun x => (hκd x).1
      · rw [Function.update_of_ne hij]; exact hks i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hKl]; exact hκmo
    · rw [hKc]
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]; exact fun x => (hκd x).2
      · rw [Function.update_of_ne hij]; exact hko i
  · refine eq_univ_of_forall fun m => ?_
    rcases hcov m with ⟨y, hy, rfl⟩ | ⟨i, t, rfl⟩
    · set y' := σ (Φ.symm (σ' y)) with hy'
      have hΨy : Ψ y' = y := by
        simp only [hΨ, hy', hσ, hσ', undunk_dunk, Φ.apply_symm_apply, dunk_undunk]
      by_cases hc : y' ∈ L'.complement
      · exact Or.inl ⟨⟨y', hc⟩, congrArg g hΨy⟩
      · rw [Knot.Link.mem_complement] at hc
        push Not at hc
        obtain ⟨i, t, hit⟩ := hc
        have hyL := (Knot.Link.mem_complement _ _).1 hy
        refine Fin.lastCases (motive := fun i => L' i t = y' → _) ?_ (fun i => ?_) i hit
        · intro e
          exfalso
          refine hyL j (-t) ?_
          rw [← hΨy, ← e, ← hμcore]
          simp only [hμ, hν, Knot.radialShrink_zero, map_zero, hψ0]
          rw [hΨT, hψhalf, T.core, hσ, dunk_link]
        · intro e
          rcases eq_or_ne i j with rfl | hij
          · refine Or.inr (mem_iUnion.2 ⟨Fin.castSucc i, (t, 0), ?_⟩)
            rw [hKc, Function.update_self]
            simp only [hκ, hφ₁, Knot.radialShrink_zero]
            rw [← hΨT, T.core, hσ, dunk_link, ← hL, e, hΨy]
          · exfalso
            refine hyL i t ?_
            rw [← hΨy, ← e, hL]
            exact (hΨout _ fun ⟨t', z, _, e'⟩ => hij (T.injective
              (e'.trans (T.core i t).symm)).1.symm).symm
    · rcases eq_or_ne i j with rfl | hij
      · refine Or.inr (mem_iUnion.2 ⟨Fin.last n, (-t, 0), ?_⟩)
        rw [hKl]
        simp [hκm]
      · refine Or.inr (mem_iUnion.2 ⟨Fin.castSucc i, (t, 0), ?_⟩)
        rw [hKc, Function.update_of_ne hij]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      linear_combination hdet j - s j * hp + r j * hq
    · simp only [Fin.snoc_castSucc]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simpa [Function.update_of_ne hij] using hdet i
  · show g (Ψ (y : Y)) = _
    revert hy
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hy
      simp only [Fin.snoc_last] at hy
      rw [hKl, hy, hTl]
      obtain ⟨u', hu'⟩ := Knot.exists_radialShrink_exp hSm u
      set t₁ : ℝ := -((d : ℝ) * θ + ((a * s j - r j : ℤ) : ℝ) * t) with ht₁
      set θ₁ : ℝ := -((c : ℝ) * θ + (s j : ℝ) * t) with hθ₁
      have hconj : ∀ b : ℝ, (starRingEnd ℂ) (Complex.exp ((u' : ℂ) + (b : ℂ) * Complex.I)) =
          Complex.exp ((u' : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) := fun b => by
        rw [← Complex.exp_conj]
        simp
      simp only [hμ, hν, hκm]
      rw [hu', hu', hconj, hconj, hΨT, ψ.apply_symm_apply, hσ, dunk_apply_exp,
        ← hglue j (-t) u' (-θ), hp, hq]
      congr 2
      refine Prod.ext ?_ ?_
      · simp only
        ring
      · simp only
        congr 3
        push_cast
        ring
    · intro hy
      simp only [Fin.snoc_castSucc] at hy
      rw [hKc, hy, hTc, Knot.Tube.squash_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp only [Function.update_self, Pi.single_eq_same, hκ, hφ₁]
        obtain ⟨u', hu'⟩ := Knot.exists_radialShrink_exp (s := 16) (by norm_num) u
        rw [hu', hu', ← hΨT, hσ, dunk_apply_exp]
        congr 3
        refine Prod.ext ?_ ?_
        · simp
        · simp only
          congr 3
          ring_nf
      · simp only [Function.update_of_ne hij, Pi.single_eq_of_ne hij,
          Knot.radialShrink_zero_left]
        rw [hΨout _ fun ⟨t', z, _, e'⟩ => hij (T.injective e').1.symm]
        exact hglue i t u θ

end FurtherProofs.DInvariant.Manifold3

end
