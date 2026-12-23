/-
Forms over a closed surface which are almost harmonic are near harmonic ones.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.ClosedLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SliceFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation

/-!
# Almost harmonic forms over a surface

Twisted one-forms on a closed surface `R` with values in the imaginary quaternions are written as
self-dual forms on the product of `R` and a flat surface.  The formal adjoint of the deformation
operator is elliptic on them.  So a form on which it is small is near a form on which it vanishes.

## Main definitions

* `FurtherProofs.PropertyP.surfaceForms J q n`: the forms.
* `FurtherProofs.PropertyP.surfaceAdjoint hp hn z`: the formal adjoint.

## Main result

* `FurtherProofs.PropertyP.exists_norm_sub_le_surfaceForms`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r} {G : Type*} [Group G] [MulAction G R] {q : G → ℍ[ℝ]}

variable (J) in
/-- Twisted one-forms on the surface `R` with values in the imaginary quaternions, as self-dual
forms. -/
def surfaceForms (q : G → ℍ[ℝ]) (n : Fin 3 → R → ℝ) : Submodule ℝ C(R, FormSpace) where
  carrier := {V | ContMDiff J 𝓘(ℝ, FormSpace) ∞ V ∧ IsCarried (twistForm q) imaginaryForms V ∧
    ∀ r, V r 0 = 0 ∧ ∑ i, n i r • V r i.succ = 0}
  zero_mem' := ⟨contMDiff_const, ⟨fun _ => imaginaryForms.zero_mem, fun _ _ => (map_zero _).symm⟩,
    fun _ => ⟨rfl, Finset.sum_eq_zero fun _ _ => smul_zero _⟩⟩
  add_mem' {V W} hV hW := ⟨hV.1.add hW.1, ⟨fun r => imaginaryForms.add_mem (hV.2.1.mem r)
    (hW.2.1.mem r), fun g r => by
      simp only [ContinuousMap.add_apply, hV.2.1.smul, hW.2.1.smul, map_add]⟩, fun r => by
      simp only [ContinuousMap.add_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib,
        hV.2.2 r, hW.2.2 r, add_zero, and_self]⟩
  smul_mem' c V hV := ⟨(c • ContinuousLinearMap.id ℝ FormSpace).contMDiff.comp hV.1,
    ⟨fun r => imaginaryForms.smul_mem c (hV.2.1.mem r), fun g r => by
      simp only [ContinuousMap.smul_apply, hV.2.1.smul, map_smul]⟩, fun r => by
      simp only [ContinuousMap.smul_apply, PiLp.smul_apply, smul_comm _ c, ← Finset.smul_sum,
        hV.2.2 r, smul_zero, and_self]⟩

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ R] [BoundarylessManifold J R] in
theorem mem_surfaceForms {V : C(R, FormSpace)} : V ∈ surfaceForms J q n ↔
    ContMDiff J 𝓘(ℝ, FormSpace) ∞ V ∧ IsCarried (twistForm q) imaginaryForms V ∧
      ∀ r, V r 0 = 0 ∧ ∑ i, n i r • V r i.succ = 0 := Iff.rfl

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ R] [BoundarylessManifold J R] in
theorem mdifferentiableAt_surfaceForms (V : surfaceForms J q n) (r : R) :
    MDifferentiableAt J 𝓘(ℝ, FormSpace) V.1 r :=
  (mem_surfaceForms.1 V.2).1.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ R] [BoundarylessManifold J R] in
/-- The derivatives of functions of the surface on its product with the circle. -/
theorem frameDeriv_circleSliceFrame_comp_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : R → F} {y : Circle × R} (hv : MDifferentiableAt J 𝓘(ℝ, F) v y.2) (i : Fin 3) :
    frameDeriv (circleSliceFrame n u) i (fun y => v y.2) y = frameDeriv u i v y.2 :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 1) × E' →L[ℝ] F => L (n i y.2 • turnField y.1, u i y.2))
    (hv.hasMFDerivAt.comp y (hasMFDerivAt_snd (I := 𝓡 1) (I' := J) y)).mfderiv

variable (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)

/-- The part of order zero of the operator on the slices. -/
private def sliceTerm (x : P × R) : FormSpace →L[ℝ] FormSpace :=
  ContinuousLinearMap.adjoint (deformationPotential (isLocalFrameOn_stableFrame hp hn) 0 x) -
    ∑ k, frameDivergence (isLocalFrameOn_stableFrame hp hn) k x •
      ContinuousLinearMap.adjoint (deformationSymbol k)

omit [BoundarylessManifold I P] [BoundarylessManifold J R] in
private theorem contMDiff_sliceTerm :
    ContMDiff (I.prod J) 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (sliceTerm hp hn) := by
  have h1 := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := FormSpace) (F := FormSpace)).contDiff
    (n := ∞) |>.comp_contMDiff (contMDiff_deformationPotential (isLocalFrameOn_stableFrame hp hn)
      (A := 0) fun i => contMDiff_const)
  exact h1.sub (ContMDiff.sum fun k _ => (contMDiff_frameDivergence _ k).smul contMDiff_const)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I P] [FiniteDimensional ℝ E']
  [BoundarylessManifold J R] in
private theorem deformationAdjointAt_comp_snd {V : R → FormSpace} {z : P} {r : R}
    (hV : MDifferentiableAt J 𝓘(ℝ, FormSpace) V r) :
    deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun x : P × R => V x.2) (z, r) =
      ∑ i : Fin 3, -ContinuousLinearMap.adjoint (deformationSymbol i.succ) (frameDeriv u i V r) +
        sliceTerm hp hn (z, r) (V r) := by
  rw [deformationAdjointAt, Fin.sum_univ_succ]
  simp only [frameDeriv_stableFrame_comp_snd (w := (z, r)) hV, Fin.cons_zero, Fin.cons_succ,
    map_zero, neg_zero, zero_add]
  rfl

/-- **The formal adjoint** of the deformation operator on the forms over the surface. -/
def surfaceAdjoint (z : P) : surfaceForms J q n →ₗ[ℝ] C(R, FormSpace) where
  toFun V := ⟨fun r => deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0
    (fun x : P × R => V.1 x.2) (z, r), by
      simp only [deformationAdjointAt_comp_snd hp hn (mdifferentiableAt_surfaceForms V _)]
      exact (continuous_finsetSum _ fun i _ => ((ContinuousLinearMap.continuous _).comp
        (contMDiff_frameDeriv (hn.contMDiff_tangent i)
          (mem_surfaceForms.1 V.2).1).continuous).neg).add
            (((contMDiff_sliceTerm hp hn).continuous.comp (Continuous.prodMk_right z)).clm_apply
              V.1.continuous)⟩
  map_add' V W := ContinuousMap.ext fun r => by
    have hV := mdifferentiableAt_surfaceForms V r
    have hW := mdifferentiableAt_surfaceForms W r
    have h1 : ∀ i, frameDeriv u i (V + W).1 r = frameDeriv u i V.1 r + frameDeriv u i W.1 r :=
      fun i => frameDeriv_fun_add u i hV hW
    have h2 : (V + W).1 r = V.1 r + W.1 r := rfl
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk,
      deformationAdjointAt_comp_snd hp hn hV, deformationAdjointAt_comp_snd hp hn hW,
      deformationAdjointAt_comp_snd hp hn (mdifferentiableAt_surfaceForms (V + W) r), h1, h2,
      map_add, neg_add, Finset.sum_add_distrib]
    abel
  map_smul' c V := ContinuousMap.ext fun r => by
    have hV := mdifferentiableAt_surfaceForms V r
    have h1 : ∀ i, frameDeriv u i (c • V).1 r = c • frameDeriv u i V.1 r := fun i =>
      frameDeriv_clm_apply u i (c • ContinuousLinearMap.id ℝ FormSpace) hV
    have h2 : (c • V).1 r = c • V.1 r := rfl
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, RingHom.id_apply,
      deformationAdjointAt_comp_snd hp hn hV,
      deformationAdjointAt_comp_snd hp hn (mdifferentiableAt_surfaceForms (c • V) r), h1, h2,
      map_smul, smul_add, Finset.smul_sum, smul_neg]

variable [MeasurableSpace (Circle × R)] [BorelSpace (Circle × R)]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E')] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E')]

omit [BoundarylessManifold I P] in
/-- **Limits of forms over the surface** on which the operator tends to zero. -/
theorem exists_subseq_surfaceForms [T2Space R] [CompactSpace R] [Countable G] (ht : IsTwist u q)
    (hnG : ∀ i (g : G) r, n i (g • r) = n i r) (z : P) {W : ℕ → surfaceForms J q n}
    (h1 : ∀ m, eLpNorm (fun y : Circle × R => (W m).1 y.2) 2
      (frameVolume (circleSliceFrame n u)) = 1)
    (h0 : Tendsto (fun m => surfaceAdjoint hp hn z (W m)) atTop (𝓝 0)) :
    ∃ (V : surfaceForms J q n) (φ : ℕ → ℕ), StrictMono φ ∧ surfaceAdjoint hp hn z V = 0 ∧
      ∀ᵐ y : Circle × R ∂frameVolume (circleSliceFrame n u),
        Tendsto (fun m => (W (φ m)).1 y.2) atTop (𝓝 (V.1 y.2)) := by
  have hf := isLocalFrameOn_circleSliceFrame hn
  set f := circleSliceFrame n u
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  set μ := frameVolume f
  let γ : Fin 3 → FormSpace →L[ℝ] FormSpace := fun i =>
    -ContinuousLinearMap.adjoint (deformationSymbol i.succ)
  have hγ : IsDiracSymbol γ := by
    have h := isDiracSymbol_deformationSymbol.adjoint
    exact ⟨fun i j a b => by simpa [γ] using h.inner_add_inner i.succ j.succ a b, fun i =>
      h.surjective i.succ⟩
  have hW := fun m => mem_surfaceForms.1 (W m).2
  have hWd := fun m => mdifferentiableAt_surfaceForms (W m)
  have hμ : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  replace h0 : Tendsto (fun m => eLpNorm (fun y : Circle × R => surfaceAdjoint hp hn z (W m) y.2) 2
      μ) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := μ univ ^ (2 : ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal h0.norm) (Or.inr (by finiteness))
    rw [norm_zero, ENNReal.ofReal_zero, mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun m => zero_le)
      fun m => eLpNorm_le_of_ae_bound (ae_of_all _ fun y =>
        (surfaceAdjoint hp hn z (W m)).norm_coe_le_norm y.2)
  obtain ⟨v, φ, hv, hφ, hv0, hDv, hae⟩ := hγ.exists_subseq_tendsto hf
    (B := fun y => sliceTerm hp hn (z, y.2))
    ((contMDiff_sliceTerm hp hn).comp (contMDiff_const.prodMk contMDiff_snd))
    (w := fun m y => (W m).1 y.2) (fun m => (hW m).1.comp contMDiff_snd) h1
    (h0.congr fun m => by
      congr 1
      funext y
      refine (deformationAdjointAt_comp_snd hp hn (hWd m y.2)).trans ?_
      simp only [f, frameDeriv_circleSliceFrame_comp_snd (n := n) (u := u) (hWd m y.2)]
      rfl)
  -- the limit does not depend on the point of the circle
  have hcl : ∀ {p : Circle × R → Prop}, IsClosed {y | p y} → (∀ᵐ y ∂μ, p y) → ∀ y, p y :=
    fun {p} h1 h2 y => by
      have h3 := (Measure.dense_of_ae h2).closure_eq
      rw [h1.closure_eq, eq_univ_iff_forall] at h3
      exact h3 y
  have h6 : ∀ y, ∑ i, n i y.2 • frameDeriv f i v y = 0 := hcl (isClosed_eq
    (continuous_finsetSum _ fun i _ => ((hn.contMDiff_normal i).continuous.comp
      continuous_snd).smul (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf
        i).continuous hv (by simp))) continuous_const) (by
    filter_upwards [hae] with y hy
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (hy.2 i).const_smul _)
      (tendsto_const_nhds.congr fun m => ?_)
    simp only [f, frameDeriv_circleSliceFrame_comp_snd (hWd (φ m) y.2)]
    exact (hn.sum_smul_frameDeriv (W (φ m)).1 y.2).symm)
  have hvV : ∀ y, v y = v (1, y.2) := fun y => by
    refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected (I := 𝓡 1) (U := univ)
      (s := fun θ : Circle => v (θ, y.2)) isOpen_univ isPreconnected_univ (fun θ _ => ?_)
      (fun θ _ => ?_) (mem_univ _) (mem_univ _)
    · exact (hv.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    · have h7 := (hv.mdifferentiableAt (x := (θ, y.2)) (by simp)).hasMFDerivAt.comp θ
        ((hasMFDerivAt_id (I := 𝓡 1) θ).prodMk (hasMFDerivAt_const (I := 𝓡 1) (I' := J) y.2 θ))
      refine h7.mfderiv.trans (ContinuousLinearMap.ext fun c => ?_)
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
        (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 from finrank_euclideanSpace_fin)
        (turnField_ne_zero θ) c
      let T : EuclideanSpace ℝ (Fin 1) × E' →L[ℝ] FormSpace :=
        mfderiv ((𝓡 1).prod J) 𝓘(ℝ, FormSpace) v (θ, y.2)
      have h8 : ∑ i, n i y.2 • circleSliceFrame n u i (θ, y.2) =
          ((turnField θ, 0) : EuclideanSpace ℝ (Fin 1) × E') :=
        (sum_smul_circleSliceFrame (fun i => n i y.2) (θ, y.2)).trans (Prod.ext
          ((congrArg (· • turnField θ) (hn.sum_mul_self y.2)).trans (one_smul ℝ _))
            (hn.sum_smul _))
      have h9 : T (turnField θ, 0) = 0 := (congrArg T h8).symm.trans (((map_sum T _ _).trans
        (Finset.sum_congr rfl fun i _ => map_smul T _ _)).trans (h6 (θ, y.2)))
      have h10 : ((a • turnField θ, 0) : EuclideanSpace ℝ (Fin 1) × E') =
          a • ((turnField θ, 0) : EuclideanSpace ℝ (Fin 1) × E') :=
        Prod.ext rfl (smul_zero a).symm
      exact (congrArg T h10).trans ((map_smul T a _).trans ((congrArg (a • ·) h9).trans
        (smul_zero a)))
  set V : R → FormSpace := fun r => v (1, r)
  have hvV' : v = fun y => V y.2 := funext hvV
  have hV : ContMDiff J 𝓘(ℝ, FormSpace) ∞ V := hv.comp (contMDiff_const.prodMk contMDiff_id)
  -- the group acts on the product with the circle
  let : MulAction G (Circle × R) :=
    { smul := fun g y => (y.1, g • y.2)
      one_smul := fun y => Prod.ext rfl (one_smul G y.2)
      mul_smul := fun g h y => Prod.ext rfl (mul_smul g h y.2) }
  have htN : IsTwist f q :=
    { contMDiff_smul := fun g => contMDiff_fst.prodMk ((ht.contMDiff_smul g).comp contMDiff_snd)
      eq_one_of_smul_eq := fun g y h => ht.eq_one_of_smul_eq g y.2 (congrArg Prod.snd h)
      mfderiv_smul := fun g i y => by
        have h1 := (hasMFDerivAt_fst (I := 𝓡 1) (I' := J) y).prodMk
          (((ht.contMDiff_smul g).mdifferentiableAt (x := y.2) (by simp)).hasMFDerivAt.comp y
            (hasMFDerivAt_snd (I := 𝓡 1) (I' := J) y))
        refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) × E' →L[ℝ]
          EuclideanSpace ℝ (Fin 1) × E' => L (n i y.2 • turnField y.1, u i y.2))
            h1.mfderiv).trans (Prod.ext ?_ ?_)
        · exact congrArg (· • turnField y.1) (hnG i g y.2).symm
        · exact ht.mfderiv_smul g i y.2
      norm_eq_one := ht.norm_eq_one
      mul := ht.mul }
  have hvi : ∀ i, Continuous fun y => v y i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.comp hv.continuous
  have hni : ∀ i, Continuous fun y : Circle × R => n i y.2 := fun i =>
    (hn.contMDiff_normal i).continuous.comp continuous_snd
  have hpr : ∀ {y : Circle × R}, Tendsto (fun m => (W (φ m)).1 y.2) atTop (𝓝 (v y)) → ∀ i,
      Tendsto (fun m => (W (φ m)).1 y.2 i) atTop (𝓝 (v y i)) := fun hy i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.tendsto _).comp hy
  refine ⟨⟨⟨V, hV.continuous⟩, mem_surfaceForms.2 ⟨hV, ⟨fun r => ?_, fun g r => ?_⟩, fun r =>
    ⟨?_, ?_⟩⟩⟩, φ, hφ, ContinuousMap.ext fun r => ?_, ?_⟩
  · refine hcl (p := fun y => v y ∈ imaginaryForms)
      (imaginaryForms.closed_of_finiteDimensional.preimage hv.continuous) ?_ (1, r)
    filter_upwards [hae] with y hy
    exact imaginaryForms.closed_of_finiteDimensional.mem_of_tendsto hy.1
      (Eventually.of_forall fun m => (hW _).2.1.mem _)
  · refine hcl (p := fun y => v (g • y) = twistForm q g (v y))
      (isClosed_eq (hv.continuous.comp (htN.contMDiff_smul g).continuous)
        ((twistForm q g).continuous.comp hv.continuous)) ?_ (1, r)
    filter_upwards [hae, htN.ae_smul hae] with y hy hy'
    exact tendsto_nhds_unique ((hy' g).1.congr fun m => (hW _).2.1.smul g y.2)
      (((twistForm q g).continuous.tendsto _).comp hy.1)
  · refine hcl (p := fun y => v y 0 = 0) (isClosed_eq (hvi 0) continuous_const) ?_ (1, r)
    filter_upwards [hae] with y hy
    exact tendsto_nhds_unique (hpr hy.1 0)
      (tendsto_const_nhds.congr fun m => ((hW _).2.2 y.2).1.symm)
  · refine hcl (p := fun y => ∑ i, n i y.2 • v y i.succ = 0) (isClosed_eq
      (continuous_finsetSum _ fun i _ => (hni i).smul (hvi i.succ)) continuous_const) ?_ (1, r)
    filter_upwards [hae] with y hy
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (hpr hy.1 i.succ).const_smul _)
      (tendsto_const_nhds.congr fun m => ((hW _).2.2 y.2).2.symm)
  · have h7 := hV.mdifferentiableAt (x := r) (by simp)
    have h8 := hDv (1, r)
    rw [hvV'] at h8
    simp only [f, frameDeriv_circleSliceFrame_comp_snd (n := n) (u := u) (y := (1, r)) h7] at h8
    exact (deformationAdjointAt_comp_snd hp hn h7).trans h8
  · filter_upwards [hae] with y hy
    have h9 := hy.1
    rw [hvV y] at h9
    exact h9

omit [BoundarylessManifold I P] in
/-- The largest value of a form over the surface. -/
theorem exists_norm_le_surfaceForms [T2Space R] [CompactSpace R] (z : P) :
    ∃ C : ℝ≥0, ∀ V : surfaceForms J q n, ‖V.1‖ ≤ C * (‖surfaceAdjoint hp hn z V‖ +
      (eLpNorm (fun y : Circle × R => V.1 y.2) 2 (frameVolume (circleSliceFrame n u))).toReal) := by
  have hf := isLocalFrameOn_circleSliceFrame hn
  set f := circleSliceFrame n u
  have he := isLocalFrameOn_cylinderFrame hf
  have := isLocallyFiniteMeasure_frameVolume hf
  have hμ : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  have hZ : Continuous fun r => sliceTerm hp hn (z, r) :=
    (contMDiff_sliceTerm hp hn).continuous.comp (Continuous.prodMk_right z)
  obtain ⟨K, hK⟩ := (isCompact_univ (X := R)).exists_bound_of_continuousOn
    (E := FormSpace →L[ℝ] FormSpace) hZ.continuousOn
  obtain ⟨C, hC⟩ := isDiracSymbol_deformationSymbol.adjoint.exists_enorm_le_eLpNorm he
    (K := {1 / 2} ×ˢ univ) (O := Ioo 0 1 ×ˢ univ) (isCompact_singleton.prod isCompact_univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)
      subset_rfl) (le_max_right K 0) (q := 2) one_le_two ENNReal.ofNat_ne_top
  refine ⟨C, fun V => (ContinuousMap.norm_le _ (by positivity)).2 fun r => ?_⟩
  have hVd := mdifferentiableAt_surfaceForms V
  have hV := (mem_surfaceForms.1 V.2).1
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) 𝓘(ℝ, FormSpace) ∞
      fun x : ℝ × Circle × R => V.1 x.2.2 := hV.comp (contMDiff_snd.comp contMDiff_snd)
  have hV2 : eLpNorm (fun y : Circle × R => V.1 y.2) 2 (frameVolume f) ≠ ⊤ :=
    ((hV.continuous.comp continuous_snd).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2.ne
  have h1 : ‖V.1 r‖ₑ ≤ C * (‖surfaceAdjoint hp hn z V‖₊ +
      eLpNorm (fun y : Circle × R => V.1 y.2) 2 (frameVolume f)) := by
    refine (hC _ (hv.of_le (by simp)).contMDiffOn ‖surfaceAdjoint hp hn z V‖₊ (fun x hx => ?_)
      (1 / 2, 1, r) ⟨rfl, mem_univ _⟩).trans_eq ?_
    · have h1 := hv.mdifferentiableAt (x := x) (by simp)
      have h2 : surfaceAdjoint hp hn z V x.2.2 = _ :=
        deformationAdjointAt_comp_snd hp hn (hVd x.2.2)
      have h3 : ∑ i, (-ContinuousLinearMap.adjoint (deformationSymbol i))
          (frameDeriv (cylinderFrame f) i (fun x : ℝ × Circle × R => V.1 x.2.2) x) =
            surfaceAdjoint hp hn z V x.2.2 - sliceTerm hp hn (z, x.2.2) (V.1 x.2.2) := by
        rw [h2, add_sub_cancel_right, Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero h1]
        simp only [frameDeriv_cylinderFrame_succ h1, f,
          frameDeriv_circleSliceFrame_comp_snd (n := n) (u := u) (hVd x.2.2), deriv_const, map_zero,
          zero_add, neg_apply]
      refine (congrArg norm h3).trans_le ((norm_sub_le _ _).trans ?_)
      rw [add_comm]
      exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hK _ (mem_univ _)).trans (le_max_left K 0)) (norm_nonneg _)))
          ((surfaceAdjoint hp hn z V).norm_coe_le_norm _)
    · have h1 : frameVolume (cylinderFrame f) = volume.prod (frameVolume f) := by
        have h := map_restrict_cylinder (j := OpenPartialHomeomorph.refl (ℝ × Circle × R)) hf he
          (A := fun _ => 1) (by simp) (fun p _ => mdifferentiableAt_id) fun p _ i =>
            (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) p →L[ℝ]
              TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) p => L (cylinderFrame f i p))
                mfderiv_id).trans (by simp [Matrix.one_apply]; rfl)
        simpa using h.symm
      have h2 : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ]
      congr 2
      exact eLpNorm_comp_measurePreserving (g := fun y : Circle × R => V.1 y.2)
        (hV.continuous.comp continuous_snd).aestronglyMeasurable measurePreserving_snd
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, hV2⟩)) h1
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.coe_ne_top hV2,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at h2

omit [MeasurableSpace (Circle × R)] [BorelSpace (Circle × R)]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E')] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E')]
  [BoundarylessManifold I P] in
/-- **Almost harmonic forms are near harmonic ones.** -/
theorem exists_norm_sub_le_surfaceForms [T2Space R] [CompactSpace R] [Countable G]
    (ht : IsTwist u q) (hnG : ∀ i (g : G) r, n i (g • r) = n i r) (z : P) :
    ∃ C : ℝ, ∀ V : surfaceForms J q n, ∃ W : surfaceForms J q n, surfaceAdjoint hp hn z W = 0 ∧
      ‖V.1 - W.1‖ ≤ C * ‖surfaceAdjoint hp hn z V‖ := by
  let : MeasurableSpace (Circle × R) := borel _
  have : BorelSpace (Circle × R) := ⟨rfl⟩
  let : MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E') := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin 1) × E') := ⟨rfl⟩
  set μ := frameVolume (circleSliceFrame n u)
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_circleSliceFrame hn)
  have hμ : IsFiniteMeasure μ := CompactSpace.isFiniteMeasure
  set D := surfaceAdjoint (q := q) hp hn z
  set N : surfaceForms J q n → ℝ := fun V => (eLpNorm (fun y : Circle × R => V.1 y.2) 2 μ).toReal
  obtain ⟨C, hC⟩ := exists_norm_le_surfaceForms (q := q) hp hn z
  replace hC : ∀ V : surfaceForms J q n, ‖V.1‖ ≤ C * (‖D V‖ + N V) := hC
  have hN : ∀ V : surfaceForms J q n, eLpNorm (fun y : Circle × R => V.1 y.2) 2 μ =
      ENNReal.ofReal (N V) := fun V => (ENNReal.ofReal_toReal
    (((V.1.continuous.comp continuous_snd).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2.ne)).symm
  obtain ⟨c, hc0, hc⟩ : ∃ c ≥ 0, ∀ V : surfaceForms J q n, N V ≤ c * ‖V.1‖ := by
    refine ⟨(μ univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal, ENNReal.toReal_nonneg, fun V => ?_⟩
    have h1 := ENNReal.toReal_mono (by finiteness) (eLpNorm_le_of_ae_bound (p := 2) (μ := μ)
      (ae_of_all _ fun y : Circle × R => V.1.norm_coe_le_norm y.2))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  by_contra! hcon
  choose V hV using fun m : ℕ => hcon (m + 1 + 2 * C)
  have hD0 : ∀ m, 0 < ‖D (V m)‖ := fun m => (norm_nonneg _).lt_of_ne fun h => by
    have h1 := hV m (V m) (norm_eq_zero.1 h.symm)
    rw [← h, mul_zero, sub_self, norm_zero] at h1
    exact lt_irrefl 0 h1
  -- forms which are nearly nearest to the harmonic ones
  set S : Set C(R, FormSpace) := (fun W : surfaceForms J q n => W.1) '' {W | D W = 0}
  have hS : S.Nonempty := ⟨_, 0, map_zero D, rfl⟩
  set d : ℕ → ℝ := fun m => Metric.infDist (V m).1 S
  have hd : ∀ m, (m + 1 + 2 * C) * ‖D (V m)‖ ≤ d m := fun m =>
    (Metric.le_infDist hS).2 fun W' ⟨W, hW, h⟩ => by
      rw [← h, dist_eq_norm]
      exact (hV m W hW).le
  have hd0 : ∀ m, 0 < d m := fun m => lt_of_lt_of_le (by have := hD0 m; positivity) (hd m)
  have hW : ∀ m, ∃ W : surfaceForms J q n, D W = 0 ∧ ‖(V m).1 - W.1‖ < 2 * d m := fun m => by
    obtain ⟨_, ⟨W, hW, rfl⟩, h⟩ := (Metric.infDist_lt_iff hS).1
      (show d m < 2 * d m by linarith [hd0 m])
    exact ⟨W, hW, (dist_eq_norm _ _).symm.trans_lt h⟩
  have hdW : ∀ m (W : surfaceForms J q n), D W = 0 → d m ≤ ‖(V m).1 - W.1‖ := fun m W hW => by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨W, hW, rfl⟩
  choose W hW hWd using hW
  set X : ℕ → surfaceForms J q n := fun m => V m - W m
  have hX : ∀ m, (X m).1 = (V m).1 - (W m).1 := fun m => rfl
  have hXD : ∀ m, D (X m) = D (V m) := fun m => (map_sub D (V m) (W m)).trans (by
    rw [hW m, sub_zero])
  have hb : ∀ m, d m < 2 * C * N (X m) := fun m => by
    have h1 := hC (X m)
    have h2 := hdW m (W m) (hW m)
    have h3 := mul_pos (show (0 : ℝ) < m + 1 by positivity) (hD0 m)
    rw [hXD, hX] at h1
    linarith [hd m]
  have hb0 : ∀ m, 0 < N (X m) := fun m =>
    pos_of_mul_pos_right ((hd0 m).trans (hb m)) (by positivity)
  -- the limit of the normalised forms
  set Y : ℕ → surfaceForms J q n := fun m => (N (X m))⁻¹ • X m
  have hY : ∀ m, (Y m).1 = (N (X m))⁻¹ • ((V m).1 - (W m).1) := fun m => rfl
  have hYD : ∀ m, ‖D (Y m)‖ ≤ 2 * C / (m + 1) := fun m => by
    rw [map_smul, hXD, norm_smul, norm_inv, Real.norm_of_nonneg (hb0 m).le,
      inv_mul_le_iff₀ (hb0 m), mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 := mul_nonneg C.coe_nonneg (hD0 m).le
    linarith [hd m, hb m]
  have h0 : Tendsto (fun m : ℕ => 2 * (C : ℝ) / (m + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨U, φ, hφ, hU, hae⟩ := exists_subseq_surfaceForms hp hn ht hnG z (W := Y) (fun m => by
    refine (eLpNorm_const_smul (N (X m))⁻¹ (fun y : Circle × R => (X m).1 y.2) 2 μ).trans ?_
    rw [hN, Real.enorm_eq_ofReal (inv_pos.2 (hb0 m)).le, ← ENNReal.ofReal_mul
      (inv_pos.2 (hb0 m)).le, inv_mul_cancel₀ (hb0 m).ne', ENNReal.ofReal_one])
    (squeeze_zero_norm hYD h0)
  set F : ℕ → surfaceForms J q n := fun m => Y (φ m) - U
  have hF1 : ∀ m, (F m).1 = (Y (φ m)).1 - U.1 := fun m => rfl
  have hF2 : ∀ m, ‖(F m).1‖ ≤ 2 * (2 * C) + ‖U.1‖ := fun m => by
    rw [hF1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [hY, norm_smul, norm_inv, Real.norm_of_nonneg (hb0 _).le, inv_mul_le_iff₀ (hb0 _)]
    linarith [hWd (φ m), hb (φ m)]
  have hF : Tendsto (fun m => N (F m)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
        (memLp_const (2 * (2 * C) + ‖U.1‖ : ℝ)) (Eventually.of_forall fun m =>
          ((F m).1.continuous.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun m => ae_of_all _ fun y =>
          ((F m).1.norm_coe_le_norm y.2).trans (hF2 m)) (by
        filter_upwards [hae] with y hy
        exact tendsto_sub_nhds_zero_iff.2 hy))
  have h1 : Tendsto (fun m => 2 * c * (C * (2 * C / (φ m + 1) + N (F m)))) atTop (𝓝 0) := by
    simpa using (((h0.comp hφ.tendsto_atTop).add hF).const_mul (C : ℝ)).const_mul (2 * c)
  obtain ⟨m, hm⟩ := (h1.eventually_lt_const one_pos).exists
  have h2 : ‖(F m).1‖ ≤ C * (2 * C / (φ m + 1) + N (F m)) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) C.coe_nonneg)
    rw [show D (F m) = D (Y (φ m)) - D U from map_sub D _ _, show D U = 0 from hU, sub_zero]
    exact hYD _
  have h3 := hdW (φ m) (W (φ m) + N (X (φ m)) • U) (LinearMap.mem_ker.1
    ((LinearMap.ker D).add_mem (hW _) ((LinearMap.ker D).smul_mem _ hU)))
  have h4 : (V (φ m)).1 - (W (φ m) + N (X (φ m)) • U).1 = N (X (φ m)) • (F m).1 :=
    ContinuousMap.ext fun r => by
      have h5 : (F m).1 r = (N (X (φ m)))⁻¹ • ((V (φ m)).1 r - (W (φ m)).1 r) - U.1 r := rfl
      rw [ContinuousMap.smul_apply, h5, smul_sub, smul_inv_smul₀ (hb0 _).ne', sub_sub]
      rfl
  rw [h4, norm_smul, Real.norm_of_nonneg (hb0 _).le] at h3
  have h5 := mul_le_mul (hc (X (φ m))) h2 (norm_nonneg _) (by positivity)
  have h6 := mul_lt_mul_of_pos_left hm (hd0 (φ m))
  have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWd (φ m)).le hc0)
    ((norm_nonneg _).trans h2)
  rw [hX] at h5
  linarith [h3.trans h5]

end FurtherProofs.PropertyP
