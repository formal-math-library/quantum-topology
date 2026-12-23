/-
The Cauchy kernels of a smooth family of groups and unitary representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeParameter
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kernel
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Reproducing

/-!
# Families of Cauchy kernels

For a smooth family of cocompact groups with unitary representations the Cauchy kernels are smooth
in the parameter and both points.  Their derivatives `∂̄` in the first point are conjugates of
twisted holomorphic one-forms and reproduce these forms.

## Main definitions

* `FurtherTheory.Faithful.IsKernelFamily`: the families of groups and representations.
* `FurtherTheory.Faithful.IsCauchyFamily`: their kernels.

## Main result

* `FurtherTheory.Faithful.IsKernelFamily.exists_isCauchyFamily`
-/

open Complex MeasureTheory Set Filter Topology Function LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {Γ : Type*} [Group Γ] {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : P → Γ →* SL(2, ℝ)}
  {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {p : V →L[ℂ] V} {σ : V →L[ℝ] V} {G : Set P}

/-- Smooth families of cocompact groups that act freely on the half-plane, with unitary
representations whose invariant vectors are killed by a projection `p`, and a real structure `σ`. -/
structure IsKernelFamily (ι : P → Γ →* SL(2, ℝ)) (R : P → Γ →* (V ≃ₗᵢ[ℂ] V)) (p : V →L[ℂ] V)
    (σ : V →L[ℝ] V) (G : Set P) : Prop where
  isOpen : IsOpen G
  isProperCocompact : ∀ q ∈ G, IsProperCocompact (ι q)
  eq_one_of_fixed : ∀ q ∈ G, ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι q γ) z = z → γ = 1
  contDiffAt_entry : ∀ q ∈ G, ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q
  contDiffAt_rep : ∀ q ∈ G, ∀ γ, ContDiffAt ℝ ∞ (fun q => (R q γ : V →L[ℂ] V)) q
  proj_comp : p ∘L p = p
  proj_rep : ∀ q γ v, p (R q γ v) = R q γ (p v)
  proj_eq_zero : ∀ q ∈ G, ∀ v, (∀ γ, R q γ v = v) → p v = 0
  conj_smul : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v
  conj_conj : ∀ v, σ (σ v) = v
  conj_rep : ∀ q ∈ G, ∀ γ v, σ (R q γ v) = R q γ (σ v)
  conj_proj : ∀ v, σ (p v) = p (σ v)

/-- **The Cauchy kernels of a family** `K`, with the derivatives `-B`, that reproduce the twisted
holomorphic one-forms. -/
structure IsCauchyFamily (ι : P → Γ →* SL(2, ℝ)) (R : P → Γ →* (V ≃ₗᵢ[ℂ] V)) (p : V →L[ℂ] V)
    (σ : V →L[ℝ] V) (G : Set P) (K B : P → ℂ → ℂ → V →L[ℂ] V) : Prop where
  isCauchyKernel : ∀ q ∈ G, IsCauchyKernel (ι q) (R q) p (K q)
  contDiffAt : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit (ι q) z w →
    ContDiffAt ℝ ∞ (fun x : P × ℂ × ℂ => K x.1 x.2.1 x.2.2) (q, z, w)
  contDiffAt_sub : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun x : P × ℂ × ℂ =>
    K x.1 x.2.1 x.2.2 - (Real.pi * (x.2.1 - x.2.2) : ℂ)⁻¹ • p) (q, z, z)
  dzbar_left : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit (ι q) z w →
    dzbar (fun y => K q y w) z = -B q z w
  differentiableOn : ∀ q ∈ G, ∀ w ∈ upperHalfPlaneSet, ∀ Y,
    DifferentiableOn ℂ (fun z => σ (B q z w Y)) upperHalfPlaneSet
  isEquivariantForm : ∀ q ∈ G, ∀ w ∈ upperHalfPlaneSet, ∀ Y,
    IsEquivariantForm (ι q) (R q) fun z => σ (B q z w Y)
  integral_inner : ∀ q ∈ G, ∀ χ, IsCutoff (ι q) χ → ∀ β, DifferentiableOn ℂ β upperHalfPlaneSet →
    IsEquivariantForm (ι q) (R q) β → ∀ w ∈ upperHalfPlaneSet, ∀ Y,
      ∫ z, χ z • inner ℂ (σ (β z)) (B q z w Y) = inner ℂ (σ (β w)) (p Y)

/-- The derivative `∂` of the negative of a map. -/
theorem dz_neg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (f : ℂ → W) (z : ℂ) :
    dz (fun y => -f y) z = -dz f z := by
  simp only [dz, fderiv_fun_neg, _root_.neg_apply]
  module

/-- Operators that agree on an orthonormal basis are equal. -/
theorem clm_ext_basis [FiniteDimensional ℂ V] {L L' : V →L[ℂ] V}
    (h : ∀ i, L (stdOrthonormalBasis ℂ V i) = L' (stdOrthonormalBasis ℂ V i)) : L = L' :=
  ContinuousLinearMap.coe_injective ((stdOrthonormalBasis ℂ V).toBasis.ext fun i => by
    simpa using h i)

namespace IsKernelFamily

variable (F : IsKernelFamily ι R p σ G)

include F

/-- The derivative of the parametrix has a smooth potential up to antiholomorphic forms. -/
theorem exists_potential_parametrixBar [FiniteDimensional ℂ V] (Y : V) :
    ∃ x : P × ℂ → ℂ → V,
      ContDiffOn ℝ ∞ (uncurry x) ((G ×ˢ upperHalfPlaneSet) ×ˢ upperHalfPlaneSet) ∧
      ∀ y ∈ G ×ˢ upperHalfPlaneSet, x y ∈ equivariantMaps (ι y.1) (R y.1) ∧
        ∀ z ∈ upperHalfPlaneSet, p (x y z) = x y z ∧
          dz (fun z => parametrixBar (ι y.1) (R y.1) z y.2 (p Y) - dzbar (x y) z) z = 0 := by
  have hpp : ∀ v, p (p v) = p v := fun v => congrArg (fun L : V →L[ℂ] V => L v) F.proj_comp
  have hp : ∀ v ∈ LinearMap.range (p : V →ₗ[ℂ] V), p v = v := by
    rintro _ ⟨v, rfl⟩
    exact hpp v
  have hb : ContDiffOn ℝ ∞ (uncurry fun (y : P × ℂ) z =>
      parametrixBar (ι y.1) (R y.1) z y.2 (p Y)) ((G ×ˢ upperHalfPlaneSet) ×ˢ upperHalfPlaneSet) :=
    fun y hy =>
      (((ContinuousLinearMap.apply ℂ V (p Y)).restrictScalars ℝ).contDiff.contDiffAt.comp y
        ((contDiffAt_parametrixBar (F.isProperCocompact _ hy.1.1) (F.contDiffAt_entry _ hy.1.1)
          (F.contDiffAt_rep _ hy.1.1) hy.2 hy.1.2).comp y
          (f := fun y : (P × ℂ) × ℂ => (y.1.1, y.2, y.1.2)) (by fun_prop))).contDiffWithinAt
  obtain ⟨x, hx, hxe⟩ := exists_hodgeFamily_bar (P := P × ℂ) (U := G ×ˢ upperHalfPlaneSet)
    (ι := fun y => ι y.1) (R := fun y => R y.1) (F.isOpen.prod isOpen_upperHalfPlaneSet)
    (fun y hy => F.isProperCocompact _ hy.1)
    (fun y hy γ i j => (F.contDiffAt_entry _ hy.1 γ i j).comp y contDiffAt_fst)
    (fun y hy γ => (F.contDiffAt_rep _ hy.1 γ).comp y contDiffAt_fst)
    (LinearMap.range (p : V →ₗ[ℂ] V))
    (fun y γ v hv => ⟨R y.1 γ v, (F.proj_rep _ _ _).trans (congrArg _ (hp v hv))⟩)
    (fun y hy v hv h => by rw [← hp v hv, F.proj_eq_zero _ hy.1 v h]) σ F.conj_smul F.conj_conj
    (fun v hv => ⟨σ v, (F.conj_proj v).symm.trans (congrArg σ (hp v hv))⟩)
    (fun y hy => F.conj_rep _ hy.1) hb
    (fun y hy z hz => ⟨parametrixBar (ι y.1) (R y.1) z y.2 Y, congrArg (fun L : V →L[ℂ] V => L Y)
      (comp_parametrix (F.isProperCocompact _ hy.1) (F.proj_rep y.1) hz hy.2).2⟩)
    (fun y hy γ z hz => congrArg (fun L : V →L[ℂ] V => L (p Y))
      (parametrixBar_moebius (F.isProperCocompact _ hy.1) γ hz hy.2))
  exact ⟨x, hx, fun y hy => ⟨(hxe y hy).1, fun z hz => ⟨hp _ ((hxe y hy).2 z hz).1,
    ((hxe y hy).2 z hz).2⟩⟩⟩

/-- **Families of Cauchy kernels exist.** -/
theorem exists_isCauchyFamily [FiniteDimensional ℂ V] : ∃ K B, IsCauchyFamily ι R p σ G K B := by
  have := FiniteDimensional.complete ℂ V
  have hH := isOpen_upperHalfPlaneSet
  set e := stdOrthonormalBasis ℂ V with he
  choose x hxs hx using fun i => F.exists_potential_parametrixBar (e i)
  set X₀ : P → ℂ → ℂ → V →L[ℂ] V := fun q z w =>
    ∑ i, (innerSL ℂ (e i)).smulRight (x i (q, w) z) with hX₀
  have hX₀e : ∀ q z w i, X₀ q z w (e i) = x i (q, w) z := fun q z w i => by
    classical
    rw [hX₀, _root_.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [e.inner_eq_zero hj]
    · simp
  have hX₀s : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun y : P × ℂ × ℂ => X₀ y.1 y.2.1 y.2.2) (q, z, w) := fun q hq z hz w hw => by
    refine ContDiffAt.sum fun i _ => ?_
    have h1 := ((hxs i).contDiffAt (((F.isOpen.prod hH).prod hH).mem_nhds
      (⟨⟨hq, hw⟩, hz⟩ : ((q, w), z) ∈ (G ×ˢ upperHalfPlaneSet) ×ˢ upperHalfPlaneSet))).comp
      (q, z, w) (f := fun y : P × ℂ × ℂ => ((y.1, y.2.2), y.2.1)) (by fun_prop)
    exact ((ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ (e i))).restrictScalars
      ℝ).contDiff.contDiffAt.comp (q, z, w) h1
  have hX₀γ : ∀ q ∈ G, ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      X₀ q (moebius (ι q γ) z) w = (R q γ : V →L[ℂ] V) ∘L X₀ q z w := fun q hq γ z hz w hw => by
    refine clm_ext_basis fun i => ?_
    rw [ContinuousLinearMap.comp_apply, hX₀e, hX₀e,
      ((hx i (q, w) ⟨hq, hw⟩).1).1 γ z hz, Pi.zero_apply, zero_add]
    rfl
  have hX₀z : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun y => X₀ q y w) z := fun q hq z hz w hw =>
    (hX₀s q hq z hz w hw).comp z (f := fun y : ℂ => (q, y, w)) (by fun_prop)
  have hXd : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, ∀ Y,
      dzbar (fun y => X₀ q y w Y) z = dzbar (fun y => X₀ q y w) z Y := fun q hq z hz w hw Y =>
    (dz_clm (ContinuousLinearMap.apply ℂ V Y)
      ((hX₀z q hq z hz w hw).differentiableAt (by simp))).2
  set B₀ : P → ℂ → ℂ → V →L[ℂ] V := fun q z w =>
    dzbar (fun y => X₀ q y w) z - parametrixBar (ι q) (R q) z w ∘L p with hB₀
  have hB₀e : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, ∀ i,
      B₀ q z w (e i) = dzbar (x i (q, w)) z - parametrixBar (ι q) (R q) z w (p (e i)) :=
    fun q hq z hz w hw i => by
    rw [hB₀, _root_.sub_apply, ← hXd q hq z hz w hw]
    simp only [hX₀e]
    rfl
  have hB₀s : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun y => B₀ q y w) z := fun q hq z hz w hw => by
    have h1 := (contDiffAt_parametrixBar (F.isProperCocompact q hq) (F.contDiffAt_entry q hq)
      (F.contDiffAt_rep q hq) hz hw).comp z (f := fun y : ℂ => (q, y, w)) (by fun_prop)
    exact (contDiffAt_dz (hX₀z q hq z hz w hw)).2.sub (contDiffAt_clm_comp h1 contDiffAt_const)
  have hB₀d : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      dz (fun y => B₀ q y w) z = 0 := fun q hq z hz w hw => clm_ext_basis fun i => by
    refine (dz_clm (ContinuousLinearMap.apply ℂ V (e i))
      ((hB₀s q hq z hz w hw).differentiableAt (by simp))).1.symm.trans ?_
    refine (dz_congr (g := fun y => -(parametrixBar (ι q) (R q) y w (p (e i)) -
      dzbar (x i (q, w)) y)) ?_).1.trans ?_
    · filter_upwards [hH.mem_nhds hz] with y hy
      exact (hB₀e q hq y hy w hw i).trans (neg_sub _ _).symm
    · rw [dz_neg, ((hx i (q, w) ⟨hq, hw⟩).2 z hz).2, neg_zero]
      rfl
  have hB₀γ : ∀ q ∈ G, ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      conj (deriv (moebius (ι q γ)) z) • B₀ q (moebius (ι q γ) z) w =
        (R q γ : V →L[ℂ] V) ∘L B₀ q z w := fun q hq γ z hz w hw => clm_ext_basis fun i => by
    have h1 := (hx i (q, w) ⟨hq, hw⟩).1
    have h2 := congrArg (fun L : V →L[ℂ] V => L (p (e i)))
      (parametrixBar_moebius (R := R q) (F.isProperCocompact q hq) γ hz hw)
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hB₀e q hq _ (moebius_mem _ hz) w hw,
      hB₀e q hq z hz w hw, smul_sub, (h1.1.dz_moebius (h1.2.of_le (by simp)) γ hz).2]
    exact (congrArg (_ - ·) h2).trans (map_sub (R q γ) _ _).symm
  have hpp : ∀ L : V →L[ℂ] V, (L ∘L p) ∘L p = L ∘L p := fun L => by
    rw [ContinuousLinearMap.comp_assoc, F.proj_comp]
  -- the correction
  set X : P → ℂ → ℂ → V →L[ℂ] V := fun q z w => X₀ q z w ∘L p with hX
  have hXs : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun y : P × ℂ × ℂ => X y.1 y.2.1 y.2.2) (q, z, w) := fun q hq z hz w hw =>
    contDiffAt_clm_comp (hX₀s q hq z hz w hw) contDiffAt_const
  have hXB : ∀ q ∈ G, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
      parametrixBar (ι q) (R q) z w ∘L p - dzbar (fun y => X q y w) z = -(B₀ q z w ∘L p) :=
    fun q hq z hz w hw => by
    have h1 : dzbar (fun y => X q y w) z = dzbar (fun y => X₀ q y w) z ∘L p :=
      (dz_clm ((ContinuousLinearMap.compL ℂ V V V).flip p)
        ((hX₀z q hq z hz w hw).differentiableAt (by simp))).2
    rw [h1, hB₀, ContinuousLinearMap.sub_comp, hpp, neg_sub]
  refine ⟨fun q z w => parametrix (ι q) (R q) z w ∘L p - X q z w, fun q z w => B₀ q z w ∘L p,
    fun q hq => ?_, fun q hq z hz w hw hO => ?_, fun q hq z hz => ?_, fun q hq z hz w hw hO => ?_,
    fun q hq w hw Y z hz => ?_, fun q hq w hw Y γ z hz => ?_, fun q hq χ hχ β hβ hβγ w hw Y => ?_⟩
  · refine isCauchyKernel_sub (F.isProperCocompact q hq) (F.eq_one_of_fixed q hq) F.proj_comp
      (F.proj_rep q) (fun z hz w hw => ?_) (fun z _ w _ => hpp _) (fun γ z hz w hw => ?_)
      (fun z hz w hw => ?_) fun z hz w hw => ?_
    · have h1 : p ∘L X₀ q z w = X₀ q z w := clm_ext_basis fun i => by
        rw [ContinuousLinearMap.comp_apply, hX₀e, ((hx i (q, w) ⟨hq, hw⟩).2 z hz).1]
      rw [hX, ← ContinuousLinearMap.comp_assoc, h1]
    · simp only [hX, hX₀γ q hq γ z hz w hw, ContinuousLinearMap.comp_assoc]
    · exact (hXs q hq z hz w hw).comp (z, w) (f := fun y : ℂ × ℂ => (q, y)) (by fun_prop)
    · refine (dz_congr (g := fun y => -(B₀ q y w ∘L p)) ?_).1.trans ?_
      · filter_upwards [hH.mem_nhds hz] with y hy using hXB q hq y hy w hw
      · rw [dz_neg, neg_eq_zero]
        refine (dz_clm ((ContinuousLinearMap.compL ℂ V V V).flip p)
          ((hB₀s q hq z hz w hw).differentiableAt (by simp))).1.trans ?_
        rw [hB₀d q hq z hz w hw, map_zero]
  · exact (contDiffAt_clm_comp (contDiffAt_parametrix (F.isProperCocompact q hq)
      (F.contDiffAt_entry q hq) (F.contDiffAt_rep q hq) hz hw hO) contDiffAt_const).sub
      (hXs q hq z hz w hw)
  · refine ((contDiffAt_clm_comp (contDiffAt_parametrix_sub (F.isProperCocompact q hq)
      (F.contDiffAt_entry q hq) (F.contDiffAt_rep q hq) hz fun γ => F.eq_one_of_fixed q hq γ z hz)
      (contDiffAt_const (c := p))).sub (hXs q hq z hz z hz)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp]
    exact sub_right_comm _ _ _
  · have h := F.isProperCocompact q hq
    have h1 : DifferentiableAt ℝ (fun y => parametrix (ι q) (R q) y w) z :=
      ((contDiffAt_parametrix h (F.contDiffAt_entry q hq) (F.contDiffAt_rep q hq) hz hw
        hO).comp z (f := fun y : ℂ => (q, y, w)) (by fun_prop)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y => X q y w) z := ((hXs q hq z hz w hw).comp z
      (f := fun y : ℂ => (q, y, w)) (by fun_prop)).differentiableAt (by simp)
    let L := (ContinuousLinearMap.compL ℂ V V V).flip p
    have h3 : dzbar (fun y => parametrix (ι q) (R q) y w ∘L p) z =
        parametrixBar (ι q) (R q) z w ∘L p :=
      (dz_clm L h1).2.trans (congrArg L (dzbar_parametrix h hz hw hO))
    have h4 : DifferentiableAt ℝ (fun y => parametrix (ι q) (R q) y w ∘L p) z :=
      (L.restrictScalars ℝ).differentiableAt.comp z h1
    rw [dzbar_sub h4 h2, h3, hXB q hq z hz w hw]
  · have h1 : DifferentiableAt ℝ (fun y => B₀ q y w) z :=
      (hB₀s q hq z hz w hw).differentiableAt (by simp)
    have h2 := (dz_clm (ContinuousLinearMap.apply ℂ V (p Y)) h1).1
    have h3 : DifferentiableAt ℝ (fun y => B₀ q y w (p Y)) z :=
      ((ContinuousLinearMap.apply ℂ V (p Y)).restrictScalars ℝ).differentiableAt.comp z h1
    refine (differentiableAt_of_dzbar_eq_zero (σ.differentiableAt.comp z h3)
      ?_).differentiableWithinAt
    refine (dz_antilinear F.conj_smul h3).2.trans ?_
    refine (congrArg σ h2).trans ?_
    rw [hB₀d q hq z hz w hw, map_zero, map_zero]
  · have h1 := congrArg (fun L : V →L[ℂ] V => σ (L (p Y))) (hB₀γ q hq γ z hz w hw)
    simp only [_root_.smul_apply, F.conj_smul, Complex.conj_conj] at h1
    exact h1.trans (F.conj_rep q hq γ _)
  · have h := F.isProperCocompact q hq
    let L : V →L[ℂ] V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun v => innerSL ℂ (σ v)
        map_add' := fun v v' => by rw [map_add, map_add]
        map_smul' := fun c v => by
          rw [F.conj_smul, map_smulₛₗ, Complex.conj_conj, RingHom.id_apply] }
    have hL : ∀ v v', L v v' = inner ℂ (σ v) v' := fun v v' => rfl
    have hLγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ v,
        deriv (moebius (ι q γ)) z * L (β (moebius (ι q γ) z)) (R q γ v) = L (β z) v :=
      fun γ z hz v => by
      rw [← smul_eq_mul, ← _root_.smul_apply, ← map_smul, hβγ γ z hz, hL, hL, F.conj_rep q hq,
        LinearIsometryEquiv.inner_map_map]
    have h1 := hχ.integral_parametrixBar h (α := fun z => L (β z))
      (L.differentiable.comp_differentiableOn hβ) hLγ hw (p Y)
    have hXz : ContDiffOn ℝ ∞ (fun z => X₀ q z w (p Y)) upperHalfPlaneSet := fun z hz =>
      (((ContinuousLinearMap.apply ℂ V (p Y)).restrictScalars ℝ).contDiff.contDiffAt.comp z
        (hX₀z q hq z hz w hw)).contDiffWithinAt
    obtain ⟨hβ1, hβ0⟩ := dzbar_eq_zero_of_differentiableOn hβ
    have hσβ : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (fun z => σ (β z)) z ∧
        dz (fun z => σ (β z)) z = 0 := fun z hz => by
      have hd := (hβ1.differentiableOn one_ne_zero).differentiableAt (hH.mem_nhds hz)
      exact ⟨σ.differentiableAt.comp z hd, by
        rw [(dz_antilinear F.conj_smul hd).1, hβ0 z hz, map_zero]⟩
    have had : ContDiffOn ℝ 1 (fun z => L (β z) (X₀ q z w (p Y))) upperHalfPlaneSet :=
      (σ.contDiff.comp_contDiffOn hβ1).inner ℂ (hXz.of_le (by simp))
    have h2 := hχ.integral_dzbar_eq_zero h had fun γ z hz => by
      rw [hX₀γ q hq γ z hz w hw, ContinuousLinearMap.comp_apply, mul_comm]
      exact hLγ γ z hz _
    have h3 : ∀ z ∈ upperHalfPlaneSet, (inner ℂ (σ (β z)) (B₀ q z w (p Y)) : ℂ) =
        dzbar (fun z => L (β z) (X₀ q z w (p Y))) z -
          L (β z) (parametrixBar (ι q) (R q) z w (p Y)) := fun z hz => by
      have h4 := (wirtinger_inner (hσβ z hz).1 ((hXz.differentiableOn (by simp)).differentiableAt
        (hH.mem_nhds hz))).2
      rw [(hσβ z hz).2, inner_zero_left, zero_add, hXd q hq z hz w hw,
        ← dzbar_eq_wirtingerBar] at h4
      rw [hB₀, _root_.sub_apply, inner_sub_right, ← h4, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply p p, F.proj_comp]
      rfl
    have h4 : ContinuousOn (fun z => L (β z) (parametrixBar (ι q) (R q) z w (p Y)))
        upperHalfPlaneSet := fun z hz =>
      ((L.continuous.comp_continuousOn hβ.continuousOn) z hz).clm_apply
        ((((contDiffAt_parametrixBar h (F.contDiffAt_entry q hq) (F.contDiffAt_rep q hq) hz
          hw).comp z (f := fun y : ℂ => (q, y, w))
            (by fun_prop)).continuousAt.continuousWithinAt).clm_apply continuousWithinAt_const)
    have h6 := integral_sub (integrable_cutoff hχ (continuousOn_dz hH had).2)
      (integrable_cutoff hχ h4)
    rw [h2, h1, zero_sub, neg_neg] at h6
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans h6
    by_cases hz : χ z = 0
    · simp [hz]
    · exact (congrArg (χ z • ·) (h3 z (hχ.tsupport_subset (subset_tsupport _ hz)))).trans
        (smul_sub _ _ _)

end IsKernelFamily

end FurtherTheory.Faithful
