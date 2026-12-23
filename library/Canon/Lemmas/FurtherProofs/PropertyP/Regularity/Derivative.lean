/-
Cut-offs and derivatives of weak solutions of systems of first order.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakSolution
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Cut-offs and derivatives of weak solutions

The product of a smooth function and a weak solution of `∑ k, γ k (e k f) = h` is a weak solution
of a system with the same symbol.  The derivative of a solution of class `L²_1` along a field of
the frame is a weak solution as well, if the right side has a weak derivative along that field; the
commutators of the fields of the frame enter with the structure functions.

## Main results

* `FurtherProofs.PropertyP.IsWeakSolution.smul`: products.
* `FurtherProofs.PropertyP.IsLocalJet.isWeakSolution_deriv`: derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : ι → V →L[ℝ] W}

omit [BoundarylessManifold I M] [NormedSpace ℝ V] in
/-- Locally integrable functions as constant sequences. -/
theorem convergesLocally_const {f : M → V} (hf : LocallyIntegrable f (frameVolume e)) :
    ConvergesLocally 1 (frameVolume e) (fun _ => f) f := fun K hK =>
  have h := memLp_one_iff_integrable.2 (hf.integrableOn_isCompact hK)
  ⟨fun _ => h, h, by simp⟩

variable [T2Space M]

/-- **The product of a smooth function and a weak solution.** -/
theorem IsWeakSolution.smul {f : M → V} {h : M → W} (hfh : IsWeakSolution he γ f h)
    (hf : LocallyIntegrable f (frameVolume e)) (hh : LocallyIntegrable h (frameVolume e))
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    IsWeakSolution he γ (fun x => θ x • f x)
      fun x => θ x • h x + ∑ k, frameDeriv e k θ x • γ k (f x) := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  have hθψ : ContMDiff I 𝓘(ℝ, W) ∞ fun x => θ x • ψ x := hθ.smul hψ
  have hθc : HasCompactSupport fun x => θ x • ψ x := hc.smul_left
  set S : M → V →L[ℝ] ℝ := fun x => ∑ k, frameDeriv e k θ x • (innerSL ℝ (ψ x)).comp (γ k)
  have hS : Continuous S := continuous_finsetSum _ fun k _ => (continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hθ (by simp)).smul
      (((innerSL ℝ).continuous.comp hψ.continuous).clm_comp continuous_const)
  have hSc : HasCompactSupport S := HasCompactSupport.intro hc fun x hx => by
    simp [S, image_eq_zero_of_notMem_tsupport hx]
  have hSv : ∀ x v, S x v = ∑ k, frameDeriv e k θ x * ⟪γ k v, ψ x⟫ := fun x v => by
    simp [S, real_inner_comm (ψ x)]
  have h1 : ∀ x v, testFunctional he γ (fun y => θ y • ψ y) x v =
      testFunctional he γ ψ x (θ x • v) + S x v := fun x v => by
    have hd : ∀ k, frameDeriv e k (fun y => θ y • ψ y) x =
        θ x • frameDeriv e k ψ x + frameDeriv e k θ x • ψ x := fun k =>
      frameDeriv_fun_smul e k (hθ.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    simp only [testFunctional_apply, hSv, hd, map_smul, inner_add_right, real_inner_smul_right]
    rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have iS := ((convergesLocally_const hf).tendsto_integral hS hSc).1
  have iT := ((convergesLocally_const hf).tendsto_integral
    (continuous_testFunctional (he := he) γ hθψ) (hasCompactSupport_testFunctional γ hθc)).1
  have ih := ((convergesLocally_const hh).tendsto_integral (L := fun x => innerSL ℝ (θ x • ψ x))
    ((innerSL ℝ).continuous.comp hθψ.continuous) (hθc.comp_left (map_zero _))).1
  have h2 := isWeakSolution_iff.1 hfh _ hθψ hθc
  have h3 : (fun x => innerSL ℝ (ψ x) (θ x • h x + ∑ k, frameDeriv e k θ x • γ k (f x))) =
      fun x => innerSL ℝ (θ x • ψ x) (h x) + S x (f x) := funext fun x => by
    simp only [hSv, innerSL_apply_apply, inner_add_right, inner_sum, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (ψ x) (γ _ _)]
  have h4 : (fun x => testFunctional he γ ψ x (θ x • f x)) =
      fun x => testFunctional he γ (fun y => θ y • ψ y) x (f x) - S x (f x) := funext fun x => by
    rw [h1, add_sub_cancel_right]
  rw [h3, h4, integral_add ih iS, integral_sub iT iS, h2]
  ring

variable [FiniteDimensional ℝ W]

omit [T2Space M] in
/-- Weak derivatives are tested by functions with values in the same space. -/
theorem integral_inner_of_isWeakFrameDeriv {i : ι} {f g : M → W} (h : IsWeakFrameDeriv he i f g)
    {ψ : M → W} (hψ : ContMDiff I 𝓘(ℝ, W) ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪g x, ψ x⟫ ∂frameVolume e =
      -∫ x, ⟪f x, frameDeriv e i ψ x + frameDivergence he i x • ψ x⟫ ∂frameVolume e := by
  set b := stdOrthonormalBasis ℝ W
  have hw : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪b l, ψ x⟫ := fun l =>
    (innerSL ℝ (b l)).contDiff.comp_contMDiff hψ
  have hd : ∀ l x, frameDeriv e i (fun y => ⟪b l, ψ y⟫) x = ⟪b l, frameDeriv e i ψ x⟫ := fun l x =>
    frameDeriv_clm_apply e i (innerSL ℝ (b l)) (hψ.mdifferentiableAt (by simp))
  choose i1 i2 i3 using fun l => h _ (hw l) (hc.comp_left (g := fun v => ⟪b l, v⟫) (by simp))
  have e1 : ∀ x, ⟪g x, ψ x⟫ = ∑ l, ⟪b l, ⟪b l, ψ x⟫ • g x⟫ := fun x => by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun l _ => by
      rw [real_inner_smul_right, real_inner_comm (g x), mul_comm]
  have e2 : ∀ x, ⟪f x, frameDeriv e i ψ x + frameDivergence he i x • ψ x⟫ =
      ∑ l, ⟪b l, (frameDeriv e i (fun y => ⟪b l, ψ y⟫) x +
        frameDivergence he i x * ⟪b l, ψ x⟫) • f x⟫ := fun x => by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun l _ => by
      rw [real_inner_smul_right, real_inner_comm (f x), hd, inner_add_right, real_inner_smul_right,
        mul_comm]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun l _ => (i1 l).const_inner _,
    integral_finsetSum _ fun l _ => (i2 l).const_inner _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_inner (i1 l), integral_inner (i2 l), i3, inner_neg_right]

/-- A function with weak derivatives is a weak solution. -/
theorem isWeakSolution_of_isWeakFrameDeriv [FiniteDimensional ℝ V] (γ : ι → V →L[ℝ] W) {f : M → V}
    {g : ι → M → V} (hf : LocallyIntegrable f (frameVolume e))
    (hfg : ∀ k, IsWeakFrameDeriv he k f (g k)) :
    IsWeakSolution he γ f fun x => ∑ k, γ k (g k x) := fun ψ hψ hc => by
  have hψ' : ∀ k, Continuous fun x => frameDeriv e k ψ x + frameDivergence he k x • ψ x := fun k =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k).continuous hψ
      (by simp)).add ((continuous_frameDivergence he k).smul hψ.continuous)
  have key : ∀ k {u : M → V} {φ : M → W}, LocallyIntegrable u (frameVolume e) → Continuous φ →
      (∀ x ∉ tsupport ψ, φ x = 0) → Integrable (fun x => ⟪γ k (u x), φ x⟫) (frameVolume e) :=
    fun k u φ hu hφ hφ0 => ((convergesLocally_const hu).tendsto_integral
      (L := fun x => (innerSL ℝ (φ x)).comp (γ k))
      (((innerSL ℝ).continuous.comp hφ).clm_comp continuous_const)
      (HasCompactSupport.intro hc fun x hx => by simp [hφ0 x hx])).1.congr
        (ae_of_all _ fun x => real_inner_comm _ _)
  simp only [sum_inner]
  rw [integral_finsetSum _ fun k _ => key k (hfg k).locallyIntegrable hψ.continuous fun x hx =>
      image_eq_zero_of_notMem_tsupport hx,
    integral_finsetSum _ fun k _ => key k hf (hψ' k) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e k hx,
        smul_zero, add_zero], ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ =>
    integral_inner_of_isWeakFrameDeriv ((hfg k).clm_comp (γ k)) hψ hc

omit [BoundarylessManifold I M] in
/-- The right side of a system is determined by a weak solution. -/
theorem IsWeakSolution.ae_eq [SigmaCompactSpace M] {f : M → V} {h h' : M → W}
    (hfh : IsWeakSolution he γ f h) (hfh' : IsWeakSolution he γ f h')
    (hh : LocallyIntegrable h (frameVolume e)) (hh' : LocallyIntegrable h' (frameVolume e)) :
    h =ᵐ[frameVolume e] h' := by
  refine ae_eq_of_integral_contMDiff_smul_eq I hh hh' fun θ hθ hθc => ?_
  have key : ∀ {u : M → W}, LocallyIntegrable u (frameVolume e) → ∀ w : W,
      ⟪w, ∫ x, θ x • u x ∂frameVolume e⟫ = ∫ x, ⟪u x, θ x • w⟫ ∂frameVolume e := fun hu w => by
    rw [← integral_inner (hu.integrable_smul_left_of_hasCompactSupport hθ.continuous hθc)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [real_inner_smul_right, real_inner_comm])
  refine ext_inner_left ℝ fun w => ?_
  have hw : ContMDiff I 𝓘(ℝ, W) ∞ fun x => θ x • w := hθ.smul contMDiff_const
  rw [key hh, key hh', hfh _ hw hθc.smul_right, hfh' _ hw hθc.smul_right]

variable [FiniteDimensional ℝ V] [SigmaCompactSpace M]

/-- **The differentiated equation.**  If `f` is of class `L²_1` on compact sets with derivatives
`g i` and `∑ k, γ k (g k) = κ`, where `κ` has the weak derivative `κ'` along the field `e j`, then
`g j` is a weak solution with right side `κ'` plus the commutator. -/
theorem IsLocalJet.isWeakSolution_deriv {f : M → V} {g : ι → M → V} (h : IsLocalJet he f g) {j : ι}
    {κ κ' : M → W} (hκ : (fun x => ∑ k, γ k (g k x)) =ᵐ[frameVolume e] κ)
    (hκ' : IsWeakFrameDeriv he j κ κ') :
    IsWeakSolution he γ (g j)
      fun x => κ' x + ∑ k, γ k (∑ l, structureFunction he k j l x • g l x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := FiniteDimensional.complete ℝ E
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  set ψ' : M → W := fun x => frameDeriv e j ψ x + frameDivergence he j x • ψ x
  have hψ' : Continuous ψ' := (continuous_frameDeriv (hei j).continuous hψ (by simp)).add
    ((continuous_frameDivergence he j).smul hψ.continuous)
  set A : ι → M → V →L[ℝ] ℝ := fun l x =>
    ∑ k, structureFunction he k j l x • (innerSL ℝ (ψ x)).comp (γ k)
  set B : ι → M → V →L[ℝ] ℝ := fun l x => (innerSL ℝ (ψ' x)).comp (γ l)
  have hA : ∀ l, Continuous (A l) := fun l => continuous_finsetSum _ fun k _ =>
    (contMDiff_structureFunction he k j l).continuous.smul
      (((innerSL ℝ).continuous.comp hψ.continuous).clm_comp continuous_const)
  have hB : ∀ l, Continuous (B l) := fun l =>
    ((innerSL ℝ).continuous.comp hψ').clm_comp continuous_const
  have hAc : ∀ l, HasCompactSupport (A l) := fun l => HasCompactSupport.intro hc fun x hx => by
    simp [A, image_eq_zero_of_notMem_tsupport hx]
  have hBc : ∀ l, HasCompactSupport (B l) := fun l => HasCompactSupport.intro hc fun x hx => by
    simp [B, ψ', image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e j hx]
  -- the pairings with the commutator and with the right side
  have hAu : ∀ u : ι → M → V, (∀ l, LocallyIntegrable (u l) (frameVolume e)) →
      Integrable (fun x => ⟪ψ x, ∑ k, γ k (∑ l, structureFunction he k j l x • u l x)⟫)
        (frameVolume e) ∧
      ∫ x, ⟪ψ x, ∑ k, γ k (∑ l, structureFunction he k j l x • u l x)⟫ ∂frameVolume e =
        ∑ l, ∫ x, A l x (u l x) ∂frameVolume e := fun u hu => by
    have h1 := fun l => ((convergesLocally_const (hu l)).tendsto_integral (hA l) (hAc l)).1
    have h2 : (fun x => ⟪ψ x, ∑ k, γ k (∑ l, structureFunction he k j l x • u l x)⟫) =
        fun x => ∑ l, A l x (u l x) := funext fun x => by
      simp only [A, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, map_sum, map_smul, inner_sum, real_inner_smul_right, smul_eq_mul]
      exact Finset.sum_comm
    rw [h2]
    exact ⟨integrable_finsetSum _ fun l _ => h1 l, integral_finsetSum _ fun l _ => h1 l⟩
  have hBu : ∀ u : ι → M → V, (∀ l, LocallyIntegrable (u l) (frameVolume e)) →
      ∫ x, ⟪∑ k, γ k (u k x), ψ' x⟫ ∂frameVolume e = ∑ l, ∫ x, B l x (u l x) ∂frameVolume e :=
    fun u hu => by
    rw [← integral_finsetSum _ fun l _ =>
      ((convergesLocally_const (hu l)).tendsto_integral (hB l) (hBc l)).1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply, sum_inner]
    exact Finset.sum_congr rfl fun l _ => real_inner_comm _ _
  -- smooth functions
  obtain ⟨w, hw, -, hw'⟩ := h.exists_approx
  have hdw : ∀ k n, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e k (w n)) := fun k n =>
    contMDiff_frameDeriv (hei k) (hw n)
  have hsmooth : ∀ n, ∑ l, ∫ x, A l x (frameDeriv e l (w n) x) ∂frameVolume e -
      ∑ l, ∫ x, B l x (frameDeriv e l (w n) x) ∂frameVolume e =
        -∫ x, testFunctional he γ ψ x (frameDeriv e j (w n) x) ∂frameVolume e := fun n => by
    have hi : ∀ l, LocallyIntegrable (frameDeriv e l (w n)) (frameVolume e) := fun l =>
      (hdw l n).continuous.locallyIntegrable
    have hs : ContMDiff I 𝓘(ℝ, W) ∞ fun x => ∑ k, γ k (frameDeriv e k (w n) x) :=
      ContMDiff.sum fun k _ => (γ k).contDiff.comp_contMDiff (hdw k n)
    have h1 := isWeakFrameDeriv_frameDeriv he j (hs.of_le (by simp))
    have h2 := integral_inner_of_isWeakFrameDeriv h1 hψ hc
    obtain ⟨i1, i2⟩ := hAu (fun l => frameDeriv e l (w n)) hi
    have i3 := ((convergesLocally_const h1.locallyIntegrable).tendsto_integral
      (L := fun x => innerSL ℝ (ψ x)) ((innerSL ℝ).continuous.comp hψ.continuous)
      (hc.comp_left (map_zero _))).1
    rw [← hBu _ hi, ← i2, ← isWeakSolution_iff.1 (isWeakSolution_of_contMDiff he γ (hdw j n)) ψ hψ
      hc, sub_eq_add_neg, ← h2,
      ← integral_add i1 (i3.congr (ae_of_all _ fun x => real_inner_comm _ _))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h3 : frameDeriv e j (fun x => ∑ k, γ k (frameDeriv e k (w n) x)) x =
        ∑ k, γ k (frameDeriv e j (frameDeriv e k (w n)) x) := by
      rw [frameDeriv_finsetSum e j (f := fun k x => γ k (frameDeriv e k (w n) x)) _ fun k _ =>
        ((γ k).contDiff.comp_contMDiff (hdw k n)).mdifferentiableAt (by simp)]
      exact Finset.sum_congr rfl fun k _ =>
        frameDeriv_clm_apply e j (γ k) ((hdw k n).mdifferentiableAt (by simp))
    have h4 : ∀ k, frameDeriv e k (frameDeriv e j (w n)) x =
        ∑ l, structureFunction he k j l x • frameDeriv e l (w n) x +
          frameDeriv e j (frameDeriv e k (w n)) x := fun k => by
      rw [← frameDeriv_frameDeriv_sub he k j (hw n) x, sub_add_cancel]
    simp only [h3, h4, innerSL_apply_apply, map_add, Finset.sum_add_distrib]
    rw [real_inner_comm (∑ k, γ k (frameDeriv e j (frameDeriv e k (w n)) x))]
  -- the limit
  have hg : ∀ l, LocallyIntegrable (g l) (frameVolume e) := fun l =>
    (h.isWeakFrameDeriv l).locallyIntegrable
  have t1 := tendsto_finsetSum Finset.univ fun l _ =>
    ((hw' l).of_two.tendsto_integral (hA l) (hAc l)).2.2
  have t2 := tendsto_finsetSum Finset.univ fun l _ =>
    ((hw' l).of_two.tendsto_integral (hB l) (hBc l)).2.2
  have t3 := ((hw' j).of_two.tendsto_integral (continuous_testFunctional (he := he) γ hψ)
    (hasCompactSupport_testFunctional γ hc)).2.2.neg
  have hlim := tendsto_nhds_unique (t1.sub t2) (t3.congr fun n => (hsmooth n).symm)
  obtain ⟨i1, i2⟩ := hAu g hg
  have i3 := ((convergesLocally_const hκ'.locallyIntegrable).tendsto_integral
    (L := fun x => innerSL ℝ (ψ x)) ((innerSL ℝ).continuous.comp hψ.continuous)
    (hc.comp_left (map_zero _))).1
  have i4 : ∫ x, innerSL ℝ (ψ x) (κ' x) ∂frameVolume e = -∫ x, ⟪κ x, ψ' x⟫ ∂frameVolume e := by
    rw [← integral_inner_of_isWeakFrameDeriv hκ' hψ hc]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  have i5 : ∫ x, ⟪κ x, ψ' x⟫ ∂frameVolume e = ∑ l, ∫ x, B l x (g l x) ∂frameVolume e := by
    rw [← hBu g hg]
    exact integral_congr_ae (hκ.mono fun x hx => congrArg (fun v => ⟪v, ψ' x⟫) hx.symm)
  rw [← hlim, ← i5, ← i2, sub_eq_add_neg, ← i4, ← integral_add i1 i3]
  exact integral_congr_ae (ae_of_all _ fun x => (map_add _ _ _).trans (add_comm _ _))

end FurtherProofs.PropertyP
