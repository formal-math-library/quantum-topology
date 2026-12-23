/-
The critical classes of the trivial bundle and the singular critical set of the empty link.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.FurtherTheory.EmptyLink.FiniteOrder
import Canon.Lemmas.FurtherTheory.EmptyLink.SmoothCritical
import Canon.Lemmas.FurtherTheory.EmptyLink.SmoothRepresentative
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# Critical classes for the empty link

On a closed framed three-manifold the gauge classes of the smooth flat connections of the trivial
bundle are those of the flat connections of Sobolev class, the critical set of the Chern-Simons
functional on singular connections for the empty link.

* `FurtherTheory.EmptyLink.exists_isSingularGaugeTransform_smooth`: a flat connection of Sobolev
  class is gauge equivalent to a smooth one.
* `FurtherTheory.EmptyLink.exists_equiv_criticalClasses`: the bijection.
-/

open Set MeasureTheory Module Manifold InstantonFloer.Closed
open InstantonFloer (flatConnections criticalClasses IsSingularGaugeTransform)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B : Form M} {k : ℕ}

/-- **Flat connections of Sobolev class have smooth representatives.** -/
theorem exists_isSingularGaugeTransform_smooth (hk : 4 ≤ k) (hB₀ : IsConnection B₀)
    (hB : B ∈ flatConnections e.isFrame B₀ k) :
    ∃ A : Form M, IsConnection A ∧ starCurvature e A = 0 ∧
      IsSingularGaugeTransform e.isFrame B₀ k B A := by
  obtain ⟨⟨hBre, hBk⟩, D, hD, hF⟩ := hB
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hBs : ∀ a, MemFrameL2Sobolev e.isFrame k (B a) := fun a =>
    (((memCovariantL2Sobolev_iff (fun c => (hB₀ c).1) k).1 hBk fun _ => a).add
      (memFrameL2Sobolev_of_contMDiff e.isFrame k (hB₀ a).1)).congr_ae
      (ae_of_all _ fun x => by simp)
  choose b hb hbe using fun a => exists_contMDiff_ae_eq_of_memFrameL2Sobolev
    e.isFrame 1 (memFrameL2Sobolev_mono (by simpa using hk) (hBs a))
  have hb1 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a) := hb
  have hdc : ∀ a c, Continuous (e.deriv a (b c)) := fun a c =>
    continuous_frameDeriv (e.contMDiff_toFun a).continuous (hb1 c) le_rfl
  have hwd : ∀ a c, IsWeakFrameDeriv e.isFrame a (b c) (e.deriv a (b c)) := fun a c =>
    isWeakFrameDeriv_frameDeriv e.isFrame a (hb1 c)
  have hre : ∀ a x, (b a x).re = 0 := fun a => congrFun
    (((Quaternion.continuous_re.comp (hb1 a).continuous).ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 (by filter_upwards [hBre a, hbe a] with x hx hbx; simpa [← hbx] using hx))
  have hflat : starCurvature e b = 0 := by
    have hc : ∀ i, Continuous (starCurvature e b i) := fun i =>
      Continuous.add (((hdc _ _).sub (hdc _ _)).sub (continuous_finsetSum _ fun l _ =>
        (contMDiff_structureFunction e.isFrame _ _ l).continuous.smul (hb1 l).continuous))
        (by
          have := fun a => (hb1 a).continuous
          simp only [Ring.lie_def]
          fun_prop)
    refine funext fun i => ((hc i).ae_eq_iff_eq (frameVolume e.toFun) continuous_const).1 ?_
    have hDe : ∀ a c, D a c =ᵐ[frameVolume e.toFun] e.deriv a (b c) := fun a c =>
      ((hD a c).congr (hbe c) (ae_eq_refl _)).ae_eq (hwd a c)
    filter_upwards [hF i, hDe (i + 1) (i + 2), hDe (i + 2) (i + 1), ae_all_iff.2 hbe]
      with x hx h1 h2 h3
    simp only [InstantonFloer.starCurvature, h1, h2, h3] at hx
    exact hx
  obtain ⟨g, hg, hg1, hA, hA0⟩ := exists_smooth_of_flat hb1 hre hflat
  set A := gaugeTransform e g b with hAdef
  have hgd : ∀ a, IsWeakFrameDeriv e.isFrame a g (e.deriv a g) := fun a =>
    isWeakFrameDeriv_frameDeriv e.isFrame a hg
  -- the transformation solves a linear equation with coefficients of class `L²_k`
  have hdg : ∀ a x, e.deriv a g x = g x * A a x - b a x * g x := fun a x => by
    have hgx : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 x])
    rw [hAdef, gaugeTransform, mul_assoc, ← mul_add, mul_inv_cancel_left₀ hgx, add_sub_cancel_left]
  have hgk : ∀ l ≤ k + 1, MemFrameL2Sobolev e.isFrame l g := by
    intro l
    induction l with
    | zero => exact fun _ => memLp_two_of_norm_eq_one (ae_of_all _ hg1) (hgd 0)
    | succ l ih =>
      intro hl
      have hgl := ih (by omega)
      refine ⟨memLp_two_of_norm_eq_one (ae_of_all _ hg1) (hgd 0), _, fun a => ⟨hgd a, ?_⟩⟩
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hb1 a).continuous.continuousOn
      have h1 := hgl.clm_field (A := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A a x))
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp (hA a).1)
      have h2 := memFrameL2Sobolev_bilin_of_bounds (by simp) (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (memFrameL2Sobolev_mono (by omega : l ≤ k) ((hBs a).congr_ae (hbe a)))
        (ae_of_all _ fun x => hC x (mem_univ x)) hgl (ae_of_all _ fun x => (hg1 x).le)
      exact (h1.add (h2.const_smul (-1))).congr_ae (ae_of_all _ fun x => by
        simp [hdg, sub_eq_add_neg])
  refine ⟨A, hA, hA0, (isSingularGaugeTransform_iff fun a => (hB₀ a).1).2
    ⟨g, fun a => e.deriv a g, ae_of_all _ hg1, hgd, fun a => ?_, fun a => ?_⟩⟩
  · obtain ⟨-, G, hG⟩ := hgk (k + 1) le_rfl
    exact (hG a).2.congr_ae ((hG a).1.ae_eq (hgd a))
  · filter_upwards [hbe a] with x hx
    rw [hx]
    rfl

/-- **The critical classes of the trivial bundle are the singular critical set of the empty link.**
The gauge classes of the critical points of the Chern-Simons functional, smooth connections modulo
smooth gauge transformations, correspond to the gauge classes of the flat connections of class
`L²_k` modulo gauge transformations of class `L²_{k+1}`: the class of `A` corresponds to the one
that contains `A`. -/
theorem exists_equiv_criticalClasses (P : PerturbationFamily e) (hk : 4 ≤ k)
    (hB₀ : IsConnection B₀) :
    ∃ φ : CriticalClass P P.zero ≃ criticalClasses e.isFrame B₀ k,
      ∀ A : {A : Form M // A ∈ criticalSet P P.zero}, A.1 ∈ (φ (.mk A)).1 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B₀ a) := fun a => (hB₀ a).1
  have hcrit : ∀ A : {A : Form M // A ∈ criticalSet P P.zero},
      IsConnection A.1 ∧ starCurvature e A.1 = 0 := fun A => by
    simpa [criticalSet_zero_eq_flat] using A.2
  have hflat : ∀ A : {A : Form M // A ∈ criticalSet P P.zero},
      A.1 ∈ flatConnections e.isFrame B₀ k := fun A =>
    (mem_flatConnections_iff hB₀ (hcrit A).1).2 (hcrit A).2
  set cls : Form M → Set (Form M) := fun B =>
    {B' ∈ flatConnections e.isFrame B₀ k | IsSingularGaugeTransform e.isFrame B₀ k B B'}
  have hcls : ∀ {B B' : Form M}, IsSingularGaugeTransform e.isFrame B₀ k B B' → cls B = cls B' :=
    fun h => ext fun C => and_congr_right fun _ =>
      ⟨isSingularGaugeTransform_trans hE hs (isSingularGaugeTransform_symm hs h),
        isSingularGaugeTransform_trans hE hs h⟩
  have hmem : ∀ A : {A : Form M // A ∈ criticalSet P P.zero}, A.1 ∈ cls A.1 := fun A =>
    ⟨hflat A, (isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ (hcrit A).1 (hcrit A).1).2
      ⟨_, one_mem_gaugeGroup, funext fun a => funext fun x => by
        simp [gaugeTransform, OrientedFrame.deriv, frameDeriv_fun_const]⟩⟩
  set F : CriticalClass P P.zero → criticalClasses e.isFrame B₀ k :=
    Quot.lift (fun A => ⟨cls A.1, A.1, hflat A, rfl⟩) fun A A' h => Subtype.ext
      (hcls ((isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ (hcrit A).1 (hcrit A').1).2 h))
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, hmem⟩
  · rintro ⟨A⟩ ⟨A'⟩ h
    have h' : cls A.1 = cls A'.1 := congrArg Subtype.val h
    exact Quot.sound ((isSingularGaugeTransform_iff_exists_gaugeGroup hB₀ (hcrit A).1
      (hcrit A').1).1 (h' ▸ hmem A' : A'.1 ∈ cls A.1).2)
  · rintro ⟨_, B, hB, rfl⟩
    obtain ⟨A, hA, hA0, hBA⟩ := exists_isSingularGaugeTransform_smooth hk hB₀ hB
    exact ⟨.mk ⟨A, by rw [criticalSet_zero_eq_flat]; exact ⟨hA, hA0⟩⟩, Subtype.ext (hcls hBA).symm⟩

end FurtherTheory.EmptyLink
