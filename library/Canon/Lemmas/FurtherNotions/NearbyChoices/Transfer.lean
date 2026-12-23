/-
Local diffeomorphisms keep the smoothness and the convergence of paths of endomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Paths of endomorphisms under local diffeomorphisms

A local diffeomorphism `Φ` on an open set `W` carries a path of endomorphisms to another one when
its derivatives intertwine the two.  Then the first path is smooth over `W` if the second one is,
and convergence with all derivatives is inherited in the same way.

## Main definition

* `FurtherNotions.TendstoOver`: the paths converge with all derivatives over a set.

## Main results

* `FurtherNotions.contDiffOn_of_intertwines`: smoothness.
* `FurtherNotions.tendstoOver_of_intertwines`: convergence.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter
open FloerAnalysis FloerAnalysis.PathSpace

noncomputable section

namespace FurtherNotions

/-- The coordinates in the chart at `x₀` of the points of the set `W`, for all times of the unit
interval. -/
def domainOver (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] (W : Set X) (x₀ : X) : Set (ℝ × E) :=
  Icc (0 : ℝ) 1 ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).target ∩ (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' W)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The paths `J i` converge to `J₀` with all derivatives, uniformly on compact subsets of `W`. -/
def TendstoOver {ι : Type*} (l : Filter ι) (J : ι → EndomorphismPath 𝓘(ℝ, E) X)
    (J₀ : EndomorphismPath 𝓘(ℝ, E) X) (W : Set X) : Prop :=
  ∀ (x₀ : X) (k : ℕ) (K : Set (ℝ × E)), IsCompact K → K ⊆ domainOver E W x₀ →
    TendstoUniformlyOn (fun i => coeffDeriv (J i) x₀ k) (coeffDeriv J₀ x₀ k) l K

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace E X'] {Φ : X → X'} {W : Set X}

/-- The coordinates of the points of `W` near `x₀` with images near `x₁`. -/
def overlap (Φ : X → X') (W : Set X) (x₀ : X) (x₁ : X') : Set E :=
  (extChartAt 𝓘(ℝ, E) x₀).target ∩
    (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (W ∩ Φ ⁻¹' (chartAt E x₁).source)

/-- The coordinates of the points of `W` near `x₀` with images near `x₁` form an open set. -/
theorem isOpen_overlap (hW : IsOpen W) (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x)
    (x₀ : X) (x₁ : X') : IsOpen (overlap (E := E) Φ W x₀ x₁) := by
  have hc : ContinuousOn Φ W := fun x hx => (hΦ x hx).contMDiffAt.continuousAt.continuousWithinAt
  exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (hc.isOpen_inter_preimage hW (chartAt E x₁).open_source)

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X']

/-- A local diffeomorphism is smooth in the charts. -/
theorem contDiffOn_chartMap_overlap
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x) (x₀ : X) (x₁ : X') :
    ContDiffOn ℝ ∞ (chartMap (E := E) Φ x₀ x₁) (overlap Φ W x₀ x₁) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ W := fun x hx => (hΦ x hx).contMDiffAt.contMDiffWithinAt
  exact contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (x := x₁)).comp
    (h1.comp ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun y hy => hy.2.1)
    fun y hy => hy.2.2

/-- Read in the charts, the derivative of a local diffeomorphism is invertible, and it intertwines
the coefficients of two paths when the derivative intertwines the paths. -/
theorem isInvertible_fderiv_chartMap
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x) {x₀ : X} {x₁ : X'} {y : E}
    (hy : y ∈ overlap (E := E) Φ W x₀ x₁) :
    (fderiv ℝ (chartMap (E := E) Φ x₀ x₁) y).IsInvertible ∧
      ∀ {J : EndomorphismPath 𝓘(ℝ, E) X} {J' : EndomorphismPath 𝓘(ℝ, E) X'} {r : ℝ},
        (∀ x ∈ W, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J r x v) =
          J' r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v)) → ∀ v,
        fderiv ℝ (chartMap (E := E) Φ x₀ x₁) y (coefficients J x₀ (r, y) v) =
          coefficients J' x₁ (r, chartMap Φ x₀ x₁ y)
            (fderiv ℝ (chartMap (E := E) Φ x₀ x₁) y v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y) :=
    (hΦ _ hy.2.1).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁)
      (Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)) := mdifferentiableAt_extChartAt hy.2.2
  have hf : ∀ v, fderiv ℝ (chartMap (E := E) Φ x₀ x₁) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((extChartAt 𝓘(ℝ, E) x₀).symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)) := fun v => by
    rw [← mfderiv_eq_fderiv, chartMap, mfderiv_comp y h3 (h2.comp y h1), mfderiv_comp y h2 h1]
    rfl
  set x := (extChartAt 𝓘(ℝ, E) x₀).symm y with hx
  have hx₁ : Φ x ∈ (extChartAt 𝓘(ℝ, E) x₁).source := by
    rw [extChartAt_source]
    exact hy.2.2
  refine ⟨?_, fun {J J' r} h v => ?_⟩
  · obtain ⟨e1, he1⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hx₁
    have h4 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy.1
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h4
    obtain ⟨e3, he3⟩ := h4
    refine ⟨(e3.trans ((hΦ x hy.2.1).mfderivToContinuousLinearEquiv (by simp))).trans e1, ?_⟩
    refine ContinuousLinearMap.ext fun v => Eq.trans ?_ (hf v).symm
    rw [← he1, ← he3]
    rfl
  · rw [hf, hf]
    have e₁ : (extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ x₀ x₁ y) = Φ x :=
      (extChartAt 𝓘(ℝ, E) x₁).left_inv hx₁
    have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hx₁
    have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy.1
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB hBA
    rw [← hx] at hBA
    set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v with hw
    have h₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y
        (coefficients J x₀ (r, y) v) = J r x w :=
      ContinuousLinearMap.ext_iff.1 hBA (J r x w)
    have h₁ : coefficients J' x₁ (r, chartMap Φ x₀ x₁ y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
          (J' r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) := by
      have key : ∀ (a : X') (_ : a = Φ x),
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) a (J' r a
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm (chartMap Φ x₀ x₁ y)
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
                  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)))) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
              (J' r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w)) := by
        rintro a rfl
        exact congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ x)
          (J' r (Φ x) u))
          (ContinuousLinearMap.ext_iff.1 hB (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w))
      exact key _ e₁
    rw [h₁, h₀, h x hy.2.1]

variable [FiniteDimensional ℝ E]

/-- Conjugation by the derivative of a local diffeomorphism in the charts. -/
def conjugation (Φ : X → X') (x₀ : X) (x₁ : X') (q : ℝ × E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E E E
      (ContinuousLinearMap.inverse (fderiv ℝ (chartMap (E := E) Φ x₀ x₁) q.2))).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (chartMap (E := E) Φ x₀ x₁) q.2))

/-- Conjugation by the derivative is smooth. -/
theorem contDiffOn_conjugation (hW : IsOpen W)
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x) (x₀ : X) (x₁ : X') :
    ContDiffOn ℝ ∞ (conjugation Φ x₀ x₁) (Icc (0 : ℝ) 1 ×ˢ overlap (E := E) Φ W x₀ x₁) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hB : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ (chartMap (E := E) Φ x₀ x₁) q.2)
      (Icc (0 : ℝ) 1 ×ˢ overlap (E := E) Φ W x₀ x₁) :=
    ((contDiffOn_chartMap_overlap hΦ x₀ x₁).fderiv_of_isOpen (isOpen_overlap hW hΦ x₀ x₁) (m := ∞)
      le_rfl).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × E =>
      ContinuousLinearMap.inverse (fderiv ℝ (chartMap (E := E) Φ x₀ x₁) q.2))
      (Icc (0 : ℝ) 1 ×ˢ overlap (E := E) Φ W x₀ x₁) := fun q hq => by
    obtain ⟨e, he⟩ := (isInvertible_fderiv_chartMap hΦ hq.2).1
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h1
    exact h1.comp_contDiffWithinAt q (hB q hq)
  exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA).clm_comp
    ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hB)

omit [FiniteDimensional ℝ E] in
/-- The coefficients of a path intertwined with another one are those of the other at the image
point, conjugated. -/
theorem coefficients_eq_conjugation
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x) {x₀ : X} {x₁ : X'}
    {J : EndomorphismPath 𝓘(ℝ, E) X} {J' : EndomorphismPath 𝓘(ℝ, E) X'}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J r x v) =
      J' r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v)) :
    EqOn (coefficients J x₀)
      (fun q => conjugation Φ x₀ x₁ q (coefficients J' x₁ (q.1, chartMap Φ x₀ x₁ q.2)))
      (Icc (0 : ℝ) 1 ×ˢ overlap (E := E) Φ W x₀ x₁) := fun q hq => by
  obtain ⟨⟨e, he⟩, h1⟩ := isInvertible_fderiv_chartMap hΦ hq.2
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := h1 (h q.1 hq.1) v
  simp only [conjugation, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ← he, ContinuousLinearMap.inverse_equiv] at h2 ⊢
  exact (e.symm_apply_apply _).symm.trans (congrArg e.symm h2)

/-- The coefficients of a path that local diffeomorphisms carry to a smooth path are smooth. -/
theorem contDiffOn_of_intertwines (hW : IsOpen W)
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x)
    {J : EndomorphismPath 𝓘(ℝ, E) X} {J' : EndomorphismPath 𝓘(ℝ, E) X'}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J r x v) =
      J' r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v))
    (hJ' : ∀ x₁, ContDiffOn ℝ ∞ (coefficients J' x₁) (chartDomain E x₁)) (x₀ : X) :
    ContDiffOn ℝ ∞ (coefficients J x₀) (domainOver E W x₀) := by
  intro q hq
  set x₁ := Φ ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) with hx₁
  have hq₁ : q.2 ∈ overlap (E := E) Φ W x₀ x₁ := ⟨hq.2.1, hq.2.2, mem_chart_source E x₁⟩
  have h1 : ContDiffOn ℝ ∞ (coefficients J x₀) (Icc (0 : ℝ) 1 ×ˢ overlap (E := E) Φ W x₀ x₁) := by
    refine ((contDiffOn_conjugation hW hΦ x₀ x₁).clm_apply ((hJ' x₁).comp
      (contDiff_fst.contDiffOn.prodMk ((contDiffOn_chartMap_overlap hΦ x₀ x₁).comp
        contDiff_snd.contDiffOn fun q hq => hq.2)) fun q hq => ⟨hq.1, ?_⟩)).congr
      (coefficients_eq_conjugation hΦ h)
    exact (extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hq.2.2.2)
  refine (h1 q ⟨hq.1, hq₁⟩).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem_nhdsWithin _ (continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_overlap hW hΦ x₀ x₁).mem_nhds hq₁))) fun p hp => ⟨hp.1.1, hp.2⟩

/-- **Local diffeomorphisms keep the convergence of paths.**  If local diffeomorphisms `Φ` of the
open set `W` carry the paths `J i` and `J₀` to smooth paths `J' i` and `J'₀`, and `J' i` converge to
`J'₀`, then so do the `J i` to `J₀` over `W`. -/
theorem tendstoOver_of_intertwines (hW : IsOpen W)
    (hΦ : ∀ x ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ x) {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, E) X} {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    {J' : ι → EndomorphismPath 𝓘(ℝ, E) X'} {J'₀ : EndomorphismPath 𝓘(ℝ, E) X'}
    (h : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J i r x v) =
      J' i r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v))
    (h₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (J₀ r x v) =
      J'₀ r (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v))
    (hJ' : ∀ i x₁, ContDiffOn ℝ ∞ (coefficients (J' i) x₁) (chartDomain E x₁))
    (hJ'₀ : ∀ x₁, ContDiffOn ℝ ∞ (coefficients J'₀ x₁) (chartDomain E x₁))
    (hlim : Tendsto J' l (𝓝 J'₀)) : TendstoOver l J J₀ W := by
  intro x₀ k K hK hKS
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  refine hK.induction_on (p := fun A => ∀ᶠ i in l, ∀ q ∈ A,
      dist (coeffDeriv J₀ x₀ k q) (coeffDeriv (J i) x₀ k q) < ε)
    (Eventually.of_forall fun i q hq => hq.elim)
    (fun A B hAB hB => hB.mono fun i hi q hq => hi q (hAB hq))
    (fun A B hA hB => (hA.and hB).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
    fun q₀ hq₀ => ?_
  set x₁ : X' := Φ ((extChartAt 𝓘(ℝ, E) x₀).symm q₀.2)
  set T : Set E := overlap (E := E) Φ W x₀ x₁ with hTdef
  have hT : IsOpen T := isOpen_overlap hW hΦ x₀ x₁
  have hTsub : T ⊆ (extChartAt 𝓘(ℝ, E) x₀).target := inter_subset_left
  have hq₀T : q₀.2 ∈ T := ⟨(hKS hq₀).2.1, (hKS hq₀).2.2, mem_chart_source E x₁⟩
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hq₀T)
  set K' : Set (ℝ × E) := K ∩ univ ×ˢ Metric.closedBall q₀.2 r
  refine ⟨K', inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds _ hr))), ?_⟩
  set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ T with hsdef
  have hus : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn
  have hut : UniqueDiffOn ℝ (chartDomain E x₁) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  set H : ℝ × E → ℝ × E := fun q => (q.1, chartMap Φ x₀ x₁ q.2) with hHdef
  have hH : ContDiffOn ℝ ∞ H s := contDiff_fst.contDiffOn.prodMk
    ((contDiffOn_chartMap_overlap hΦ x₀ x₁).comp contDiff_snd.contDiffOn fun q hq => hq.2)
  have hHt : MapsTo H s (chartDomain E x₁) := fun q hq => ⟨hq.1,
    (extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hq.2.2.2)⟩
  have hL := contDiffOn_conjugation hW hΦ x₀ x₁
  have hzero : ∀ (j : ℕ) (A : Set (ℝ × E)), IsCompact A → A ⊆ chartDomain E x₁ → ∀ δ > 0,
      ∀ᶠ i in l, ∀ z ∈ A, ‖iteratedFDerivWithin ℝ j (coefficients (J' i) x₁ - coefficients J'₀ x₁)
        (chartDomain E x₁) z‖ < δ := by
    intro j A hA hAt δ hδ
    filter_upwards [tendstoUniformlyOn_deriv_iff.1 (tendsto_nhds_iff.1 hlim x₁ j A hA hAt) δ hδ]
      with i hd z hz
    rw [iteratedFDerivWithin_sub_apply (((hJ' i x₁) z (hAt hz)).of_le (by exact_mod_cast le_top))
      ((hJ'₀ x₁ z (hAt hz)).of_le (by exact_mod_cast le_top)) hut (hAt hz), ← dist_eq_norm,
      dist_comm]
    exact hd z hz
  have hK' : IsCompact K' := hK.inter_right (isClosed_univ.prod Metric.isClosed_closedBall)
  have hK's : K' ⊆ s := fun q hq => ⟨(hKS hq.1).1, hrT hq.2.2⟩
  have hmain := eventually_norm_iteratedFDerivWithin_apply_comp_lt hus hut hL hH hHt
    (Eventually.of_forall fun i => (hJ' i x₁).sub (hJ'₀ x₁)) hzero k hK' hK's hε
  filter_upwards [hmain] with i hmi q hq
  have hqs := hK's hq
  have hd : ∀ (A' : EndomorphismPath 𝓘(ℝ, E) X'),
      ContDiffOn ℝ ∞ (coefficients A' x₁) (chartDomain E x₁) →
      ContDiffOn ℝ ∞ (fun q => conjugation Φ x₀ x₁ q (coefficients A' x₁ (H q))) s :=
    fun A' hA' => hL.clm_apply (hA'.comp hH hHt)
  have key : ∀ {A : EndomorphismPath 𝓘(ℝ, E) X} {A' : EndomorphismPath 𝓘(ℝ, E) X'},
      EqOn (coefficients A x₀) (fun q => conjugation Φ x₀ x₁ q (coefficients A' x₁ (H q))) s →
      coeffDeriv A x₀ k q =
        iteratedFDerivWithin ℝ k (fun q => conjugation Φ x₀ x₁ q (coefficients A' x₁ (H q))) s q :=
    fun hA => (iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k hqs.2).symm.trans
      (iteratedFDerivWithin_congr hA hqs k)
  refine lt_of_eq_of_lt ((congrArg₂ dist (key (coefficients_eq_conjugation hΦ h₀))
    (key (coefficients_eq_conjugation hΦ (h i)))).trans ((dist_comm _ _).trans ((dist_eq_norm
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)) _ _).trans
        (congrArg norm ?_)))) (hmi q hq)
  have hk : ((k : ℕ∞) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine (iteratedFDerivWithin_sub_apply (((hd _ (hJ' i x₁)) q hqs).of_le hk)
    (((hd _ (hJ'₀ x₁)) q hqs).of_le hk) hus hqs).symm.trans ?_
  refine congrArg (fun f => iteratedFDerivWithin ℝ k f s q) (funext fun p => ?_)
  exact (map_sub _ _ _).symm

end FurtherNotions
