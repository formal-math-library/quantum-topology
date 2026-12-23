/-
The bundle with connection that is given by orbifold frames off the singular set.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SectionChange
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.FrameChange
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Gluing

/-!
# Connections on bifolds without singular set

Where a bifold has no singular set its charts have smooth local sections.  A bifold bundle with a
connection, read in such sections, is local data of a vector bundle with connection.

## Main definitions

* `InstantonWeb.sectionCore`: the vector bundle.
* `InstantonWeb.sectionForms`: the forms of the connection.

## Main results

* `InstantonWeb.BifoldBundle.IsConnection.fderiv_transition`: the derivative of the changes of
  frames.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

open SO3Connection (formOf formOf_apply formOf_single star_formOf contDiffOn_formOf eq_sum_single)

/-- The derivative of the changes of frames of a bundle with connection along a change of
charts. -/
theorem BifoldBundle.IsConnection.fderiv_transition {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hψ : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) (v : Coord n) :
    fderiv ℝ (fun t => P.transition i j t (ψ t)) r v =
      P.transition i j r (ψ r) * formOf (B i) r v -
        formOf (B j) (ψ r) (fderiv ℝ ψ r v) * P.transition i j r (ψ r) := by
  refine SO3Connection.apply_eq_of_single (b' := (formOf (B j) (ψ r)).comp (fderiv ℝ ψ r))
    (fun μ => ?_) v
  rw [formOf_single, ContinuousLinearMap.comp_apply, formOf_apply]
  exact eq_sub_iff_add_eq'.2 (add_eq_of_eq_sub (hB.2.2.2 i j U ψ hψ r hr hf μ))

section Cocycle

variable {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}
  {σ ρ : ChartSection A} {p : M}

/-- The form of a connection in the frame over a section. -/
def sectionForm (B : FrameOneForm A) (σ : ChartSection A) (p : M) : TangentSpace I p →L[ℝ] End3 :=
  (formOf (B σ.index) (σ.toFun p)).comp (mfderiv I 𝓘(ℝ, Coord n) σ.toFun p)

/-- A smooth function in the coordinates of a section. -/
theorem mvfderiv_comp_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Coord n → F} (hσ : p ∈ σ.baseSet) (hg : ContDiffAt ℝ ∞ g (σ.toFun p))
    (v : TangentSpace I p) : mvfderiv I (fun q => g (σ.toFun q)) p v =
      fderiv ℝ g (σ.toFun p) (mfderiv I 𝓘(ℝ, Coord n) σ.toFun p v) :=
  DFunLike.congr_fun ((hg.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp p
    ((σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ)).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv v

/-- The changes of frames between sections carry the forms of a connection into each other. -/
theorem mvfderiv_cocycle (hB : P.IsConnection B) (hσ : p ∈ σ.baseSet) (hρ : p ∈ ρ.baseSet)
    (v : TangentSpace I p) : mvfderiv I (cocycle P ρ σ) p v =
      cocycle P ρ σ p * sectionForm B σ p v - sectionForm B ρ p v * cocycle P ρ σ p := by
  have hl := isLift_chartChange ρ σ.index
  have hr := toFun_mem_changeDomain hσ hρ
  have hψ : ∀ q ∈ σ.baseSet, chartChange ρ σ.index (σ.toFun q) = ρ.toFun q := fun q hq =>
    congrArg ρ.toFun (σ.chart_toFun q hq)
  have hN := σ.isOpen_baseSet.mem_nhds hσ
  obtain ⟨h, hh, hhr⟩ := P.exists_extension _ _ _ _ hl
  have hg : ContDiffAt ℝ ∞ (fun t => P.transition σ.index ρ.index t (chartChange ρ σ.index t))
      (σ.toFun p) := (hh.contDiffAt (hl.1.mem_nhds hr)).congr_of_eventuallyEq <| by
    filter_upwards [hl.1.mem_nhds hr] with t ht
    exact (hhr t ht (isFree_of_mem_domain ht.1)).symm
  have h1 : cocycle P ρ σ =ᶠ[𝓝 p] fun q => P.transition σ.index ρ.index (σ.toFun q)
      (chartChange ρ σ.index (σ.toFun q)) := by
    filter_upwards [hN] with q hq
    rw [hψ q hq]
    rfl
  have h2 : ρ.toFun =ᶠ[𝓝 p] fun q => chartChange ρ σ.index (σ.toFun q) := by
    filter_upwards [hN] with q hq using (hψ q hq).symm
  have h3 := (DFunLike.congr_fun h1.mfderiv_eq v).trans (mvfderiv_comp_section hσ hg v)
  have h4 := (DFunLike.congr_fun h2.mfderiv_eq v).trans (mvfderiv_comp_section hσ
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)) v)
  refine h3.trans ((hB.fderiv_transition hl hr (isFree_of_mem_domain hr.1) _).trans ?_)
  rw [hψ p hσ, ← h4]
  rfl

/-- The form in the frame over a section is smooth. -/
theorem contMDiffAt_sectionForm [CompleteSpace E] [IsManifold I ∞ M] (hB : P.IsConnection B)
    (hσ : p ∈ σ.baseSet) (v : E) : ContMDiffAt I 𝓘(ℝ, End3) ∞
      (fun q => sectionForm B σ q (ChernWeil.chartField I p v q)) p := by
  have hX := (ChernWeil.contMDiffOn_chartField p v).contMDiffAt
    ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source (I := I) p))
  have h1 := Manifold.contMDiffAt_mfderiv_section σ.isOpen_baseSet hσ σ.contMDiffOn_toFun hX
  have h2 : ContMDiffAt I 𝓘(ℝ, Coord n →L[ℝ] End3) ∞ (fun q => formOf (B σ.index) (σ.toFun q)) p :=
    ((contDiffOn_formOf (hB.1 σ.index)).contDiffAt
      ((A.isOpen_domain _).mem_nhds (σ.mapsTo hσ))).contMDiffAt.comp p
        (σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ))
  exact h2.clm_apply h1

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

variable (P) in
/-- The vector bundle of a bifold bundle over a bifold without singular set. -/
def sectionCore : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) (ChartSection A) where
  baseSet := ChartSection.baseSet
  isOpen_baseSet := ChartSection.isOpen_baseSet
  indexAt p := (exists_chartSection_mem A p).choose
  mem_baseSet_at p := (exists_chartSection_mem A p).choose_spec
  coordChange σ ρ := cocycle P ρ σ
  coordChange_self _ _ hσ v := congrArg (fun k : End3 => k v) (cocycle_self hσ)
  continuousOn_coordChange _ _ _ hp :=
    (contMDiffAt_cocycle hp.2 hp.1).continuousAt.continuousWithinAt
  coordChange_comp _ _ _ _ hp v :=
    congrArg (fun k : End3 => k v) (cocycle_mul hp.2 hp.1.2 hp.1.1)

instance : (sectionCore P).IsContMDiff I ∞ where
  contMDiffOn_coordChange _ _ _ hp := (contMDiffAt_cocycle hp.2 hp.1).contMDiffWithinAt

instance : SO3Connection.IsRotational (sectionCore P) where
  isRotation _ _ _ hσ hρ := isRotation_cocycle hρ hσ

/-- The forms of a connection in the frames over the sections. -/
def sectionForms (hB : P.IsConnection B) : ChernWeil.FrameForms I (sectionCore P) where
  form := sectionForm B
  contMDiffAt_form _ _ hσ v := contMDiffAt_sectionForm hB hσ v
  form_coordChange _ _ _ hp v z := by
    have h := congrArg (fun k : End3 => k z) (mvfderiv_cocycle hB hp.1 hp.2 v)
    exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 h)

end Cocycle

end InstantonWeb

end
