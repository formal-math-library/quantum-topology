/-
The exterior derivative of the differential of a function composed with a complex structure.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.OneFormBracket
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The form `dd^c F` as an exterior derivative

On a Kähler manifold the exterior derivative of the one-form `-dF ∘ J` of a smooth function `F` is
the two-form `dd^c F`.  The one-form is smooth, because its values on smooth vector fields are.

## Main results

* `FurtherNotions.ExplicitFormula.isSmoothForm_ofSubsingleton`: one-forms with smooth values.
* `FurtherNotions.ExplicitFormula.extDeriv_eq_ddc`: the exterior derivative of `-dF ∘ J`.
-/

open Bundle Set
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherNotions.ExplicitFormula

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]

/-- A field of linear forms whose values on smooth vector fields are smooth is a smooth form. -/
theorem isSmoothForm_ofSubsingleton {θ : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (h : ∀ X : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) →
        ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => θ x (X x)) :
    Manifold.IsSmoothForm (𝓡 m) fun x =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 m) x) ℝ (0 : Fin 1) (θ x) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ContDiffAt.contDiffWithinAt ?_
  obtain ⟨ψ⟩ : Nonempty (SmoothBumpFunction (𝓡 m) x) := inferInstance
  set t := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) x with ht
  set e := extChartAt (𝓡 m) x with he
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (ψ.eventuallyEq_one.and (extChartAt_source_mem_nhds (I := 𝓡 m) x))
  let s : Set (EuclideanSpace ℝ (Fin m)) := e.target ∩ e.symm ⁻¹' U
  have hs : IsOpen s := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hUo
  have hxs : e x ∈ s := ⟨mem_extChartAt_target x, by
    change e.symm (e x) ∈ U
    rwa [he, extChartAt_to_inv]⟩
  let L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun z =>
    (show EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ from θ (e.symm z)).comp
      (tangentCoordChange (𝓡 m) x (e.symm z) (e.symm z))
  have hL : ContDiffOn ℝ ∞ L s := contDiffOn_clm_apply.2 fun v => by
    let X : Π x : M, TangentSpace (𝓡 m) x := 
      (ψ : M → ℝ) • FiberBundle.extend (EuclideanSpace ℝ (Fin m)) (show TangentSpace (𝓡 m) x from v)
    have hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M)) := by
      refine ContMDiffOn.smul_section_of_tsupport ψ.contMDiff.contMDiffOn t.open_baseSet
        (by rw [ht, TangentBundle.trivializationAt_baseSet]; exact ψ.tsupport_subset_chartAt_source)
        ?_
      rw [t.contMDiffOn_section_baseSet_iff]
      refine (contMDiffOn_const (c := (t ⟨x, v⟩).2)).congr fun y hy => ?_
      simp [FiberBundle.extend, ← ht, hy]
    have h1 := (h X hX).comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 m) (n := ∞) x)
    refine (contMDiffOn_iff_contDiffOn.1 (h1.mono inter_subset_left)).congr fun z hz => ?_
    have h2 : X (e.symm z) = tangentCoordChange (𝓡 m) x (e.symm z) (e.symm z) v := by
      have h3 : ψ (e.symm z) = 1 := (hU _ hz.2).1
      have h4 : X (e.symm z) = (1 : ℝ) • t.symm (e.symm z) (t ⟨x, v⟩).2 := by
        rw [← h3]
        rfl
      have hb : e.symm z ∈ t.baseSet := by
        rw [ht, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 m)]
        exact e.map_target hz.1
      have h5 : t ⟨x, v⟩ = ⟨x, v⟩ := (tangentBundleCore (𝓡 m) M).localTrivAt_apply_mk x v
      rw [h4, one_smul, h5]
      exact (tangentBundleCore (𝓡 m) M).localTriv_symm_apply (achart _ x) hb v
    exact congrArg (θ (e.symm z)) h2.symm
  refine (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
    (F := ℝ) (0 : Fin 1)).contDiff (n := ∞)).contDiffAt.comp (e x)
      (hL.contDiffAt (hs.mem_nhds hxs))).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun z => rfl

/-- **The exterior derivative of `-dF ∘ J`** is `dd^c F`. -/
theorem extDeriv_eq_ddc
    {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    (K : Manifold.KahlerStructure (𝓡 m) Ω) {F : M → ℝ} (hF : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ F)
    {X Y : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) (x : M) :
    Manifold.extDeriv (𝓡 m) (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      (-(mfderiv (𝓡 m) 𝓘(ℝ) F y).comp (K.J y))) x ![X x, Y x] = Manifold.ddc K F X Y x := by
  have h1 := isSmoothForm_ofSubsingleton
    (θ := fun y => -(mfderiv (𝓡 m) 𝓘(ℝ) F y).comp (K.J y)) fun Z hZ =>
      (FurtherTheory.Faithful.contMDiff_mfderiv_apply hF (K.contMDiff_J Z hZ)).neg
  have hXY : ∀ i, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x =>
      (⟨x, (![X, Y] : Fin 2 → Π x : M, TangentSpace (𝓡 m) x) i x⟩ : TangentBundle (𝓡 m) M) :=
    Fin.forall_fin_two.2 ⟨hX, hY⟩
  exact Manifold.extDeriv_apply_vectorFields h1 hXY 0 1 x

end FurtherNotions.ExplicitFormula

end
