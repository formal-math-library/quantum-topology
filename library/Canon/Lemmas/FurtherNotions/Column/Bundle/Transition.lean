/-
Changes of the heights between local trivialisations of an `I`-bundle.
-/
import Canon.Lemmas.Manifold.IBundleBoundary
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Lemmas.FurtherNotions.Column.Bundle.FibreInverse

/-!
# Changes of the heights in an `I`-bundle

Let `p : W → F` and `s : F → W` be a smooth `I`-bundle with zero section.  This file names the
smooth local trivialisations in which the zero section is the level `1/2`, and shows: if two of them
give a point of a fibre the height `1`, then the change of the heights on this fibre has positive
derivative and fixes `0`, `1/2` and `1`.

## Main definitions

* `FurtherNotions.Column.IsLevelled I J s e`: the local trivialisation `e` is smooth and the section `s`
  is its level `1/2`.

## Main results

* `FurtherNotions.Column.IsLevelled.hasDerivWithinAt_coordChange`: the change of the heights.
* `FurtherNotions.Column.exists_isLevelled`: near every point of the base there is such a trivialisation
  in which a given end point of the fibres has the height `1`.
-/

open Set Bundle Manifold Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.Column

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : W → F} {s : F → W}

variable (I J s) in
/-- The local trivialisation `e` of `p` with fibre the unit interval is smooth, with smooth inverse,
and the section `s` is its level `1/2`. -/
structure IsLevelled (e : Trivialization unitInterval p) : Prop where
  /-- The trivialisation is smooth. -/
  contMDiffOn : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source
  /-- The inverse of the trivialisation is smooth. -/
  contMDiffOn_symm : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target
  /-- The section is the level `1/2`. -/
  level : ∀ y ∈ e.baseSet, p (s y) = y ∧ ((e (s y)).2 : ℝ) = 1 / 2

variable {e e' : Trivialization unitInterval p}

/-- The fibre over a point of the base set, parametrised by the height, is smooth. -/
theorem IsLevelled.contMDiffOn_fibre (he : IsLevelled I J s e) {y : F} (hy : y ∈ e.baseSet) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞
      (fun t => e.toOpenPartialHomeomorph.symm (y, projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
  he.contMDiffOn_symm.comp (contMDiffOn_const.prodMk contMDiffOn_projIcc)
    fun _ _ => e.mem_target.2 hy

/-- The change of the heights on a fibre is smooth. -/
theorem IsLevelled.contDiffOn_coordChange (he : IsLevelled I J s e) (he' : IsLevelled I J s e')
    {y : F} (hy : y ∈ e.baseSet) (hy' : y ∈ e'.baseSet) :
    ContDiffOn ℝ ∞ (fun t => (e.coordChange e' y (projIcc 0 1 zero_le_one t) : ℝ)) (Icc 0 1) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  refine (contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp_contMDiffOn
    (he'.contMDiffOn.comp (he.contMDiffOn_fibre hy) fun t _ => ?_)
  exact e'.mem_source.2 (by rw [e.proj_symm_apply' hy]; exact hy')

/-- **The change of the heights on a fibre** between two trivialisations which give a point of the
fibre the height `1`: it fixes `0` and `1` and has positive derivative. -/
theorem IsLevelled.hasDerivWithinAt_coordChange (he : IsLevelled I J s e)
    (he' : IsLevelled I J s e') {z : W} (hz : p z ∈ e.baseSet) (hz' : p z ∈ e'.baseSet)
    (h1 : (e z).2 = 1) (h1' : (e' z).2 = 1) :
    e.coordChange e' (p z) 0 = 0 ∧ e.coordChange e' (p z) 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧
      HasDerivWithinAt (fun t => (e.coordChange e' (p z) (projIcc 0 1 zero_le_one t) : ℝ)) d
        (Icc 0 1) t := by
  set g : ℝ → ℝ := fun t => (e.coordChange e' (p z) (projIcc 0 1 zero_le_one t) : ℝ) with hg
  set g' : ℝ → ℝ := fun t => (e'.coordChange e (p z) (projIcc 0 1 zero_le_one t) : ℝ) with hg'
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 1) := he.contDiffOn_coordChange he' hz hz'
  have hgs' : ContDiffOn ℝ ∞ g' (Icc 0 1) := he'.contDiffOn_coordChange he hz' hz
  have hm : ∀ t, g t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.coe_prop _
  have hm' : ∀ t, g' t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.coe_prop _
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, g' (g t) = t := fun t ht => by
    simp only [hg, hg', projIcc_val]
    rw [Trivialization.coordChange_coordChange _ _ _ hz hz', e.coordChange_same_apply hz,
      projIcc_of_mem zero_le_one ht]
  have hinv' : ∀ t ∈ Icc (0 : ℝ) 1, g (g' t) = t := fun t ht => by
    simp only [hg, hg', projIcc_val]
    rw [Trivialization.coordChange_coordChange _ _ _ hz' hz, e'.coordChange_same_apply hz',
      projIcc_of_mem zero_le_one ht]
  have hone : e.coordChange e' (p z) 1 = 1 := by
    have h2 := Trivialization.coordChange_apply_snd e e' hz
    rwa [h1, h1'] at h2
  have hg1 : g 1 = 1 := by
    simp only [hg, projIcc_right]
    exact congrArg Subtype.val hone
  have hmono : StrictMonoOn g (Icc 0 1) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hgs.continuousOn
      fun t ht t' ht' h => ?_).resolve_right fun h => ?_
    · rw [← hinv t ht, ← hinv t' ht', h]
    · have h2 := h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
      rw [hg1] at h2
      exact absurd (hm 0).2 (not_le.2 h2)
  have hg0 : g 0 = 0 := by
    refine le_antisymm ?_ (hm 0).1
    have h2 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) (hm' 0) (hm' 0).1
    rwa [hinv' 0 (left_mem_Icc.2 zero_le_one)] at h2
  refine ⟨Subtype.ext ?_, hone, fun t ht => ?_⟩
  · have h2 : g 0 = (e.coordChange e' (p z) 0 : ℝ) := by
      simp only [hg, projIcc_left]
      rfl
    rw [← h2, hg0]
    rfl
  · have hd := ((hgs t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hd' := ((hgs' (g t) (hm t)).differentiableWithinAt (by simp)).hasDerivWithinAt
    refine ⟨_, lt_of_le_of_ne hmono.monotoneOn.derivWithin_nonneg fun h0 => ?_, hd⟩
    have h2 := hd'.comp t hd fun t _ => hm t
    rw [← h0, mul_zero] at h2
    have h3 : HasDerivWithinAt (g' ∘ g) 1 (Icc 0 1) t :=
      (hasDerivWithinAt_id t _).congr (fun t ht => hinv t ht) (hinv t ht)
    exact zero_ne_one ((uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h2 h3)

/-- Turning the heights of a trivialisation around, which fixes the level `1/2`. -/
theorem IsLevelled.symm_height (he : IsLevelled I J s e) :
    IsLevelled I J s (e.transFiberHomeomorph unitInterval.symmHomeomorph) := by
  refine ⟨e.contMDiffOn_transFiberHomeomorph he.contMDiffOn _ unitInterval.contMDiff_symm,
    e.contMDiffOn_transFiberHomeomorph_symm he.contMDiffOn_symm _ unitInterval.contMDiff_symm,
    fun y hy => ⟨(he.level y hy).1, ?_⟩⟩
  rw [Trivialization.transFiberHomeomorph_apply]
  show 1 - ((e (s y)).2 : ℝ) = 1 / 2
  rw [(he.level y hy).2]
  norm_num

/-- **Trivialisations with a given upper end.**  Let the points `T v` be end points of the fibres
over the points `D v` of the interior of the base, and let them depend continuously on `v`.  Then
near every `v₀` there is a smooth trivialisation in which the points `T v` have the height `1`. -/
theorem exists_isLevelled (h : IsIBundleWithZeroSection I J p s) {A : Type*} [TopologicalSpace A]
    {D : A → F} (hD : Continuous D) (hDJ : ∀ v, D v ∉ J.boundary F) {T : A → W}
    (hT : Continuous T) (hTD : ∀ v, p (T v) = D v) (hTI : ∀ v, T v ∈ I.boundary W) (v₀ : A) :
    ∃ e : Trivialization unitInterval p, IsLevelled I J s e ∧
      ∀ᶠ v in 𝓝 v₀, D v ∈ e.baseSet ∧ (e (T v)).2 = 1 := by
  obtain ⟨e, hye, he, hes, hs⟩ := h (D v₀)
  have hnear : ∀ᶠ v in 𝓝 v₀, D v ∈ e.baseSet :=
    hD.continuousAt.eventually (e.open_baseSet.mem_nhds hye)
  have hend : ∀ v, D v ∈ e.baseSet → ((e (T v)).2 : ℝ) = 0 ∨ ((e (T v)).2 : ℝ) = 1 := fun v hv =>
    ((IsIBundleWithZeroSection.mem_boundary_iff_of_trivialization he hes
      (e.mem_source.2 (by rwa [hTD]))).1 (hTI v)).resolve_left (by rw [hTD]; exact hDJ v)
  have hcont : ContinuousAt (fun v => ((e (T v)).2 : ℝ)) v₀ :=
    continuous_subtype_val.continuousAt.comp (continuousAt_snd.comp
      (ContinuousAt.comp (g := e) (e.toOpenPartialHomeomorph.continuousAt
        (e.mem_source.2 (by rwa [hTD]))) hT.continuousAt))
  rcases hend v₀ hye with h0 | h0
  · -- turn the heights around
    refine ⟨e.transFiberHomeomorph unitInterval.symmHomeomorph,
      IsLevelled.symm_height ⟨he, hes, hs⟩, ?_⟩
    have h2 : ∀ᶠ v in 𝓝 v₀, ((e (T v)).2 : ℝ) < 1 :=
      hcont.eventually_lt continuousAt_const (by rw [h0]; exact zero_lt_one)
    filter_upwards [hnear, h2] with v hv hv2
    refine ⟨hv, ?_⟩
    rw [Trivialization.transFiberHomeomorph_apply]
    refine Subtype.ext ?_
    show 1 - ((e (T v)).2 : ℝ) = 1
    rw [(hend v hv).resolve_right hv2.ne, sub_zero]
  · refine ⟨e, ⟨he, hes, hs⟩, ?_⟩
    have h2 : ∀ᶠ v in 𝓝 v₀, 0 < ((e (T v)).2 : ℝ) :=
      continuousAt_const.eventually_lt hcont (by rw [h0]; exact zero_lt_one)
    filter_upwards [hnear, h2] with v hv hv2
    exact ⟨hv, Subtype.ext ((hend v hv).resolve_left hv2.ne')⟩

end FurtherNotions.Column
