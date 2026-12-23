import Canon.Lemmas.Links3.Manifold.ProjectiveBundle
import Canon.Published3.Manifold.TautologicalBundle
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# The tautological line bundle is smooth

* `Published3.isContMDiff_tautologicalBundle`: the tautological line bundle of a vector bundle of
  class `C^n` is of class `C^n`.
-/

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace Published3

open ProjectiveBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r : ℕ} {B : Type*} [TopologicalSpace B]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (Fin (r + 1) → 𝕜) E] [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E]
  {HB : Type*} [TopologicalSpace HB] [ChartedSpace HB B]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {I : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}

/-- The tautological line bundle of a vector bundle of class `C^n` is of class `C^n`. -/
theorem isContMDiff_tautologicalBundle [ContMDiffVectorBundle n (Fin (r + 1) → 𝕜) E I] :
    (tautologicalBundle 𝕜 r E).IsContMDiff (I.prod 𝓘(𝕜, Fin r → 𝕜)) n := ⟨by
  rintro _ ⟨e, _, j, rfl⟩ _ ⟨e', _, j', rfl⟩
  have h : ContMDiffOn (I.prod 𝓘(𝕜, Fin r → 𝕜)) 𝓘(𝕜, 𝕜) n
      (fun p => changeVector e e' j (chart e j p) j') ((chart e j).source ∩ (chart e' j').source) :=
    (contMDiffOn_pi_space.1 (contMDiffOn_changeVector e e' j I n) j').comp
      ((contMDiffOn_chart e j).mono inter_subset_left) fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, trivial⟩
  exact ⟨_, h.smul contMDiffOn_const, fun p hp t => smul_id_eq_lineTriv hp t⟩⟩

/-- The coordinates of a vector of the tautological bundle. -/
theorem apply_eq_lineCoord_smul (e : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E))
    [MemTrivializationAtlas e] {j : Fin (r + 1)} {p : ProjectiveBundle 𝕜 r E}
    (hp : p ∈ (chart e j).source) (v : tautologicalLine p) :
    (e ⟨p.proj, v⟩).2 = lineCoord e j p v • affineVector j (chart e j p).2 := by
  have h (w : E p.proj) : (e ⟨p.proj, w⟩).2 = fibreEquiv e p.proj w := by
    rw [fibreEquiv, dif_pos hp.1, Trivialization.linearEquivAt_apply]
  have h1 : fibreEquiv e p.proj (frame e j p) = affineVector j (chart e j p).2 :=
    (map_smul _ _ _).trans (affineVector_affineCoord hp.2).symm
  conv_lhs => rw [← lineCoord_smul_frame hp.2 v]
  rw [h, ← h1, ← map_smul]
  rfl

/-- The tautological bundle lies continuously in the vector bundle. -/
theorem continuous_inclusion :
    letI := (tautologicalBundle 𝕜 r E).totalSpaceTopology
    Continuous fun v : TotalSpace 𝕜 (fun p : ProjectiveBundle 𝕜 r E => tautologicalLine p) =>
      TotalSpace.mk' (Fin (r + 1) → 𝕜) v.proj.proj (v.2 : E v.proj.proj) := by
  let _ := (tautologicalBundle 𝕜 r E).totalSpaceTopology
  refine continuous_iff_continuousAt.2 fun v => ?_
  set e := trivializationAt (Fin (r + 1) → 𝕜) E v.proj.proj
  obtain ⟨j, hj⟩ := exists_vector_ne_zero e v.proj
  have hv : v.proj ∈ (chart e j).source := ⟨mem_baseSet_trivializationAt _ _ _, hj⟩
  set τ := (tautologicalBundle 𝕜 r E).trivializationOfMemPretrivializationAtlas
    (e := lineTriv e j) ⟨e, inferInstance, j, rfl⟩
  have hτ : ContinuousAt τ v := τ.continuousOn.continuousAt (τ.open_source.mem_nhds hv)
  have hp : ContinuousAt (fun w : TotalSpace 𝕜 fun p : ProjectiveBundle 𝕜 r E =>
    tautologicalLine p => w.proj) v := continuous_fst.continuousAt.comp hτ
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨?_, ?_⟩
  · exact (continuous_proj (𝕜 := 𝕜) (r := r) (E := E)).continuousAt.comp hp
  · have h1 : ContinuousAt (fun w => (τ w).2 • affineVector j (chart e j w.proj).2) v :=
      (continuous_snd.continuousAt.comp hτ).smul
        ((contDiff_affineVector 0 j).continuous.continuousAt.comp
          (continuous_snd.continuousAt.comp (((continuousOn_chart e j).continuousAt
            ((isOpen_chart_source e j).mem_nhds hv)).comp hp)))
    refine h1.congr ?_
    filter_upwards [τ.open_source.mem_nhds hv] with w hw
    exact (apply_eq_lineCoord_smul e hw w.2).symm

end Published3
