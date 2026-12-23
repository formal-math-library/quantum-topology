/-
The singular points of an orbifold whose local groups have order at most two off finitely many
points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Near

/-!
# The singular points of an orbifold with involutions

Off finitely many points the moves near a singular point are rotations of order two.  So the
singular points have codimension two.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.isSlight_compl_regular`
-/

open scoped Manifold ContDiff Topology
open Set Module Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

variable (I) in
/-- The fibres of the projection are countable. -/
theorem OrbifoldSpace.countable_preimage_proj {P : Set X} (hP : P.Countable) :
    (proj ⁻¹' P : Set (Cover I X)).Countable := by
  have := hP.to_subtype
  refine (countable_range fun p : P × Move I X => move p.2 (lift p.1.1)).mono fun u hu => ?_
  exact ⟨(⟨proj u, hu⟩, base u), move_base u⟩

variable [I.Boundaryless]

/-- Near a point whose local group has order at most two, the singular points lie in the image of a
subspace of codimension two. -/
theorem MetricFrame.exists_image_of_isDoubleAt (T : MetricFrame I X n) (hs : IsSharp I X)
    {y : Cover I X} (hy : y ∉ regular) (hd : IsDoubleAt I y) :
    ∃ W ∈ 𝓝 y, ∃ (O : Set E) (K : Submodule ℝ E) (g : E → Cover I X), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, E) I 1 g O ∧ W ∩ regularᶜ ⊆ g '' (O ∩ K) ∧
        finrank ℝ K + 2 ≤ finrank ℝ E := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨W, s, e, m, hyW, -, hW, hs', he, hmm, hmy⟩ := hd.exists_involution univ_mem
  have hms : m ∈ s := (hs' m).2 (.inr rfl)
  have hmy : move m y = y := hmy.elim (fun h => h ▸ he y hyW) id
  have hWy := hW.isOpen.mem_nhds hyW
  have hmc {u} (hu : u ∈ W) : ContMDiffAt I I ∞ (move m) u :=
    (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds (hW.subset_source hms hu))
  have hmm' := mem_of_superset hWy hmm
  obtain ⟨L, a, hLa, hdet⟩ := T.exists_rotation (hW.subset_source hms hyW) hmy
  obtain ⟨φ, ρ, hφO, hyφ, -, htarget, -, h2, h3⟩ := exists_linearChart
    (mem_of_superset hWy fun u => hmc) hmm' hmy L a hLa hWy
  have haa (v) : a (a v) = v := by
    obtain ⟨v, rfl⟩ := L.surjective v
    exact (congrArg a (hLa v)).trans ((hLa _).trans (congrArg L
      (mfderiv_mfderiv_of_involution (hmc hyW) hmm' hmy v)))
  have hsing {u} (hu : u ∈ φ.source) (hur : u ∉ regular) : m ≠ e ∧ a (φ u) = φ u := by
    obtain ⟨h4, h5⟩ := (hW.proj_mem_singularSet_iff hs' he (hφO hu)).1
      (proj_mem_singularSet.2 fun V hV hi => hur (hs u ⟨V, hV, hi⟩))
    exact ⟨h4, (h3 u hu).2.symm.trans (congrArg φ h5)⟩
  let K := LinearMap.eqLocus a.toLinearMap LinearMap.id
  have hK : finrank ℝ K + 2 ≤ finrank ℝ E := by
    rw [L.toLinearEquiv.finrank_eq]
    refine finrank_eqLocus_add_two_le haa hdet ?_
    by_contra! ha
    obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (φ.open_source.mem_nhds hyφ)
    have hmu : move m u = u := φ.injOn (h3 u hu).1 hu (((h3 u hu).2).trans (ha _))
    exact (hsing hyφ hy).1 (hW.injOn (hφO hu) hur hms ((hs' e).2 (.inl rfl))
      (hmu.trans (he u (hφO hu)).symm))
  refine ⟨φ.source, φ.open_source.mem_nhds hyφ, L ⁻¹' φ.target, K.comap L.toLinearMap,
    fun v => φ.symm (L v), φ.open_target.preimage L.continuous,
    (h2.of_le (by simp)).comp L.contDiff.contMDiff.contMDiffOn fun v hv => hv, ?_, ?_⟩
  · rintro u ⟨hu, hur⟩
    refine ⟨L.symm (φ u), ⟨?_, ?_⟩, by simp [φ.left_inv hu]⟩
    · rw [mem_preimage, L.apply_symm_apply]
      exact φ.map_source hu
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      exact (congrArg (· ∈ K) (L.apply_symm_apply _)).mpr (hsing hu hur).2
  · rwa [(L.toLinearEquiv.submoduleMap _).finrank_eq, Submodule.map_comap_eq_of_surjective
      L.surjective]

/-- **The singular points** have codimension two if off finitely many points the local groups have
order at most two. -/
theorem MetricFrame.isSlight_compl_regular [IsNearlyDouble I X] (T : MetricFrame I X n)
    (hE : 2 ≤ finrank ℝ E) : IsSlight I (regular : Set (Cover I X))ᶜ := by
  have : IsManifold I 1 (Cover I X) := .of_le (n := ∞) (by simp)
  obtain ⟨P, hP, h⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
  refine ⟨isOpen_regular.isClosed_compl, fun x => ?_⟩
  have h1 := dimH_image_add_two_le (S := regularᶜ \ proj ⁻¹' P) hE (fun y hy => by
    obtain ⟨W, hW, O, K, g, hO, hg, hWK, hK⟩ :=
      T.exists_image_of_isDoubleAt IsNearlyDouble.isSharp hy.1 (h y hy.2)
    have h1 : dimH (K : Set E) = finrank ℝ K := by
      rw [← Real.dimH_univ_eq_finrank K, ← K.subtypeₗᵢ.isometry.dimH_image, image_univ]
      simp
    refine ⟨W, hW, O, O ∩ K, g, hO, inter_subset_left, hg,
      (inter_subset_inter_right _ sdiff_subset).trans hWK,
      (add_le_add_left ((dimH_mono inter_subset_right).trans_eq h1) 2).trans ?_⟩
    exact_mod_cast hK) x
  have h2 := ((countable_preimage_proj I hP.countable).image (extChartAt I x)).dimH_zero
  refine le_trans (add_le_add_left ((dimH_mono (t := _ ∪ _) ?_).trans_eq
    ((dimH_union _ _).trans (sup_eq_left.2 (h2.trans_le zero_le)))) 2) h1
  rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
  by_cases hzP : proj z ∈ P
  exacts [.inr ⟨z, hzP, rfl⟩, .inl ⟨z, ⟨hz, hzr, hzP⟩, rfl⟩]

end FurtherProofs.Orbifold
