/-
Finitely many points which meet all parts of the singular set of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Near
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The parts of the singular set

A closed orbifold with local groups of order at most two consists of finitely many parts: those of
its singular set and those of the complement.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_finite_parts_near`: the parts near a point.
* `FurtherProofs.Orbifold.MetricFrame.exists_finite_parts`: finitely many points in all parts.
-/

open scoped Manifold ContDiff Topology
open Set Module Metric Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A ball without a space of codimension at least two is connected. -/
private theorem isPreconnected_ball_sdiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Submodule ℝ V} (hK : finrank ℝ K + 2 ≤ finrank ℝ V) (ρ : ℝ) :
    IsPreconnected (ball (0 : V) ρ \ K) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, empty_sdiff]
    exact isPreconnected_empty
  have h1 : 1 < Module.rank ℝ (V ⧸ K) := by
    have h1 := K.finrank_quotient_add_finrank
    rw [← finrank_eq_rank]
    exact_mod_cast (by omega : 1 < finrank ℝ (V ⧸ K))
  have h2 (x : V) : 0 < 1 + ‖x‖ := by positivity
  have h3 : Continuous fun x : V => (ρ / (1 + ‖x‖)) • x :=
    (continuous_const.div (by fun_prop) fun x => (h2 x).ne').smul continuous_id
  have h4 : ball (0 : V) ρ \ K = (fun x : V => (ρ / (1 + ‖x‖)) • x) '' (K : Set V)ᶜ := by
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have h5 : 0 < ρ - ‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw.1)
      refine ⟨(ρ - ‖w‖)⁻¹ • w, fun h => hw.2 ((K.smul_mem_iff (inv_ne_zero h5.ne')).1 h), ?_⟩
      have h6 : 1 + ‖(ρ - ‖w‖)⁻¹ • w‖ = ρ / (ρ - ‖w‖) := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h5.le]
        field_simp
        ring
      simp only [h6, smul_smul]
      rw [div_div_cancel₀ hρ.ne', mul_inv_cancel₀ h5.ne', one_smul]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => hx ((K.smul_mem_iff (div_pos hρ (h2 x)).ne').1 h)⟩
      rw [norm_smul, Real.norm_of_nonneg (div_pos hρ (h2 x)).le, div_mul_eq_mul_div,
        div_lt_iff₀ (h2 x)]
      exact mul_lt_mul_of_pos_left (lt_one_add _) hρ
  rw [h4]
  exact (isConnected_compl_of_one_lt_codim h1).isPreconnected.image _ h3.continuousOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Finitely many points near a point** whose local group has order at most two meet all parts of
the singular set and of its complement there. -/
theorem MetricFrame.exists_finite_parts_near {n : ℕ} (T : MetricFrame I X n) {y : Cover I X}
    (h : IsDoubleAt I y) {O : Set X} (hO : O ∈ 𝓝 (proj y)) :
    ∃ N : Set X, IsOpen N ∧ proj y ∈ N ∧ N ⊆ O ∧ ∃ P ⊆ N, P.Finite ∧ ∀ x ∈ N, ∃ C ⊆ N,
      IsPreconnected C ∧ x ∈ C ∧ (C ∩ P).Nonempty ∧
        ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X := by
  obtain ⟨W, s, e, m, hy, hWO, hW, hs, he, hmm, hmy⟩ :=
    h.exists_involution (continuous_proj.continuousAt.preimage_mem_nhds hO)
  have hms : m ∈ s := (hs m).2 (.inr rfl)
  have hmy : move m y = y := hmy.elim (fun h => h ▸ he y hy) id
  have hWy := hW.isOpen.mem_nhds hy
  have hmc {u} (hu : u ∈ W) : ContMDiffAt I I ∞ (move m) u :=
    (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds (hW.subset_source hms hu))
  have hmm' := mem_of_superset hWy hmm
  obtain ⟨L, a, hLa, hdet⟩ := T.exists_rotation (hW.subset_source hms hy) hmy
  obtain ⟨φ, ρ, hφO, hyφ, -, htarget, -, -, h3⟩ := exists_linearChart
    (mem_of_superset hWy fun u => hmc) hmm' hmy L a hLa hWy
  have haa (v) : a (a v) = v := by
    obtain ⟨v, rfl⟩ := L.surjective v
    exact (congrArg a (hLa v)).trans ((hLa _).trans (congrArg L
      (mfderiv_mfderiv_of_involution (hmc hy) hmm' hmy v)))
  -- the singular points are those below fixed vectors
  let K := LinearMap.eqLocus a.toLinearMap LinearMap.id
  let D (c : Prop) : Set (EuclideanSpace ℝ (Fin n)) := {v ∈ ball 0 ρ | v ∈ K ↔ c}
  have hD (c : Prop) : IsPreconnected (D c) := by
    by_cases hc : c
    · have h4 : D c = ball 0 ρ ∩ K := by
        ext v
        simp [D, hc]
      exact h4 ▸ ((convex_ball 0 ρ).inter K.convex).isPreconnected
    · have h4 : D c = ball 0 ρ \ K := by
        ext v
        simp [D, hc]
      rw [h4]
      by_cases ha : ∃ v, a v ≠ v
      · exact isPreconnected_ball_sdiff (finrank_eqLocus_add_two_le haa hdet ha) ρ
      · push Not at ha
        have h5 : ball 0 ρ \ (K : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
          sdiff_eq_empty.2 fun v _ => ha v
        exact h5 ▸ isPreconnected_empty
  have hρ : φ y ∈ ball 0 ρ := htarget ▸ φ.map_source hyφ
  have hv (c : Prop) : ∃ v ∈ ball 0 ρ, (D c).Nonempty → v ∈ D c := by
    by_cases h4 : (D c).Nonempty
    exacts [h4.imp fun v hv => ⟨hv.1, fun _ => hv⟩, ⟨_, hρ, fun h => (h4 h).elim⟩]
  choose v hvρ hv using hv
  let q (v : EuclideanSpace ℝ (Fin n)) : X := proj (φ.symm v)
  have hqs {v} (hv : v ∈ ball 0 ρ) : φ.symm v ∈ φ.source := φ.map_target (htarget ▸ hv)
  have hq {v} (hv : v ∈ ball 0 ρ) : q v ∈ singularSet I X ↔ m ≠ e ∧ v ∈ K := by
    refine (hW.proj_mem_singularSet_iff hs he (hφO (hqs hv))).trans
      (and_congr_right fun _ => ?_)
    rw [← φ.injOn.eq_iff (h3 _ (hqs hv)).1 (hqs hv), (h3 _ (hqs hv)).2,
      φ.right_inv (htarget ▸ hv)]
    rfl
  refine ⟨proj '' φ.source, isOpenMap_proj _ φ.open_source, mem_image_of_mem _ hyφ,
    image_subset_iff.2 fun u hu => hWO (hφO hu), range fun c : Prop => q (v c),
    range_subset_iff.2 fun c => mem_image_of_mem _ (hqs (hvρ c)), finite_range _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h4 : φ u ∈ D (φ u ∈ K) := ⟨htarget ▸ φ.map_source hu, Iff.rfl⟩
  have h5 : q (φ u) = proj u := congrArg proj (φ.left_inv hu)
  refine ⟨q '' D (φ u ∈ K), image_subset_iff.2 fun v hv => mem_image_of_mem _ (hqs hv.1),
    (hD _).image q (continuous_proj.comp_continuousOn (φ.continuousOn_symm.mono fun v hv =>
      htarget ▸ hv.1)), ⟨_, h4, h5⟩, ⟨_, mem_image_of_mem q (hv _ ⟨_, h4⟩), mem_range_self _⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← h5, hq hw.1, hq h4.1, hw.2]

/-- **Finitely many points** of a closed orbifold meet all parts of the singular set and of its
complement. -/
theorem MetricFrame.exists_finite_parts [CompactSpace X] {n : ℕ} (T : MetricFrame I X n)
    (h : IsLocallyDouble I X) : ∃ P : Set X, P.Finite ∧ ∀ x, ∃ C : Set X, IsPreconnected C ∧
      x ∈ C ∧ (C ∩ P).Nonempty ∧ ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X := by
  choose N hN hxN _ P _ hP hNP using fun x : X =>
    T.exists_finite_parts_near (h.isDoubleAt (lift x)) (O := univ) Filter.univ_mem
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover N fun x _ =>
    (hN x).mem_nhds (by simpa only [proj_lift] using hxN x)
  refine ⟨⋃ x ∈ t, P x, t.finite_toSet.biUnion fun x _ => hP x, fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  obtain ⟨C, -, hC, hxC, hCP, h⟩ := hNP y x hx
  exact ⟨C, hC, hxC, hCP.mono (inter_subset_inter_right _ (subset_biUnion_of_mem hy)), h⟩

end FurtherProofs.Orbifold
