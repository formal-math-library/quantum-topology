/-
Lifts of a bundle off a closed set that is a straight line near each of its points.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.Marking.FiniteClasses
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected

/-!
# Lifts off a locally straight line

Space less a line is the union of two slit spaces, each star-shaped and meeting in two open half
spaces.  So off a closed set that is a straight line near each of its points a bundle over a
compact space has only finitely many lifts up to comparisons.

## Main results

* `GaugeAnalysis.Marking.IsLocallyStraight`: sets that are a line, or another flat subspace of
  codimension two, near each of their points.
* `GaugeAnalysis.Marking.finitelyManyClasses_compl`: finitely many classes off such a set.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

/-- Space, with the line `{p | p.2 = 0}`. -/
abbrev LineModel : Type := ℝ × ℝ × ℝ

variable {F : Type*}

/-- The complement of the half plane on the side `σ` of the line, or of the half space on this side
of another subspace of codimension two. -/
def slit (σ : ℝ) : Set (F × ℝ × ℝ) := {p | p.2.1 ≠ 0 ∨ σ * p.2.2 < 0}

/-- The two slit spaces fill the complement of the line. -/
theorem slit_union : slit 1 ∪ slit (-1) = {p : F × ℝ × ℝ | p.2 ≠ 0} := by
  ext ⟨a, b, c⟩
  simp only [slit, mem_union, mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and_or]
  constructor
  · rintro ((h | h) | h | h) <;> first
      | exact Or.inl h
      | exact Or.inr fun hc => by simp [hc] at h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))

variable [NormedAddCommGroup F]

/-- A slit space is open. -/
theorem isOpen_slit (σ : ℝ) : IsOpen (slit (F := F) σ) :=
  (isOpen_compl_singleton.preimage (by fun_prop)).union
    (isOpen_Iio.preimage (f := fun p : F × ℝ × ℝ => σ * p.2.2) (by fun_prop))

/-- The point behind the slit. -/
def slitCentre (e σ : ℝ) : F × ℝ × ℝ := (0, 0, -(σ * e))

/-- The point behind the slit lies in the slit space. -/
theorem slitCentre_mem {e σ : ℝ} (he : 0 < e) (hσ : σ ≠ 0) : slitCentre (F := F) e σ ∈ slit σ :=
  Or.inr (by simp only [slitCentre]; nlinarith [mul_self_pos.2 hσ, sq_nonneg σ])

variable [NormedSpace ℝ F]

/-- A slit space is star-shaped about the point behind the slit, also within a convex set. -/
theorem starConvex_slit {B : Set (F × ℝ × ℝ)} (hB : Convex ℝ B) {e σ : ℝ} (he : 0 < e) (hσ : σ ≠ 0)
    (hc : slitCentre e σ ∈ B) : StarConvex ℝ (slitCentre e σ) (B ∩ slit σ) := by
  intro p hp a b ha hb hab
  refine ⟨hB hc hp.1 ha hb hab, ?_⟩
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    rw [hab, one_smul, zero_smul, add_zero]
    exact slitCentre_mem he hσ
  rcases eq_or_ne p.2.1 0 with h0 | h0
  · refine Or.inr ?_
    have hp2 : σ * p.2.2 < 0 := hp.2.resolve_left fun h => h h0
    simp only [slitCentre, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg ha (mul_nonneg he.le (mul_self_nonneg σ)), mul_neg_of_pos_of_neg hb' hp2]
  · exact Or.inl (by simp [slitCentre, h0, hb'.ne'])

/-- Near a point of the line the complement of the line in a ball is connected. -/
theorem isPreconnected_ball_diff {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball (0 : F × ℝ × ℝ) r ∩ {p | p.2 ≠ 0}) := by
  have hc : ∀ σ : ℝ, |σ| = 1 → slitCentre (r / 2) σ ∈ Metric.ball (0 : F × ℝ × ℝ) r := fun σ h => by
    rw [mem_ball_zero_iff]
    simp [slitCentre, Prod.norm_def, h, abs_of_pos hr]
    linarith
  have hs : ∀ σ : ℝ, |σ| = 1 → IsPreconnected (Metric.ball (0 : F × ℝ × ℝ) r ∩ slit σ) :=
    fun σ h => by
      have hσ : σ ≠ 0 := fun h0 => by simp [h0] at h
      exact ((starConvex_slit (convex_ball 0 r) (half_pos hr) hσ (hc σ h)).isPathConnected
        ⟨hc σ h, slitCentre_mem (half_pos hr) hσ⟩).isConnected.isPreconnected
  rw [← slit_union, inter_union_distrib_left]
  refine IsPreconnected.union ((0, r / 2, 0) : F × ℝ × ℝ) ⟨?_, Or.inl (by simp [hr.ne'])⟩
    ⟨?_, Or.inl (by simp [hr.ne'])⟩ (hs 1 (by simp)) (hs (-1) (by simp)) <;>
  · rw [mem_ball_zero_iff]
    simp [Prod.norm_def, abs_of_pos hr]
    linarith

variable {M : Type*} [TopologicalSpace M]

/-- Near each of its points the set `w` is a straight line, or another flat subspace `F` of
codimension two. -/
def IsLocallyStraight (w : Set M) (F : Type := ℝ) [NormedAddCommGroup F] : Prop :=
  ∀ m ∈ w, ∃ φ : OpenPartialHomeomorph M (F × ℝ × ℝ), m ∈ φ.source ∧ φ m = 0 ∧
    ∀ z ∈ φ.source, z ∈ w ↔ (φ z).2 = 0

/-- A locally straight curve is a submanifold of codimension two. -/
theorem IsLocallyStraight.isCodimTwoAt {V w : Set M} (h : IsLocallyStraight w) {m : M} (hm : m ∈ w)
    (hV : V ∈ 𝓝 m) : IsCodimTwoAt 3 V w m := by
  obtain ⟨φ, hφ, h0, hw⟩ := h m hm
  refine isCodimTwoAt_of_chart (by simp) (by simp) φ hφ (l := LinearMap.snd ℝ ℝ (ℝ × ℝ))
    Prod.snd_surjective ?_ hV
  filter_upwards [φ.open_source.mem_nhds hφ] with z hz
  simp [hw z hz, h0]

/-- The preimage in a chart of a star-shaped open set is simply connected and locally path
connected. -/
theorem simplyConnected_chart_preimage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : OpenPartialHomeomorph M F) {S : Set F} {c : F} (hS : StarConvex ℝ c S) (hne : S.Nonempty)
    (hSo : IsOpen S) (hSt : S ⊆ φ.target) :
    SimplyConnectedSpace (φ.symm '' S) ∧ LocallyPathConnectedSpace (φ.symm '' S) := by
  have := hS.contractibleSpace hne
  have := hSo.locallyPathConnectedSpace
  let e : S ≃ₜ φ.symm '' S := φ.symm.homeomorphOfImageSubsetSource hSt rfl
  have := e.symm.contractibleSpace
  exact ⟨inferInstance, e.symm.isOpenEmbedding.locallyPathConnectedSpace⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- A chart of the atlas is a homeomorphism near each point. -/
theorem exists_coordHomeomorph (A : BifoldAtlas n I M (∅ : Set M)) (m : M) :
    ∃ φ : OpenPartialHomeomorph M (Coord n), m ∈ φ.source := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨-, -, -, -, W, hW, hinj, -⟩ := exists_injOn_chartSection i hx
  obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hW ((A.isOpen_domain i).mem_nhds hx))
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hinj.mono fun _ h => (hOW h).1).toPartialEquiv)
    ((A.continuousOn_chart i).mono fun _ h => (hOW h).2)
    (isOpenMap_iff_nhds_le.2 fun z => le_trans le_rfl (by
      intro U hU
      obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (mem_map.1 hU)
      obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.1 hVo
      refine mem_of_superset ((A.isOpen_image i (O ∩ V') (hOo.inter hV'o)
        fun r hr => (hOW hr.1).2).mem_nhds ⟨z, ⟨z.2, hzV⟩, rfl⟩) ?_
      rintro _ ⟨r, ⟨hrO, hrV⟩, rfl⟩
      exact hV (show (⟨r, hrO⟩ : O) ∈ ((↑) : O → Coord n) ⁻¹' V' from hrV))) hOo
  exact ⟨e.symm, e.map_source hxO⟩

variable [CompactSpace M] [T2Space M] {P : BifoldBundle A} {w : Set M}

/-- **Finitely many lifts.**  Off a closed set that is locally a straight line a bundle over a
compact Hausdorff manifold has finitely many lifts up to comparisons. -/
theorem finitelyManyClasses_compl (hw : IsClosed w) (hs : IsLocallyStraight w) {R : Set M}
    (hR : R = wᶜ) : FinitelyManyClasses P R R := by
  subst hR
  refine finitelyManyClasses_of_local (fun m => ?_) fun m N hN => ?_
  · by_cases hm : m ∈ w
    · obtain ⟨φ, hmφ, hφ0, hφw⟩ := hs m hm
      obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
        (φ.open_target.mem_nhds (hφ0 ▸ φ.map_source hmφ))
      refine ⟨φ.source ∩ φ ⁻¹' Metric.ball 0 r,
        φ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hmφ, by simp [hφ0, hr]⟩, ?_⟩
      set T := wᶜ ∩ (φ.source ∩ φ ⁻¹' Metric.ball 0 r) with hT
      let σ : Bool → ℝ := fun b => if b then 1 else -1
      let O : Bool → Set M := fun b => φ.symm '' (Metric.ball 0 r ∩ slit (σ b))
      have hO : ∀ b, O b = φ.source ∩ φ ⁻¹' (Metric.ball 0 r ∩ slit (σ b)) := fun b =>
        φ.symm_image_eq_source_inter_preimage fun p hp => hrt hp.1
      have hline : ∀ b, ∀ p ∈ slit (F := ℝ) (σ b), p.2 ≠ 0 := fun b p hp h0 => by
        rcases hp with h | h <;> simp [h0] at h
      have hOT : ∀ b, O b ⊆ T := fun b z hz => by
        rw [hO] at hz
        exact ⟨fun h => hline b _ hz.2.2 ((hφw z hz.1).1 h), hz.1, hz.2.1⟩
      have hOo : ∀ b, IsOpen (O b) := fun b => by
        rw [hO]; exact φ.isOpen_inter_preimage (Metric.isOpen_ball.inter (isOpen_slit _))
      have hcmp : ∀ b, FinitelyManyClasses P wᶜ (T ∩ O b) := fun b => by
        refine FinitelyManyClasses.mono (T := O b) ?_ inter_subset_right
        have hσ : |σ b| = 1 := by cases b <;> simp [σ]
        have hσ' : σ b ≠ 0 := fun h => by simp [h] at hσ
        have hc : slitCentre (r / 2) (σ b) ∈ Metric.ball (0 : LineModel) r := by
          rw [mem_ball_zero_iff]
          simp [slitCentre, Prod.norm_def, hσ, abs_of_pos hr]
          linarith
        obtain ⟨h1, h2⟩ := simplyConnected_chart_preimage φ
          (starConvex_slit (convex_ball 0 r) (half_pos hr) hσ' hc)
          ⟨_, hc, slitCentre_mem (half_pos hr) hσ'⟩ (Metric.isOpen_ball.inter (isOpen_slit _))
          fun p hp => hrt hp.1
        exact finitelyManyClasses_of_subsingleton fun L L' =>
          exists_isComparison_of_simplyConnected L L' (hOo b) (fun z hz => (hOT b hz).1)
            fun z hz => (hOT b hz).1
      let C : Bool → Set M := fun b => φ.symm '' (Metric.ball 0 r ∩ {p | 0 < σ b * p.2.1})
      refine finitelyManyClasses_glue (fun z hz => hz.1) hcmp (V := O) id hOo
        (fun b z hz => hz.2) (fun z hz => ?_) (C := C) (fun b => ?_) fun b b' hne z hz => ?_
      · obtain ⟨hzw, hzs, hzr⟩ := hz
        have hmem : φ z ∈ slit 1 ∪ slit (-1) := slit_union.symm ▸ fun h => hzw ((hφw z hzs).2 h)
        rcases hmem with h | h
        · exact mem_iUnion.2 ⟨true, by rw [hO]; exact ⟨hzs, hzr, by simpa [σ] using h⟩⟩
        · exact mem_iUnion.2 ⟨false, by rw [hO]; exact ⟨hzs, hzr, by simpa [σ] using h⟩⟩
      · refine (((convex_ball 0 r).inter ?_).isPreconnected).image _
          (φ.continuousOn_symm.mono fun p hp => hrt hp.1)
        exact convex_halfSpace_gt ⟨fun _ _ => by simp [mul_add], fun _ _ => by simp; ring⟩ 0
      · have hzz : ∀ b, z ∈ O b := fun c => by
          cases b <;> cases b' <;> cases c <;>
            first | exact hz.1.2 | exact hz.2 | exact absurd rfl hne
        have h1 := hzz true
        have h2 := hzz false
        rw [hO] at h1 h2
        have hne1 : (φ z).2.1 ≠ 0 := fun h0 => by
          have a1 := h1.2.2.resolve_left fun h => h h0
          have a2 := h2.2.2.resolve_left fun h => h h0
          simp [σ] at a1 a2
          linarith
        obtain ⟨c, hc⟩ : ∃ c : Bool, 0 < σ c * (φ z).2.1 := by
          rcases lt_or_gt_of_ne hne1 with h | h
          · exact ⟨false, by simpa [σ] using h⟩
          · exact ⟨true, by simpa [σ] using h⟩
        refine ⟨c, ⟨φ z, ⟨h1.2.1, hc⟩, φ.left_inv h1.1⟩, ?_⟩
        rintro y ⟨p, ⟨hp, hp'⟩, rfl⟩
        have hp0 : p.2.1 ≠ 0 := fun h => by simp [h] at hp'
        have hall : ∀ d, φ.symm p ∈ O d := fun d => ⟨p, ⟨hp, Or.inl hp0⟩, rfl⟩
        exact ⟨⟨hOT c (hall c), hall b⟩, hall b'⟩
    · obtain ⟨φ, hmφ⟩ := exists_coordHomeomorph A m
      obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ((φ.open_target.inter
        (φ.symm.isOpen_inter_preimage hw.isOpen_compl)).mem_nhds
          (show φ m ∈ φ.target ∩ (φ.target ∩ φ.symm ⁻¹' wᶜ) from
            ⟨φ.map_source hmφ, φ.map_source hmφ, by simpa [φ.left_inv hmφ] using hm⟩))
      have hb : IsOpen (φ.symm '' Metric.ball (φ m) r) :=
        φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1
      refine ⟨_, hb, ⟨φ m, Metric.mem_ball_self hr, φ.left_inv hmφ⟩,
        FinitelyManyClasses.mono (T := φ.symm '' Metric.ball (φ m) r) ?_ inter_subset_right⟩
      obtain ⟨h1, h2⟩ := simplyConnected_chart_preimage φ
        ((convex_ball (φ m) r).starConvex (Metric.mem_ball_self hr))
        ⟨_, Metric.mem_ball_self hr⟩ Metric.isOpen_ball fun p hp => (hrt hp).1
      have hsub : φ.symm '' Metric.ball (φ m) r ⊆ wᶜ := image_subset_iff.2 fun p hp => (hrt hp).2.2
      exact finitelyManyClasses_of_subsingleton fun L L' =>
        exists_isComparison_of_simplyConnected L L' hb hsub hsub
  · by_cases hm : m ∈ w
    · obtain ⟨φ, hmφ, hφ0, hφw⟩ := hs m hm
      obtain ⟨N', hN'N, hN'o, hmN'⟩ := mem_nhds_iff.1 hN
      obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ((φ.symm.isOpen_inter_preimage hN'o).mem_nhds
        (show (0 : LineModel) ∈ φ.target ∩ φ.symm ⁻¹' N' from hφ0 ▸
          ⟨φ.map_source hmφ, by simpa [φ.left_inv hmφ] using hmN'⟩))
      refine ⟨φ.symm '' Metric.ball 0 r, image_subset_iff.2 fun p hp => hN'N (hrt hp).2,
        φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1,
        ⟨0, Metric.mem_ball_self hr, by rw [← hφ0, φ.left_inv hmφ]⟩, ?_⟩
      have e : wᶜ ∩ φ.symm '' Metric.ball 0 r =
          φ.symm '' (Metric.ball 0 r ∩ {p | p.2 ≠ 0}) := by
        ext z
        constructor
        · rintro ⟨hzw, p, hp, rfl⟩
          exact ⟨p, ⟨hp, fun h => hzw ((hφw _ (φ.map_target (hrt hp).1)).2
            (by rw [φ.right_inv (hrt hp).1]; exact h))⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
          exact ⟨fun h => hp' (φ.right_inv (hrt hp).1 ▸ (hφw _ (φ.map_target (hrt hp).1)).1 h),
            p, hp, rfl⟩
      rw [e]
      exact (isPreconnected_ball_diff hr).image _
        (φ.continuousOn_symm.mono fun p hp => (hrt hp.1).1)
    · obtain ⟨φ, hmφ⟩ := exists_coordHomeomorph A m
      obtain ⟨N', hN'N, hN'o, hmN'⟩ := mem_nhds_iff.1
        (inter_mem hN (hw.isOpen_compl.mem_nhds hm))
      obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ((φ.symm.isOpen_inter_preimage hN'o).mem_nhds
        (show φ m ∈ φ.target ∩ φ.symm ⁻¹' N' from
          ⟨φ.map_source hmφ, by simpa [φ.left_inv hmφ] using hmN'⟩))
      refine ⟨φ.symm '' Metric.ball (φ m) r, image_subset_iff.2 fun p hp => (hN'N (hrt hp).2).1,
        φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1,
        ⟨φ m, Metric.mem_ball_self hr, φ.left_inv hmφ⟩, ?_⟩
      have hsub : φ.symm '' Metric.ball (φ m) r ⊆ wᶜ :=
        image_subset_iff.2 fun p hp => (hN'N (hrt hp).2).2
      rw [inter_eq_right.2 hsub]
      exact (convex_ball _ r).isPreconnected.image _
        (φ.continuousOn_symm.mono fun p hp => (hrt hp).1)

end GaugeAnalysis.Marking
