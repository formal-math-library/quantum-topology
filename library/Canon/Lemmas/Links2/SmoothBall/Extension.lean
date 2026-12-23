/-
Smooth maps of the closed unit ball to a manifold extend to a neighbourhood.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Extension of smooth maps to a manifold

Let `M` be a manifold without boundary.  A map from a compact subset of a vector space to `M` that
has a smooth continuation near each point has one near the whole set: two continuations are joined
in a chart, where they agree on the set.  By Seeley's theorem this applies to the smooth maps of the
closed unit ball.

## Main results

* `Published2.SmoothBall.exists_contMDiffOn_extension`: the continuation near a compact set.
* `Published2.SmoothBall.exists_contMDiffOn_extension_of_extChartAt`: the same, from continuations
  of the expressions of the map in charts.
* `Published2.SmoothBall.exists_contMDiffOn_extension_closedBall`: smooth maps of the closed unit
  ball extend to a neighbourhood.
-/

open Function Manifold Metric Module Set Topology
open scoped ContDiff

namespace Published2.SmoothBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

section Compact

variable [FiniteDimensional ℝ V] {f : V → M} {s : Set V}

/-- A continuation near a part `C` of a set can be joined with one near a point `x` of the set: the
result is a continuation near the points of `C` and near the points of the set close to `x`. -/
theorem exists_extension_union {x : V} (hx : x ∈ s) {g : V → M} {O : Set V} (hO : IsOpen O)
    (hxO : x ∈ O) (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g O) (hgf : EqOn g f (O ∩ s)) :
    ∃ t ∈ 𝓝 x, ∀ C ⊆ s, (∃ (F : V → M) (U : Set V), IsOpen U ∧ C ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, V) I ∞ F U ∧ EqOn F f (U ∩ s)) →
      ∃ (F : V → M) (U : Set V), IsOpen U ∧ C ∪ t ∩ s ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, V) I ∞ F U ∧ EqOn F f (U ∩ s) := by
  classical
  set κ := extChartAt I (f x) with hκ
  have hgx : g x = f x := hgf ⟨hxO, hx⟩
  -- a convex piece of the chart
  obtain ⟨r, hr, hrκ⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1
    (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := f x))))
  set N : Set M := κ.source ∩ κ ⁻¹' ball (κ (f x)) r
  have hN : IsOpen N := (continuousOn_extChartAt (f x)).isOpen_inter_preimage
    (isOpen_extChartAt_source (f x)) isOpen_ball
  have hgN : O ∩ g ⁻¹' N ∈ 𝓝 x :=
    (hg.continuousOn.isOpen_inter_preimage hO hN).mem_nhds
      ⟨hxO, by rw [mem_preimage, hgx]; exact ⟨mem_extChartAt_source _, mem_ball_self hr⟩⟩
  obtain ⟨ε, hε, hεg⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hgN
  let χ : ContDiffBump x := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hsub : ball x (ε / 2) ⊆ closedBall x ε :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hε.le))
  refine ⟨ball x (ε / 2), ball_mem_nhds x (by positivity), fun C hC => ?_⟩
  rintro ⟨F, U, hU, hCU, hF, hFf⟩
  set B : V → M := fun y => κ.symm ((1 - χ y) • κ (F y) + χ y • κ (g y)) with hB
  have hFN : IsOpen (U ∩ F ⁻¹' N) := hF.continuousOn.isOpen_inter_preimage hU hN
  refine ⟨fun y => if y ∈ closedBall x ε then B y else F y,
    U ∩ (closedBall x ε)ᶜ ∪ U ∩ F ⁻¹' N ∪ ball x (ε / 2),
    ((hU.inter isClosed_closedBall.isOpen_compl).union hFN).union isOpen_ball, ?_, ?_, ?_⟩
  · rintro y (hy | hy)
    · by_cases hyb : y ∈ closedBall x ε
      · refine Or.inl (Or.inr ⟨hCU hy, ?_⟩)
        rw [mem_preimage, hFf ⟨hCU hy, hC hy⟩, ← hgf ⟨(hεg hyb).1, hC hy⟩]
        exact (hεg hyb).2
      · exact Or.inl (Or.inl ⟨hCU hy, hyb⟩)
    · exact Or.inr hy.1
  · have hFout : ∀ y ∈ U, y ∉ closedBall x ε → ContMDiffAt 𝓘(ℝ, V) I ∞
        (fun y => if y ∈ closedBall x ε then B y else F y) y := fun y hy hyb =>
      (hF.contMDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq <|
        Filter.mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hyb) fun z hz => if_neg hz
    rintro y ((hy | hy) | hy)
    · exact (hFout y hy.1 hy.2).contMDiffWithinAt
    · by_cases hyb : y ∈ closedBall x ε
      · refine ContMDiffAt.contMDiffWithinAt ?_
        have hBy : ContMDiffAt 𝓘(ℝ, V) I ∞ B y := by
          have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (κ ∘ F) y :=
            (contMDiffAt_extChartAt' (by simpa [κ, extChartAt_source] using hy.2.1)).comp y
              (hF.contMDiffAt (hU.mem_nhds hy.1))
          have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (κ ∘ g) y :=
            (contMDiffAt_extChartAt' (by simpa [κ, extChartAt_source] using (hεg hyb).2.1)).comp y
              (hg.contMDiffAt (hO.mem_nhds (hεg hyb).1))
          have h3 : ContDiffAt ℝ ∞ (fun z => (1 - χ z) • κ (F z) + χ z • κ (g z)) y :=
            ((contDiffAt_const.sub χ.contDiffAt).smul h1.contDiffAt).add
              (χ.contDiffAt.smul h2.contDiffAt)
          exact ((contMDiffOn_extChartAt_symm (f x)).contMDiffAt (Filter.mem_of_superset
            (isOpen_ball.mem_nhds (convex_ball _ _ hy.2.2 (hεg hyb).2.2 (sub_nonneg.2 χ.le_one)
              χ.nonneg (by ring))) hrκ)).comp y h3.contMDiffAt
        refine hBy.congr_of_eventuallyEq ?_
        filter_upwards [hFN.mem_nhds hy] with z hz
        split_ifs with hzb
        · rfl
        · have h0 : χ z = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 hzb))
          simp [hB, h0, κ.left_inv hz.2.1]
      · exact (hFout y hy.1 hyb).contMDiffWithinAt
    · refine ((hg.contMDiffAt (hO.mem_nhds (hεg (hsub hy)).1)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [if_pos (hsub hz)]
      simp [hB, χ.one_of_mem_closedBall (ball_subset_closedBall hz),
        κ.left_inv (hεg (hsub hz)).2.1]
  · rintro y ⟨hy, hys⟩
    by_cases hyb : y ∈ closedBall x ε
    · have hgy := hgf ⟨(hεg hyb).1, hys⟩
      have hκy : κ.symm (κ (f y)) = f y := κ.left_inv (hgy ▸ (hεg hyb).2.1)
      refine (if_pos hyb).trans ?_
      rcases hy with hy | hy
      · rw [hB]
        simp only
        rw [hgy, hFf ⟨hy.elim (·.1) (·.1), hys⟩, ← add_smul, sub_add_cancel, one_smul, hκy]
      · simp [hB, χ.one_of_mem_closedBall (ball_subset_closedBall hy), hgy, hκy]
    · refine (if_neg hyb).trans (hFf ⟨?_, hys⟩)
      rcases hy with hy | hy
      · exact hy.elim (·.1) (·.1)
      · exact absurd (hsub hy) hyb

/-- **Extension near a compact set.**  If a map from a compact set to a manifold without boundary
has a smooth continuation near each point of the set, then it has one near the whole set. -/
theorem exists_contMDiffOn_extension (hs : IsCompact s)
    (h : ∀ x ∈ s, ∃ (g : V → M) (O : Set V), IsOpen O ∧ x ∈ O ∧
      ContMDiffOn 𝓘(ℝ, V) I ∞ g O ∧ EqOn g f (O ∩ s)) :
    ∃ (F : V → M) (U : Set V), IsOpen U ∧ s ⊆ U ∧ ContMDiffOn 𝓘(ℝ, V) I ∞ F U ∧
      EqOn F f s := by
  let Q : Set V → Prop := fun C => ∃ (F : V → M) (U : Set V), IsOpen U ∧ C ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, V) I ∞ F U ∧ EqOn F f (U ∩ s)
  have hQ : ∀ C ⊆ s, Q C → Q (C ∪ s ∩ s) := by
    refine hs.induction_on (p := fun A => ∀ C ⊆ s, Q C → Q (C ∪ A ∩ s)) ?_ ?_ ?_ ?_
    · intro C _ h
      simpa using h
    · rintro A B hAB hB C hC h
      obtain ⟨F, U, hU, hCU, hF⟩ := hB C hC h
      exact ⟨F, U, hU, (union_subset_union_right C (inter_subset_inter_left s hAB)).trans hCU, hF⟩
    · intro A B hA hB C hC h
      have := hB _ (union_subset hC inter_subset_right) (hA C hC h)
      rwa [union_assoc, ← union_inter_distrib_right] at this
    · intro x hx
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ := h x hx
      obtain ⟨t, ht, htC⟩ := exists_extension_union hx hO hxO hg hgf
      exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, htC⟩
  obtain ⟨F, U, hU, hsU, hF, hFf⟩ := hQ ∅ (empty_subset s)
    ⟨f, ∅, isOpen_empty, subset_rfl, fun x hx => hx.elim, fun _ _ => rfl⟩
  have hsU' : s ⊆ U := fun x hx => hsU (Or.inr ⟨hx, hx⟩)
  exact ⟨F, U, hU, hsU', hF, fun x hx => hFf ⟨hsU' hx, hx⟩⟩

/-- **Extension in charts.** If the expression of a continuous map from a compact set to a manifold
without boundary, in a chart around each of its values, has a smooth continuation near the point,
then the map has one near the whole set. -/
theorem exists_contMDiffOn_extension_of_extChartAt (hs : IsCompact s) (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∃ (g : V → E) (O : Set V), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      EqOn g (extChartAt I (f x) ∘ f) (O ∩ s)) :
    ∃ (F : V → M) (U : Set V), IsOpen U ∧ s ⊆ U ∧ ContMDiffOn 𝓘(ℝ, V) I ∞ F U ∧ EqOn F f s := by
  refine exists_contMDiffOn_extension hs fun x hx => ?_
  obtain ⟨g, O, hO, hxO, hg, hgf⟩ := h x hx
  obtain ⟨W, hW, hxW, hWf⟩ := mem_nhdsWithin.1 ((hf x hx).preimage_mem_nhdsWithin
    (extChartAt_source_mem_nhds (I := I) (f x)))
  set T := interior (extChartAt I (f x)).target
  have hxT : g x ∈ T := by
    rw [hgf ⟨hxO, hx⟩]
    exact I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := f x))
  refine ⟨(extChartAt I (f x)).symm ∘ g, O ∩ g ⁻¹' T ∩ W,
    (hg.continuousOn.isOpen_inter_preimage hO isOpen_interior).inter hW, ⟨⟨hxO, hxT⟩, hxW⟩,
    (contMDiffOn_extChartAt_symm (f x)).comp (hg.contMDiffOn.mono fun y hy => hy.1.1)
      fun _ hy => interior_subset (s := (extChartAt I (f x)).target) hy.1.2, fun y hy => ?_⟩
  rw [Function.comp_apply, hgf ⟨hy.1.1.1, hy.2⟩]
  exact (extChartAt I (f x)).left_inv (hWf ⟨hy.1.2, hy.2⟩)

end Compact

/-- **Extension from the closed unit ball.** A smooth map from the closed unit ball to a manifold
without boundary extends to a neighbourhood of the ball. -/
theorem exists_contMDiffOn_extension_closedBall [FiniteDimensional ℝ E] {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → M} (hf : ContMDiffOn (𝓡 k) I ∞ f (closedBall 0 1)) :
    ∃ (F : EuclideanSpace ℝ (Fin k) → M) (U : Set (EuclideanSpace ℝ (Fin k))), IsOpen U ∧
      closedBall 0 1 ⊆ U ∧ ContMDiffOn (𝓡 k) I ∞ F U ∧ EqOn F f (closedBall 0 1) := by
  refine exists_contMDiffOn_extension_of_extChartAt (isCompact_closedBall 0 1) hf.continuousOn
    fun x hx => ?_
  set κ := extChartAt I (f x)
  obtain ⟨W, hW, hxW, hWκ⟩ := mem_nhdsWithin.1 ((hf.continuousOn x hx).preimage_mem_nhdsWithin
    (extChartAt_source_mem_nhds (I := I) (f x)))
  have hκf : ContDiffOn ℝ ∞ (κ ∘ f) (W ∩ closedBall 0 1) :=
    (contMDiffOn_extChartAt.comp (hf.mono inter_subset_right)
      fun y hy => by simpa [κ, extChartAt_source] using hWκ hy).contDiffOn
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | hx1
  · exact ⟨κ ∘ f, W ∩ ball 0 1, hW.inter isOpen_ball, ⟨hxW, mem_ball_zero_iff.2 hlt⟩,
      hκf.mono (inter_subset_inter_right W ball_subset_closedBall), fun _ _ => rfl⟩
  -- near a point of the sphere Seeley's theorem continues the expression in the chart
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  obtain ⟨g, O, hO, hxO, hg, hgf⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_of_regular (ρ := fun y => 1 - ‖y‖ ^ 2) isOpen_univ
      (mem_univ x) (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn (v := x)
      (by
        rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv]
        simp [hx1])
      (hW.mem_nhds hxW) ((L.contDiff.comp_contDiffOn hκf).mono fun y hy => ⟨hy.1,
        mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg y)).1 (sub_nonneg.1 hy.2))⟩)
  refine ⟨L.symm ∘ g, O, hO, hxO, L.symm.contDiff.comp_contDiffOn hg, fun y hy => ?_⟩
  rw [Function.comp_apply, hgf y hy.1 (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg y)).2
    (mem_closedBall_zero_iff.1 hy.2)))]
  exact L.symm_apply_apply _

end Published2.SmoothBall
