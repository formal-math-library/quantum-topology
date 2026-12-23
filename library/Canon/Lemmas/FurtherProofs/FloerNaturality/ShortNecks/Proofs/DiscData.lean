/-
The structures of a diagram with arbitrarily short necks at a disc.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.MarkedData
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckPieces

/-!
# Paths with arbitrarily short necks are standard in the disc

A path of structures over a diagram that has arbitrarily short necks at a disc is the complex
structure wherever a point is in the disc, so the tuples with a point there may be added to the open
set of the data.

## Main results

* `FurtherProofs.FloerNaturality.apply_eq_I_of_mem_closure`: where a path is the complex structure
  is closed.
* `FurtherProofs.FloerNaturality.ShortNeck.apply_eq_I`: the band of one neck.
* `FurtherProofs.FloerNaturality.exists_isPath_nearDiagonal`: the data.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0}

/-- A path that is the complex structure on a set of tuples is so on its closure. -/
theorem apply_eq_I_of_mem_closure (hJ : A.IsPath J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {W : Set (SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ x ∈ W, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v)
    {x : SymmetricProductSpace D.Surface D.d} (hx : x ∈ closure W) (v : Fin D.d → ℂ) :
    J s x v = Complex.I • v := by
  have := FurtherTheory.VectorBundleCharts.t2Space_totalSpace (Fin D.d → ℂ)
    (TangentSpace 𝓘(ℝ, Fin D.d → ℂ) : SymmetricProductSpace D.Surface D.d → Type _)
  have hcont : ∀ L, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) L → Continuous
      fun a : TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
        (⟨a.1, L s a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin D.d → ℂ) _) := fun L hL =>
    hL.2.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun a => ⟨hs, mem_univ _⟩
  have hcl := isClosed_eq (hcont _ hJ.1) (hcont _ ComplexStructurePath.isAlmostComplexPath_smul_I)
  have h := closure_minimal (s := Bundle.TotalSpace.proj ⁻¹' W) (fun a ha =>
    congrArg (Bundle.TotalSpace.mk a.1) (hW a.1 ha a.2)) hcl
      ((FiberBundle.isOpenMap_proj (Fin D.d → ℂ) _).preimage_closure_subset_closure_preimage
        (a := ⟨x, v⟩) hx)
  exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2

/-- The path of a short neck is the complex structure on the tuples outside the middle circle with a
point in the band. -/
theorem ShortNeck.apply_eq_I {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    (M : ShortNeck N A J U K b P) (hU : AngleTorus.mk 1 1 ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {x : SymmetricProductSpace D.Surface D.d} (hx : ∀ a ∈ points x, a ∈ M.outer.source)
    {q : D.Surface} (hq : q ∈ points x) (hqs : q ∈ (N.coord.coord 0).source)
    (hbq : b < ‖N.coord.coord 0 q‖) (hq1 : ‖N.coord.coord 0 q‖ < 1) (v : Fin D.d → ℂ) :
    J s x v = Complex.I • v := by
  have hn : AngleTorus.mk 1 1 ∈ (newMap M.small).source :=
    M.mem_newMap_source (mk_notMem_torusCoord_source 1).1
  set p : SymmetricProductSpace D.Surface D.d × M.marking.Carrier :=
    (x, M.marking.map (newMap M.small (AngleTorus.mk 1 1)))
  have hp : p ∈ M.split.source :=
    (mem_splitChart_source _ _ _).2 ⟨hx, M.map_newMap_mem_inner hn⟩
  obtain ⟨L, -, hL, hprod⟩ := M.isShortNeck.split s hs p hp
  have h := hprod v 0
  rw [hL ⟨_, ⟨_, hU, rfl⟩, rfl⟩] at h
  have hc := M.contMDiffOn_outer
  have hI := M.isShortNeck.eq_I s hs (M.split p) ⟨M.outer q, by
      rw [split, coe_splitChart, points_gluePoint]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hq),
    ⟨_, (oldMap_mem_neckBand_iff (M.outer_source_subset (hx q hq))).2 ⟨hqs, hbq, hq1⟩, rfl⟩⟩
    (splitDeriv M.outer M.isOpen_inner M.disjoint_outer_inner p (v, 0))
  have h' := hI.symm.trans h
  have hi := (splitDeriv_inverse M.outer M.isOpen_inner M.disjoint_outer_inner hc.1 hc.2 hp).1
  exact (congrArg Prod.fst ((hi _).symm.trans ((congrArg _ ((mfderiv_splitChart_smul_I M.outer
    M.isOpen_inner M.disjoint_outer_inner hc.1 hc.2 hp v 0).trans h')).trans (hi _)))).symm

/-- **The data of a path with arbitrarily short necks**: the tuples with a point in the disc are in
the open set. -/
theorem exists_isPath_nearDiagonal (hJ : A.IsPath J) (hU : AngleTorus.mk 1 1 ∈ U) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {P : ℕ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    (M : ∀ n, ShortNeck N A J U K (b n) (P n)) :
    ∃ A' : AnalyticData D, A'.IsPath J ∧
      ∀ q ∈ (N.coord.coord 0).source, ‖N.coord.coord 0 q‖ < 1 → ∀ t : Fin D.d → D.Surface,
        (∃ i, t i = q) → SymmetricProductSpace.mk t ∈ A'.nearDiagonal := by
  have hne : ∀ x : D.Surface, (𝓝[≠] x).NeBot := fun x => ⟨fun h =>
    not_isOpen_singleton (chartAt ℂ x x) (by
      simpa using (chartAt ℂ x).isOpen_image_of_subset_source
        ((isOpen_singleton_iff_punctured_nhds x).2 h)
        (singleton_subset_iff.2 (mem_chart_source ℂ x)))⟩
  set φ := N.coord.coord 0
  set B : Set D.Surface := φ.source ∩ φ ⁻¹' ball 0 1
  have hB : IsOpen B := φ.isOpen_inter_preimage isOpen_ball
  have hbs : Tendsto (fun n => 2 * √(b n)) atTop (𝓝 0) := by
    simpa using (hb.sqrt.const_mul 2)
  have hd : Dense {x : SymmetricProductSpace D.Surface D.d | φ.symm 0 ∉ points x} := by
    refine (mk_surjective.denseRange.dense_image mk.continuous
      (dense_pi univ fun _ _ => dense_compl_singleton (φ.symm 0))).mono ?_
    rintro _ ⟨t, ht, rfl⟩ h
    obtain ⟨i, hi⟩ := mem_points_mk.1 h
    exact ht i (mem_univ i) hi
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ {y : SymmetricProductSpace D.Surface D.d |
      ∃ a ∈ points y, a ∈ B}, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v := by
    intro s hs x hx v
    refine apply_eq_I_of_mem_closure hJ hs (fun y hy w => ?_) (hd.open_subset_closure_inter
      (isOpen_and_isClosed_setOf_exists_mem.1 hB) hx) v
    obtain ⟨⟨q, hq, hqs, hq1⟩, hy0⟩ := hy
    obtain ⟨n, hn⟩ := ((eventually_all_finite (Multiset.finite_toSet (points y))).2 fun a ha =>
      show ∀ᶠ n in atTop, a ∈ φ.source → 2 * √(b n) < ‖φ a‖ by
        by_cases h : a ∈ φ.source
        · filter_upwards [hbs.eventually_lt_const (norm_pos_iff.2 fun h0 => hy0 (by
            rwa [← h0, φ.left_inv h]))] with n hn _ using hn
        · exact .of_forall fun n h' => absurd h' h).exists
    obtain ⟨h0, h1, h2, -⟩ := (M n).sqrt_bounds
    exact (M n).apply_eq_I hU hs
      (fun a ha => (M n).mem_outer_source.2 fun h => (hn a ha h.1).not_ge h.2) hq hqs
      (by nlinarith [hn q hq hqs]) (mem_ball_zero_iff.1 hq1) w
  have hball : closedBall (0 : ℂ) 1 ⊆ φ.target :=
    N.target ▸ closedBall_subset_ball (by norm_num)
  have hF : Disjoint (φ.symm '' closedBall 0 1)
      (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k) := by
    refine N.disjoint.mono (image_subset_iff.2 fun ζ hζ => φ.map_target (hball hζ)) ?_
    rw [iUnion_union_distrib]
    exact subset_union_left
  obtain ⟨A', hm, hn⟩ := exists_analyticData_of_subset_union A hB (F := φ.symm '' closedBall 0 1)
    (B := A.marked) (K := ∅)
    ((isCompact_closedBall 0 1).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
    (fun x hx => ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩) hF A.isData.1
    subset_union_right A.w_mem A.meetsEveryRegion isClosed_empty (by simp) (by simp)
  rw [sdiff_empty] at hn
  refine ⟨A', ?_, fun q hq hq1 t ht => ?_⟩
  · show IsNearlySymmetricPathFor _ A'.nearDiagonal A'.metric J
    rw [hm, hn]
    exact isNearlySymmetricPathFor_union hJ hI
  · rw [hn]
    exact Or.inr ⟨q, mem_points_mk.2 ht, hq, mem_ball_zero_iff.2 hq1⟩

end FurtherProofs.FloerNaturality

end
