/-
A subsequence of pairwise isomorphic bundles from bounds on the forms in gauges.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.ChangeCompactness
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerBounds

/-!
# The step for bundles

Connections on bundles over one atlas of a closed manifold, whose forms in gauges on finitely many
patches that cover are bounded of every order, have a subsequence along which the changes of
frames converge with all derivatives.  Any two late members of it are bundles isomorphic by their
intertwiner, and these intertwiners tend to one with all derivatives: the isomorphisms differ
little from the identifications of the frames.

## Main results

* `GaugeAnalysis.exists_subseq_tendstoNear_frameChange`: the limit changes of frames.
* `GaugeAnalysis.exists_subseq_isBundleIso`: the isomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- A point of the open unit cube lies in a smaller one. -/
theorem exists_lt_one_mem_cube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cube n 1) :
    ∃ r < 1, x ∈ cube n r := by
  obtain ⟨r, ⟨hr, hr'⟩⟩ : ∃ r, (∀ μ, |x μ| < r) ∧ r < 1 :=
    ((((Finset.univ : Finset (Fin n)).eventually_all (l := 𝓝[<] (1 : ℝ))).2 fun μ _ =>
      nhdsWithin_le_nhds (eventually_gt_nhds (hx μ))).and self_mem_nhdsWithin).exists.imp
      fun r h => ⟨fun μ => h.1 μ (Finset.mem_univ μ), h.2⟩
  exact ⟨r, hr', hr⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {s : Finset (Patch A)}
  {P : ℕ → BifoldBundle A} {B : ℕ → FrameOneForm A} {u : ℕ → Patch A → Coord 3 → End3}

/-- **Limit changes of frames.**  Bounds of every order on the forms in the gauges give a
subsequence of the changes of frames that converges with all derivatives. -/
theorem exists_subseq_tendstoNear_frameChange (hB : ∀ n, (P n).IsConnection (B n))
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
    (hbd : ∀ k, ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r)) :
    ∃ (φ : ℕ → ℕ) (g : Patch A → Patch A → Coord 3 → End3), StrictMono φ ∧
      ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b 1 le_rfl).set,
        TendstoNear atTop (fun n => a.frameChange b (P (φ n)) (u (φ n))) (g a b) x := by
  classical
  obtain ⟨φ, g, hφ, hg⟩ := exists_subseq_tendstoNear_changes (σ := s × s) (κ := s)
    (a := fun i : s => i.1) (src := Prod.fst) (tgt := Prod.snd)
    (fun e => e.1.1.overlap e.2.1 1 le_rfl) (r := 1)
    (fun e => ⟨(e.1.1.overlap e.2.1 1 le_rfl).subset_cube, (e.1.1.overlap e.2.1 1 le_rfl).mapsTo⟩)
    (u := fun n i => u n i.1) hB (fun n i => hu n i.1 i.2)
    (fun i x hx k μ => by
      obtain ⟨r, hr, hxr⟩ := exists_lt_one_mem_cube hx
      exact ⟨cube 3 r, (isOpen_cube r).mem_nhds hxr, hbd k i.1 i.2 μ r hr⟩)
  refine ⟨φ, fun a b => if h : a ∈ s ∧ b ∈ s then g (⟨a, h.1⟩, ⟨b, h.2⟩) else fun _ => 0, hφ,
    fun a ha b hb x hx => ?_⟩
  simp only [dif_pos (And.intro ha hb)]
  exact hg (⟨a, ha⟩, ⟨b, hb⟩) x hx

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- **Late bundles are isomorphic.**  Along a subsequence any two late bundles are isomorphic by
the intertwiner of their gauges, and the intertwiners tend to one with all derivatives. -/
theorem exists_subseq_isBundleIso (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (hB : ∀ n, (P n).IsConnection (B n)) (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a))
    (hbd : ∀ k, ∀ a ∈ s, ∀ μ, ∀ r < 1,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r)) :
    ∃ (φ : ℕ → ℕ) (ρ : SmoothPartitionOfUnity s I M univ), StrictMono φ ∧
      ρ.IsSubordinate (fun b : s => b.1.point '' cube 3 (3 / 4)) ∧
      (∀ a ∈ s, ∀ x ∈ cube 3 (3 / 4), TendstoNear (atTop ×ˢ atTop) (fun ij : ℕ × ℕ =>
        a.intertwiner ρ (P (φ ij.1)) (P (φ ij.2)) (u (φ ij.1)) (u (φ ij.2))) (fun _ => 1) x) ∧
      ∀ᶠ ij : ℕ × ℕ in atTop ×ˢ atTop, ∃ τ, (P (φ ij.1)).IsBundleIso (P (φ ij.2)) τ ∧
        ∀ a ∈ s, ∀ x ∈ cube 3 (3 / 4),
          star (u (φ ij.2) a x) * τ a.index (a.toFun x) * u (φ ij.1) a x =
            a.intertwiner ρ (P (φ ij.1)) (P (φ ij.2)) (u (φ ij.1)) (u (φ ij.2)) x := by
  obtain ⟨φ, g, hφ, hg⟩ := exists_subseq_tendstoNear_frameChange hB hu hbd
  obtain ⟨ρ, hρ⟩ := exists_patchPartition s hcov
  have hlim : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b 1 le_rfl).set, ∃ g,
      TendstoNear (atTop ×ˢ atTop)
        (fun ij : ℕ × ℕ => a.frameChange b (P (φ ij.1)) (u (φ ij.1))) g x ∧
      TendstoNear (atTop ×ˢ atTop)
        (fun ij : ℕ × ℕ => a.frameChange b (P (φ ij.2)) (u (φ ij.2))) g x :=
    fun a ha b hb x hx => ⟨g a b,
      (hg a ha b hb x hx).comp_tendsto tendsto_fst (Eventually.of_forall fun _ => rfl),
      (hg a ha b hb x hx).comp_tendsto tendsto_snd (Eventually.of_forall fun _ => rfl)⟩
  have hframe : ∀ n, IsFrameField s (u n) := fun n a ha => ⟨(hu n a ha).1, (hu n a ha).2.1⟩
  refine ⟨φ, ρ, hφ, hρ, fun a ha x hx => ?_, ?_⟩
  · exact Patch.tendstoNear_intertwiner (P := fun ij : ℕ × ℕ => P (φ ij.1))
      (Q := fun ij => P (φ ij.2)) (u := fun ij => u (φ ij.1)) (w := fun ij => u (φ ij.2))
      hρ a ha (fun ij => hframe (φ ij.2))
      (fun b hb y hy => hlim a ha b hb y (a.overlap_mono b (by norm_num) le_rfl hy)) hx
  · filter_upwards [eventually_frameChange_close (P := fun ij : ℕ × ℕ => P (φ ij.1))
      (Q := fun ij => P (φ ij.2)) (u := fun ij => u (φ ij.1)) (w := fun ij => u (φ ij.2))
      (show (7 / 8 : ℝ) < 1 by norm_num) hlim (half_pos retractionRadius_pos)] with ij hij
    exact exists_isBundleIso_intertwiner hρ (hframe _) (hframe _)
      (half_lt_self retractionRadius_pos) hij

end GaugeAnalysis
