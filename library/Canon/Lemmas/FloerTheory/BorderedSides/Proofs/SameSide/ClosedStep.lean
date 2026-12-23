/-
A surgery that lowers the crossings, in a connected capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.SurgeryStep
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ClosedSeparating

/-!
# One step of the descent in a connected capped surface

A system of a closed surface is not complete in the sense of `Sutured.Slides.IsCompleteSystem`,
but its capped surface is connected, and that is enough for the surgery.

## Main results

* `Sutured.Slides.Capping.exists_surgery_step_connected`.
-/

open Set Filter Topology Function Metric Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X]
  {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)

/-- **One step in a connected capped surface.** -/
theorem exists_surgery_step_connected [PreconnectedSpace C.Surface]
    (o : ManifoldOrientation (𝓡 2) F)
    {ι : Type*} [Finite ι] (g : ι → SimpleClosedCurve (𝓡 2) F) (b : SimpleClosedCurve (𝓡 2) F)
    (hgb : ∀ j, Disjoint (g j).range b.range)
    (hk : IsKilledBy (fun l => range (γ l)) (range fun t => d.symm (b t)))
    (ht : ∀ l, (C.core d l).IsTransverse b) (hg : ∀ l j, (C.core d l).IsTransverse (g j))
    (hmeet : ∃ t l, b t ∈ (C.core d l).range) :
    ∃ (i : Fin n) (s : Bool) (c : Circle → X) (D : ℂ → C.Surface)
      (z : SimpleClosedCurve (𝓡 2) F) (f : ℝ × ℝ → F) (hf : IsAnnularBand (𝓡 2) f) (ρ : ℝ),
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ d '' range c = z.range ∧
      range c ⊆ (⋃ l, range (γ l))ᶜ ∧ IsDiscMap D ∧
      D '' sphere 0 1 = range (C.incl ∘ c) ∧
      C.centre (i, s) ∈ D '' ball 0 1 ∧ C.centre (i, !s) ∉ D '' ball 0 1 ∧
      hf.parallel 0 = b ∧ (∀ j, Disjoint (range f) (g j).range) ∧
      (∀ l, (C.core d l).IsTransverse (hf.parallel ρ) ∧
        ((C.core d l).range ∩ (hf.parallel ρ).range).ncard =
          ((C.core d l).range ∩ b.range).ncard) ∧
      z.IsTransverse (hf.parallel ρ) ∧
      (z.range ∩ (hf.parallel ρ).range).ncard < ((C.core d i).range ∩ b.range).ncard ∧
      ∀ j, z.IsTransverse (g j) ∧
        (z.range ∩ (g j).range).ncard ≤ ((C.core d i).range ∩ (g j).range).ncard := by
  classical
  obtain ⟨G, _, ψ, hψ, hdetect⟩ := exists_nullDetecting C.hasPlaneCharts
  obtain ⟨A⟩ := C.exists_shiftedArc d o hψ g b hk ht hg hmeet
  -- the ends on the parallel
  obtain ⟨u₀, h₀⟩ := A.left_mem
  obtain ⟨t₁, ht₁⟩ := A.right_mem
  obtain ⟨u₁, hu₁, e₁⟩ := A.parallel.periodic.exists_mem_Ico one_pos t₁ u₀
  have h₁ : A.parallel u₁ = b A.right := e₁.symm.trans ht₁
  replace h₀ : A.parallel u₀ = b A.left := h₀
  have hne : b A.left ≠ b A.right := fun h => A.lt.ne
    (b.injOn_Ico A.left ⟨le_rfl, by linarith⟩ ⟨A.lt.le, A.lt_add_one⟩ h)
  have hlt : u₀ < u₁ := lt_of_le_of_ne hu₁.1 fun h => hne (h₀.symm.trans (h ▸ h₁))
  -- a band about the curve and two parallels
  obtain ⟨f, hf, hfb, hfg⟩ := exists_annularBand_subset o
    (U := (⋃ j, (g j).range)ᶜ)
    (isClosed_iUnion_of_finite fun j => (g j).isCompact_range.isClosed).isOpen_compl (γ := b)
    (fun x hx hx' => let ⟨j, hj⟩ := mem_iUnion.1 hx'; disjoint_left.1 (hgb j) hj hx)
  have hfg' : ∀ j, Disjoint (range f) (g j).range := fun j =>
    disjoint_left.2 fun x hx hx' => hfg hx (mem_iUnion.2 ⟨j, hx'⟩)
  obtain ⟨δ, hδ, hcount⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun l =>
    hf.eventually_ncard_eq o (g := C.core d l) (hfb.symm ▸ (ht l).symm))
  have hpb : ∀ s : ℝ, s ≠ 0 → Disjoint (hf.parallel s).range b.range := fun s hs => by
    rw [← hfb]
    exact disjoint_left.2 fun x ⟨t, hx⟩ ⟨t', hx'⟩ =>
      hs (hf.injective_mod _ _ (hx.trans hx'.symm)).1
  -- a parallel for each half of the parallel of the circle
  have hpar : ∀ x₀ x₁, x₀ < x₁ → x₁ < x₀ + 1 → A.parallel x₀ ∈ b.range →
      ∃ s, s ≠ 0 ∧ (∀ l, (C.core d l).IsTransverse (hf.parallel s) ∧
          ((C.core d l).range ∩ (hf.parallel s).range).ncard =
            ((C.core d l).range ∩ b.range).ncard) ∧
        (hf.parallel s).IsTransverse A.parallel ∧
        ((hf.parallel s).range ∩ A.parallel.toFun '' Ioo x₀ x₁).ncard <
          ((C.core d A.index).range ∩ b.range).ncard := by
    intro x₀ x₁ hx hx' hx₀
    obtain ⟨s, hs, hsδ, hstr, hsle⟩ := hf.exists_parallel_arc o (g := A.parallel)
      (hfb.symm ▸ A.transverse.symm) hx hx' (hfb.symm ▸ hx₀) hδ
    refine ⟨s, hs, fun l => ?_, hstr, hsle.trans_lt ?_⟩
    · obtain ⟨htr, hn⟩ := hcount (show dist s 0 < δ by simpa [Real.dist_eq] using hsδ) l
      rw [hfb] at hn
      exact ⟨htr.symm, by rwa [inter_comm, inter_comm _ b.range]⟩
    · rw [hfb, ← A.ncard_eq, inter_comm (C.shifted d _ _ _).range]
      refine ncard_lt_ncard ⟨inter_subset_inter_right _ (image_subset_range _ _), fun hsub => ?_⟩
        (by rw [inter_comm]; exact finite_inter_range o A.transverse)
      obtain ⟨w, hw, e⟩ := (hsub ⟨hx₀, mem_range_self x₀⟩).2
      rcases hw.2.eq_or_lt with rfl | hw₁
      · exact hw.1.ne' (A.parallel.injOn_Ico x₀ ⟨hw.1.le, hx'⟩ ⟨le_rfl, by linarith⟩ e)
      · exact hw.1.ne' (A.parallel.injOn_Ico x₀ ⟨hw.1.le, hw₁.trans hx'⟩
          ⟨le_rfl, by linarith⟩ e)
  obtain ⟨s₀, hs₀, hc₀, ht₀, hn₀⟩ := hpar u₀ u₁ hlt hu₁.2 ⟨A.left, h₀.symm⟩
  obtain ⟨s₁, hs₁, hc₁, ht₁', hn₁⟩ :=
    hpar u₁ (u₀ + 1) hu₁.2 (by linarith) ⟨A.right, h₁.symm⟩
  -- small corners
  set p : Fin n × Bool := (A.index, A.side)
  set E : Set F := (⋃ j, (g j).range) ∪ ((hf.parallel s₀).range ∪ (hf.parallel s₁).range)
  have hE : IsClosed E := (isClosed_iUnion_of_finite fun j => (g j).isCompact_range.isClosed).union
    ((hf.parallel s₀).isCompact_range.isClosed.union (hf.parallel s₁).isCompact_range.isClosed)
  have hEb : ∀ x ∈ b.range, x ∉ E := fun x hx h => by
    rcases h with h | h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hgb j) hj hx
    · exact disjoint_left.1 (hpb s₀ hs₀) h hx
    · exact disjoint_left.1 (hpb s₁ hs₁) h hx
  have hclear : ∀ u, A.parallel u ∈ b.range →
      ∀ᶠ w in 𝓝 (A.parallelPoint u), C.bandPoint d p w ∉ E :=
    fun u hu => ((C.continuous_bandPoint d p).continuousAt (x := A.parallelPoint u)).eventually
      (hE.isOpen_compl.mem_nhds (hEb (A.parallel u) hu))
  obtain ⟨δ₀, hδ₀, hclear₀⟩ := Metric.eventually_nhds_iff.1 (hclear u₀ ⟨A.left, h₀.symm⟩)
  obtain ⟨δ₁, hδ₁, hclear₁⟩ := Metric.eventually_nhds_iff.1 (hclear u₁ ⟨A.right, h₁.symm⟩)
  obtain ⟨R, hR, hRh, hR₀, hR₁⟩ : ∃ R > 0, R ≤ A.height ∧ 2 * R < u₁ - u₀ ∧
      2 * R < u₀ + 1 - u₁ := by
    refine ⟨min A.height (min ((u₁ - u₀) / 3) ((u₀ + 1 - u₁) / 3)), lt_min A.height_pos
      (lt_min (by linarith) (by linarith [hu₁.2])), min_le_left _ _, ?_, ?_⟩
    · linarith [min_le_right A.height (min ((u₁ - u₀) / 3) ((u₀ + 1 - u₁) / 3)),
        min_le_left ((u₁ - u₀) / 3) ((u₀ + 1 - u₁) / 3)]
    · linarith [min_le_right A.height (min ((u₁ - u₀) / 3) ((u₀ + 1 - u₁) / 3)),
        min_le_right ((u₁ - u₀) / 3) ((u₀ + 1 - u₁) / 3), hu₁.2]
  obtain ⟨r, hr, hrR, hr₀, hr₁⟩ : ∃ r > 0, r < R ∧ r ≤ δ₀ ∧ r ≤ δ₁ :=
    ⟨min (R / 2) (min δ₀ δ₁), lt_min (by linarith) (lt_min hδ₀ hδ₁),
      by linarith [min_le_left (R / 2) (min δ₀ δ₁)], (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set W : Set F := A.corners u₀ u₁ r
  have hW : IsOpen W := C.isOpenMap_bandPoint d p _ (isOpen_ball.union isOpen_ball)
  have hEW : E ⊆ Wᶜ := by
    rintro x hx ⟨w, hw | hw, rfl⟩
    · exact hclear₀ (lt_of_lt_of_le hw hr₀) hx
    · exact hclear₁ (lt_of_lt_of_le hw hr₁) hx
  have hW₀ : A.parallel u₀ ∈ W := ⟨_, Or.inl (mem_ball_self hr), rfl⟩
  have hW₁ : A.parallel u₁ ∈ W := ⟨_, Or.inr (mem_ball_self hr), rfl⟩
  -- the two candidates
  have hcand : ∀ x₀ x₁ s, x₀ < x₁ → x₁ < x₀ + 1 →
      (A.parallel x₀ = b A.left ∧ A.parallel x₁ = b A.right ∨
        A.parallel x₀ = b A.right ∧ A.parallel x₁ = b A.left) →
      A.parallel x₀ ∈ W → A.parallel x₁ ∈ W → s ≠ 0 →
      (hf.parallel s).range ⊆ E → (hf.parallel s).IsTransverse A.parallel →
      ((hf.parallel s).range ∩ A.parallel.toFun '' Ioo x₀ x₁).ncard <
        ((C.core d A.index).range ∩ b.range).ncard →
      ∃ (c : Circle → X) (D : ℂ → C.Surface) (z : SimpleClosedCurve (𝓡 2) F),
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ d '' range c = z.range ∧
        range c ⊆ (⋃ l, range (γ l))ᶜ ∧ IsDiscMap D ∧ D '' sphere 0 1 = range (C.incl ∘ c) ∧
        (∀ q, C.centre q ∉ D '' sphere 0 1) ∧
        (D '' sphere 0 1) \ A.cornerDiscs u₀ u₁ r =
          (A.arcImage ∪ A.levelImage x₀ x₁) \ A.cornerDiscs u₀ u₁ r ∧
        z.IsTransverse (hf.parallel s) ∧
        (z.range ∩ (hf.parallel s).range).ncard < ((C.core d A.index).range ∩ b.range).ncard ∧
        ∀ j, z.IsTransverse (g j) ∧
          (z.range ∩ (g j).range).ncard ≤ ((C.core d A.index).range ∩ (g j).range).ncard := by
    intro x₀ x₁ s hx hx' hends hx₀ hx₁ hs hsE hst hsn
    obtain ⟨z, -, hzK, hzt⟩ := exists_surgery_inter o isOpen_univ (a := A.parallel) (b := b)
      (subset_univ _) (subset_univ _) A.transverse hx hx' A.lt A.lt_add_one hends A.free
      hW.isClosed_compl (fun h => h hx₀) (fun h => h hx₁)
    have hz : z.range \ W =
        (A.parallel.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo A.left A.right) \ W := by
      rw [Set.sdiff_eq, Set.sdiff_eq, hzK]
    obtain ⟨c, D, hc, hcr, hcd, hD, hDr, hrim⟩ :=
      A.exists_candidate hdetect (hrR.le.trans hRh) hz
    have hzsub : ∀ S : Set F, S ⊆ E → Disjoint S b.range →
        z.range ∩ S ⊆ A.parallel.toFun '' Ioo x₀ x₁ ∩ S := fun S hS hSb x ⟨hxz, hxS⟩ => by
      refine ⟨(hz.subset ⟨hxz, hEW (hS hxS)⟩).1.resolve_right ?_, hxS⟩
      rintro ⟨t, -, rfl⟩
      exact disjoint_left.1 hSb hxS (mem_range_self t)
    have hgE : ∀ j, (g j).range ⊆ E := fun j =>
      (subset_iUnion (fun j => (g j).range) j).trans subset_union_left
    refine ⟨c, D, z, hc, hcr, hcd, hD, hDr, fun q hq => ?_, hrim,
      hzt _ (hsE.trans hEW) hst.symm
        (SimpleClosedCurve.isTransverse_of_disjoint (hpb s hs).symm), lt_of_le_of_lt ?_ hsn,
      fun j => ⟨hzt _ ((hgE j).trans hEW) (A.transverse_all j)
        (SimpleClosedCurve.isTransverse_of_disjoint (hgb j).symm), ?_⟩⟩
    · rw [hDr] at hq
      obtain ⟨w, hw⟩ := hq
      exact C.image_incl.subset (mem_image_of_mem C.incl (hcd (mem_range_self w))) ⟨q, hw.symm⟩
    · rw [inter_comm (hf.parallel s).range]
      exact ncard_le_ncard (hzsub _ hsE (hpb s hs))
        ((finite_inter_range o hst.symm).subset
          (inter_subset_inter_left _ (image_subset_range _ _)))
    · rw [← A.ncard_eq_all j]
      exact ncard_le_ncard ((hzsub _ (hgE j) (hgb j)).trans
        (inter_subset_inter_left _ (image_subset_range _ _)))
        (finite_inter_range o (A.transverse_all j))
  obtain ⟨c₀, D₀, z₀, hc, hcr, hcd, hD₀, hDr, hq₀, hrim₀, hzt, hzn, hzg⟩ :=
    hcand u₀ u₁ s₀ hlt hu₁.2 (Or.inl ⟨h₀, h₁⟩) hW₀ hW₁ hs₀
      (subset_union_left.trans subset_union_right) ht₀ hn₀
  obtain ⟨c₁, D₁, z₁, hc', hcr', hcd', hD₁, hDr', hq₁, hrim₁, hzt', hzn', hzg'⟩ :=
    hcand u₁ (u₀ + 1) s₁ hu₁.2 (by linarith)
      (Or.inr ⟨h₁, (A.parallel.periodic u₀).trans h₀⟩) hW₁
      (by rw [A.parallel.periodic]; exact hW₀) hs₁
      (subset_union_right.trans subset_union_right) ht₁' hn₁
  rcases A.exists_separating_connected hlt hu₁.2 hr.le hrR hRh hR₀ hR₁ h₀ h₁ hf hfb hD₀ hD₁
      hrim₀ hrim₁
      hq₀ hq₁ with ⟨s, hin, hout⟩ | ⟨s, hin, hout⟩
  · exact ⟨A.index, s, c₀, D₀, z₀, f, hf, s₀, hc, hcr, hcd, hD₀, hDr, hin, hout, hfb, hfg', hc₀,
      hzt, hzn, hzg⟩
  · exact ⟨A.index, s, c₁, D₁, z₁, f, hf, s₁, hc', hcr', hcd', hD₁, hDr', hin, hout, hfb, hfg',
      hc₁, hzt', hzn', hzg'⟩

end Sutured.Slides.Capping

end
