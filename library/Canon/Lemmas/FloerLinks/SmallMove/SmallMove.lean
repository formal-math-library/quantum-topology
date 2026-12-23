/-
A small move: an isotopy with a map, and one that follows every segment.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FloerLinks.SmallMove.IsotopyMap
import Canon.Lemmas.FloerLinks.SmallMove.Parameters

/-!
# Small moves with parameters

Two diagrams near a third are joined by an isotopy with a map.  A second isotopy, equal to it at
time one on the marked points and plain segments, takes every segment, also those of crossings, to
the corresponding one.

* `FloerLinks.SmallMove.exists_isTracingMap_smallMove`: both isotopies and the map.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

namespace FloerLinks.SmallMove

variable {D : DrawnDiagram}

/-- **Segments followed.**  Two diagrams near `D` differ by an isotopy that takes each segment
onto the corresponding one, linearly before and after its cut. -/
theorem exists_isotopy_segments (D : DrawnDiagram) :
    ∃ η > 0, ∀ (D₁ D₂ : DrawnDiagram)
      (ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges) (σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings)
      (ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges) (σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings),
      (∀ c, D₁.overEdge (σ₁ c) = ε₁ (D.overEdge c)) →
      (∀ c, D₁.underEdge (σ₁ c) = ε₁ (D.underEdge c)) →
      (∀ e, ‖D₁.tail (ε₁ e) - D.tail e‖ < η ∧ ‖D₁.head (ε₁ e) - D.head e‖ < η) →
      (∀ c, D₂.overEdge (σ₂ c) = ε₂ (D.overEdge c)) →
      (∀ c, D₂.underEdge (σ₂ c) = ε₂ (D.underEdge c)) →
      (∀ e, ‖D₂.tail (ε₂ e) - D.tail e‖ < η ∧ ‖D₂.head (ε₂ e) - D.head e‖ < η) →
      ∃ θ : PlaneIsotopy, ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        θ.toFun 1 (lineMap (D₁.tail (ε₁ e)) (D₁.head (ε₁ e)) s) =
          lineMap (D₂.tail (ε₂ e)) (D₂.head (ε₂ e))
            (kinkMap (splitParam D (endPairs ε₁) e) (splitParam D (endPairs ε₂) e) s) := by
  classical
  obtain ⟨ρ, hρ, hmove⟩ := (isSegmentSystem_halves D).exists_fanMotion
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 (continuousAt_splitPoint D) ρ hρ
  obtain ⟨η₀, hη₀, htarget⟩ := exists_targets D one_pos
  refine ⟨min (min ρ δ) η₀, lt_min (lt_min hρ hδ) hη₀,
    fun D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂ => ?_⟩
  set κ := splitParam D (ownEnds D) with hκdef
  have hgoal : ∀ (D' : DrawnDiagram) (ε : Fin D.numEdges ≃ Fin D'.numEdges)
      (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
      (∀ c, D'.overEdge (σ c) = ε (D.overEdge c)) →
      (∀ c, D'.underEdge (σ c) = ε (D.underEdge c)) →
      (∀ e, ‖D'.tail (ε e) - D.tail e‖ < min (min ρ δ) η₀ ∧
        ‖D'.head (ε e) - D.head e‖ < min (min ρ δ) η₀) →
      ∃ g : ℝ × ℝ → ℝ × ℝ, (∀ i : Fin D.numEdges × Bool,
        g (halfStart D i) = lineMap (D'.tail (ε i.1)) (D'.head (ε i.1))
            (halfLow (splitParam D (endPairs ε) i.1) i.2) ∧
          g (halfStop D i) = lineMap (D'.tail (ε i.1)) (D'.head (ε i.1))
            (halfHigh (splitParam D (endPairs ε) i.1) i.2)) ∧
        ∀ i, ‖g (halfStart D i) - halfStart D i‖ < ρ ∧ ‖g (halfStop D i) - halfStop D i‖ < ρ := by
    intro D' ε σ ho hu hc
    obtain ⟨-, g₀, hends, -, -, -⟩ := htarget D' ε σ ho hu fun e =>
      ⟨(hc e).1.trans_le (min_le_right _ _), (hc e).2.trans_le (min_le_right _ _)⟩
    have hspec := splitParam_spec ε σ ho hu
    have hfac : Function.FactorsThrough (splitPoint D (endPairs ε))
        (splitPoint D (ownEnds D)) := by
      intro e e' he
      rcases eq_or_ne e e' with rfl | hne
      · rfl
      rcases eq_split_or_end hne (Ioo_subset_Icc_self (splitParam_own_mem D e))
          (Ioo_subset_Icc_self (splitParam_own_mem D e')) he with ⟨⟨c, h⟩, -, -⟩ | ⟨h, -⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hspec.2 c, (hspec.2 c).symm]
      · rcases h with h | h
        exacts [absurd h (splitParam_own_mem D e).1.ne', absurd h (splitParam_own_mem D e).2.ne]
    have hoff : ∀ (e : Fin D.numEdges) (u : ℝ), u = 0 ∨ u = 1 →
        ¬ ∃ e', splitPoint D (ownEnds D) e' = lineMap (D.tail e) (D.head e) u := by
      rintro e u hu ⟨e', he'⟩
      have hI : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> norm_num
      have hin := splitParam_own_mem D e'
      suffices h : splitParam D (ownEnds D) e' = 0 ∨ splitParam D (ownEnds D) e' = 1 by
        rcases h with h | h
        exacts [hin.1.ne' h, hin.2.ne h]
      rcases eq_or_ne e' e with rfl | hne
      · rw [lineMap_injective ℝ (D.tail_ne_head e') he']
        exact hu
      · rcases eq_split_or_end hne (Ioo_subset_Icc_self hin) hI he' with ⟨-, -, h⟩ | ⟨h, -⟩
        · have := splitParam_own_mem D e
          rcases hu with rfl | rfl <;> linarith [this.1, this.2]
        · exact h
    set g := Function.extend (splitPoint D (ownEnds D)) (splitPoint D (endPairs ε)) g₀ with hg
    have hmid : ∀ e, g (lineMap (D.tail e) (D.head e) (κ e)) =
        lineMap (D'.tail (ε e)) (D'.head (ε e)) (splitParam D (endPairs ε) e) :=
      fun e => hfac.extend_apply _ e
    have htail : ∀ e, g (lineMap (D.tail e) (D.head e) (0 : ℝ)) =
        lineMap (D'.tail (ε e)) (D'.head (ε e)) (0 : ℝ) := fun e => by
      rw [hg, Function.extend_apply' _ _ _ (hoff e 0 (.inl rfl)), lineMap_apply_zero,
        lineMap_apply_zero]
      exact (hends e).1
    have hhead : ∀ e, g (lineMap (D.tail e) (D.head e) (1 : ℝ)) =
        lineMap (D'.tail (ε e)) (D'.head (ε e)) (1 : ℝ) := fun e => by
      rw [hg, Function.extend_apply' _ _ _ (hoff e 1 (.inr rfl)), lineMap_apply_one,
        lineMap_apply_one]
      exact (hends e).2
    have hclose : ∀ e, dist (splitPoint D (endPairs ε) e) (splitPoint D (ownEnds D) e) < ρ := by
      refine (dist_pi_lt_iff hρ).1 (hnear ((dist_pi_lt_iff hδ).2 fun e => ?_))
      rw [dist_eq_norm]
      exact max_lt ((hc e).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        ((hc e).2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hzero : ∀ e, ‖g (lineMap (D.tail e) (D.head e) (0 : ℝ)) -
        lineMap (D.tail e) (D.head e) (0 : ℝ)‖ < ρ ∧
        ‖g (lineMap (D.tail e) (D.head e) (1 : ℝ)) -
          lineMap (D.tail e) (D.head e) (1 : ℝ)‖ < ρ := fun e => by
      rw [htail, hhead, lineMap_apply_zero, lineMap_apply_zero, lineMap_apply_one,
        lineMap_apply_one]
      exact ⟨(hc e).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        (hc e).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hcut : ∀ e, ‖g (lineMap (D.tail e) (D.head e) (κ e)) -
        lineMap (D.tail e) (D.head e) (κ e)‖ < ρ := fun e => by
      rw [hmid, ← dist_eq_norm]
      exact hclose e
    refine ⟨g, ?_, ?_⟩ <;> rintro ⟨e, _ | _⟩
    exacts [⟨htail e, hmid e⟩, ⟨hmid e, hhead e⟩, ⟨(hzero e).1, hcut e⟩, ⟨hcut e, (hzero e).2⟩]
  obtain ⟨g₁, hval₁, hd₁⟩ := hgoal D₁ ε₁ σ₁ ho₁ hu₁ hc₁
  obtain ⟨g₂, hval₂, hd₂⟩ := hgoal D₂ ε₂ σ₂ ho₂ hu₂ hc₂
  obtain ⟨π, θ, -, -, -, hseg⟩ := hmove g₁ g₂ hd₁ hd₂
  refine ⟨θ, fun e s hs => ?_⟩
  obtain ⟨b, u, hu, rfl⟩ := exists_half ((splitParam_spec ε₁ σ₁ ho₁ hu₁).1 e) hs
  have := ((hseg (e, b) (halfStart_ne_halfStop D _)).1).apply_one hu
  rw [(hval₁ (e, b)).1, (hval₁ (e, b)).2, (hval₂ (e, b)).1, (hval₂ (e, b)).2,
    ← apply_lineMap, ← apply_lineMap] at this
  rw [kinkMap_half ((splitParam_spec ε₁ σ₁ ho₁ hu₁).1 e) hu b]
  exact this

/-- **Small moves with parameters.**  Any two uncoloured diagrams with the segments and crossings
of `D`, their ends near those in `D`, are joined by an isotopy of the plane with a map.  A second
isotopy agrees with it at time one on the marked points and the plain segments and there takes
every segment onto the corresponding one, keeping the direction. -/
theorem exists_isTracingMap_smallMove (hD : D.IsUncoloured) (N : ℕ) :
    ∃ η > 0, ∀ (D₁ D₂ : DrawnDiagram), D₁.IsUncoloured → D₂.IsUncoloured →
      ∀ (ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges) (σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings)
        (ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges) (σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings),
      (∀ c, D₁.overEdge (σ₁ c) = ε₁ (D.overEdge c)) →
      (∀ c, D₁.underEdge (σ₁ c) = ε₁ (D.underEdge c)) →
      (∀ e, ‖D₁.tail (ε₁ e) - D.tail e‖ < η ∧ ‖D₁.head (ε₁ e) - D.head e‖ < η) →
      (∀ c, D₂.overEdge (σ₂ c) = ε₂ (D.overEdge c)) →
      (∀ c, D₂.underEdge (σ₂ c) = ε₂ (D.underEdge c)) →
      (∀ e, ‖D₂.tail (ε₂ e) - D.tail e‖ < η ∧ ‖D₂.head (ε₂ e) - D.head e‖ < η) →
      ∃ (ψ θ : PlaneIsotopy) (F : GradedChainMap N D₁ D₂ 0),
        IsTracingMap ψ (σ₁.symm.trans σ₂) F ∧
        Set.EqOn (ψ.toFun 1) (θ.toFun 1) (markedSupport D₁) ∧
        ∀ e, ∃ μ : ℝ → ℝ, StrictMonoOn μ (Icc 0 1) ∧ ContinuousOn μ (Icc 0 1) ∧ μ 0 = 0 ∧
          μ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
            θ.toFun 1 (lineMap (D₁.tail (ε₁ e)) (D₁.head (ε₁ e)) s) =
              lineMap (D₂.tail (ε₂ e)) (D₂.head (ε₂ e)) (μ s) := by
  obtain ⟨η₁, hη₁, hplain⟩ := exists_isTracingMap_smallMove_plain hD N
  obtain ⟨η₂, hη₂, hsegs⟩ := exists_isotopy_segments D
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂,
    fun D₁ D₂ hD₁ hD₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂ => ?_⟩
  obtain ⟨ψ, F, hF, hends, hline⟩ := hplain D₁ D₂ hD₁ hD₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁
    (fun e => ⟨(hc₁ e).1.trans_le (min_le_left _ _), (hc₁ e).2.trans_le (min_le_left _ _)⟩)
    ho₂ hu₂
    (fun e => ⟨(hc₂ e).1.trans_le (min_le_left _ _), (hc₂ e).2.trans_le (min_le_left _ _)⟩)
  obtain ⟨θ, hθ⟩ := hsegs D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁
    (fun e => ⟨(hc₁ e).1.trans_le (min_le_right _ _), (hc₁ e).2.trans_le (min_le_right _ _)⟩)
    ho₂ hu₂
    (fun e => ⟨(hc₂ e).1.trans_le (min_le_right _ _), (hc₂ e).2.trans_le (min_le_right _ _)⟩)
  have h₁ := (splitParam_spec ε₁ σ₁ ho₁ hu₁).1
  have h₂ := (splitParam_spec ε₂ σ₂ ho₂ hu₂).1
  refine ⟨ψ, θ, F, hF, ?_, fun e => ⟨_, (strictMono_kinkMap (h₁ e) (h₂ e)).strictMonoOn _,
    (continuous_kinkMap _ _).continuousOn, kinkMap_zero (h₁ e), kinkMap_one (h₁ e), hθ e⟩⟩
  rintro x (⟨e', rfl⟩ | hx)
  · obtain ⟨e, rfl⟩ := ε₁.surjective e'
    have := hθ e 0 ⟨le_rfl, zero_le_one⟩
    rw [lineMap_apply_zero, kinkMap_zero (h₁ e), lineMap_apply_zero] at this
    exact (hends e).1.trans this.symm
  · simp only [plainSupport, mem_iUnion, mem_ofPred_eq, exists_prop] at hx
    obtain ⟨e', he', hx⟩ := hx
    obtain ⟨e, rfl⟩ := ε₁.surjective e'
    have he : D.IsPlain e := fun c =>
      ⟨fun h => (he' (σ₁ c)).1 (by rw [ho₁, h]), fun h => (he' (σ₁ c)).2 (by rw [hu₁, h])⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [hline e he s hs, hθ e s hs, splitParam_of_isPlain he, splitParam_of_isPlain he,
      kinkMap_self (by norm_num)]

end FloerLinks.SmallMove
