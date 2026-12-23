/-
The markings before and after an F-move in a chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AddCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.Surface.TypeCompact
import Canon.FurtherTheorems.MaximalMarkings

/-!
# The markings before and after an F-move

The marking before an F-move in a chart has one round cut more than the marking after it, with its
lowest point marked.

## Main result

* `FurtherTheorems.MaximalMarkings.isDrawnCut_of_isDrawnBelow`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- A connected set which a chart carries into the closure of the inside of a round cut, and which
enters this inside, lies inside the cut. -/
theorem IsRoundCut.subset_closedBall {C : Set (Set S)} {V : Set S} (h : IsRoundCut R a b r)
    (hφ : IsPieceChart X C V R a φ) {s : Set ℂ} (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s)
    (hsU : φ '' s ⊆ closure (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)))
    (hne : (φ '' s ∩ φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)).Nonempty) :
    s ⊆ closedBall (b : ℂ) r := by
  have ho := BordismPresentation.isOpen_openHoledDisc R a
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hsc (closedBall (b : ℂ) r)
    ((openHoledDisc R a)ᶜ \ ball (b : ℂ) r) isClosed_closedBall
    (ho.isClosed_compl.sdiff isOpen_ball) (fun z hz => ?_) ?_).resolve_right fun hsF => ?_
  · by_contra hzF
    have hzb : z ∉ closedBall (b : ℂ) r := fun h => hzF (.inl h)
    have hzo : z ∈ openHoledDisc R a := by_contra fun h =>
      hzF (.inr ⟨h, fun h => hzb (ball_subset_closedBall h)⟩)
    obtain ⟨_, ⟨u, ⟨huo, hub⟩, rfl⟩, v, ⟨hvo, hvb⟩, e⟩ := mem_closure_iff.1
      (hsU (mem_image_of_mem φ hz)) _ (isOpen_image_of_isPieceChart hφ
        (ho.sdiff isClosed_closedBall) sdiff_subset) (mem_image_of_mem φ ⟨hzo, hzb⟩)
    exact hub (ball_subset_closedBall (hφ.2.1 hvo huo e ▸ hvb))
  · exact eq_empty_of_forall_notMem fun z hz =>
      hz.2.2.1 (h.subset (le_antisymm hz.2.1 (not_lt.1 hz.2.2.2)))
  · obtain ⟨_, ⟨z, hz, rfl⟩, hzU⟩ := hne
    exact (hsF hz).1 (mem_open_of_apply_mem hφ (hs hz) (image_mono inter_subset_left hzU))

/-- The marking before an F-move has one round cut more. -/
theorem isDrawnCut_of_isDrawnBelow {D : Set (Set ℂ)}
    (h : Marking.AgreeOutside (φ '' openHoledDisc R a) N M)
    (hN : IsDrawnBelow N R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ)
    (hM : IsDrawnBelow M R a ∅ D φ) : IsDrawnCut R a φ b r N M := by
  obtain ⟨⟨G, D', ha, hd, v, hv, hv', -, -⟩, -, hsub, hcN, heN⟩ := hN
  obtain ⟨-, hφ, -, hcM, heM⟩ := hM
  rw [image_empty] at hcM
  set O := φ '' openHoledDisc R a with hO
  have hM' : {c ∈ M.curves | ¬ c ⊆ O} = M.curves := sep_eq_self_iff_mem_true.2 fun c hc hcO =>
    hcM.subset ⟨hc, hcO⟩
  rw [hM'] at hφ
  have hc : N.curves = insert (φ '' sphere (b : ℂ) r) M.curves := by
    rw [image_singleton] at hcN
    rw [← hM', ← h.2.2.1, insert_eq, ← hcN]
    ext c
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hcirc : IsSimpleClosedCurve (φ '' sphere (b : ℂ) r) :=
    N.isSimpleClosedCurve _ (hc ▸ mem_insert _ _)
  have hr : 0 < r := not_le.1 fun h =>
    hcirc.infinite ((subsingleton_sphere (b : ℂ) h).image φ).finite
  have hb : IsRoundCut R a b r := ⟨ha, hd, hr, by simpa using hsub⟩
  have hlow : ∀ A ∈ seamsIn N.edges O, ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A :=
    fun A hA => (heN A hA).imp fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hpb : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos hr]
  suffices hp : φ (b - r * Complex.I) ∈ N.points by
    refine ⟨⟨⟨half_lt_of_vertex hv hv', ha, hd⟩, hφ, fun A hA => (heM A hA).imp fun s hs =>
      ⟨hs.1, hs.2.1, hs.2.2.1⟩⟩, hb, hc, ?_, h.2.2.2.2.1, hlow⟩
    have hMO : ∀ d ∈ M.curves, ∀ x ∈ d, x ∉ O := fun d hd x hx hxO =>
      (mem_region.1 (subset_region hφ.2.2.1 hxO)).2 d hd hx
    refine Subset.antisymm (fun x hx => ?_) (insert_subset hp fun x hx => ?_)
    · obtain ⟨d, hd, hxd⟩ := N.points_subset hx
      rcases hc.subset hd with rfl | hdM
      · exact .inl ((N.existsUnique_point _ hd).unique ⟨hx, hxd⟩ ⟨hp, mem_image_of_mem φ hpb⟩)
      · exact .inr (h.2.2.2.1.subset ⟨hx, hMO d hdM x hxd⟩).1
    · obtain ⟨d, hd, hxd⟩ := M.points_subset hx
      exact (h.2.2.2.1.superset ⟨hx, hMO d hd x hxd⟩).1
  -- the distinguished edge inside the cut leads to its lowest point
  have hU : IsCutComponent I N.curves (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)) :=
    hc ▸ (hb.isCutComponent_iff hφ).2 (.inr (.inl rfl))
  rcases isPieceStar N hU with
    ⟨R', a', _, _, ψ, ⟨ha', -, w, hw, hw', rfl, rfl⟩, hψ, hψU, -, hD'⟩ | ⟨hT, -⟩
  · have hA := hD'.superset (mem_image_of_mem _ (mem_singleton (segment ℝ w (-R' * Complex.I))))
    have hAe := N.distinguished_subset hA.1
    obtain ⟨s, hs, hsc, hsA, hsD⟩ := heN _ ⟨hAe, hA.2.mono (inter_subset_inter_right _
      (image_mono inter_subset_left))⟩
    have hsb := hb.subset_closedBall hφ (hs.trans inter_subset_left) hsc
      (hsA ▸ ((isPieceStar N hU).edges.2 _ ⟨hAe, hA.2⟩).2) (hsA ▸ hA.2)
    rcases hsD.1 hA.1 with hR | ⟨hs', -⟩
    · have := (hb.of_dist_le (hsb hR)).1
      rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at this
      exact absurd this (not_lt.2 (le_abs_self R))
    · obtain ⟨u, hu, e⟩ := hsA.subset (mem_image_of_mem φ hs')
      by_cases hu' : u = -R' * Complex.I
      · exact e ▸ hu' ▸ (hψ.2.2.2.2.2 (.inl rfl)).resolve_right fun hm =>
          (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ (hb.subset hpb)))).1
            (e ▸ hu' ▸ X.markedPoints_subset hm)
      · obtain ⟨z, hz, hzu⟩ := hψU.subset (mem_image_of_mem ψ
          (segment_sdiff_subset ha' hw hw' (.inl rfl) ⟨hu, hu'⟩))
        rw [e] at hzu
        exact absurd hz.2 (hφ.2.1 hz.1 (hb.subset hpb) hzu ▸ fun h => (mem_ball.1 h).ne hpb)
  -- the inside is not a closed sphere, as its closure contains the cut
  · have := X.t2Space
    have := hT.compactSpace
    have hsub := BordismPresentation.openHoledDisc_subset R a
    obtain ⟨z, hz, hzp⟩ := (isCompact_iff_compactSpace.2 this).isClosed.closure_subset
      (((hφ.1 _ (hsub (hb.subset hpb))).mono (inter_subset_left.trans hsub)).mem_closure_image
        ((BordismPresentation.isOpen_openHoledDisc R a).inter_closure
          ⟨hb.subset hpb, closure_ball (b : ℂ) hr.ne' ▸ sphere_subset_closedBall hpb⟩))
    exact absurd hz.2 (hφ.2.1 hz.1 (hb.subset hpb) hzp ▸ fun h => (mem_ball.1 h).ne hpb)

end FurtherTheorems.MaximalMarkings
