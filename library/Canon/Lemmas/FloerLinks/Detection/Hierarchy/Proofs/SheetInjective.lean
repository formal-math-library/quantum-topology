/-
Lemmas only: a sheet whose rim spans no disc has no compressing loop.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetInjective

/-!
# Sheets without discs at the rim

The variant of `Canon.Sutured.Piece.IsSheet.injective_fundamentalGroup_sheet` for pieces that may
have no sutures, such as the exterior of a link: in place of tautness, sutures and normal rim it
asks that no circle of the rim off the sutures spans a disc in the piece, which is all that the
last step of that proof uses.

## Main results

* `FloerLinks.Detection.injective_fundamentalGroup_sheet_of_discs`
* `FloerLinks.Detection.injective_fundamentalGroup_sheet_of_not_disc`
-/

open private nullhomotopic_of_high_disc from Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetInjective

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- The open sheet of a sheet is injective on fundamental groups into the open piece, when no circle
of the rim off the sutures spans a disc in the piece and the parts of the edges of its children are
incompressible. -/
theorem injective_fundamentalGroup_sheet_of_discs (hφ : P.IsSheet φ)
    (hrim : ∀ g : ℂ → N, ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) P.side →
      InjOn g (sphere 0 1) → g '' sphere 0 1 ⊆ P.rim φ ∩ {x | P.sign x ≠ 0} → False)
    (hc : ∀ Q, P.IsChild φ Q → ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) Q.side → InjOn f (sphere 0 1) →
        MapsTo f (sphere 0 1) (Q.edge \ Q.sutures) → ∃ D, IsDiscMap D ∧
          MapsTo D (closedBall 0 1) (Q.edge \ Q.sutures) ∧ D '' sphere 0 1 = f '' sphere 0 1)
    (a : {y | 0 < P.height y ∧ φ y = 1}) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a) := by
  by_contra ha
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨t, E, l, ht0, hE, hEm, hl, hln, hEl⟩ := hφ.exists_sideDisc C ha
  obtain ⟨c, ε, f, hB, hf, hfm, hfi, hfl⟩ := B.exists_disc_cut hφ ht0 hE hEm hl hEl
  have hc0 := hB.height_pos
  -- the disc lies in a child
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hB.admissible (hfm h0).1
  have hfQ : MapsTo f (closedBall 0 1) Q.side := fun z hz => hQs.ge <|
    ((convex_closedBall _ _).isPreconnected.image f hf).subset_connectedComponentIn
      (mem_image_of_mem f h0) (by rintro _ ⟨w, hw, rfl⟩; exact (hfm hw).1) (mem_image_of_mem f hz)
  have hfrim : MapsTo f (sphere 0 1) (Q.edge \ Q.sutures) := fun z hz => by
    obtain ⟨s, hts, hb, hz0⟩ := hfl ⟨z, hz⟩
    have hh : c / 2 ≤ P.height (f z) := by
      linarith [(hfm (sphere_subset_closedBall hz)).2]
    refine ⟨hQ.edge_eq.ge ⟨hfQ (sphere_subset_closedBall hz), hz0⟩, fun hsut => ?_⟩
    have hne := (hB.toIsThin.near_sheet hφ hz0 hh).2.2.2.2
    obtain ⟨h1, h2⟩ := hB.toIsThin.cutSign_pos_iff_im hφ hz0 hh
    rw [(hQ.sutures_eq.le hsut).2, lt_self_iff_false, false_iff] at h1 h2
    exact hne (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  -- so its rim bounds a disc in the edge of the child off the sutures
  obtain ⟨D, hD, hDm, hDrim⟩ := hc Q ⟨ε, hQ⟩ f hf hfQ hfi hfrim
  set K := D '' closedBall (0 : ℂ) 1
  have hDZ : K ⊆ {z | P.cutHeight φ ε z = 0} \ {z | P.cutSign φ z = 0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hQ.edge_eq.le (hDm hz).1).2, fun h => (hDm hz).2 (hQ.sutures_eq.ge ⟨(hDm hz).1, h⟩)⟩
  have hfD : ∀ w : Circle, f w ∈ K := fun w => image_mono sphere_subset_closedBall
    (hDrim.ge (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 (Circle.norm_coe w))))
  by_cases hhigh : ∀ z ∈ K, c / 2 ≤ P.height z
  · exact hln (nullhomotopic_of_high_disc hφ hB hD hDZ hhigh ht0 l
      (hf.mono sphere_subset_closedBall) hfD fun w => let ⟨s, h1, h2, _⟩ := hfl w; ⟨s, h1, h2⟩)
  push Not at hhigh
  obtain ⟨y, hy, hylow⟩ := hhigh
  obtain ⟨z, hzK, hz⟩ := hD.isPreconnected_image.intermediate_value hy (hfD 1)
    P.continuous_height.continuousOn (show c / 2 ∈ Icc (P.height y) (P.height (f (1 : Circle))) from
      ⟨hylow.le, by linarith [(hfm (mem_closedBall_zero_iff.2 (Circle.norm_coe 1).le)).2]⟩)
  -- below the height the disc is closed off, as its rim is above
  have habs : ∀ {S}, IsPreconnected S → S ⊆ {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c} →
      (S ∩ K).Nonempty → S ⊆ K := fun {S} hS hSZ ⟨x, hxS, hxK⟩ => by
    obtain ⟨u, hu, rfl⟩ := hxK
    have hSe : S ⊆ Q.edge := by
      have hxQ : D u ∈ connectedComponentIn {y | 0 ≤ P.cutHeight φ ε y} (f 0) :=
        hQs.le (hDm hu).1.ge
      intro y hy
      refine hQ.edge_eq.ge ⟨hQs.ge ?_, (hSZ hy).1⟩
      rw [connectedComponentIn_eq hxQ]
      exact hS.subset_connectedComponentIn hxS (fun w hw => (hSZ hw).1.ge) hy
    rcases hD.subset_or_disjoint_of_disjoint_rim Q.hasPlaneCharts_edge (fun v hv => (hDm hv).1)
      hS hSe (disjoint_left.2 fun w hwS hwD => by
        obtain ⟨v, hv, rfl⟩ := hDrim.le hwD
        linarith [(hSZ hwS).2, (hfm (sphere_subset_closedBall hv)).2]) with h | h
    · exact h.trans (image_mono ball_subset_closedBall)
    · exact absurd (mem_image_of_mem D hu) (disjoint_left.1 h hxS)
  -- and gives a circle of the rim that bounds a disc in the edge off the sutures
  obtain ⟨g, hg, hgs, hgi, hgr⟩ := hB.toIsThin.exists_disc_of_disc hφ hD hDZ habs hzK hz
  exact hrim g hg hgs hgi hgr

/-- The open sheet of a sheet with taut children with sutures is injective on fundamental groups
into the open piece, when no circle of the rim off the sutures spans a disc in the piece. -/
theorem injective_fundamentalGroup_sheet_of_not_disc (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ)
    (hrim : ∀ g : ℂ → N, ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) P.side →
      InjOn g (sphere 0 1) → g '' sphere 0 1 ⊆ P.rim φ ∩ {x | P.sign x ≠ 0} → False)
    (hc : ∀ Q, P.IsChild φ Q → Q.IsTaut) (hcs : ∀ Q, P.IsChild φ Q → Q.sutures.Nonempty)
    (a : {y | 0 < P.height y ∧ φ y = 1}) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a) :=
  injective_fundamentalGroup_sheet_of_discs hφ hrim (fun Q hQ _ hf hfQ hfi hfr =>
    (hc Q hQ).exists_disc_edge hN (hcs Q hQ) hf hfQ hfi hfr) a

end FloerLinks.Detection

end
