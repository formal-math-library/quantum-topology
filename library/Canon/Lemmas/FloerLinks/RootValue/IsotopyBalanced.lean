/-
Lemmas only: maps of isotopies of the plane are balanced.
-/
import Canon.Lemmas.FloerLinks.RootValue.LocalMatrices
import Canon.Lemmas.FloerLinks.TraceMatching.Colourings
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FloerLinks.TraceUnique

/-!
# Root powers of isotopies

A colouring of a trace is fixed by its bottom and every point of the top web lies over the bottom
web.  So between the oriented resolutions the monochrome colourings see only each other, with the
entry of a foam without decorations, and the map of an isotopy is balanced.

## Main results

* `FloerLinks.RootValue.exists_isRootBalanced_of_isTracingMap`.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.Monochrome

namespace FloerLinks.RootValue

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {ψ : PlaneIsotopy} {W : FoamBetween Γ Γ'}

/-- The facets of the trace of a thin web are thin and each reaches the bottom. -/
theorem thin_of_trace (hW : IsTraceFoam ψ W) (h1 : ∀ e, Γ.thickness e = 1) (hN : 0 < N) :
    (∀ g, W.thickness g = 1) ∧ ∀ g, ∃ e, W.toFoam.facet (W.bottomSide e).1 = g := by
  have P := Trace.polyhedron_of_isTraceFoam ψ hW
  have key : ∀ g, ∃ e, W.toFoam.facet (W.bottomSide e).1 = g ∧ W.thickness g = Γ.thickness e :=
    fun g => by
      obtain ⟨t, rfl⟩ := Quot.exists_rep g
      obtain ⟨e, he, -, hth⟩ := TraceMatching.exists_bottom_colour P
        (isColouring_monochrome (N := N) h1 ⟨0, hN⟩) t
      exact ⟨e, he.symm, hth⟩
  exact ⟨fun g => by obtain ⟨e, -, he⟩ := key g; rw [he, h1],
    fun g => (key g).imp fun e h => h.1⟩

/-- Monochrome above, monochrome below. -/
theorem bottomPigments_eq_monochrome (hW : IsTraceFoam ψ W) {a : Fin N}
    {y : Colouring N W.toFoam} (ht : W.topPigments y = monochrome a) :
    W.bottomPigments y = monochrome a := funext fun e => by
  have P := Trace.polyhedron_of_isTraceFoam ψ hW
  obtain ⟨hp, -, hv⟩ := TraceMatching.middle_not_mem_points (Γ := Γ) e
  obtain ⟨e', he'⟩ := Set.mem_iUnion.1 (show ψ.toFun 1 (Γ.segmentMiddle e) ∈ webSupport Γ' from
    TraceMatching.image_webSupport hW ▸ Set.mem_image_of_mem _ (Set.mem_iUnion.2 ⟨e, hp⟩))
  rw [← TraceMatching.topPigments_eq P y he' hv hp, ht]
  rfl

variable {D D' : DrawnDiagram} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

open Classical in
/-- **The map of an isotopy is balanced.** -/
theorem exists_isRootBalanced_of_isTracingMap {f : GradedChainMap N D D' 0}
    (h : IsTracingMap ψ σ f) : ∃ p, TangleMaps.IsRootBalanced p f := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact ⟨0, fun _ _ a => a.elim0⟩
  obtain ⟨hD, hD', -, hc⟩ := h
  obtain ⟨W, htr, hcomp⟩ := (hc (orientedState D) (orientedState D')).2 fun _ => rfl
  rw [show renumberSign σ (orientedState D) = 1 by simp [renumberSign, orientedState],
    one_smul] at hcomp
  have P := Trace.polyhedron_of_isTraceFoam ψ htr
  obtain ⟨hthin, hbot⟩ := thin_of_trace htr (thickness_orientedState hD) hN
  have hdec : ∀ g, W.decoration g = 1 := htr.1
  set p := (eulerChar W.vertex Finset.univ +
    (D'.resolution (orientedState D')).circlesOf Finset.univ -
      (D.resolution (orientedState D)).circlesOf Finset.univ) / 2
  refine ⟨p, fun hD hD' a => ?_⟩
  have n₀ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD a)
  have n₁ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD' a)
  have hentry : colourMatrix N W (monochrome a) (monochrome a) =
      TangleMaps.rootFactor p D D' a := by
    have e := colourMatrix_monochrome W hthin (fun g => Or.inl (hbot g))
      (isFillable_monochrome (N := N) hD a) (isFillable_monochrome (N := N) hD' a)
    rw [foamRoot_of_undecorated W hthin hdec] at e
    rw [TangleMaps.rootFactor]
    field_simp
    linear_combination e
  have hcol : ∀ γ, γ ≠ monochrome a → colourMatrix N W γ (monochrome a) = 0 := fun γ hne =>
    Finset.sum_eq_zero fun y hy => absurd (bottomPigments_eq_monochrome htr
      (Finset.mem_filter.1 hy).2.2) (by rw [(Finset.mem_filter.1 hy).2.1]; exact hne)
  have hrow : ∀ γ', γ' ≠ monochrome a → colourMatrix N W (monochrome a) γ' = 0 := fun γ' hne =>
    Finset.sum_eq_zero fun y hy => by
      obtain ⟨-, hb, ht⟩ := Finset.mem_filter.1 hy
      refine absurd ?_ hne
      rw [← ht, TraceMatching.eq_of_bottomPigments_eq P (y := y)
        (y' := singleColouring hthin a) (by rw [hb]; rfl)]
      rfl
  have hne₀ : ∀ r, D.stateDegree r = 0 → r ≠ orientedState D → ∀ v,
      stateVector N D' (orientedState D') (f.component r (orientedState D') v) (monochrome a) =
        0 := fun r _ hr v => by
    obtain ⟨c, hne⟩ : ∃ c, r c ≠ 0 := Function.ne_iff.1 hr
    rw [(hc r (orientedState D')).1 ⟨c, fun e => hne (Fin.ext e)⟩, LinearMap.zero_apply, map_zero]
    rfl
  refine ⟨?_, ?_⟩
  · refine carriesFunctional_of_rootValue a fun x => ?_
    have e := rootRatio_toFun_of_top (w := sphereRoot a ^ p) a hne₀ (fun v => ?_) x
    · rw [rootRatio_apply, rootRatio_apply] at e
      rw [TangleMaps.rootFactor]
      field_simp at e ⊢
      linear_combination e
    · rw [hcomp, stateVector_foamMap, Matrix.vecMul, dotProduct,
        Finset.sum_eq_single (monochrome a) (fun γ _ hne => by rw [hcol γ hne, mul_zero])
          (by simp), hentry, TangleMaps.rootFactor]
      field_simp
  · let M : ∀ r' : {r : D'.State // D'.stateDegree r = 0},
        Matrix (Fin (D.resolution (orientedState D)).numEdges → Finset (Fin N))
          (Fin (D'.resolution r'.1).numEdges → Finset (Fin N)) (RatFunInt N) :=
      Function.update (fun _ => 0) (orientedIndex D') (colourMatrix N W)
    refine carriesVector_of_entries hD hD' a M (fun r' y => ?_) (fun γ' => ?_) fun r' γ' hne => ?_
    · rw [toFun_apply f _ r'.2, Finset.sum_eq_single (orientedIndex D)
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, map_zero]) (by simp), Pi.single_eq_same]
      by_cases hr : r' = orientedIndex D'
      · subst hr
        rw [show M (orientedIndex D') = colourMatrix N W from Function.update_self ..]
        exact (congrArg _ (LinearMap.congr_fun hcomp y)).trans (stateVector_foamMap W y)
      · obtain ⟨c', hc'⟩ : ∃ c', r'.1 c' ≠ 0 :=
          Function.ne_iff.1 fun e => hr (Subtype.ext e)
        rw [show M r' = 0 from Function.update_of_ne hr .., Matrix.vecMul_zero,
          (hc (orientedState D) r'.1).1 ⟨σ.symm c', fun e => hc' (Fin.ext (by
            rw [σ.apply_symm_apply] at e; exact e.symm))⟩, LinearMap.zero_apply, map_zero]
    · rw [show M (orientedIndex D') = colourMatrix N W from Function.update_self ..]
      split_ifs with h
      · rw [← h, hentry]
      · exact hrow γ' fun e => h e.symm
    · rw [show M r' = 0 from Function.update_of_ne hne ..]
      rfl

end FloerLinks.RootValue
