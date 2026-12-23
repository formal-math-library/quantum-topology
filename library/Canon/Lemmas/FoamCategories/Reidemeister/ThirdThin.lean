/-
The maps of a third move agree between the resolutions without thick edges.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThinPairs

/-!
# Maps of a third move without thick edges

Between resolutions without thick edges in the disc the maps of a third move, there and back, are
one integer, which the value at one pigment shows not to be zero.  So two maps of a third move agree
there, and each colouring is joined to one.

* `FoamCat.component_eq_of_isThinPair`: **two maps of a third move agree there.**
* `FoamCat.exists_entry_of_isThinPair`: every colouring is joined to one.
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks FloerLinks.RootValue FloerLinks.Monochrome

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N m : ℕ} {E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {f f' : GradedChainMap N E E' 0}

/-- A map between diagrams with three crossings in the disc is that of a third move, made of pieces,
and no strand closes up in the disc in any resolution. -/
theorem IsReidemeisterMap.exists_thirdPieces (hE : E.numCrossings = m + 3)
    (hE' : E'.numCrossings = m + 3) (h : IsReidemeisterMap U f) :
    AgreeOutside E E' U m ∧ (∃ tf, IsLocalMapWith U m tf f) ∧
      (∀ r, IsRankedInside U (E.resolution r)) ∧ ∀ s, IsRankedInside U (E'.resolution s) := by
  have ranked : ∀ {D D' : DrawnDiagram} {g : GradedChainMap N D D' 0}, AgreeOutside D D' U m →
      IsMoveShape D U m 3 3 → IsMoveShape D' U m 3 3 → IsNormalized U m True g →
      (∀ r, IsRankedInside U (D.resolution r)) ∧ ∀ s, IsRankedInside U (D'.resolution s) :=
    fun hA hs hs' hn => by
      obtain ⟨T, W, hT, hW, -⟩ := exists_foam_of_isNormalized hn
      exact ⟨fun r => isRankedInside_of_thirdMove hA.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.2.1 hs
          (fun e => exists_linked_bottom_of_through hA.1 hW hT
            (thickness_orientedState hA.2.2.2.1) e) r,
        fun s => isRankedInside_of_thirdMove hA.1 hA.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.2.1 hs'
          (fun e => exists_linked_top_of_through hA.1 hW hT
            (thickness_orientedState hA.2.2.2.2.1) e) s⟩
  obtain ⟨n, a, k, k', g, tf, tg, hA, hk, hs, hs', hf, -, -, -, hn⟩ := h.exists_pieces
  have e := hs.1
  have e' := hs'.1
  obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 3 ∧ k = 3 ∧ k' = 3 ∧ n = m := by
    rcases hk with q | q | q | q | q <;> omega
  rw [show ((3 : ℕ) = 3) = True from eq_self 3] at hn
  refine ⟨hA, ⟨tf, hf⟩, ?_⟩
  rcases hn with hn | hn
  · exact ranked hA hs hs' hn.2
  · exact (ranked hA.symm hs' hs hn.2).symm

/-- **There and back without thick edges** the maps of a third move are one integer, not zero. -/
theorem exists_int_of_isReidemeisterMap (hN : 2 ≤ N) (hE : E.numCrossings = m + 3)
    (hE' : E'.numCrossings = m + 3) (hf : IsReidemeisterMap U f) {g : GradedChainMap N E' E 0}
    (hg : IsReidemeisterMap U g) : ∃ z : ℤ, z ≠ 0 ∧ ∀ (r : E.State) (s : E'.State),
      IsThinPair m r s → g.component s r ∘ₗ f.component r s = z • LinearMap.id := by
  classical
  obtain ⟨hA, ⟨tf, hfl⟩, hr, hs⟩ := hf.exists_thirdPieces hE hE'
  obtain ⟨-, ⟨tg, hgl⟩, -⟩ := hg.exists_thirdPieces hE' hE
  obtain ⟨z, hz⟩ := exists_int_of_isThinPair hA hfl hgl hN fun r _ => hr r
  have hu := hA.2.2.2.1
  have hu' := hA.2.2.2.2.1
  refine ⟨z, ?_, hz⟩
  rintro rfl
  let a : Fin N := ⟨0, by omega⟩
  have hf₀ := (monochrome_entry hN hu hu' hf hf a).1
  have hg₀ := (monochrome_entry hN hu' hu hg hg a).1
  have e := congrFun (congrFun (congrArg Sweep.mapEntries (hz _ _ isThinPair_orientedState))
    (monochromeColouring hu a)) (monochromeColouring hu a)
  rw [zero_smul, Sweep.mapEntries_zero, Sweep.mapEntries_comp, Matrix.mul_apply,
    Finset.sum_eq_single (monochromeColouring hu' a) (fun δ _ hδ => ?_)
      fun h => absurd (Finset.mem_univ _) h] at e
  · exact mul_ne_zero hf₀ hg₀ e
  by_contra h
  obtain ⟨-, c₁⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA hfl
    (x := ⟨_, monochromeColouring hu a⟩) (y := ⟨_, δ⟩) (left_ne_zero_of_mul h)
  obtain ⟨o₂, c₂⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA.symm hgl
    (x := ⟨_, monochromeColouring hu' a⟩) (y := ⟨_, monochromeColouring hu a⟩) hg₀
  exact hδ (Subtype.ext (Locality.colours_eq_of_ranked
    (not_isVertex_of_isThinFrom hA.symm fun _ _ => rfl) (hs _)
    (Finset.mem_filter.1 (monochromeColouring hu' a).2).2 (Finset.mem_filter.1 δ.2).2
    (FurtherTheory.sameOuterColours_trans hA.symm o₂ c₂ c₁)).symm)

/-- **Two maps of a third move agree without thick edges.** -/
theorem component_eq_of_isThinPair (hN : 2 ≤ N) (hE : E.numCrossings = m + 3)
    (hE' : E'.numCrossings = m + 3) (hf : IsReidemeisterMap U f) (hf' : IsReidemeisterMap U f')
    {r : E.State} {s : E'.State} (h : IsThinPair m r s) :
    f'.component r s = f.component r s := by
  obtain ⟨g, hg, -⟩ := hf.exists_inverse
  obtain ⟨w, hw, hw'⟩ := exists_int_of_isReidemeisterMap hN hE' hE hg hf
  obtain ⟨z, -, hz⟩ := exists_int_of_isReidemeisterMap hN hE hE' hf' hg
  have key : ∀ {r s}, IsThinPair m r s → w • f'.component r s = z • f.component r s :=
    fun {r s} h => by
      rw [← LinearMap.id_comp (f'.component r s), ← LinearMap.smul_comp, ← hw' s r h.symm,
        LinearMap.comp_assoc, hz r s h, LinearMap.comp_smul, LinearMap.comp_id]
  obtain ⟨hA, -⟩ := hf.exists_thirdPieces hE hE'
  let a : Fin N := ⟨0, by omega⟩
  obtain ⟨hne, he⟩ := monochrome_entry hN hA.2.2.2.1 hA.2.2.2.2.1 hf hf' a
  have cancel : ∀ {r s} {γ γ'}, IsThinPair m r s →
      (w : RatFunInt N) * Sweep.mapEntries (f'.component r s) γ γ' =
        z * Sweep.mapEntries (f.component r s) γ γ' := fun {r s γ γ'} h => by
    have e := congrFun (congrFun (congrArg Sweep.mapEntries (key h)) γ) γ'
    rwa [Sweep.mapEntries_zsmul, Sweep.mapEntries_zsmul, Matrix.smul_apply, Matrix.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul] at e
  have e := cancel (γ := monochromeColouring hA.2.2.2.1 a)
    (γ' := monochromeColouring hA.2.2.2.2.1 a) isThinPair_orientedState
  rw [he] at e
  obtain rfl : w = z := by exact_mod_cast mul_right_cancel₀ hne e
  exact mapEntries_injective fun γ γ' =>
    mul_left_cancel₀ (by exact_mod_cast hw) (cancel h)

/-- **Every colouring is joined to one** without thick edges, on either side. -/
theorem exists_entry_of_isThinPair (hN : 2 ≤ N) (hE : E.numCrossings = m + 3)
    (hE' : E'.numCrossings = m + 3) (hf : IsReidemeisterMap U f) {r : E.State} {s : E'.State}
    (h : IsThinPair m r s) : (∀ γ, ∃ δ, Sweep.mapEntries (f.component r s) γ δ ≠ 0) ∧
      ∀ δ, ∃ γ, Sweep.mapEntries (f.component r s) γ δ ≠ 0 := by
  classical
  obtain ⟨g, hg, -⟩ := hf.exists_inverse
  constructor <;> intro γ
  · obtain ⟨z, hz, e⟩ := exists_int_of_isReidemeisterMap hN hE hE' hf hg
    have e := congrFun (congrFun (congrArg Sweep.mapEntries (e r s h)) γ) γ
    rw [Sweep.mapEntries_comp, Matrix.mul_apply, Sweep.mapEntries_zsmul, Sweep.mapEntries_id,
      Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one] at e
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne (by exact_mod_cast hz))
    exact ⟨δ, left_ne_zero_of_mul hδ⟩
  · obtain ⟨z, hz, e⟩ := exists_int_of_isReidemeisterMap hN hE' hE hg hf
    have e := congrFun (congrFun (congrArg Sweep.mapEntries (e s r h.symm)) γ) γ
    rw [Sweep.mapEntries_comp, Matrix.mul_apply, Sweep.mapEntries_zsmul, Sweep.mapEntries_id,
      Matrix.smul_apply, Matrix.one_apply_eq, zsmul_eq_mul, mul_one] at e
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne (by exact_mod_cast hz))
    exact ⟨δ, right_ne_zero_of_mul hδ⟩

end FoamCat
