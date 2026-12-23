/-
One module for a diagram before and after a slide inside the tip of a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Elimination
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Swap
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Reading
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RigidElimination

/-!
# Slides inside the tip of a finger keep the module

When two nice diagrams are read on a map before and after a slide inside the tip of a finger, the
new generators are eliminated in pairs, so one module serves both diagrams.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.haveNearModule`: slides of β-circles.
* `FurtherProofs.BorderedSlides.IsTipSite.haveNearModule_swap`: slides of α-curves.
-/

open Function Set BorderedFloer Canon.Floer.Heegaard FloerTheory.BorderedPairing
open FurtherProofs.BorderedInvariance

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {M : SquareMap} {ι κ : Type} {C : Curves M ι κ}
  {t e : M.Dart}

variable [NeZero k] {D D' : AnalyticBorderedDiagram Z} (L : AnalyticBorderedDiagram Z.reverse)
  (hn : Gluing.IsNiceBordered D) (hn' : Gluing.IsNiceBordered D')
  (hD : D.IsProvinciallyAdmissible) (hD' : D'.IsProvinciallyAdmissible)
  (hs : IsTipSite C t e) (hsign : dartSign e = -1) {z : Fin (4 * k + 1) → M.Dart}
include L hn hn' hD hD' hsign

/-- **One module serves a diagram before and after a slide** inside the tip of a finger, when the
generators and the rigid domains of both are those of the map. -/
theorem IsTipSite.haveNearModule_of_ncard (hz : ∀ j, z j ∉ C.free)
    (g : D.Generator ≃ {X // IsTuple C X})
    (g' : D'.Generator ≃ {X // IsTuple (slidCurves hs.canSlide C) X})
    (hnil : ∀ x y, (rigidDomains D x y []).ncard = (rigid C.free z 0 4 (g x).1 (g y).1).ncard)
    (hnil' : ∀ x y, (rigidDomains D' x y []).ncard = (rigid (slidCurves hs.canSlide C).free
      (fun j => oldDart hs.canSlide (z j)) 0 4 (g' x).1 (g' y).1).ncard)
    (hone : ∀ x y, ∀ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 → (rigidDomains D x y [{c}]).ncard =
      (rigid C.free z (fun j => (sectorProfile [{c}] j : ℤ)) 2 (g x).1 (g y).1).ncard)
    (hone' : ∀ x y, ∀ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 →
      (rigidDomains D' x y [{c}]).ncard = (rigid (slidCurves hs.canSlide C).free
        (fun j => oldDart hs.canSlide (z j)) (fun j => (sectorProfile [{c}] j : ℤ)) 2 (g' x).1
          (g' y).1).ncard)
    (hocc : ∀ x x', (slidCurves hs.canSlide C).labels (g' x').1 = C.labels (g x).1 →
      D'.occupied x' = D.occupied x) : HaveNearModule D D' := by
  obtain ⟨P, _, σ, φ, r, hσ, hφ, hN⟩ := hs.exists_elimination hsign
  obtain ⟨hd, ht, hz, h₁, h₂, hc⟩ := hN z hz
  have hnil₂ : ∀ F G, rigidCount D' (g'.symm F) (g'.symm G) [] = domainCount
      (slidCurves hs.canSlide C).free (fun j => oldDart hs.canSlide (z j)) 0 4 F.1 G.1 :=
    fun F G => by rw [rigidCount, hnil', g'.apply_symm_apply, g'.apply_symm_apply, domainCount]
  have hone₂ : ∀ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 → ∀ F G,
      rigidCount D' (g'.symm F) (g'.symm G) [{c}] = domainCount (slidCurves hs.canSlide C).free
        (fun j => oldDart hs.canSlide (z j)) (fun j => (sectorProfile [{c}] j : ℤ)) 2 F.1 G.1 :=
    fun c hc F G => by
      rw [rigidCount, hone' _ _ _ hc, g'.apply_symm_apply, g'.apply_symm_apply, domainCount]
  have hg : ∀ {F x}, (slidCurves hs.canSlide C).labels F.1 = C.labels (g x).1 →
      D'.occupied (g'.symm F) = D.occupied x := fun {F x} h =>
    hocc _ _ ((g'.apply_symm_apply F).symm ▸ h)
  refine HaveNearModule.of_elimination L hn hn' hD hD'
    (g'.trans (σ.trans ((g.symm.sumCongr (.refl P)).sumCongr (.refl P))))
    (fun x p => φ (g x) p) r (fun x => hg (hσ (g x))) (fun x p hp => hg (hφ (g x) p hp))
    (fun p => (hnil₂ _ _).trans (hd p)) (fun p q h => ht p q fun h' => h ((hnil₂ _ _).trans h'))
    (fun x q => (hnil₂ _ _).trans ((hz (g x) q).trans
      (Finset.sum_congr rfl fun p _ => congrArg (φ (g x) p * ·) (hnil₂ _ _).symm)))
    (fun c hc x q => (hone₂ c hc.1 _ _).trans (h₁ _ (g x) q))
    (fun c hc p q => (hone₂ c hc.1 _ _).trans (h₂ _ p q)) ?_
  rintro _ (rfl | ⟨c, hc', rfl⟩) x y
  · rw [rigidCount, hnil]
    refine (hc 0 4 le_rfl (g x) (g y)).trans (congrArg₂ (· + ·) (hnil₂ _ _).symm ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (φ (g x) p * ·) (hnil₂ _ _).symm
  · rw [rigidCount, hone _ _ _ hc'.1]
    refine (hc _ 2 (by norm_num) (g x) (g y)).trans
      (congrArg₂ (· + ·) (hone₂ _ hc'.1 _ _).symm ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (φ (g x) p * ·) (hone₂ _ hc'.1 _ _).symm

/-- **A slide of a β-circle** inside the tip of a finger keeps the module. -/
theorem IsTipSite.haveNearModule {g : D.Generator ≃ {X // IsTuple C X}} {a : Fin (2 * k) → ι}
    (h : IsReading D C g a z) {g' : D'.Generator ≃ {X // IsTuple (slidCurves hs.canSlide C) X}}
    (h' : IsReading D' (slidCurves hs.canSlide C) g' a fun j => oldDart hs.canSlide (z j)) :
    HaveNearModule D D' :=
  hs.haveNearModule_of_ncard L hn hn' hD hD' hsign h.notMem_free g g' h.ncard_nil h'.ncard_nil
    h.ncard_singleton h'.ncard_singleton fun x x' e => Finset.ext fun i => by
      rw [h.mem_occupied_iff, h'.mem_occupied_iff]
      exact iff_of_eq (congrArg (a i ∈ ·) (congrArg Prod.fst e))

omit [NeZero k] L hn hn' hD hD' hsign in
/-- The generators on the exchanged curves. -/
def swapTuples (C : Curves M ι κ) : {X // IsTuple C.swap X} ≃ {X // IsTuple C X} :=
  Equiv.subtypeEquivRight fun _ => isTuple_swap

/-- **A slide of an α-curve** inside the tip of a finger keeps the module. -/
theorem IsTipSite.haveNearModule_swap {g : D.Generator ≃ {X // IsTuple C.swap X}}
    {a : Fin (2 * k) → κ} (h : IsReading D C.swap g a z)
    {g' : D'.Generator ≃ {X // IsTuple (slidCurves hs.canSlide C).swap X}}
    (h' : IsReading D' (slidCurves hs.canSlide C).swap g' a fun j => oldDart hs.canSlide (z j)) :
    HaveNearModule D D' :=
  hs.haveNearModule_of_ncard L hn hn' hD hD' hsign h.notMem_free (g.trans (swapTuples C))
    (g'.trans (swapTuples _))
    (fun x y => (h.ncard_nil x y).trans (congrArg Set.ncard (rigid_swap ..)))
    (fun x y => (h'.ncard_nil x y).trans (congrArg Set.ncard (rigid_swap ..)))
    (fun x y c hc => (h.ncard_singleton x y c hc).trans (congrArg Set.ncard (rigid_swap ..)))
    (fun x y c hc => (h'.ncard_singleton x y c hc).trans (congrArg Set.ncard (rigid_swap ..)))
    fun x x' e => Finset.ext fun i => by
      rw [h.mem_occupied_iff, h'.mem_occupied_iff]
      exact iff_of_eq (congrArg (a i ∈ ·) (congrArg Prod.snd e))

end FurtherProofs.BorderedSlides
