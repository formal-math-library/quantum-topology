import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Pushforward
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Turns

/-!
# Data for an inverse

The inverse `t` of a diffeomorphism `s` in general position carries the standard system to the one
moved by `t` and the one moved by `s` to the standard one.  It carries the data of a generator to
data of its image, with the two orientations interchanged.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsGeneral.symm`: the position.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.IsPairData.symm`: the data.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField SymmetricProductSpace

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The inverse keeps the basepoint. -/
theorem symm_base (hs : s ∈ M.fixedGroup) : s.symm M.base = M.base :=
  (symm_mem_fixedGroup hs).2 (mem_of_mem_nhds M.disc_mem)

/-- The inverse carries the moved circles to the standard ones. -/
theorem symm_comp_movedCircle : (fun k => s.symm ∘ M.movedCircle s k) = M.circle :=
  funext fun _ => funext fun _ => s.symm_apply_apply _

/-- It carries oriented moved circles to oriented standard ones. -/
theorem symm_comp_orient_movedCircle (ε : Fin n → Bool) :
    (fun k => s.symm ∘ orient ε (M.movedCircle s) k) = orient ε M.circle :=
  funext fun _ => funext fun _ => s.symm_apply_apply _

/-- It carries the moved tether to the standard one. -/
theorem map_symm_movedTether (ε : Fin n → Bool) :
    (M.movedTether s ε).map s.symm = M.tether ε := by
  simp only [Tether.map, movedTether, tether, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single]
  congr 2
  funext k
  exact congrArg (Finsupp.single · (1 : ℚ)) (funext fun _ => s.symm_apply_apply _)

/-- It carries the standard tether to the moved one of the inverse. -/
theorem map_symm_tether (ε : Fin n → Bool) :
    (M.tether ε).map s.symm = M.movedTether s.symm ε := by
  simp only [Tether.map, movedTether, tether, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single]

/-- **The inverse is in general position.** -/
theorem IsGeneral.symm (hs : M.IsGeneral s) : M.IsGeneral s.symm where
  mem := symm_mem_fixedGroup hs.mem
  transverse i j u v e := by
    have h := MOV.crosses_symm (MOV.crosses_comp s.symm
      (fun k => (M.circle_attaching.1 k).contMDiff)
      (fun k => s.contMDiff.comp (M.circle_attaching.1 k).contMDiff :
        ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (M.movedCircle s k))
      (SmallTranslate.crosses_of_isTransversePair hs.transverse))
    change Crosses (fun k => s.symm ∘ M.movedCircle s k) (M.movedCircle s.symm) at h
    rw [symm_comp_movedCircle] at h
    exact SmallTranslate.crossingSign_ne_zero (h i j u v e)
  base_off i j := by
    have h := hs.moved_off i j
    simp only [mem_union, mem_range, movedCircle, comp_apply, not_or, not_exists] at h ⊢
    exact ⟨fun t e => h.1 t (by rw [← e, s.apply_symm_apply]),
      fun t e => h.2 t (by rw [← e, s.apply_symm_apply])⟩
  moved_off i j := by
    have h := hs.base_off i j
    simp only [mem_union, mem_range, movedCircle, comp_apply, not_or, not_exists] at h ⊢
    exact ⟨fun t e => h.1 t (by rw [e, s.apply_symm_apply]),
      fun t e => h.2 t (by rw [e, s.apply_symm_apply])⟩

variable {p : Fin n → M.Surface}

/-- **The corners of the inverse** are the images of the corners. -/
theorem cornerSet_symm (hs : s ∈ M.fixedGroup) :
    s.symm '' M.cornerSet s (SymmetricProductSpace.mk p) =
      M.cornerSet s.symm (SymmetricProductSpace.mk (s.symm ∘ p)) := by
  have hp : ∀ {f : Fin n → M.Surface},
      {q | q ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk f)} = range f :=
    fun {f} => Set.ext fun q => SymmetricProductSpace.mem_points_mk
  simp only [cornerSet, hp, image_insert_eq, image_union, ← range_comp, symm_base hs]
  congr 2
  rw [union_comm]
  exact congrArg₂ (· ∪ ·) (congrArg range (funext fun k => s.symm_apply_apply _)) rfl

variable {ε ε' : Fin n → Bool} {I : IndexData M.Surface}

/-- **The data for the inverse.** -/
theorem IsPairData.symm (hs : s ∈ M.fixedGroup)
    (h : M.IsPairData s (SymmetricProductSpace.mk p) ε ε' I) :
    M.IsPairData s.symm (SymmetricProductSpace.mk (s.symm ∘ p)) ε' ε (I.conjugate s.symm) := by
  have hdet := fun q => (symm_mem_fixedGroup hs).1 q (mem_univ q)
  have hW := cornerSet_symm (p := p) hs
  have hz := symm_base hs
  have hfix := M.isFixedNearZeros (symm_mem_fixedGroup hs)
  have hI := h.index.conjugate s.symm
  have hA := h.standard.conjugate s.symm hdet
    (isCurveFamily_orient (M.isCurveFamily_movedCircle s.symm) ε)
    fun k t => h.sect_eq ▸ hfix.apply_ne_zero (h.sect_eq ▸ h.standard.sect_ne_zero k t)
  have hB := h.moved.conjugate s.symm hdet
    (symm_comp_orient_movedCircle (s := s) ε' ▸
      isCurveFamily_orient M.circle_attaching.isCurveFamily ε')
    fun k t => h.sect_eq ▸ hfix.apply_ne_zero (h.sect_eq ▸ h.moved.sect_ne_zero k t)
  have hτ := h.tether.conjugate s.symm
  have hτ' := h.moved_tether.conjugate s.symm
  rw [hW, hz] at hI hA hB hτ hτ'
  rw [symm_comp_orient_movedCircle] at hB hτ'
  rw [map_symm_movedTether] at hτ'
  rw [map_symm_tether] at hτ
  refine ⟨hI, h.sect_eq, h.zeros_eq, h.sign_eq, hB, hA, hτ', hτ, ?_⟩
  have e := I.conjugate_field s.symm M.base
  rw [hz, (eventuallyEq_base (symm_mem_fixedGroup hs)).mfderiv_eq, mfderiv_id] at e
  rw [e]
  exact h.stem_side

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
