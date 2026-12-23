/-
The signed volumes of ideal tetrahedra given by homogeneous vectors, and of chains at such a vector.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CrossRatio
import Canon.Lemmas.Links2.Proofs.Hyperbolic.CycleVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume

/-!
# Volumes of ideal tetrahedra and of representations

`Canon.idealVolume w` is the Bloch–Wigner function of the cross-ratio of four points of the Riemann
sphere, given by homogeneous vectors, and `Canon.chainVolume c ρ v` is the sum of its values over
the simplices of a chain, with the vertices in the orbit of the point of `v`.  Officially they are
`Published2.StraightSimplex.signedVolume`, the hyperbolic volume of the simplex with its
orientation, and `Published2.ChainVolume.chainVolume`.  The orientations are opposite, so the first
volumes are minus the second ones.

## Main results

* `Published2.Links.IdealVolume.idealVolume_eq_neg`
* `Published2.Links.IdealVolume.chainVolume_eq_neg`
-/

open Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron Published2.LorentzModel
open Published2.StraightSimplex (signedVolume)
open Published2.Links.CrossRatio (point)
open Published2.Links.IdealSphere (toMinkowski toMinkowski_apply toMinkowski_formAction)
open Published2.Links.StraightVolume (formVector straightVolume_eq_neg)
open Published2.Links.ChainVolume (formVector_toMinkowski)
open scoped MatrixGroups OnePoint

namespace Published2.Links.IdealVolume

/-- Positive multiples of the vertices give the same signed volume. -/
theorem signedVolume_smul (v : Fin 4 → Fin 4 → ℝ) {c : Fin 4 → ℝ} (hc : ∀ i, 0 < c i) :
    signedVolume (fun i => c i • v i) = signedVolume v := by
  rw [← neg_inj, ← straightVolume_eq_neg, ← straightVolume_eq_neg]
  simp only [map_smul]
  exact straightVolume_smul hc

/-- The null form of homogeneous coordinates lies on the ray of their point at infinity. -/
theorem exists_toMinkowski_idealForm {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ toMinkowski (idealForm v) = c • KleinModel.idealPoint (point v hv) := by
  rw [point, OnePoint.equivProjectivization_symm_apply_mk]
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨Complex.normSq (v 0) / 2, half_pos (Complex.normSq_pos.2 h0), ?_⟩
    rw [if_pos h, toMinkowski_apply, idealForm_apply]
    ext i
    fin_cases i <;> simp [h, KleinModel.idealPoint]
  · obtain ⟨z, hz⟩ : ∃ z, z = (v 1)⁻¹ * v 0 := ⟨_, rfl⟩
    have hpos : 0 < Complex.normSq z + 1 :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos
    have hv' : v = v 1 • ![z, 1] := funext fun i => by
      fin_cases i <;> simp [hz, mul_inv_cancel_left₀ h]
    have e : toMinkowski (idealForm v) =
        Complex.normSq (v 1) • toMinkowski (idealForm ![z, 1]) := by
      rw [← map_smul, ← idealForm_smul, ← hv']
    have e' : KleinModel.idealPoint z = (Complex.normSq z + 1)⁻¹ • ![Complex.normSq z + 1, 2 * z.re,
      2 * z.im, Complex.normSq z - 1] := rfl
    refine ⟨Complex.normSq (v 1) * ((Complex.normSq z + 1) / 2),
      mul_pos (Complex.normSq_pos.2 h) (half_pos hpos), ?_⟩
    rw [if_neg h, ← hz, e, e', smul_smul, mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hpos.ne',
      mul_smul, toMinkowski_apply, idealForm_apply]
    congr 1
    ext i
    fin_cases i <;> simp <;> ring

/-- **Volumes of ideal tetrahedra.**  For four nonzero vectors the Bloch–Wigner function of the
cross-ratio of their points on the Riemann sphere is minus the official signed volume of the ideal
simplex with these vertices. -/
theorem idealVolume_eq_neg {w : Fin 4 → Fin 2 → ℂ} (hw : ∀ i, w i ≠ 0) :
    idealVolume w = -signedVolume fun i => KleinModel.idealPoint (point (w i) (hw i)) := by
  choose c hc h using fun i => exists_toMinkowski_idealForm (hw i)
  rw [← signedVolume_smul _ hc, ← straightVolume_eq_neg, idealVolume_eq_straightVolume]
  simp only [← h, formVector_toMinkowski]

/-- **Volumes of representations.**  For every integral chain of a group, every representation in
`SL(2, ℂ)` and every nonzero vector, the volume that the proofs attach to the chain is minus the
official volume, for the action by Möbius transformations and the point at infinity of the
vector. -/
theorem chainVolume_eq_neg {Γ : Type*} [Group Γ] (c : (Fin 4 → Γ) →₀ ℤ) (ρ : Γ →* SL(2, ℂ))
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    chainVolume c ρ v = -Published2.ChainVolume.chainVolume (Hyperbolic.moebius.comp ρ)
      (KleinModel.idealPoint (point v hv)) c := by
  obtain ⟨a, ha, h⟩ := exists_toMinkowski_idealForm hv
  have h1 := Published2.Links.ChainVolume.cycleVolume_eq_neg (Hyperbolic.moebius.comp ρ) c
    (idealForm v)
  have h2 : chainVolume c ρ v =
      cycleVolume (Hyperbolic.isometryGroupEquiv.toMonoidHom.comp (Hyperbolic.moebius.comp ρ)) c
        (idealForm v) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [idealVolume_eq_straightVolume, MonoidHom.comp_apply, ← congrMatrix_mulVec_idealForm,
      ← formAction_toIsometryEquiv, ← Hyperbolic.isometryGroupEquiv_moebius]
    rfl
  rw [h2, h1, h, Published2.ChainVolume.chainVolume, Published2.ChainVolume.chainVolume]
  simp only [map_smul, signedVolume_smul _ fun _ => ha]

end Published2.Links.IdealVolume
