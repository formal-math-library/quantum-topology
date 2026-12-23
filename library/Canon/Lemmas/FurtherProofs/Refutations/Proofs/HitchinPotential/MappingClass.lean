/-
The Ricci potentials of the moduli space of rank and genus two and the mapping classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Exists
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConePotential
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeTwist
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.Formula

/-!
# Ricci potentials and mapping classes

A mapping class acts on the moduli space of flat `SU(2)`-connections in genus two, and carries the
complex structure of a point of Teichmüller space to that of the moved point.  So it carries the
Ricci potential of the one to that of the other, up to a constant: the potentials are densities of
homogeneous coordinates, and the mapping class changes these by a matrix.

## Main results

* `FurtherProofs.exists_coneDensity_eq_add`: densities of homogeneous coordinates that a matrix
  relates.
* `FurtherProofs.exists_potential_precompModuli`: the potentials and the mapping classes.
-/

open FurtherTheory.Faithful FlatConnection Matrix FurtherNotions.HitchinOperator QuantumRep.SUn
open scoped ComplexConjugate Manifold MatrixGroups

noncomputable section

namespace FurtherProofs

section Density

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V V' : Set (EuclideanSpace ℝ (Fin N))} {Z Z' : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q q' : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  {y y' : EuclideanSpace ℝ (Fin N)}

/-- When a matrix relates the homogeneous coordinates of two complex structures along a map of the
moduli space, their densities agree along this map up to a constant. -/
theorem exists_coneDensity_eq_add (hF : IsHitchinFrame Q C V Z q) (hy : y ∈ V)
    (hF' : IsHitchinFrame Q C V' Z' q') (hy' : y' ∈ V') (hm : moduliDim g n + 2 = 2 * m)
    {φ : IrrTotal Q → IrrTotal Q} {f : irreducibleModuli g n d → irreducibleModuli g n d}
    (hf : ∀ p, Q.projIrr (φ p) = f (Q.projIrr p)) {B : Matrix (Fin m) (Fin m) ℂ}
    (hB : ∀ p, Z' y' (φ p).1 = B *ᵥ Z y p.1) :
    ∃ b : ℝ, ∀ x, coneDensity Z' y' (f x) = coneDensity Z y x + b := by
  refine ⟨2 * Real.log ‖B.det‖, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  have h1 : (fun w => coneNorm Z' y' (B *ᵥ w)) =ᶠ[nhds (Z y p.1)] coneNorm Z y :=
    hF.eventually_frame hy hm (.of_forall fun p' a ha => by
      beta_reduce
      rw [mulVec_smul, ← hB, coneNorm_smul_frame hF' hy' hm _ ha,
        coneNorm_smul_frame hF hy hm _ ha])
  have h2 := levi_congr h1
  rw [levi_comp_mulVec (by rw [← hB]; exact eventually_contDiffAt_coneNorm hF' hy' hm _), ← hB]
    at h2
  have h3 := congrArg det h2
  rw [det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.re_ofReal_mul] at h4
  have h5 := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF hy hm p)).1
  have h6 : B.det ≠ 0 := fun h => by
    rw [← h4, h, norm_zero, zero_pow two_ne_zero, zero_mul] at h5
    exact h5.false
  have h7 := (Complex.pos_iff.1 (det_levi_coneNorm_pos hF' hy' hm (φ p))).1
  rw [← hf, coneDensity_projIrr hF' hy' hm, coneDensity_projIrr hF hy hm, ← h4,
    Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 h6)) h7.ne', Real.log_pow]
  push_cast
  ring

end Density

variable {Q : QuantumModuli 2 2 0}
  {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
  {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}

/-- **The Ricci potentials and the mapping classes.** A mapping class carries the Ricci potential of
a point of Teichmüller space to that of the moved point, up to a constant. -/
theorem exists_potential_precompModuli (hF : Q.AreRicciPotentials F) (hh : IsTeichmullerPoint h)
    (α : SurfaceGroupExtension.centreAut 2) :
    ∃ b, ∀ m, F (h.comp α.1.toMonoidHom) (precompModuli α m) = F h m + b := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hh' := Marking.isTeichmullerPoint_comp hh α
  obtain ⟨V, hy, Z, q, hZ⟩ := exists_isHitchinFrame_genusTwo Q C (C.coord h)
  obtain ⟨V', hy', Z', q', hZ'⟩ :=
    exists_isHitchinFrame_genusTwo Q C (C.coord (h.comp α.1.toMonoidHom))
  obtain ⟨Ψ⟩ := nonempty_bundleLift_smul_genusTwo (Q := Q) α
  have hV {h} (hh : IsTeichmullerPoint h) : Q.verlindeFibre 1 h hh =
      Q.verlindeFibre 1 (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) :=
    verlindeFibre_congr _ _ (complexStructure_eq_lift (fun _ _ e => complexStructure_congr Q e) hh)
  have hB : ∀ i, ∃ b : Fin 4 → ℂ, ∀ p, Z' (C.coord (h.comp α.1.toMonoidHom))
      (Ψ.restrict.symm p).1 i = ∑ j, b j * Z (C.coord h) p.1 j := fun i => by
    have h1 := hZ'.mem_verlindeFibre _ hy' i
    rw [← hV hh', ← comp_symm_mem_verlindeFibre_iff hh hh' Ψ, hV hh] at h1
    obtain ⟨P, hP, h2⟩ := hZ.exists_isHomogeneous _ hy 1 _ h1
    obtain ⟨b, hb⟩ := exists_eq_sum_of_isHomogeneous_one hP
    exact ⟨b, fun p => (h2 p).trans (hb _)⟩
  choose B hB using hB
  obtain ⟨b, hb⟩ := exists_coneDensity_eq_add hZ hy hZ' hy' rfl (projIrr_restrict_symm Q Ψ)
    (B := Matrix.of B) fun p => funext fun i => hB i p
  obtain ⟨a, ha⟩ := exists_two_mul_eq_coneDensity_add hZ hy hF
  obtain ⟨a', ha'⟩ := exists_two_mul_eq_coneDensity_add hZ' hy' hF
  refine ⟨(b + a' - a) / 2, fun m => ?_⟩
  rw [potential_eq_lift C hF hh, potential_eq_lift C hF hh']
  linarith [ha m, ha' (precompModuli α m), hb m]

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
