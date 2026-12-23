/-
The complex structures of a prequantised moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Marking
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Action
import Canon.QuantumRep.SUn.Representation

/-!
# The complex structures of a prequantised moduli space

The complex structure of a point of Teichmüller space on a prequantised moduli space does not
depend on the marking, it is compatible with the symplectic form, which is positive on complex
lines, and the lifts of the mapping classes to the line bundle carry it to that of the moved point.

## Main results

* `FurtherTheory.Faithful.complexStructure_congr`
* `FurtherTheory.Faithful.form_complexStructure`, `FurtherTheory.Faithful.form_complexStructure_pos`
* `FurtherTheory.Faithful.complexStructure_lift`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **The complex structure depends only on the point of Teichmüller space.** -/
theorem complexStructure_congr {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : SameMarkedStructure h h') (m : irreducibleModuli g n d) :
    Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) ρ
  exact congrArg DFunLike.coe (isRotationBy_congr Q.two_le_genus hL e
    (Q.complexStructureData h e.1 _).2 (Q.complexStructureData h' e.2.1 _).2)

/-- **The complex structure is an isometry of the symplectic form.** -/
theorem form_complexStructure (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form m (Q.complexStructure h hh m X) (Q.complexStructure h hh m Y) = Q.form m X Y := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) ρ
  exact symplecticForm_rotation hL Q.symplecticForm_eq Q.two_le_genus hh
    (Q.complexStructureData h hh _).2 X Y

include Q in
/-- The symplectic form is a positive multiple of the pairing of Atiyah and Bott. -/
theorem ampleMultiple_pos : (0 : ℝ) < 2 * ampleMultiple n d := by
  have : 0 < ampleMultiple n d :=
    Nat.div_pos (Nat.gcd_le_left _ Q.rank_pos) (Nat.gcd_pos_of_pos_left _ Q.rank_pos)
  positivity

/-- **The symplectic form is positive on complex lines.** -/
theorem form_complexStructure_pos (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} (hX : X ≠ 0) :
    0 < Q.form m X (Q.complexStructure h hh m X) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) ρ
  exact symplecticForm_rotation_pos hL Q.symplecticForm_eq Q.two_le_genus (ampleMultiple_pos Q) hh
    (Q.complexStructureData h hh _).2 hX

/-- The differential of the action of a mapping class on the irreducible locus. -/
def dPrecomp (α : SurfaceGroupExtension.centreAut g) (m : irreducibleModuli g n d) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := Q.charted
  mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m

/-- **The mapping classes preserve the symplectic form.** -/
theorem form_dPrecomp (α : SurfaceGroupExtension.centreAut g) (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form (precompModuli α m) (dPrecomp Q α m X) (dPrecomp Q α m Y) = Q.form m X Y := by
  let := Q.charted
  let := Q.isManifold
  exact IsAtiyahBottForm.apply_mfderiv_precompModuli Q.symplecticForm_eq Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) α m X Y

/-- **The mapping classes carry the complex structure** of a point of Teichmüller space to that of
the moved point. -/
theorem dPrecomp_complexStructure (α : SurfaceGroupExtension.centreAut g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom)) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    dPrecomp Q α m (Q.complexStructure h hh m X) =
      Q.complexStructure _ hh' (precompModuli α m) (dPrecomp Q α m X) := by
  let := Q.charted
  let := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  exact isRotationBy_precomp Q.two_le_genus hh hh'
    ((IsModuliAtlas.contMDiff_precompModuli Q.smooth_iff hg α).mdifferentiable (by simp) _)
    (fun γ hγ => (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
    (Q.complexStructureData h hh _).2 (Q.complexStructureData _ hh' _).2 _

/-- The lift of a mapping class covers the action on the irreducible locus. -/
theorem projIrr_restrict_symm {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Q.projIrr (Ψ.restrict.symm p) = precompModuli α (Q.projIrr p) := by
  have h := Ψ.rel_proj (Ψ.restrict.symm p).1
  rw [← Ψ.restrict_apply, Equiv.apply_symm_apply] at h
  exact Subtype.ext (eq_inv_smul_iff.2 h.symm)

/-- The differential of the lift of a mapping class covers that of the action. -/
theorem dproj_restrict_symm {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.dproj (Ψ.restrict.symm p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p v) =
      dPrecomp Q α (Q.projIrr p) (Q.dproj p v) := by
  let := Q.charted
  let := Q.isManifold
  have hα : MDifferentiable (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n))
      (precompModuli α : irreducibleModuli g n d → irreducibleModuli g n d) :=
    (IsModuliAtlas.contMDiff_precompModuli Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus) α).mdifferentiable (by simp)
  have hp : MDifferentiable (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr :=
    Q.contMDiff_proj.mdifferentiable (by simp)
  have h1 := mfderiv_comp p (hp _) (Ψ.contMDiff_restrict_symm.mdifferentiable (by simp) p)
  have h2 := mfderiv_comp p (hα _) (hp p)
  rw [show Q.projIrr ∘ Ψ.restrict.symm = precompModuli α ∘ Q.projIrr from
    funext (projIrr_restrict_symm Q Ψ)] at h1
  exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) => A v) (h1.symm.trans h2)

/-- **The lifts of the mapping classes carry the complex structure** of a point of Teichmüller
space to that of the moved point. -/
theorem complexStructure_lift {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom))
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (hw : Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v)) :
    Q.dproj (Ψ.restrict.symm p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p w) =
      Q.complexStructure _ hh' (Q.projIrr (Ψ.restrict.symm p))
        (Q.dproj (Ψ.restrict.symm p)
          (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p v)) := by
  rw [dproj_restrict_symm, dproj_restrict_symm, hw, projIrr_restrict_symm]
  exact dPrecomp_complexStructure Q α hh hh' _ _

end FurtherTheory.Faithful
