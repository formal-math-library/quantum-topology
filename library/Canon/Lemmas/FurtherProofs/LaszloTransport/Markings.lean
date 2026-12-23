/-
Markings that differ by an automorphism of the surface group have the same vacua.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.MappingClass
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Change of marking

An automorphism `α` of the extended surface group takes a marking `h` to `h ∘ α`, which has the
same image and so gives the same curve.  The conditions on functions, matrices and vector fields
are asked at the generators of the surface group only; they follow at all elements, so that they
are the same for both markings.  Nor do they see the signs of the matrices.

## Main results

* `LaszloTransport.apply_smul_eq_smul`: equivariance under the generators is equivariance.
* `LaszloTransport.vacuaFibre_comp`: the two markings have the same vacua.
-/

noncomputable section

open FlatConnection LowDimensionalTopology.TwistedHodge LaszloLoops QuantumRep.SUn UpperHalfPlane
open scoped MatrixGroups

namespace LaszloTransport

variable {g N : ℕ}

/-- A subgroup with the generators of the surface group is the whole extended group. -/
theorem mem_of_forall_generator_mem {H : Subgroup (SurfaceGroupExtension g)}
    (hH : ∀ x : Fin g × Fin 2, PresentedGroup.of (some x) ∈ H) (y : SurfaceGroupExtension g) :
    y ∈ H := by
  obtain ⟨w, rfl⟩ := FurtherTheory.Faithful.exists_mk_map_some_eq y
  have h1 : (⊤ : Subgroup (FreeGroup (Fin g × Fin 2))) ≤
      H.comap ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)) := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact hH x
  exact h1 (Subgroup.mem_top w)

/-- **A function off the orbit of `i` that is equivariant under the generators** is equivariant. -/
theorem apply_smul_eq_smul {h : SurfaceGroupExtension g →* SL(2, ℝ)} {G X : Type*} [Group G]
    [MulAction G X] (θ : SurfaceGroupExtension g →* G) {F : ℂ → X}
    (hF : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
      F ((markedGenerator h x • z : ℍ) : ℂ) = θ (PresentedGroup.of (some x)) • F z)
    (y : SurfaceGroupExtension g) (z : ℍ) (hz : (z : ℂ) ∉ markedOrbit h) :
    F ((h y • z : ℍ) : ℂ) = θ y • F z := by
  let H : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → F ((h y • z : ℍ) : ℂ) = θ y • F z}
      one_mem' := fun z _ => by simp
      mul_mem' := fun {a b} ha hb z hz => by
        rw [map_mul, map_mul, mul_smul, mul_smul, ← hb z hz]
        exact ha _ fun hm => hz ((smul_mem_markedOrbit_iff h b z).1 hm)
      inv_mem' := fun {a} ha z hz => by
        have h1 := ha (h a⁻¹ • z) fun hm => hz ((smul_mem_markedOrbit_iff h a⁻¹ z).1 hm)
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h1
        rw [h1, map_inv θ, inv_smul_smul] }
  exact mem_of_forall_generator_mem (H := H) hF y z hz

/-- Matrices with one image in `PSL(2, ℝ)`, conjugated by the reflection, move the half-plane in
the same way. -/
theorem reflectConj_smul_eq_smul {a b : SL(2, ℝ)}
    (e : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) a = QuotientGroup.mk' _ b) (z : ℍ) :
    reflectConj a • z = reflectConj b • z := by
  obtain ⟨r, hr, h1⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 e)
  have h2 : b.1 = r • a.1 := by
    have h3 : b.1 = a.1 * (a⁻¹ * b).1 := congrArg Subtype.val (mul_inv_cancel_left a b).symm
    rw [h3, ← h1, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
  have h3 : (r : ℂ) ≠ 0 := fun h3 => by simp [Complex.ofReal_eq_zero.1 h3] at hr
  have h4 : (reflectConj b).1 = r • (reflectConj a).1 := by
    change reflection * b.1 * reflection = r • (reflection * a.1 * reflection)
    rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  refine UpperHalfPlane.ext ?_
  simp only [← moebius_coe, moebius, h4, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_assoc, ← mul_add]
  exact (mul_div_mul_left _ _ h3).symm

/-- A marking with the same image in `PSL(2, ℝ)` as `h ∘ α` acts in the same way on the conjugate
side. -/
theorem mirrorMarking_smul_eq_smul {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {α : MulAut (SurfaceGroupExtension g)}
    (e : projectiveHom h' = (projectiveHom h).comp α.toMonoidHom) (y : SurfaceGroupExtension g)
    (z : ℍ) : mirrorMarking h' y • z = (mirrorMarking h).comp α.toMonoidHom y • z :=
  reflectConj_smul_eq_smul (DFunLike.congr_fun e y) z

section Congr

variable {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hs : ∀ y (z : ℍ), h' y • z = h y • z)

include hs

/-- Markings that act in the same way have the same orbit of `i`. -/
theorem markedOrbit_congr : markedOrbit h' = markedOrbit h :=
  congrArg Set.range (funext fun y => congrArg UpperHalfPlane.coe (hs y _))

/-- Markings that act in the same way have the same regular functions. -/
theorem isRegularOffOrbit_congr {f : ℂ → ℂ} : IsRegularOffOrbit h' f ↔ IsRegularOffOrbit h f := by
  simp only [IsRegularOffOrbit, IsHolomorphicOffOrbit, markedOrbit_congr hs, markedGenerator, hs]

/-- Markings that act in the same way have the same vacua. -/
theorem vacuaFibre_congr (hN : 2 ≤ N) (K : ℕ) : vacuaFibre hN K h' = vacuaFibre hN K h := by
  simp only [vacuaFibre, vacuumRelations, isRegularOffOrbit_congr hs]

/-- Markings that act in the same way have the same gluings. -/
theorem isGluingOf_congr {ρ : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} :
    IsGluingOf h' ρ w ↔ IsGluingOf h ρ w := by
  simp only [IsGluingOf, IsHolomorphicOffOrbit, markedOrbit_congr hs, markedGenerator, hs]

end Congr

section Automorphism

variable (h : SurfaceGroupExtension g →* SL(2, ℝ)) (α : MulAut (SurfaceGroupExtension g))

/-- The automorphism and its inverse cancel. -/
theorem comp_comp_inv : (h.comp α.toMonoidHom).comp (α⁻¹).toMonoidHom = h :=
  MonoidHom.ext fun y => congrArg h (α.apply_symm_apply y)

/-- The two markings have the same orbit of `i`. -/
theorem markedOrbit_comp : markedOrbit (h.comp α.toMonoidHom) = markedOrbit h :=
  α.surjective.range_comp fun y => ((h y • UpperHalfPlane.I : ℍ) : ℂ)

/-- The two markings have the same regular functions. -/
theorem isRegularOffOrbit_comp_iff {f : ℂ → ℂ} :
    IsRegularOffOrbit (h.comp α.toMonoidHom) f ↔ IsRegularOffOrbit h f := by
  have key : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (α : MulAut (SurfaceGroupExtension g)),
      IsRegularOffOrbit h f → IsRegularOffOrbit (h.comp α.toMonoidHom) f := fun h α hf => by
    rw [IsRegularOffOrbit, IsHolomorphicOffOrbit, markedOrbit_comp]
    refine ⟨hf.1, fun x z hz => ?_⟩
    have h1 := apply_smul_eq_smul (G := ℂˣ) 1 (F := f)
      (fun x z hz => (hf.2 x z hz).trans (one_smul _ _).symm) (α (PresentedGroup.of (some x))) z hz
    exact h1.trans (one_smul _ _)
  exact ⟨fun hf => comp_comp_inv h α ▸ key _ α⁻¹ hf, key h α⟩

/-- **The two markings have the same vacua.** -/
theorem vacuaFibre_comp (hN : 2 ≤ N) (K : ℕ) :
    vacuaFibre hN K (h.comp α.toMonoidHom) = vacuaFibre hN K h := by
  simp only [vacuaFibre, vacuumRelations, isRegularOffOrbit_comp_iff]

end Automorphism

end LaszloTransport

end
