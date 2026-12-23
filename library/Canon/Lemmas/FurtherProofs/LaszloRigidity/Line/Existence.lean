/-
General lines through induced bundles consist of irreducible flat unitary bundles.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.WordFamily
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Closed

/-!
# General lines consist of irreducible bundles

The places of a general line with flat unitary bundles are a closed set, and an open one, since
families of words modify a bundle to families of irreducible bundles.  So all bundles on the line
are flat, unitary and irreducible.

## Main results

* `LaszloRigidity.exists_isIrreducibleLine`
-/

open Complex Set Filter Topology Matrix FlatConnection QuantumRep.SUn LaszloRoute
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful FurtherProofs.LaszloSection LaszloVacuum
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups ContDiff

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ₀ ρ' : IrreducibleRep g N d} {x : Fin g × Fin 2} {p : {p : Fin N × Fin N // p.1 ≠ p.2}}

/-- The flat bundles on a line have the same degree. -/
theorem IsModification.lift_relator (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {b : ℂ}
    {a : Tuple g N} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hA : IsModification (mirrorMarking h) (values (tuple ρ₀)) (values a)
      (loopMatrix [(p, -1, b)]) A) :
    FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre N d).1 := by
  obtain ⟨z, hz⟩ := (eventually_mem_offOrbits (isProperCocompact_mirrorHom hg hh)
    (finite_singleton I) (by simp [upperHalfPlaneSet])
    (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)).exists
  have h1 := hA.isLineMap.apply_moebius hg hh (FreeGroup.mk (surfaceWord g)) hz
  rw [PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))), map_one,
    moebius_one hz.1, lift_tuple] at h1
  have h2 := hA.det_eq_one ⟨z, hz.1⟩ ((mem_offOrbits_singleton hg hh).1 hz).2
  have h3 : A z * (A z).adjugate = 1 := by
    rw [mul_adjugate, show (A z).det = 1 from h2, one_smul]
  refine Subtype.ext ?_
  rw [show (specialUnitaryCentre N d).1.1 = Complex.exp _ • (1 : Matrix (Fin N) (Fin N) ℂ) from rfl,
    smul_mul_assoc, one_mul] at h1
  have h4 := congrArg (A z * ·) h1
  simp only [← mul_assoc, h3, one_mul, mul_smul_comm] at h4
  exact h4

variable [NeZero N]

/-- **General lines consist of irreducible bundles.** -/
theorem exists_isIrreducibleLine (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {hρ : IsMonomial ρ₀ (rotationHom N x)} (hgen : IsGeneralLine h hρ p)
    (hend : ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple ρ'))
      (loopMatrix (endWord p)) A) :
    ∃ ρ : ℂ → IrreducibleRep g N d, ρ 0 = ρ₀ ∧ IsIrreducibleLine h p ρ ρ' := by
  set S := {b : ℂ | ∃ (a : Tuple g N) (A : _), IsModification (mirrorMarking h) (values (tuple ρ₀))
    (values a) (loopMatrix [(p, -1, b)]) A}
  have hS : IsClosed S := isClosed_setOf_isModification hg hh hgen
  have hrep : ∀ b ∈ S, ∃ (ρ : IrreducibleRep g N d) (A : _), IsModification (mirrorMarking h)
      (values (tuple ρ₀)) (values (tuple ρ)) (loopMatrix [(p, -1, b)]) A := by
    rintro b ⟨a, A, hA⟩
    obtain ⟨ρ, rfl⟩ := exists_tuple_eq (isIrreducible_of_isModification hg hh hgen hA)
      (hA.lift_relator hg hh)
    exact ⟨ρ, A, hA⟩
  have h0 : ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀)) (values (tuple ρ₀))
      (loopMatrix [(p, -1, 0)]) A :=
    ⟨_, isModification_of_isModificationData one_pos (isModificationData_line_zero p _ 1)⟩
  have hSb : ∀ b, b ∈ S := fun b => by
    have h1 : IsClopen {t : ℝ | (t : ℂ) * b ∈ S} := by
      refine ⟨hS.preimage (by fun_prop), isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
      obtain ⟨ρ₁, A, hA⟩ := hrep _ ht
      obtain ⟨r, hr, B, hB⟩ := hA.exists_isModificationData hg hh
      obtain ⟨ρ, r', A', B', -, hF⟩ := exists_isModificationFamilyAt (h := fun _ : ℝ => h)
        (L := [(p, -1, fun t : ℝ => (t : ℂ) * b)]) hg (NeZero.ne N) (.of_forall fun _ => hh)
        (fun _ _ _ => contDiffAt_const) (fun f hf => by
          rw [List.mem_singleton.1 hf]
          exact (ofRealCLM.contDiff.contDiffAt).mul contDiffAt_const) (lift_tuple ρ₀) hr hB
      filter_upwards [hF.isModificationData] with t' ht'
      exact ⟨tuple (ρ t'), _, isModification_of_isModificationData hF.pos ht'⟩
    have h2 := h1.eq_univ ⟨0, by
      obtain ⟨A, hA⟩ := h0
      exact ⟨tuple ρ₀, A, by simpa using hA⟩⟩
    have h3 : (1 : ℝ) ∈ {t : ℝ | (t : ℂ) * b ∈ S} := h2 ▸ mem_univ _
    simpa using h3
  choose ρ A hA using fun b => hrep b (hSb b)
  refine ⟨Function.update ρ 0 ρ₀, Function.update_self _ _ _, fun b => ?_, by
    rwa [Function.update_self]⟩
  rw [Function.update_self]
  rcases eq_or_ne b 0 with rfl | hb
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hb]
    exact ⟨A b, hA b⟩

end LaszloRigidity

end
