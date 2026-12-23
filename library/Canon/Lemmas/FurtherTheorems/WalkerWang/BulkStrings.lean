/-
Strings in the bulk and the two-cells of a Walker–Wang model.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTransparent
import Canon.Lemmas.FurtherTheorems.WalkerWang.StepsOver
import Canon.Lemmas.FurtherTheorems.WalkerWang.TransparentExchange

/-!
# Strings in the bulk and two-cells

If the braiding is nondegenerate, a string in the bulk violates the two-cells that it threads. If
its label is transparent, it commutes with all two-cells that do not pass its ends.

## Main results

* `FurtherTheorems.WalkerWang.BulkPath.plaquetteOp_mul_op_mul_plaquetteOp`
* `FurtherTheorems.WalkerWang.BulkPath.commute_op_plaquetteOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB LatticeConjectures LatticeConjectures.RegularModel
  FurtherNotions.BoundaryStrings

universe u

namespace FurtherTheorems.WalkerWang

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {P Q : Type*} {L : PlaquetteCurves Γ P}

/-- The operators of the two-cells fix the ground states. -/
theorem plaquetteOp_of_mem_groundSpace {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : Ω ∈ L.groundSpace T B b) (p : P) : L.plaquetteOp T B b p Ω = Ω := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    ContinuousLinearMap.coe_coe] at hΩ
  exact hΩ.2 p

namespace BulkPath

variable {K : PlaquetteCurves Γ Q} {i : P → Q} (C : BulkPath L K i) (once : ∀ p, ∀ x ∈ L.loop p,
  ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) {s : M} {p : P}
include once

/-- **A string violates the two-cells that it threads** if the braiding is nondegenerate and its
label is not the unit. -/
theorem plaquetteOp_mul_op_mul_plaquetteOp (hB : B.IsNondegenerate) (hs : s ≠ T.one)
    (hp : p ∈ C.threaded) :
    L.plaquetteOp T B b p * C.op T B b s * L.plaquetteOp T B b p = 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  obtain ⟨h₁, h₂, h₃⟩ := (C.mem_threaded p).1 hp
  rw [C.mem_sourceCells] at h₁
  rw [C.mem_targetCells] at h₂
  obtain ⟨n, hn, hc, huniq⟩ := exists_crosses h₃
  exact StringPath.plaquetteOp_mul_op_mul_plaquetteOp (b := b) hchord hjoin hstart h₁ h₂
    (fun x hx => C.isGuided x hx p) hB hn hc huniq hs

/-- The operator of a two-cell that a string threads has the value `0` in the state that the string
makes of a ground state. -/
theorem plaquetteOp_op_eq_zero (hB : B.IsNondegenerate) (hs : s ≠ T.one)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (hp : p ∈ C.threaded) : L.plaquetteOp T B b p (C.op T B b s Ω) = 0 := by
  have h := DFunLike.congr_fun (C.plaquetteOp_mul_op_mul_plaquetteOp once (b := b) hB hs hp) Ω
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, plaquetteOp_of_mem_groundSpace hΩ] at h

/-- **A string commutes with the two-cells** that do not pass its ends if its label is
transparent. -/
theorem commute_op_plaquetteOp (hs : IsTransparent B s) (hp : p ∉ C.sourceCells)
    (hp' : p ∉ C.targetCells) : Commute (C.op T B b s) (L.plaquetteOp T B b p) := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  rw [C.mem_sourceCells] at hp
  rw [C.mem_targetCells] at hp'
  exact StringPath.commute_op_plaquetteOp hchord hjoin hstart hp hp' (fun x hx => C.isGuided x hx p)
    (endExchange_not B hs)

/-- The state that a transparent string makes of a ground state is a ground state of the two-cells
that do not pass its ends. -/
theorem plaquetteOp_op_eq_self (hs : IsTransparent B s)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (hp : p ∉ C.sourceCells) (hp' : p ∉ C.targetCells) :
    L.plaquetteOp T B b p (C.op T B b s Ω) = C.op T B b s Ω := by
  have h := DFunLike.congr_fun (C.commute_op_plaquetteOp once (b := b) hs hp hp').eq Ω
  rw [mul_apply_eq_comp, mul_apply_eq_comp, plaquetteOp_of_mem_groundSpace hΩ] at h
  exact h.symm

end BulkPath

end FurtherTheorems.WalkerWang
