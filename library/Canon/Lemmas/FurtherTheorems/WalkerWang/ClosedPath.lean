/-
Closed string paths just above the surface.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.FurtherTheorems.WalkerWang.EdgeChains
import Canon.Lemmas.FurtherTheorems.WalkerWang.LoopString
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EssentialLoop
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Closed string paths just above the surface

A closed path just above the surface runs once round its curve, and the string along it is that of
the closed curve in the plaquette operators. Round a solid torus such strings move one ground state
to a basis of the ground space.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.op_eq_loopOp`
* `FurtherNotions.BoundaryStrings.SurfacePath.exists_orthonormalBasis_op`
-/

set_option synthInstance.maxSize 1024

namespace FurtherNotions.BoundaryStrings

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel
  FurtherNotions.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M) (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*}

namespace SurfacePath

variable {L : PlaquetteCurves Γ P} {Y : Type*} [TopologicalSpace Y] {S : LatticeIn L Y}
  {K : PlaquetteCurves Γ (Option P)} (C : SurfacePath S K some none)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- If no two-cell runs along an edge twice, no curve does so when a closed path is added. -/
theorem exists_ofSystem_eq (hC : C.stop = C.start)
    (hL : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) :
    ∃ S : Γ.PlaquetteSystem (Option P), ofSystem S = K := by
  have hK : ∀ q, ∀ x ∈ K.loop q, ∀ y ∈ K.loop q, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y := by
    rintro (_ | p)
    · rw [C.loop_none hC]
      have : Std.Symm fun x y : Γ.SidePoint K.mid K.corner =>
          x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1 :=
        ⟨fun _ _ h h₁ h₂ => (h h₂ h₁).symm⟩
      exact fun x hx y hy h₁ h₂ h₃ => by_contra fun h => C.once.forall hx hy h h₁ h₂ h₃
    · obtain ⟨f, hf, -⟩ := C.isAbove
      rw [loop_subsystem hf.1 hf.2.1 hf.2.2]
      simp only [List.forall_mem_map]
      exact fun x hx y hy h₁ h₂ h₃ => congrArg _ (hL p x hx y hy h₁ h₂ h₃)
  exact ⟨{ K with
    once := fun p m n h₁ h₂ h₃ => hK p _ (K.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (K.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩

/-- **The string along a closed path is that of its curve in the plaquette operators.** -/
theorem op_eq_loopOp (hC : C.stop = C.start) (s : M) : C.op T B b s = K.loopOp T B b none s :=
  C.toStringPath.op_eq_loopOp hC (C.loop_none hC) s

/-- **The strings along a closed path round a solid torus** that does not separate the cut surface
move one ground state to an orthonormal basis of the ground space. -/
theorem exists_orthonormalBasis_op [Fintype P] (hB : B.IsNondegenerate)
    (hL : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    (hcard : Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent))
    (hC : C.stop = C.start)
    (hK : Nat.card (Quot K.AreAdjacent) = Nat.card (Quot L.AreAdjacent)) :
    ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b), ∀ s, C.op T B b s (e T.one) = e s := by
  obtain ⟨f, hf, -⟩ := C.isAbove
  simp only [C.op_eq_loopOp T B b hC]
  exact exists_orthonormalBasis_loopOp B b hB hcard
    (by rw [Finite.card_option, hK, ← add_assoc, hcard]) (C.exists_ofSystem_eq hC hL)
    fun p => plaquetteOp_subsystem hf.1 hf.2.1 hf.2.2 T B b p

end SurfacePath

end FurtherNotions.BoundaryStrings
