/-
The deformations of a stable map with discs, by its closed part and the modes of the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscModes
import Canon.Lemmas.GromovWitten.FixedMaps.DiscSections

/-!
# The deformations of a map with discs

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `F` and of invariant discs, whose centres are joined to it.  Its
deformations `H⁰(Σ)` are the sections over the closed part and the discs that agree at the nodes.
The deformations of a disc move its centre along a line `V`.  So an element of `H⁰(Σ)` consists of a
section over the closed part with values in `V` at the discs, and of the modes of the discs that do
not move the centre: complex numbers for the weights `0 < k < min (Pμ) (Qμ)`, and a real number for
turning the disc in itself.

## Main definitions

* `GromovWitten.FixedMaps.NodeCover.equivJoinSections`: the Čech group `H⁰` of every cover of `Σ`.
* `GromovWitten.FixedMaps.joinSectionsEquiv`: the closed part and the modes of the discs.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q : ℕ} {ε : ℝ} {g h n d : ℕ} {μ : Fin h → ℕ} {F : StableMap g (h + n) d}

variable (P Q ε μ) in
/-- **For every cover of the curve `Σ`** the Čech group `H⁰` consists of the sections over the
closed part and over the discs that agree at the nodes. -/
def NodeCover.equivJoinSections (C : NodeCover F) :
    JoinDeformations C P Q ε μ ≃ₗ[ℝ] LinearMap.ker (nodeDifference F P Q ε μ) :=
  .ofInjective (restrictDeformation C P Q ε μ) (exact_deformations C P Q ε μ).1 ≪≫ₗ
    .ofEq _ _ (exact_restrictDeformation C P Q ε μ).linearMap_ker_eq.symm

theorem mem_ker_nodeDifference {p : (∀ i, lineSections F.curve.node F.toFun (lineDegree i)) ×
    ∀ j, discH0 P Q ε (μ j)} : p ∈ LinearMap.ker (nodeDifference F P Q ε μ) ↔
      ∀ j, deformationCentre P Q ε (μ j) (p.2 j) = F.discValue j p.1 := by
  refine LinearMap.mem_ker.trans (funext_iff.trans (forall_congr' fun j => ?_))
  exact (sub_eq_zero (a := F.discValue j p.1)).trans eq_comm

variable {N : Fin h → Type} (L : ∀ j, discH0 P Q ε (μ j) ≃ₗ[ℝ] centreLine P Q × (N j → ℂ) × ℝ)
  (hL : ∀ j v, ((L j v).1 : Fin 3 → ℂ) = deformationCentre P Q ε (μ j) v)

variable (F) in
/-- **A deformation of a map with discs** consists of a section over the closed part whose values at
the discs lie in the line `V`, and of the modes of the discs that do not move the centre. -/
def joinSectionsEquiv : LinearMap.ker (nodeDifference F P Q ε μ) ≃ₗ[ℝ]
    F.centredSections (centreLine P Q) × (∀ j, N j → ℂ) × (Fin h → ℝ) where
  toFun p := (⟨p.1.1, StableMap.mem_centredSections.2 fun j => by
    rw [← mem_ker_nodeDifference.1 p.2 j, ← hL]
    exact (L j (p.1.2 j)).1.2⟩, fun j => (L j (p.1.2 j)).2.1, fun j => (L j (p.1.2 j)).2.2)
  map_add' p q := Prod.ext rfl (Prod.ext
    (funext fun j => congrArg (·.2.1) (map_add (L j) (p.1.2 j) (q.1.2 j)))
    (funext fun j => congrArg (·.2.2) (map_add (L j) (p.1.2 j) (q.1.2 j))))
  map_smul' c p := Prod.ext rfl (Prod.ext
    (funext fun j => congrArg (·.2.1) (map_smul (L j) c (p.1.2 j)))
    (funext fun j => congrArg (·.2.2) (map_smul (L j) c (p.1.2 j))))
  invFun q := ⟨(q.1.1, fun j => (L j).symm
    (⟨F.discValue j q.1.1, StableMap.mem_centredSections.1 q.1.2 j⟩, q.2.1 j, q.2.2 j)),
    mem_ker_nodeDifference.2 fun j => by rw [← hL, LinearEquiv.apply_symm_apply]⟩
  left_inv p := Subtype.ext (Prod.ext rfl (funext fun j => (L j).symm_apply_eq.2 (Prod.ext
    (Subtype.ext ((mem_ker_nodeDifference.1 p.2 j).symm.trans (hL j _).symm)) rfl)))
  right_inv q := Prod.ext rfl (Prod.ext
    (funext fun j => congrArg (·.2.1) ((L j).apply_symm_apply _))
    (funext fun j => congrArg (·.2.2) ((L j).apply_symm_apply _)))

end GromovWitten.FixedMaps
