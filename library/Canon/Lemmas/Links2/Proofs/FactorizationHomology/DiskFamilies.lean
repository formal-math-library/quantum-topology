import Canon.Bridge.Proofs.SkeinHomology.LFPAlgebra
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Families of unions of disks

The proof that a disk algebra takes its values among locally finitely presentable categories works
with the finite families of oriented surfaces whose members are disjoint unions of planes, and with
the morphisms between them. They are the objects and the morphisms of the official ∞-category of
oriented disks without boundary: its vertices and its edges.

## Main definitions and results

* `Published2.Links.FactorizationHomology.diskFamObjEquiv`: the objects.
* `Published2.Links.FactorizationHomology.diskFamHomEquiv`: the morphisms.
* `Published2.Links.FactorizationHomology.mem_disk2Op_iff`: all simplices.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace Published2.Links.FactorizationHomology

open _root_.FactorizationHomology _root_.FactorizationHomology.Bridge

/-- The families of unions of disks of the proof correspond one to one to the vertices of the
official ∞-category of oriented disks without boundary. A family goes to the vertex that stands
for it. -/
def diskFamObjEquiv :
    DiskFamObj.{w} ≃ (Disk2Op.{w + 1} false false : SSet.{w + 2}) _⦋0⦌ where
  toFun X := partVertex (P := fullPart IsDiskFamily.{w}) X
  invFun v := ⟨OperadicNerve.family v.1, by
    have h := v.2 (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h⟩
  left_inv _ := rfl
  right_inv v := Subtype.ext (OperadicNerve.vertex_family v.1)

/-- The morphisms between two families of unions of disks of the proof correspond one to one to the
edges of the official ∞-category of disks between the two vertices. -/
def diskFamHomEquiv (X Y : DiskFamObj.{w}) :
    (X.1 ⟶ Y.1) ≃ SSet.Edge (diskFamObjEquiv X) (diskFamObjEquiv Y) :=
  Equiv.ofBijective (fun f => partEdge (P := fullPart IsDiskFamily.{w}) f) <| by
    constructor
    · intro f g h
      exact OperadicNerve.edge_injective (congrArg Subtype.val (congrArg SSet.Edge.edge h))
    · intro e
      obtain ⟨⟨X, hX⟩, Y, hY⟩ := X, Y
      obtain ⟨X', Y', f, hf⟩ := OperadicNerve.exists_edge_eq e.edge.1
      have h₁ : OperadicNerve.vertex X' = OperadicNerve.vertex X := by
        rw [← OperadicNerve.δ_one_edge f, ← hf]
        exact congrArg Subtype.val e.src_eq
      have h₂ : OperadicNerve.vertex Y' = OperadicNerve.vertex Y := by
        rw [← OperadicNerve.δ_zero_edge f, ← hf]
        exact congrArg Subtype.val e.tgt_eq
      obtain rfl := OperadicNerve.vertex_injective h₁
      obtain rfl := OperadicNerve.vertex_injective h₂
      exact ⟨f, SSet.Edge.ext (Subtype.ext hf.symm)⟩

/-- A simplex of the official ∞-category of oriented surfaces lies in that of disks exactly if the
family at each of its vertices is a family of unions of disks of the proof. -/
theorem mem_disk2Op_iff {n : ℕ} (x : (Mfld2Op.{w + 1} false).1 _⦋n⦌) :
    x ∈ (Disk2Op.{w + 1} false false).obj (op ⦋n⦌) ↔
      ∀ v : ⦋0⦌ ⟶ ⦋n⦌, ∃ X : DiskFamObj.{w},
        OperadicNerve.vertex X.1 = (Mfld2Op.{w + 1} false).1.map v.op x := by
  refine forall_congr' fun v => ?_
  let y : (OperadicNerve (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) _⦋0⦌ := (Mfld2Op.{w + 1} false).1.map v.op x
  show IsDiskFamily (OperadicNerve.family y) ↔ ∃ X : DiskFamObj.{w}, OperadicNerve.vertex X.1 = y
  exact ⟨fun h => ⟨⟨_, h⟩, OperadicNerve.vertex_family y⟩, fun ⟨X, hX⟩ => hX ▸ X.2⟩

end Published2.Links.FactorizationHomology

end
