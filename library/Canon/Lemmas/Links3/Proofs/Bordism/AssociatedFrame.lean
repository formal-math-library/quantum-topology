/-
The frame space of a space with a group action and the extension of the structure group.
-/
import Canon.Other.Proofs.HigherCategory.Bordism.Structured
import Canon.Published3.Topology.StructureGroupExtension

/-!
# The frame space `(X × O(n))/G` and the extension of the structure group

Both are the quotient of `X × O(n)` in which `(g x, k)` and `(x, k χ(g))` have one class, with the
quotient topology and the action of `O(n)` from the left.
-/

namespace Published3.Links.AssociatedFrame

variable {n : ℕ} {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The frame space of `X` and `χ : G → O(n)` is the space that the extension of the structure group
along `χ` makes of `X`: the map that keeps the class of every pair is a homeomorphism, and it
commutes with the actions of `O(n)`. -/
theorem exists_homeomorph_structureGroupExtension (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ e : Canon.AssociatedFrame χ X ≃ₜ StructureGroupExtension χ X,
      (∀ p, e (Canon.AssociatedFrame.mk p) = StructureGroupExtension.mk χ p.1 p.2) ∧
        ∀ (k : Matrix.orthogonalGroup (Fin n) ℝ) y, e (k • y) = k • e y := by
  have h : ∀ p q : X × Matrix.orthogonalGroup (Fin n) ℝ,
      (Canon.associatedFrameSetoid (X := X) χ).r p q →
        StructureGroupExtension.mk χ p.1 p.2 = StructureGroupExtension.mk χ q.1 q.2 :=
    fun _ _ ⟨g, h, h'⟩ => Quot.sound ⟨g, h, h'.symm⟩
  refine ⟨⟨⟨Quot.lift _ h, Quot.lift Canon.AssociatedFrame.mk fun _ _ ⟨g, h, h'⟩ =>
      Quotient.sound ⟨g, h, h'.symm⟩, Quot.ind fun _ => rfl, Quot.ind fun _ => rfl⟩,
    continuous_quot_lift _ continuous_quot_mk, continuous_quot_lift _ continuous_quot_mk⟩,
    fun _ => rfl, fun _ => Quot.ind fun _ => rfl⟩

end Published3.Links.AssociatedFrame
