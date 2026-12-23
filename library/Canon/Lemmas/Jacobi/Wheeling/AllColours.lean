import Canon.Jacobi.ColouredOpenAlgebra
import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues

/-!
# The wheeling maps at several colours

The wheeling maps at the colours of a list are applied one after the other. At all the colours of
the coloured open diagrams, followed by the symmetrization onto strands, they give the wheeled
symmetrization, a map from the coloured open diagrams to the diagrams on strands.

## Main definitions

* `Jacobi.wheelingOver k κ l`: the composite of the wheeling maps at the colours of the list `l`.
* `Jacobi.wheeledSymmetrization k m`: the wheeling maps at all the `m` colours, followed by the
  symmetrization map onto `m` strands.
-/

noncomputable section

namespace Jacobi

variable (k : Type*) [Field k] [CharZero k] {S : Type}

/-- The wheeling maps at the free colours of a list, applied one after the other, the last
colour of the list first. -/
def wheelingOver (κ : S → SiteKind) :
    (l : List S) → (∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) →
      (TangleSpace k κ →ₗ[k] TangleSpace k κ)
  | [], _ => LinearMap.id
  | s :: l, h =>
    (wheelingMap k s (h s List.mem_cons_self)).comp
      (wheelingOver κ l fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- Wheeling over no colours is the identity. -/
@[simp]
theorem wheelingOver_nil (κ : S → SiteKind)
    (h : ∀ s ∈ ([] : List S), κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    wheelingOver k κ [] h = LinearMap.id :=
  rfl

/-- Wheeling over a longer list is the wheeling at its head after that over its tail. -/
theorem wheelingOver_cons (κ : S → SiteKind) (s : S) (l : List S)
    (h : ∀ t ∈ s :: l, κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) :
    wheelingOver k κ (s :: l) h = (wheelingMap k s (h s List.mem_cons_self)).comp
      (wheelingOver k κ l fun t ht => h t (List.mem_cons_of_mem _ ht)) :=
  rfl

/-- The wheeling maps at the colours of a list keep the degree. -/
theorem wheelingOver_mem_degreePart (κ : S → SiteKind) {n : ℕ} :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
      {x : TangleSpace k κ}, x ∈ TangleSpace.degreePart k κ n →
        wheelingOver k κ l h x ∈ TangleSpace.degreePart k κ n
  | [], _, _, hx => hx
  | _ :: l, _, _, hx =>
    wheelingMap_mem_degreePart k _ _ (wheelingOver_mem_degreePart κ l _ hx)

/-- The wheeled symmetrization of the open diagrams with `m` colours: the wheeling maps at all
the colours, followed by the symmetrization map, which places the legs of each colour on a strand
of its own in all orders and averages. -/
def wheeledSymmetrization (m : ℕ) :
    TangleSpace k (colourKinds m) →ₗ[k] TangleSpace k (fun _ : Fin m => SiteKind.interval) :=
  (symmetrization k (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
      (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht)).comp
    (wheelingOver k (colourKinds m) (List.finRange m) fun _ _ => Or.inl rfl)

/-- The wheeled symmetrization keeps the degree. -/
theorem wheeledSymmetrization_mem_degreePart (m : ℕ) {n : ℕ}
    {x : TangleSpace k (colourKinds m)} (hx : x ∈ TangleSpace.degreePart k (colourKinds m) n) :
    wheeledSymmetrization k m x
      ∈ TangleSpace.degreePart k (fun _ : Fin m => SiteKind.interval) n := by
  refine symmetrization_mem_span (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (P := fun D => D.degree = n)
    (fun _ _ _ h _ => h) ?_
  exact wheelingOver_mem_degreePart k (colourKinds m) (List.finRange m)
    (fun _ _ => Or.inl rfl) hx

end Jacobi

end
