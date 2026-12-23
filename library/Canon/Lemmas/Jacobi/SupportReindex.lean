import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportReverse

/-!
# Renaming the components of the support of a chord diagram

The chord diagram whose components of the support are renamed along a bijection, the linear map
that this gives on the spaces of chord diagrams, and two instances: the support of a connected
sum with a diagram on one circle, and a closed Jacobi diagram as a chord diagram on one circle.
Also the linear form that counts the univalent vertices of a chord diagram on each component.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X Y : Type}

/-- The chord diagram whose components of the support are renamed along a bijection `e`: the
component `y` carries the univalent vertices that `F` has on the component `e y`. -/
abbrev comap (e : Y ≃ X) (F : ListedDiagram X) : ListedDiagram Y :=
  .ofNames F.names (graph := F.graph) (legs := fun y => F.legs (e y))
    (legs_nodup := fun y => F.legs_nodup (e y))
    (legs_disjoint := fun y y' h => F.legs_disjoint (e y) (e y') fun h' => h (e.injective h'))
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := F.legs_cover l
      exact ⟨e.symm x, by rwa [e.apply_symm_apply]⟩)

theorem comap_swapSlots (e : Y ≃ X) (D : ListedDiagram X) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).comap e = (D.comap e).swapSlots v i j :=
  rfl

theorem comap_ihxH (e : Y ≃ X) (D : ListedDiagram X) (v w : D.V) :
    (D.ihxH v w).comap e = (D.comap e).ihxH v w :=
  rfl

theorem comap_ihxX (e : Y ≃ X) (D : ListedDiagram X) (v w : D.V) :
    (D.ihxX v w).comap e = (D.comap e).ihxX v w :=
  rfl

theorem comap_fuse (e : Y ≃ X) (D : ListedDiagram X) (p q : D.L) (hpq : p ≠ q) :
    (D.fuse p q hpq).comap e = (D.comap e).fuse p q hpq :=
  rfl

theorem comap_permLegs (e : Y ≃ X) (D : ListedDiagram X) (σ : Equiv.Perm D.L) :
    (D.permLegs σ).comap e = (D.comap e).permLegs σ :=
  rfl

end ListedDiagram

namespace SupportSpace

open ListedDiagram

section comap

variable {k : Type*} [CommRing k] {X Y : Type}

/-- The linear map on the spaces of chord diagrams that renames the components of the support
along a bijection. -/
def reindex (closed : X → Bool) (e : Y ≃ X) :
    SupportSpace k closed →ₗ[k] SupportSpace k (closed ∘ e) :=
  lift (fun F => of k (closed ∘ e) (F.comap e))
    (fun _ _ h => by
      obtain ⟨f, g, hG, hl⟩ := h
      exact of_iso ⟨f, g, hG, fun y => hl (e y)⟩)
    (fun D v i j hij => by
      rw [comap_swapSlots]
      exact of_swapSlots (k := k) (closed := closed ∘ e) (D.comap e) v hij)
    (fun D v w hvw hD => by
      rw [comap_ihxH, comap_ihxX]
      exact of_ihx (k := k) (closed := closed ∘ e) (D.comap e) hvw hD)
    (fun D x l₁ l₂ p q hpq hl => by
      have hl' : (D.comap e).legs (e.symm x) = l₁ ++ p :: q :: l₂ := by
        change D.legs (e (e.symm x)) = _
        rw [e.apply_symm_apply]
        exact hl
      rw [comap_fuse, comap_permLegs]
      exact of_stu (k := k) (closed := closed ∘ e) (D.comap e) hpq hl')

@[simp]
theorem reindex_of (closed : X → Bool) (e : Y ≃ X) (F : ListedDiagram X) :
    reindex closed e (of k closed F) = of k (closed ∘ e) (F.comap e) :=
  lift_of _ _ _ _ _ F

/-- The linear form on the space of chord diagrams that is `1` on the diagrams without trivalent
vertices that have `n x` univalent vertices on every component `x`, and `0` on all other
diagrams. -/
def legCountIndicator (closed : X → Bool) (n : X → ℕ) : SupportSpace k closed →ₗ[k] k :=
  chordIndicator (fun D => ∀ x, (D.legs x).length = n x)
    (fun _ _ h => forall_congr' fun x => by rw [length_legs_eq_of_iso h x])
    (fun D _ _ _ p q _ => forall_congr' fun x => by
      change _ ↔ ((D.legs x).map (Equiv.swap p q)).length = n x
      rw [List.length_map])

open Classical in
theorem legCountIndicator_of (closed : X → Bool) (n : X → ℕ) (D : ListedDiagram X) :
    legCountIndicator (k := k) closed n (of k closed D)
      = if IsEmpty D.V ∧ ∀ x, (D.legs x).length = n x then 1 else 0 :=
  chordIndicator_of _ _ _ D

end comap

section unit

variable (k : Type*) [CommRing k] {X' : Type}

/-- For a support `X` that is one circle, the support of a connected sum has the components of
`X'` and no others: the linear map that forgets the empty family of the other components of
`X`. -/
def forgetUnit (closed' : X' → Bool) :
    SupportSpace k (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) closed') →ₗ[k]
      SupportSpace k closed' :=
  reindex (Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) closed')
    (@Equiv.emptySum {x : Unit // x ≠ ()} X' ⟨fun x => x.2 rfl⟩).symm

theorem forgetUnit_of (closed' : X' → Bool) (F : ListedDiagram ({x : Unit // x ≠ ()} ⊕ X')) :
    forgetUnit k closed' (of k _ F)
      = of k closed'
        (F.comap (@Equiv.emptySum {x : Unit // x ≠ ()} X' ⟨fun x => x.2 rfl⟩).symm) :=
  reindex_of _ _ F

/-- A closed Jacobi diagram, in which every component of the graph meets the Wilson loop, as a
chord diagram with support one circle. -/
def ofClosedSpace : ClosedSpace k →ₗ[k] SupportSpace k (fun _ : Unit => true) :=
  ofTangle (closed := fun _ : Unit => true)

theorem ofClosedSpace_of (D : TangleDiagram Unit) :
    ofClosedSpace k (TangleSpace.of k (fun _ : Unit => SiteKind.circle) D)
      = of k (fun _ : Unit => true) D.toSupport :=
  ofTangle_of (closed := fun _ : Unit => true) D

end unit

end SupportSpace

end Jacobi

end
