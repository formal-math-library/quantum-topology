/-
The union of two surfaces that turn open boundaries into closed ones.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingUnion
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps

/-!
# Unions of surfaces that cap incoming boundaries

## Main results

* `FurtherNotions.CircleCapping.isUnion_turn`: unions may be read backwards.
* `FurtherNotions.CircleCapping.IsPrecapping.union`
-/

open Set Function Manifold StatementNotions.OpenModuli ChainFactorization
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u}

/-- The half-turn of a collar depends only on the kind of the boundary. -/
theorem coe_turnCollar_map {c o c' o' : ℕ} (f : Fin c → Fin c') (f' : Fin o → Fin o')
    (k : Fin c ⊕ Fin o) {z : collar k} {w : collar (k.map f f')} (h : w.1 = z.1) :
    (turnCollar w).1 = (turnCollar z).1 := by
  show turnPoint _ w.1 = turnPoint _ z.1
  rw [h]
  cases k <;> rfl

/-- Unions that are read backwards. -/
theorem isUnion_turn {α β α' β' : OpenClosedBoundary L} {n : ℕ} {X : OpenClosedFamily α β n}
    {X' : OpenClosedFamily α' β' n} {Z : OpenClosedFamily (α.union α') (β.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → X'.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X X' Z i j) (hX : IsTurnable X) (hX' : IsTurnable X')
    (hZ : IsTurnable Z) :
    OpenClosedFamily.IsUnion (turnFamily X hX) (turnFamily X' hX') (turnFamily Z hZ) i j where
  left := h.left
  right := h.right
  mem_range := h.mem_range
  ne := h.ne
  incoming_left k b _ _ e := h.outgoing_left k b _ _ (coe_turnCollar_map _ _ k e)
  incoming_right k b _ _ e := h.outgoing_right k b _ _ (coe_turnCollar_map _ _ k e)
  outgoing_left k b _ _ e := h.incoming_left k b _ _ (coe_turnCollar_map _ _ k e)
  outgoing_right k b _ _ e := h.incoming_right k b _ _ (coe_turnCollar_map _ _ k e)

variable {α α' : OpenClosedBoundary L} {γ γ' : OpenBoundary L}
  {W : OpenClosedFamily γ.1 α 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier}
  {W' : OpenClosedFamily γ'.1 α' 0} {e' : Fin α'.numClosed ⊕ Fin α'.numOpen ≃ Fin γ'.1.numOpen}
  {g' : Fin α'.numClosed → EuclideanHalfSpace 2 → W'.carrier}

/-- Unions of surfaces that turn open boundaries into closed ones are of the same kind. -/
theorem IsPrecapping.union (hW : IsPrecapping W e g) (hW' : IsPrecapping W' e' g')
    {Z : OpenClosedFamily (γ.union γ').1 (α.union α') 0}
    {i : ExtendedSimplex 0 → W.carrier → Z.carrier}
    {j : ExtendedSimplex 0 → W'.carrier → Z.carrier} (h : OpenClosedFamily.IsUnion W W' Z i j) :
    ∃ e'' g'', IsPrecapping (γ := γ.union γ') Z e'' g'' ∧
      range (fun k => e'' (.inl k)) =
        unionRims (range fun k => e (.inl k)) (range fun k => e' (.inl k)) := by
  obtain ⟨hT, hW⟩ := hW
  obtain ⟨hT', hW'⟩ := hW'
  have hZ : IsTurnable Z := isTurnable_of_open (γ := γ.union γ') Z
  obtain ⟨e'', g'', h1, h2⟩ := hW.union hW' (isUnion_turn h hT hT' hZ)
  exact ⟨e'', g'', ⟨hZ, h1⟩, h2⟩

end FurtherNotions.CircleCapping

end
