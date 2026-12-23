/-
Points of the collars of the boundaries of a surface.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.UnionExists

/-!
# Points of collars

The collars of all boundaries of a boundary type together.  Identifications of boundaries and unions
act on their points.

## Main definitions

* `FurtherNotions.OpenClosedModuli.EndPoint`: the points of the collars.
* `FurtherNotions.OpenClosedModuli.EndPoint.map`: the action of an identification.
* `FurtherNotions.OpenClosedModuli.EndPoint.inl`, `inr`: the collars of a union.
-/

open ChainFactorization Function StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L}

/-- The points of the collars of all boundaries. -/
abbrev EndPoint (α : OpenClosedBoundary L) : Type :=
  (k : Fin α.numClosed ⊕ Fin α.numOpen) × collar k

namespace EndPoint

theorem ext {p q : EndPoint α} (h : p.1 = q.1) (h' : p.2.1 = q.2.1) : p = q := by
  obtain ⟨k, z⟩ := p
  obtain ⟨l, w⟩ := q
  obtain rfl : k = l := h
  obtain rfl : z = w := Subtype.ext h'
  rfl

/-- The point of the collar of the boundary that takes the place of another one. -/
def relabel (f : Fin α.numClosed → Fin β.numClosed) (g : Fin α.numOpen → Fin β.numOpen)
    (p : EndPoint α) : EndPoint β :=
  ⟨p.1.map f g, p.2.1, (collar_map f g p.1).symm ▸ p.2.2⟩

theorem relabel_injective {f : Fin α.numClosed → Fin β.numClosed}
    {g : Fin α.numOpen → Fin β.numOpen}
    (hf : Injective f) (hg : Injective g) : Injective (relabel (α := α) (β := β) f g) :=
  fun _ _ h => ext ((Sum.map_injective.2 ⟨hf, hg⟩) (congrArg Sigma.fst h))
    (congrArg (fun p : EndPoint β => p.2.1) h)

/-- The action of an identification of boundaries. -/
def map (e : BoundaryIso α β) : EndPoint α → EndPoint β := relabel e.closed e.intervals

theorem map_refl (p : EndPoint α) : map (.refl α) p = p := by
  obtain ⟨k | k, z⟩ := p <;> rfl

theorem map_trans (e : BoundaryIso α β) (f : BoundaryIso β γ) (p : EndPoint α) :
    map (e.trans f) p = map f (map e p) := by
  obtain ⟨k | k, z⟩ := p <;> rfl

theorem map_symm (e : BoundaryIso α β) (p : EndPoint β) : map e (map e.symm p) = p := by
  rw [← map_trans, BoundaryIso.symm_trans_self, map_refl]

theorem map_surjective (e : BoundaryIso α β) : Surjective (map e) := fun p => ⟨_, map_symm e p⟩

theorem map_injective (e : BoundaryIso α β) : Injective (map e) :=
  relabel_injective e.closed.injective e.intervals.injective

/-- The collars of the first part of a union. -/
def inl (β : OpenClosedBoundary L) : EndPoint α → EndPoint (α.union β) :=
  relabel (β := α.union β) (Fin.castAdd _) (Fin.castAdd _)

/-- The collars of the second part of a union. -/
def inr (α : OpenClosedBoundary L) : EndPoint β → EndPoint (α.union β) :=
  relabel (β := α.union β) (Fin.natAdd _) (Fin.natAdd _)

theorem exists_inl_or_inr (p : EndPoint (α.union β)) :
    (∃ q, inl β q = p) ∨ ∃ q, inr α q = p := by
  obtain ⟨k, z⟩ := p
  obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := exists_union_index k
  · exact .inl ⟨⟨l, z.1, collar_map (Fin.castAdd β.numClosed) (Fin.castAdd β.numOpen) l ▸ z.2⟩,
      ext rfl rfl⟩
  · exact .inr ⟨⟨l, z.1, collar_map (Fin.natAdd α.numClosed) (Fin.natAdd α.numOpen) l ▸ z.2⟩,
      ext rfl rfl⟩

theorem map_union_inl (e : BoundaryIso α α') (f : BoundaryIso β β') (p : EndPoint α) :
    map (e.union f) (inl β p) = inl β' (map e p) := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (BoundaryIso.union_closed_castAdd e f k)) rfl
  · exact ext (congrArg Sum.inr (BoundaryIso.union_intervals_castAdd e f k)) rfl

theorem map_union_inr (e : BoundaryIso α α') (f : BoundaryIso β β') (p : EndPoint β) :
    map (e.union f) (inr α p) = inr α' (map f p) := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (BoundaryIso.union_closed_natAdd e f k)) rfl
  · exact ext (congrArg Sum.inr (BoundaryIso.union_intervals_natAdd e f k)) rfl

theorem map_assoc_inl_inl (p : EndPoint α) :
    map (.assoc α β γ) (inl γ (inl β p)) = inl (β.union γ) p := by
  obtain ⟨k | k, z⟩ := p <;> exact ext rfl rfl

theorem map_assoc_inl_inr (p : EndPoint β) :
    map (.assoc α β γ) (inl γ (inr α p)) = inr α (inl γ p) := by
  obtain ⟨k | k, z⟩ := p <;> exact ext rfl rfl

theorem map_assoc_inr (p : EndPoint γ) :
    map (.assoc α β γ) (inr (α.union β) p) = inr α (inr β p) := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (Fin.ext (Nat.add_assoc _ _ _))) rfl
  · exact ext (congrArg Sum.inr (Fin.ext (Nat.add_assoc _ _ _))) rfl

theorem map_swap_inl (p : EndPoint α) : map (.swap α β) (inl β p) = inr β p := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (finAddFlip_apply_castAdd k _)) rfl
  · exact ext (congrArg Sum.inr (finAddFlip_apply_castAdd k _)) rfl

theorem map_swap_inr (p : EndPoint β) : map (.swap α β) (inr α p) = inl α p := by
  obtain ⟨k | k, z⟩ := p
  · exact ext (congrArg Sum.inl (finAddFlip_apply_natAdd k _)) rfl
  · exact ext (congrArg Sum.inr (finAddFlip_apply_natAdd k _)) rfl

end EndPoint

end FurtherNotions.OpenClosedModuli
