/-
The branes of annuli between circles and intervals.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Chains
import Canon.Lemmas.FurtherNotions.CircleCap.CapsUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles

/-!
# The branes of annuli

The annuli between circles and intervals from `b` to `b` have the brane `b` on their free boundary.

## Main results

* `FurtherNotions.CircleCap.branesProj_annuli`: annuli with an incoming interval.
* `FurtherNotions.CircleCap.IsCaps.branesProj_eq`: annuli with an outgoing interval.
-/

universe w u

namespace ChainFactorization

variable {L : Type u} {α β : OpenClosedBoundary L}

theorem BoundaryIso.branes_eq (e : BoundaryIso α β) : α.branes = β.branes := by
  have h₁ : α.src = β.src ∘ e.intervals := funext fun o => (e.src_eq o).symm
  have h₂ : α.tgt = β.tgt ∘ e.intervals := funext fun o => (e.tgt_eq o).symm
  rw [OpenClosedBoundary.branes, h₁, h₂, e.intervals.surjective.range_comp,
    e.intervals.surjective.range_comp]
  rfl

theorem branes_union (α β : OpenClosedBoundary L) :
    (α.union β).branes = α.branes ∪ β.branes := by
  have h {m n : ℕ} (f : Fin m → L) (g : Fin n → L) :
      Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, (Fin.append_left f g i).symm⟩
      | right i => exact .inr ⟨i, (Fin.append_right f g i).symm⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, Fin.append_left f g i⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, Fin.append_right f g i⟩
  rw [OpenClosedBoundary.branes, OpenClosedBoundary.branes, OpenClosedBoundary.branes,
    Set.union_union_union_comm]
  exact congrArg₂ (· ∪ ·) (h _ _) (h _ _)

end ChainFactorization

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellList

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}
  {b : L} {S : Set L}

theorem itemBranes_openCircles {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen}
    {l : CellList α β} : itemBranes (openCircles b e l) ⊆ insert b (itemBranes l) := by
  have h (w : List (ℕ × Option L)) :
      wordBranes (w.map (fillCorner b)) ⊆ insert b (wordBranes w) := by
    intro v hv
    obtain ⟨x, hx, hv⟩ := List.mem_map.1 (mem_wordBranes.1 hv)
    obtain ⟨⟨a, c⟩, hc, rfl⟩ := List.mem_map.1 hx
    cases c with
    | none => exact .inl (Option.some.inj hv).symm
    | some c => exact .inr (mem_wordBranes.2 (List.mem_map.2 ⟨_, hc, hv⟩))
  intro v hv
  obtain ⟨_, hy, hv⟩ := mem_itemBranes.1 hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have : v ∈ insert b x.branes := by
    cases x with
    | freeDisc => exact .inr hv
    | _ => exact h _ hv
  exact this.imp id fun h => mem_itemBranes.2 ⟨x, hx, h⟩

omit [CharZero K] in
theorem branesProj_surfaceRelabel (e : BoundaryIso α β) (h : α.branes ⊆ S) :
    branesProj K d S (surfaceRelabel K d e) = surfaceRelabel K d e :=
  branesProj_chainClass (isNodal_relabelling_iso e) (itemBranes_relabelling _ _ ▸ h)

/-- **Annuli over intervals from `b` to `b`** have the brane `b` on their free boundary. -/
theorem branesProj_annuli (hγ : γ.numClosed = 0)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)
    (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
    (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k) (hb : b ∈ S)
    (hα : α.branes ⊆ S) : branesProj K d S (annuli K d b e) = annuli K d b e :=
  have : IsEmpty (Fin γ.numClosed) := hγ ▸ inferInstance
  branesProj_chainClass (isNodal_openCircles h₁ h₂ (isNodal_relabelling_refl α))
    (itemBranes_openCircles.trans (Set.insert_subset hb (itemBranes_relabelling _ _ ▸ hα)))

omit [CharZero K] in
theorem branesProj_caps (hb : b ∈ S) (n : ℕ) :
    branesProj K d S (caps K d b n) = caps K d b n := by
  induction n with
  | zero => exact branesProj_surfaceRelabel (.refl _) (by simp [OpenClosedBoundary.branes, circles])
  | succ n ih =>
    refine (unionChains_branesProj _ _).symm.trans (congrArg₂ (fun x => unionChains K d _ _ _ _ x)
      ih (branesProj_chainClass (isNodal_capCell b) ?_))
    simp [capCell, hb, wordBranes]

/-- **Annuli that cap circles** have the brane of the new intervals on their free boundary. -/
theorem IsCaps.branesProj_eq {J : Set (Fin β.numOpen)} {n : ℕ} {x : SurfaceChains K d α β}
    (hx : IsCaps b J n x) (hb : b ∈ S) (hα : α.branes ⊆ S) : branesProj K d S x = x := by
  obtain ⟨X, -, e, f, s, -, -, h⟩ := hx
  have hX : X.branes ⊆ S := Set.subset_union_left.trans
    ((branes_union X _).symm.subset.trans (e.branes_eq.symm.subset.trans hα))
  have hY : β.branes ⊆ S := by
    rw [f.branes_eq, branes_union]
    refine Set.union_subset hX ?_
    rw [capIntervals_eq]
    rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact hb
  have h' := congrArg (branesProj K d S) h
  rw [map_smul, ← glueChain_branesProj, ← glueChain_branesProj, branesProj_surfaceRelabel f hY,
    branesProj_surfaceRelabel e hα, ← unionChains_branesProj, branesProj_caps hb,
    ← surfaceRelabel_refl, branesProj_surfaceRelabel _ hX, surfaceRelabel_refl, ← h] at h'
  exact (comp_surfaceRelabel_symm f _).symm.trans ((congrArg (fun y => glueChain K d _ _ _ y
    (surfaceRelabel K d f.symm)) h').trans (comp_surfaceRelabel_symm f x))

end FurtherNotions.CircleCap
