/-
Unions of annuli over incoming intervals.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.CapsUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles

/-!
# Unions of annuli

Strips and one annulus for each circle turn incoming circles into intervals.  Unions of such
surfaces are of the same kind.

## Main definitions

* `FurtherNotions.CircleCap.IsAnnuli`: strips and annuli.

## Main results

* `FurtherNotions.CircleCap.IsAnnuli.union`: unions.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization Set
open ChainFactorization.CellList (glueChain relabelling unionChains)

variable {L : Type u} {α α' β β' γ γ' : OpenClosedBoundary L}

section Union

variable (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)
  (e' : Fin α'.numClosed ⊕ Fin α'.numOpen ≃ Fin γ'.numOpen)

/-- The incoming intervals of a union that take the place of the boundaries. -/
def unionIntervals :
    Fin (α.union α').numClosed ⊕ Fin (α.union α').numOpen ≃ Fin (γ.union γ').numOpen :=
  (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((e.sumCongr e').trans finSumFinEquiv))

theorem unionIntervals_inl_castAdd (k : Fin α.numClosed) :
    unionIntervals e e' (.inl (Fin.castAdd _ k)) = Fin.castAdd _ (e (.inl k)) := by
  change finSumFinEquiv (e.sumCongr e' (Equiv.sumSumSumComm _ _ _ _
    (.inl (finSumFinEquiv.symm (Fin.castAdd _ k))))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem unionIntervals_inl_natAdd (k : Fin α'.numClosed) :
    unionIntervals e e' (.inl (Fin.natAdd _ k)) = Fin.natAdd _ (e' (.inl k)) := by
  change finSumFinEquiv (e.sumCongr e' (Equiv.sumSumSumComm _ _ _ _
    (.inl (finSumFinEquiv.symm (Fin.natAdd _ k))))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem unionIntervals_inr_castAdd (k : Fin α.numOpen) :
    unionIntervals e e' (.inr (Fin.castAdd _ k)) = Fin.castAdd _ (e (.inr k)) := by
  change finSumFinEquiv (e.sumCongr e' (Equiv.sumSumSumComm _ _ _ _
    (.inr (finSumFinEquiv.symm (Fin.castAdd _ k))))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem unionIntervals_inr_natAdd (k : Fin α'.numOpen) :
    unionIntervals e e' (.inr (Fin.natAdd _ k)) = Fin.natAdd _ (e' (.inr k)) := by
  change finSumFinEquiv (e.sumCongr e' (Equiv.sumSumSumComm _ _ _ _
    (.inr (finSumFinEquiv.symm (Fin.natAdd _ k))))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Intervals in place of the incoming circles of a union. -/
theorem openCircles_disjointUnion (b : L) (l : CellList α β) (r : CellList α' β') :
    openCircles b (unionIntervals e e') (l.disjointUnion r) =
      (openCircles b e l).disjointUnion (openCircles b e' r) := by
  have h (f : ℕ → ℕ) (w : List (ℕ × Option L)) : (w.map (Prod.map f id)).map (fillCorner b) =
      (w.map (fillCorner b)).map (Prod.map f id) := by
    simp [fillCorner]
  simp only [CellList.disjointUnion_eq, openCircles, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)
  · cases x with
    | disc w => exact congrArg _ (h _ w)
    | annulus c w => exact congrArg _ (h _ w)
    | closedIn c a => exact congrArg (CellItem.openIn · _) (unionIntervals_inl_castAdd e e' c)
    | openIn o a => exact congrArg (CellItem.openIn · _) (unionIntervals_inr_castAdd e e' o)
    | _ => rfl
  · cases x with
    | disc w => exact congrArg _ (h _ w)
    | annulus c w => exact congrArg _ (h _ w)
    | closedIn c a => exact congrArg (CellItem.openIn · _) (unionIntervals_inl_natAdd e e' c)
    | openIn o a => exact congrArg (CellItem.openIn · _) (unionIntervals_inr_natAdd e e' o)
    | _ => rfl

end Union

variable {K : Type w} [Field K] [CharZero K] {d : ℤ}

/-- The chain `t` consists of a strip for each interval of `α` and of an annulus for each circle,
with an incoming interval from `b` to `b`.  These intervals are those in `I`. -/
def IsAnnuli (b : L) (I : Set (Fin γ.numOpen)) (t : SurfaceChains K d γ α) : Prop :=
  ∃ e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen,
    (∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b) ∧
    (∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k) ∧
    I = range (fun k => e (.inl k)) ∧ t = annuli K d b e

/-- Every numbering of the incoming intervals belongs to strips and annuli. -/
theorem exists_isAnnuli (b : L) (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)
    (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
    (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k) :
    ∃ t : SurfaceChains K d γ α, IsAnnuli b (range fun k => e (.inl k)) t :=
  ⟨_, e, h₁, h₂, rfl, rfl⟩

/-- Strips alone. -/
theorem isAnnuli_surfaceId (b : L) (hα : α.numClosed = 0) :
    IsAnnuli b ∅ (surfaceId K d α) := by
  have : IsEmpty (Fin α.numClosed) := by
    rw [hα]
    infer_instance
  refine ⟨Equiv.emptySum _ _, isEmptyElim, fun _ => ⟨rfl, rfl⟩, (range_eq_empty _).symm,
    congrArg _ ?_⟩
  have h : List.finRange α.numClosed = [] := by
    rw [List.finRange_eq_nil_iff, hα]
  simp [openCircles, openItem, relabelling, fillCorner, h, List.map_flatMap]

namespace IsAnnuli

variable {b : L} {I : Set (Fin γ.numOpen)} {t : SurfaceChains K d γ α} {I' : Set (Fin γ'.numOpen)}
  {t' : SurfaceChains K d γ' α'}

/-- Strips and annuli have degree zero. -/
theorem mem (h : IsAnnuli b I t) : t ∈ chainsOfDegree K d γ α 0 := by
  obtain ⟨e, -, -, -, rfl⟩ := h
  exact annuli_mem e b

/-- **Unions of annuli.** -/
theorem union (hγ : γ.numClosed = 0) (hγ' : γ'.numClosed = 0) (h : IsAnnuli b I t)
    (h' : IsAnnuli b I' t') :
    IsAnnuli b (unionMarks I I') (unionChains K d γ α γ' α' t t') := by
  obtain ⟨e, h₁, h₂, rfl, rfl⟩ := h
  obtain ⟨e', h₁', h₂', rfl, rfl⟩ := h'
  have : IsEmpty (Fin (γ.union γ').numClosed) := by
    rw [show (γ.union γ').numClosed = 0 from (congrArg₂ (· + ·) hγ hγ').trans (zero_add 0)]
    infer_instance
  have H₁ : ∀ k, (γ.union γ').src (unionIntervals e e' (.inl k)) = b ∧
      (γ.union γ').tgt (unionIntervals e e' (.inl k)) = b :=
    Fin.addCases (fun k => by
      rw [unionIntervals_inl_castAdd]
      exact ⟨(Fin.append_left _ _ _).trans (h₁ k).1, (Fin.append_left _ _ _).trans (h₁ k).2⟩)
      fun k => by
        rw [unionIntervals_inl_natAdd]
        exact ⟨(Fin.append_right _ _ _).trans (h₁' k).1, (Fin.append_right _ _ _).trans (h₁' k).2⟩
  have H₂ : ∀ k, (γ.union γ').src (unionIntervals e e' (.inr k)) = (α.union α').src k ∧
      (γ.union γ').tgt (unionIntervals e e' (.inr k)) = (α.union α').tgt k :=
    Fin.addCases (fun k => by
      rw [unionIntervals_inr_castAdd]
      exact ⟨(Fin.append_left _ _ _).trans ((h₂ k).1.trans (Fin.append_left _ _ _).symm),
        (Fin.append_left _ _ _).trans ((h₂ k).2.trans (Fin.append_left _ _ _).symm)⟩)
      fun k => by
        rw [unionIntervals_inr_natAdd]
        exact ⟨(Fin.append_right _ _ _).trans ((h₂' k).1.trans (Fin.append_right _ _ _).symm),
          (Fin.append_right _ _ _).trans ((h₂' k).2.trans (Fin.append_right _ _ _).symm)⟩
  refine ⟨unionIntervals e e', H₁, H₂, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨_, ⟨k, rfl⟩, rfl⟩)
      · exact ⟨_, unionIntervals_inl_castAdd e e' k⟩
      · exact ⟨_, unionIntervals_inl_natAdd e e' k⟩
    · rintro _ ⟨k, rfl⟩
      revert k
      exact Fin.addCases (fun k => .inl ⟨_, ⟨k, rfl⟩, (unionIntervals_inl_castAdd e e' k).symm⟩)
        fun k => .inr ⟨_, ⟨k, rfl⟩, (unionIntervals_inl_natAdd e e' k).symm⟩
  · have h := CellList.chainClass_disjointUnion_relabelling (K := K) (d := d) (BoundaryIso.refl α)
      (BoundaryIso.refl α')
    rw [BoundaryIso.union_refl_refl] at h
    have h' := respectsRelations_openCircles (K := K) (d := d) (β := α.union α') H₁ H₂
    rw [annuli, annuli, CellList.unionChains_chainClass, ← openCircles_disjointUnion]
    exact (liftChains_chainClass h' ((isNodal_relabelling_refl α).disjointUnion
      (isNodal_relabelling_refl α'))).symm.trans ((congrArg (liftChains _ h') h).trans
        (liftChains_chainClass h' (isNodal_relabelling_refl (α.union α'))))

variable (hγ : γ.numClosed = 0)

include hγ

/-- Strips and annuli do not degenerate. -/
theorem boundaryChain_eq_zero (h : IsAnnuli b I t) : CellList.boundaryChain K d γ α t = 0 := by
  obtain ⟨e, h₁, h₂, -, rfl⟩ := h
  exact boundaryChain_annuli hγ e b h₁ h₂

/-- **Gluing annuli to the incoming circles.** -/
theorem isOpening (h : IsAnnuli b I t) : IsOpening I fun β => glueChain K d γ α β t := by
  obtain ⟨e, h₁, h₂, rfl, rfl⟩ := h
  exact isOpening_annuli hγ e b h₁ h₂

end IsAnnuli

end FurtherNotions.CircleCap
