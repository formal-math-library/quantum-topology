/-
Unions of annuli that cap circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.CapBoundary
import Canon.Lemmas.FurtherNotions.CircleCap.Caps
import Canon.Lemmas.FurtherNotions.CircleCap.Renumbered

/-!
# Unions of caps

Strips and one annulus for each circle cap the circles of a boundary type.  Unions of such surfaces
are of the same kind, up to the numbering of the boundaries.

## Main definitions

* `FurtherNotions.CircleCap.IsCaps`: strips and annuli, up to the numbering.

## Main results

* `FurtherNotions.CircleCap.IsCaps.union`: unions.
* `FurtherNotions.CircleCap.exists_isCaps`: every boundary type has such a surface.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellList Set

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α α' β β' : OpenClosedBoundary L}

theorem unionMarks_univ : unionMarks (univ : Set (Fin β.numOpen)) (univ : Set (Fin β'.numOpen)) =
    univ := by
  refine eq_univ_of_forall fun o => ?_
  induction o using Fin.addCases with
  | left i => exact .inl ⟨i, trivial, rfl⟩
  | right i => exact .inr ⟨i, trivial, rfl⟩

theorem unionMarks_empty : unionMarks (∅ : Set (Fin β.numOpen)) (∅ : Set (Fin β'.numOpen)) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact h

variable (K d) in
omit [CharZero K] in
theorem caps_mem (b : L) (n : ℕ) :
    caps K d b n ∈ chainsOfDegree K d (circles L n) (capIntervals b n) (-(n * d)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, neg_zero]
    exact surfaceId_mem
  | succ n ih =>
    have h := unionChains_mem ih (chainClass_mem (K := K) (d := d) (capCell b))
    rw [degree_capCell, show -(n * d) + -d = -((n + 1 : ℕ) * d) by push_cast; ring] at h
    exact h

variable (K d) in
theorem boundaryChain_caps (b : L) (n : ℕ) : boundaryChain K d _ _ (caps K d b n) = 0 := by
  induction n with
  | zero => exact boundaryChain_surfaceRelabel (BoundaryIso.refl _)
  | succ n ih =>
    refine (boundaryChain_unionChains _ (caps_mem K d b n)).trans ?_
    rw [ih, boundaryChain_chainClass (isNodal_capCell b), boundarySum_capCell, map_zero,
      map_zero, LinearMap.zero_apply, zero_add]
    exact smul_zero (M := K) (A := SurfaceChains K d _ _) _

/-- Caps of several circles are a union of caps. -/
theorem isRenumbering_caps (b : L) (m n : ℕ) :
    IsRenumbering (unionMarks univ univ) univ
      (unionChains K d _ _ _ _ (caps K d b m) (caps K d b n)) (caps K d b (m + n)) := by
  induction n with
  | zero =>
    exact (isRenumbering_swap (caps_mem K d b m) surfaceId_mem).trans
      (isRenumbering_empty univ univ (caps K d b m))
  | succ n ih =>
    have h := (isRenumbering_assoc univ univ univ (caps K d b m) (caps K d b n)
      (chainClass K d (capCell b))).symm.trans (ih.union (IsRenumbering.refl univ _)
        (unionChains_mem (caps_mem K d b m) (caps_mem K d b n)) (chainClass_mem (capCell b)))
    rw [unionMarks_univ, unionMarks_univ, unionMarks_univ] at h
    rw [unionMarks_univ]
    exact h

/-- Strips and annuli that cap all circles. -/
abbrev stripsCaps (K : Type w) [Field K] [CharZero K] (d : ℤ) (X : OpenClosedBoundary L) (b : L)
  (n : ℕ) :
    SurfaceChains K d (X.union (circles L n)) (X.union (capIntervals b n)) :=
  unionChains K d X X _ _ (surfaceId K d X) (caps K d b n)

/-- The new intervals. -/
abbrev newIntervals (X : OpenClosedBoundary L) (b : L) (n : ℕ) :
    Set (Fin (X.union (capIntervals b n)).numOpen) := unionMarks ∅ univ

theorem isRenumbering_stripsCaps (X Y : OpenClosedBoundary L) (b : L) (m n : ℕ) :
    IsRenumbering (unionMarks (newIntervals X b m) (newIntervals Y b n))
      (newIntervals (X.union Y) b (m + n))
      (unionChains K d _ _ _ _ (stripsCaps K d X b m) (stripsCaps K d Y b n))
      (stripsCaps K d (X.union Y) b (m + n)) := by
  have hm := caps_mem K d b m
  have hn := caps_mem K d b n
  have hX : surfaceId K d X ∈ chainsOfDegree K d X X 0 := surfaceId_mem
  have hY : surfaceId K d Y ∈ chainsOfDegree K d Y Y 0 := surfaceId_mem
  have h₁ := ((isRenumbering_assoc univ ∅ univ (caps K d b m) (surfaceId K d Y)
    (caps K d b n)).symm.trans (((isRenumbering_swap hm hY).union (.refl univ _)
      (unionChains_mem hm hY) hn).trans (isRenumbering_assoc ∅ univ univ _ _ _))).trans
    ((IsRenumbering.refl ∅ _).union (isRenumbering_caps b m n) hY (caps_mem K d b (m + n)))
  have h₂ := (isRenumbering_assoc ∅ univ (newIntervals Y b n) (surfaceId K d X) (caps K d b m)
    (stripsCaps K d Y b n)).trans (((IsRenumbering.refl ∅ _).union h₁ hX
      (unionChains_mem hY (caps_mem K d b (m + n)))).trans
        (isRenumbering_assoc ∅ ∅ univ _ _ _).symm)
  have e : unionChains K d X X Y Y (surfaceId K d X) (surfaceId K d Y) =
      surfaceId K d (X.union Y) := by
    have h := unionChains_surfaceRelabel (K := K) (d := d) (BoundaryIso.refl X) (BoundaryIso.refl Y)
    rwa [BoundaryIso.union_refl_refl, surfaceRelabel_refl, surfaceRelabel_refl,
      surfaceRelabel_refl] at h
  rw [e, unionMarks_empty] at h₂
  exact h₂

theorem stripsCaps_mem (X : OpenClosedBoundary L) (b : L) (n : ℕ) :
    stripsCaps K d X b n ∈ chainsOfDegree K d _ _ (-(n * d)) := by
  rw [← zero_add (-(n * d))]
  exact unionChains_mem surfaceId_mem (caps_mem K d b n)

theorem boundaryChain_stripsCaps (X : OpenClosedBoundary L) (b : L) (n : ℕ) :
    boundaryChain K d _ _ (stripsCaps K d X b n) = 0 := by
  rw [boundaryChain_unionChains _ surfaceId_mem, boundaryChain_caps, map_zero,
    ← surfaceRelabel_refl, boundaryChain_surfaceRelabel, map_zero, LinearMap.zero_apply, zero_add]
  exact smul_zero (M := K) (A := SurfaceChains K d _ _) _

/-- Up to the numbering of the boundaries, the chain `x` consists of strips and `n` annuli, which
end in the intervals in `J`. -/
def IsCaps (b : L) (J : Set (Fin β.numOpen)) (n : ℕ) (x : SurfaceChains K d α β) : Prop :=
  ∃ X : OpenClosedBoundary L, X.numClosed = 0 ∧
    IsRenumbering J (newIntervals X b n) x (stripsCaps K d X b n)

namespace IsCaps

variable {b : L} {J : Set (Fin β.numOpen)} {J' : Set (Fin β'.numOpen)} {m n : ℕ}
  {x : SurfaceChains K d α β} {x' : SurfaceChains K d α' β'}

theorem mem (h : IsCaps b J n x) : x ∈ chainsOfDegree K d α β (-(n * d)) :=
  let ⟨X, _, h⟩ := h
  h.mem (stripsCaps_mem X b n)

theorem boundaryChain_eq_zero (h : IsCaps b J n x) : boundaryChain K d α β x = 0 :=
  let ⟨X, _, h⟩ := h
  h.boundaryChain_eq_zero (stripsCaps_mem X b n) (boundaryChain_stripsCaps X b n)

/-- **Unions** of caps are caps. -/
theorem union (h : IsCaps b J m x) (h' : IsCaps b J' n x') :
    IsCaps b (unionMarks J J') (m + n) (unionChains K d α β α' β' x x') := by
  have hx := h.mem
  obtain ⟨X, hX, h⟩ := h
  obtain ⟨Y, hY, h'⟩ := h'
  exact ⟨X.union Y, by simp [OpenClosedBoundary.union, hX, hY],
    (h.union h' hx (stripsCaps_mem Y b n)).trans (isRenumbering_stripsCaps X Y b m n)⟩

end IsCaps

section Existence

theorem numClosed_circles (n : ℕ) : (circles L n).numClosed = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem numOpen_circles (n : ℕ) : (circles L n).numOpen = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 0) ih

theorem capIntervals_eq (b : L) (n : ℕ) : capIntervals b n = ⟨0, n, fun _ => b, fun _ => b⟩ := by
  induction n with
  | zero =>
    exact congrArg₂ (OpenClosedBoundary.mk 0 0) (funext fun i => i.elim0)
      (funext fun i => i.elim0)
  | succ n ih =>
    rw [capIntervals, ih]
    refine congrArg₂ (OpenClosedBoundary.mk 0 (n + 1)) (funext fun i => ?_) (funext fun i => ?_) <;>
      induction i using Fin.lastCases with
      | last => exact Fin.append_right (fun _ : Fin n => b) (fun _ : Fin 1 => b) 0
      | cast i => exact Fin.append_left (fun _ : Fin n => b) (fun _ : Fin 1 => b) i

variable (K d) in
/-- **Every boundary type has caps.** -/
theorem exists_isCaps (b : L) (hβ : β.numClosed = 0)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.numOpen)
    (hb : ∀ k, β.src (e (.inl k)) = b ∧ β.tgt (e (.inl k)) = b)
    (he : ∀ k, β.src (e (.inr k)) = α.src k ∧ β.tgt (e (.inr k)) = α.tgt k) :
    ∃ x : SurfaceChains K d α β, IsCaps b (range fun k => e (.inl k)) α.numClosed x := by
  let X : OpenClosedBoundary L := ⟨0, α.numOpen, α.src, α.tgt⟩
  let n := α.numClosed
  have hn : (capIntervals b n).numOpen = n := by rw [capIntervals_eq]
  have hl : ∀ k, (capIntervals b n).src k = b ∧ (capIntervals b n).tgt k = b := by
    rw [capIntervals_eq]
    exact fun _ => ⟨rfl, rfl⟩
  have : IsEmpty (Fin (circles L n).numOpen) := by
    rw [numOpen_circles]
    exact Fin.isEmpty
  let σ : BoundaryIso (X.union (circles L n)) α :=
    { closed := finCongr ((Nat.zero_add _).trans (numClosed_circles n))
      intervals := finCongr (congrArg (α.numOpen + ·) (numOpen_circles n))
      src_eq := Fin.addCases (fun k => (Fin.append_left _ _ k).symm) isEmptyElim
      tgt_eq := Fin.addCases (fun k => (Fin.append_left _ _ k).symm) isEmptyElim }
  let t : Fin (X.union (capIntervals b n)).numOpen ≃ Fin β.numOpen :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr (finCongr hn)).trans
      ((Equiv.sumComm _ _).trans e))
  have ht₁ : ∀ k, t (Fin.castAdd _ k) = e (.inr k) := fun k => by
    show e (Sum.swap (Sum.map id (finCongr hn) (finSumFinEquiv.symm (Fin.castAdd _ k)))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have ht₂ : ∀ k, t (Fin.natAdd _ k) = e (.inl (finCongr hn k)) := fun k => by
    show e (Sum.swap (Sum.map id (finCongr hn) (finSumFinEquiv.symm (Fin.natAdd _ k)))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  let τ : BoundaryIso (X.union (capIntervals b n)) β :=
    { closed := finCongr ((Nat.zero_add _).trans
        (show (capIntervals b n).numClosed = β.numClosed by rw [capIntervals_eq, hβ]))
      intervals := t
      src_eq := Fin.addCases
        (fun k => ((congrArg _ (ht₁ k)).trans (he k).1).trans (Fin.append_left _ _ k).symm)
        fun k => ((congrArg _ (ht₂ k)).trans ((hb _).1.trans (hl k).1.symm)).trans
          (Fin.append_right _ _ k).symm
      tgt_eq := Fin.addCases
        (fun k => ((congrArg _ (ht₁ k)).trans (he k).2).trans (Fin.append_left _ _ k).symm)
        fun k => ((congrArg _ (ht₂ k)).trans ((hb _).2.trans (hl k).2.symm)).trans
          (Fin.append_right _ _ k).symm }
  refine ⟨glueChain K d _ _ _ (surfaceRelabel K d σ.symm) (glueChain K d _ _ _
    (stripsCaps K d X b n) (surfaceRelabel K d τ)), X, rfl,
    IsRenumbering.symm ⟨σ, τ, 1, ?_, isUnit_one, ?_⟩⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, h, -⟩ | ⟨k, -, rfl⟩, rfl⟩
      · exact h.elim
      · exact ⟨_, (ht₂ k).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, .inr ⟨(finCongr hn).symm k, trivial, rfl⟩, (ht₂ _).trans (by simp)⟩
  · rw [chains_one_smul, ← glueChain_assoc (surfaceRelabel K d σ), glueChain_surfaceRelabel,
      BoundaryIso.self_trans_symm, surfaceRelabel_refl, surfaceId_comp]

end Existence

end FurtherNotions.CircleCap
