/-
Rigid discs of a conormal torus as classes of discs.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.KnotContact.BoundaryOrder.Points

/-!
# Rigid discs

The points of the moduli spaces of dimension zero are the classes of the discs of index one.  So a
sum over rigid discs is a sum over classes of discs, with the words in the order of the boundary.

## Main results

* `Supplements.exists_rigidDisc`, `Supplements.rigidDisc_eq`: a disc of index one represents one
  rigid disc.
* `Supplements.exists_sum_rigidDisc_iff`: a sum over rigid discs is a sum over classes of discs.
-/

open ContactCurves.ConormalDGA (isSame_symm isSame_trans)

noncomputable section

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {hN : IsSeifertNormal K N}
  {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c} {c : ReebChord K}
  {D E : ConeDisc K J}

/-- Discs that are the same have the same index. -/
theorem isRigid_of_isSame (h : D.IsSame E) (hD : D.IsRigid) : E.IsRigid := by
  have key (D : ConeDisc K J) : D.IsRigid ↔ D.positive.degree =
      ((List.ofFn D.negative).map ReebChord.degree).sum + 1 := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  obtain ⟨h1, h2⟩ := chords_eq_of_isSame h
  rwa [key, h1, h2, ← key]

/-- The discs that represent a rigid disc have index one and are positive at its chord, and they
have its negative chords and its classes. -/
theorem exists_of_mem_discs {x : RigidDisc J hN path c} (hD : D ∈ discs x.point) :
    (D.positive = c ∧ D.IsRigid) ∧ x.negative = (List.ofFn D.negative).reverse ∧
      ∃ B, D.HasArcClasses hN path B ∧ List.ofFn B = x.2.1 := by
  have h := x.2.2.2 D hD
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hD
  exact ⟨⟨h1, h⟩, by rw [h2, List.reverse_reverse]; rfl, h3⟩

/-- **Every disc of index one represents a rigid disc.** -/
theorem exists_rigidDisc (hN : IsSeifertNormal K N) (path : ∀ c : ReebChord K, CappingPath b c)
    (h : D.positive = c ∧ D.IsRigid) : ∃ x : RigidDisc J hN path c, D ∈ discs x.point := by
  obtain ⟨B, hB, -⟩ := D.existsUnique_hasArcClasses hN path
  let x : PuncturedDisc J hN path c (List.ofFn D.negative).reverse (List.ofFn B) :=
    Quot.mk _ ⟨D, h.1, (List.reverse_reverse _).symm, B, hB, rfl⟩
  have hx : D ∈ discs x := ⟨_, rfl⟩
  exact ⟨⟨_, _, x, fun E hE => isRigid_of_isSame ((mem_discs_iff hx).1 hE) h.2⟩, hx⟩

/-- **A disc represents at most one rigid disc.** -/
theorem rigidDisc_eq {x y : RigidDisc J hN path c} (hx : D ∈ discs x.point)
    (hy : D ∈ discs y.point) : x = y := by
  obtain ⟨-, h1, B, hB, h2⟩ := exists_of_mem_discs hx
  obtain ⟨-, h3, B', hB', h4⟩ := exists_of_mem_discs hy
  obtain rfl := (D.existsUnique_hasArcClasses hN path).unique hB hB'
  obtain ⟨q, A, x, _⟩ := x
  obtain ⟨q', A', y, _⟩ := y
  obtain rfl : q = q' := h1.trans h3.symm
  obtain rfl : A = A' := h2.symm.trans h4
  obtain rfl : x = y := eq_of_mem_discs hx hy
  rfl

/-- **A sum over rigid discs is a sum over classes of discs**, where each disc has the sign and the
weight of its class. -/
theorem exists_sum_rigidDisc_iff (hN : IsSeifertNormal K N)
    (path : ∀ c : ReebChord K, CappingPath b c) (c : ReebChord K)
    {value : ConeDisc K J → ℤˣ → (Fin 3 → ℤ) → Prop} {v : FreeAlgebra Coefficient (ReebChord K)} :
    (∃ (_ : Fintype (RigidDisc J hN path c)) (σ : RigidDisc J hN path c → ℤˣ)
        (m : RigidDisc J hN path c → Fin 3 → ℤ),
      (∀ x, ∀ D ∈ discs x.point, value D (σ x) (m x)) ∧
      v = ∑ x, signedMonomial (σ x) (m x) • chordProduct x.negative) ↔
    IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid) ConeDisc.IsSame value
      (fun D => ((List.ofFn D.negative).reverse.map (FreeAlgebra.ι Coefficient)).prod) v := by
  have word {x : RigidDisc J hN path c} {D : ConeDisc K J} (hD : D ∈ discs x.point) :
      chordProduct x.negative =
        ((List.ofFn D.negative).reverse.map (FreeAlgebra.ι Coefficient)).prod := by
    rw [(exists_of_mem_discs hD).2.1]
    rfl
  constructor
  · rintro ⟨_, σ, m, hv, h⟩
    choose D hD using fun x : RigidDisc J hN path c => nonempty_discs x.point
    let e := (Fintype.equivFin (RigidDisc J hN path c)).symm
    refine ⟨_, fun i => D (e i), fun i => σ (e i), fun i => m (e i), fun i =>
      ⟨(exists_of_mem_discs (hD _)).1, hv _ _ (hD _)⟩, fun i j hij =>
      e.injective (rigidDisc_eq ((mem_discs_iff (hD _)).2 hij) (hD _)), fun E hE => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := exists_rigidDisc hN path hE
      obtain ⟨i, rfl⟩ := e.surjective x
      exact ⟨i, (mem_discs_iff (hD _)).1 hx, hv _ _ hx⟩
    · rw [h, ← e.sum_comp]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (word (hD _))
  · rintro ⟨n, D, σ, m, hD, hinj, hall, h⟩
    choose f hf using fun i => exists_rigidDisc hN path (hD i).1
    have hf' : Function.Bijective f := by
      refine ⟨fun i j hij => hinj i j ((mem_discs_iff (hf i)).1 (hij ▸ hf j)), fun x => ?_⟩
      obtain ⟨E, hE⟩ := nonempty_discs x.point
      obtain ⟨i, hi, -⟩ := hall E (exists_of_mem_discs hE).1
      exact ⟨i, rigidDisc_eq ((mem_discs_iff (hf i)).2 hi) hE⟩
    let e := Equiv.ofBijective f hf'
    let : Fintype (RigidDisc J hN path c) := .ofEquiv _ e
    refine ⟨this, fun x => σ (e.symm x), fun x => m (e.symm x), fun x E hE => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, hj, hv⟩ := hall E (exists_of_mem_discs hE).1
      obtain rfl := hinj j i (isSame_trans hj (isSame_symm ((mem_discs_iff (hf i)).1 hE)))
      beta_reduce
      rwa [e.symm_apply_apply]
    · rw [h]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      beta_reduce
      rw [e.symm_apply_apply]
      exact congrArg _ (word (hf i)).symm

end Supplements
