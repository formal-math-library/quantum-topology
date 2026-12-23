/-
A single string that threads a two-cell.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.NotTransparent
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimGroundState

/-!
# A single string that threads a two-cell

An open string in the bulk that threads a two-cell commutes with the Hamiltonian except at its ends,
and makes a deconfined pair of point excitations, if and only if its label is transparent.

If the label is not transparent, then the operator `B` of a two-cell that the string threads and the
operator `W` of the string satisfy `B W B = 0`. Hence they do not commute, as `W B` does not vanish
on the state without strings.

## Main results

* `FurtherTheorems.WalkerWang.BulkPath.commutesExceptAt_op_iff`
* `FurtherTheorems.WalkerWang.BulkPath.createsDeconfinedExcitations_op_iff`
-/

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings FurtherNotions.WalkerWang

universe u

namespace FurtherTheorems.WalkerWang.BulkPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F P Q : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q} {s : M} {p : P}

/-- A string does not vanish on the state that the operator of a two-cell away from its end makes of
the state without strings. -/
theorem op_mul_plaquetteOp_ne_zero (C : StringPath K) (hC : C.IsOpenPath) (hs : s ≠ T.one)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) (hp : C.target ∉ L.plaquetteVertices p) :
    C.op T B b s * L.plaquetteOp T B b p ≠ 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  obtain ⟨x, hx, hv, he⟩ := exists_empty_state T b
  -- the operator of the two-cell leaves the edges at the end of the string empty
  have hempty : emptyPart Γ T C.target x = x := PiLp.ext fun c => by
    rw [emptyPart_apply]
    refine ite_eq_left_iff.2 fun hc => ?_
    obtain ⟨d, hd⟩ := not_forall.1 hc
    have h := labelPart_apply b (Γ.edge d) T.one x c
    rw [he, if_neg fun h => hd fun _ => dartLabel_dir_eq_one_iff.1 h] at h
    exact h.symm
  have hcomm : Commute ((ofSystem S).plaquetteOp T B b p) (emptyPart Γ T C.target) :=
    commute_plaquetteOp_diagonal B b fun c c' h => if_congr (forall₂_congr fun d hd => by
      rw [← dartLabel_dir_eq_one_iff (b := b), h _ fun y hy hy0 he =>
        hp (hd ▸ vert_mem_plaquetteVertices_of_edge_eq hy hy0 he.symm), dartLabel_dir_eq_one_iff])
      rfl rfl
  intro h
  refine C.vertexProj_target_op_ne (B := B) (b := b) hC.1 hC.2 hs
    (Ω := (ofSystem S).plaquetteOp T B b p x) (fun v => ?_) ?_ ?_
  · rw [← mul_apply_eq_comp, ((ofSystem S).commute_vertexProj_plaquetteOp T B b v p).eq,
      mul_apply_eq_comp, hv]
  · rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, hempty]
    exact plaquetteOp_ne_zero B S b hx hv (he _)
  · rw [← mul_apply_eq_comp (C.op T B b s), h]
    simp

/-- **An open string in the bulk that threads a two-cell** and whose label is not the unit commutes
with the Hamiltonian except at its ends if and only if its label is transparent. -/
theorem commutesExceptAt_op_iff (C : BulkPath L K i) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p,
    x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hC : C.IsOpenPath)
    (hs : s ≠ T.one) (hp : C.threaded.Nonempty) :
    CommutesExceptAt L T B b (C.op T B b s) C.source C.target ↔ IsTransparent B s := by
  refine ⟨fun h => by_contra fun hs' => ?_, C.commutesExceptAt_op once⟩
  obtain ⟨p, hp⟩ := hp
  have hst := (C.mem_threaded p).1 hp
  rw [C.mem_sourceCells, C.mem_targetCells] at hst
  refine op_mul_plaquetteOp_ne_zero (B := B) (b := b) C.toStringPath hC hs once hst.2.1 ?_
  have hB := (L.isStarProjection_plaquetteOp (T := T) B b p).isIdempotentElem.eq
  rw [← hB, ← mul_assoc, (h.plaquetteOp p hst.1 hst.2.1).eq]
  exact C.plaquetteOp_mul_op_mul_plaquetteOp_of_not_isTransparent once hs' hp

/-- Such a string makes deconfined excitations if and only if its label is transparent. -/
theorem createsDeconfinedExcitations_op_iff {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (C : BulkPath L K i) (hC : C.IsOpenPath) (hs : s ≠ T.one) (hp : C.threaded.Nonempty) :
    CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target ↔ IsTransparent B s :=
  ⟨fun h => (C.commutesExceptAt_op_iff S.once hC hs hp).1 h.1,
    C.createsDeconfinedExcitations_op S hC hs⟩

end FurtherTheorems.WalkerWang.BulkPath
