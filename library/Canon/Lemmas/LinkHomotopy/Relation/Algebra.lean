/-
The groupoid laws for homotopy of paths inside a set.
-/
import Canon.Lemmas.LinkHomotopy.HomotopicIn

/-!
# Groupoid laws inside a set

Homotopy inside a set satisfies the laws of the fundamental groupoid, and it is carried along by
continuous maps.

## Main results

* `Path.HomotopicIn.refl_trans`, `Path.HomotopicIn.trans_refl`, `Path.HomotopicIn.trans_symm`,
  `Path.HomotopicIn.symm_trans`, `Path.HomotopicIn.map`.
* `Path.HomotopicIn.conj_change`: conjugating a loop by another path to its base point.
-/

open Set
open scoped unitInterval

namespace Path.HomotopicIn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {a b c : X}

/-- Homotopy inside a set, read from an equation in the fundamental groupoid of the subspace. -/
theorem of_quotient_eq {p q : Path a b} (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S)
    (h : Path.Homotopic.Quotient.mk (p.subtypeMk hp) =
      Path.Homotopic.Quotient.mk (q.subtypeMk hq)) : p.HomotopicIn S q :=
  ⟨hp, hq, Path.Homotopic.Quotient.eq.1 h⟩

/-- A constant path in front changes nothing. -/
theorem refl_trans {p : Path a b} (hp : ∀ t, p t ∈ S) :
    ((Path.refl a).trans p).HomotopicIn S p := by
  have ha : ∀ t, Path.refl a t ∈ S := fun _ => by simpa using hp 0
  refine of_quotient_eq (trans_mem ha hp) hp ?_
  rw [subtypeMk_trans _ _ ha hp, Path.Homotopic.Quotient.mk_trans,
    show (Path.refl a).subtypeMk ha = Path.refl _ from Path.ext (funext fun t => rfl),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

/-- A constant path at the end changes nothing. -/
theorem trans_refl {p : Path a b} (hp : ∀ t, p t ∈ S) :
    (p.trans (Path.refl b)).HomotopicIn S p := by
  have hb : ∀ t, Path.refl b t ∈ S := fun _ => by simpa using hp 1
  refine of_quotient_eq (trans_mem hp hb) hp ?_
  rw [subtypeMk_trans _ _ hp hb, Path.Homotopic.Quotient.mk_trans,
    show (Path.refl b).subtypeMk hb = Path.refl _ from Path.ext (funext fun t => rfl),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

/-- A path followed by its reverse is null homotopic. -/
theorem trans_symm {p : Path a b} (hp : ∀ t, p t ∈ S) :
    (p.trans p.symm).HomotopicIn S (Path.refl a) := by
  have ha : ∀ t, Path.refl a t ∈ S := fun _ => by simpa using hp 0
  refine of_quotient_eq (trans_mem hp (symm_mem hp)) ha ?_
  rw [subtypeMk_trans _ _ hp (symm_mem hp), subtypeMk_symm p hp,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm,
    show (Path.refl a).subtypeMk ha = Path.refl _ from Path.ext (funext fun t => rfl),
    Path.Homotopic.Quotient.mk_refl]

/-- The reverse of a path followed by the path is null homotopic. -/
theorem symm_trans {p : Path a b} (hp : ∀ t, p t ∈ S) :
    (p.symm.trans p).HomotopicIn S (Path.refl b) := by
  simpa using trans_symm (p := p.symm) (symm_mem hp)

/-- Conjugating a loop by another path to its base point conjugates its class by the loop that
compares the two paths. -/
theorem conj_change {u v : Path a b} {o : Path b b} (hu : ∀ t, u t ∈ S) (hv : ∀ t, v t ∈ S)
    (ho : ∀ t, o t ∈ S) :
    ((u.trans o).trans u.symm).HomotopicIn S
      (((u.trans v.symm).trans ((v.trans o).trans v.symm)).trans (u.trans v.symm).symm) := by
  have hv' := symm_mem hv
  have hu' := symm_mem hu
  have huv := trans_mem hu hv'
  have hvo := trans_mem (trans_mem hv ho) hv'
  refine ⟨trans_mem (trans_mem hu ho) hu', trans_mem (trans_mem huv hvo) (symm_mem huv), ?_⟩
  let U := u.subtypeMk hu
  let V := v.subtypeMk hv
  let O := o.subtypeMk ho
  have key : ((U.trans O).trans U.symm).Homotopic
      (((U.trans V.symm).trans ((V.trans O).trans V.symm)).trans (U.trans V.symm).symm) := by
    have hl : ∀ {x y z : S} (r : Path.Homotopic.Quotient x y) (w : Path.Homotopic.Quotient y z),
        r.symm.trans (r.trans w) = w := fun r w => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    rw [Path.trans_symm, Path.symm_symm, ← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, hl]
  refine Path.Homotopic.of_forall_eq (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) key
  · simp only [U, O, Path.coe_subtypeMk_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  · simp only [U, V, O, Path.coe_subtypeMk_apply, Path.trans_apply, Path.symm_apply,
      Function.comp_apply]
    split_ifs <;> rfl

/-- Continuous maps carry homotopy inside a set to homotopy inside a set that receives it. -/
theorem map {p q : Path a b} (h : p.HomotopicIn S q) {f : X → Y} (hf : Continuous f) {T : Set Y}
    (hST : MapsTo f S T) : (p.map hf).HomotopicIn T (q.map hf) := by
  obtain ⟨hp, hq, hh⟩ := h
  refine ⟨fun t => hST (hp t), fun t => hST (hq t), ?_⟩
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
    (hh.map ⟨MapsTo.restrict f S T hST, hf.restrict hST⟩)

end Path.HomotopicIn
