/-
The group of link-homotopy classes as an iterated semidirect product.
-/
import Canon.Lemmas.LinkHomotopy.Insertion.EscapeArc
import Canon.Lemmas.LinkHomotopy.Plane.InteriorArcs
import Canon.Lemmas.LinkHomotopy.Relation
import Canon.Lemmas.LinkHomotopy.Splitting.Assembly

/-!
# The iterated semidirect product

Deleting the last string splits with kernel the reduced free group, for the points of any string
link; hence the group of classes is an iterated semidirect product of reduced free groups.

## Main result

* `LinkHomotopy.isIterated_homotopyClass`: the statement.
-/

open Set Function unitInterval
open DiscStringLink (openDisc puncturedDisc IsArcSystem HomotopyClass)

noncomputable section

namespace LinkHomotopy

/-- The classes of string links over no points are trivial. -/
theorem subsingleton_homotopyClass_zero (q : Fin 0 ↪ openDisc) : Subsingleton (HomotopyClass q) :=
  ⟨fun x y => by
    obtain ⟨γ, rfl⟩ := x.exists_mk_eq
    obtain ⟨δ, rfl⟩ := y.exists_mk_eq
    refine HomotopyClass.mk_eq_mk_iff.2 (Config.homotopic_ofDisc_iff.1 ?_)
    rw [show Config.ofDisc γ = Config.ofDisc δ from Config.ext fun i => i.elim0]
    exact Config.Homotopic.refl _⟩

/-- The group of link-homotopy classes is an iterated semidirect product of reduced free groups. -/
theorem isIterated_homotopyClass : ∀ {m : ℕ} (q : Fin m ↪ openDisc),
    IsIteratedReducedFreeSemidirect m (HomotopyClass q)
  | 0, q => subsingleton_homotopyClass_zero q
  | n + 1, p => by
    obtain ⟨a, ha⟩ := Plane.exists_isArcSystem
      (p := fun j : Fin n => (p j.castSucc : ℂ)) (b := (p (Fin.last n) : ℂ))
      (fun j k e => Fin.castSucc_injective n (p.injective (Subtype.ext e)))
      (fun j => mem_ball_zero_iff.1 (p j.castSucc).2) (mem_ball_zero_iff.1 (p (Fin.last n)).2)
      fun j e => Fin.castSucc_ne_last j (p.injective (Subtype.ext e))
    obtain ⟨α, hα⟩ := exists_isEscapeArc p (Fin.last n)
    let b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ) :=
      ⟨p (Fin.last n), Metric.ball_subset_closedBall (p (Fin.last n)).2,
        fun ⟨j, hj⟩ => Fin.castSucc_ne_last j (p.injective (Subtype.ext hj))⟩
    obtain ⟨e, he⟩ := Plane.exists_isMeridianHom (bs := b) ha
    obtain ⟨s, -, hs⟩ := exists_insertionHom hα
    obtain ⟨Φ, -⟩ := exists_kernelIso rfl ha he fun L L' hL hL' w w' hw hw' h =>
      mk_eq_of_reducedFree_eq rfl ha he hL hL' hw hw' h
    obtain ⟨φ, Ψ, -, -⟩ := exists_splitting s hs Φ
    exact isIterated_of_split isUnit_homotopyClass (isIterated_homotopyClass _) φ Ψ

end LinkHomotopy

end
