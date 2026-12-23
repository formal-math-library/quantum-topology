/-
The map on cycles of a second move as an isomorphism in all bidegrees.
-/
import Canon.Khovanov.CycleClass
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The chain map of a bigon induces isomorphisms of Khovanov homology

At a bigon on the first two crossings `b`, `a` the chains of the diagram without the bigon are the
part `01` of the cube, and `z ↦ (-1)^i (z - t (κ z))` gives isomorphisms in all bidegrees, where
`t` splits off the circle and `κ` is the component of the differential at `a`.

## Main results

* `KhovanovB.exists_bigon_cycleEquiv`: the isomorphisms, from the splitting
  `ReidemeisterII.exists_splitting`.
-/

namespace KhovanovB

open Diagram ReidemeisterII

universe u

/-- At a bigon on the first two crossings the map on cycles of the second move is an isomorphism
of Khovanov homology in each bidegree. -/
theorem exists_bigon_cycleEquiv (R : Type u) [CommRing R] {D : PD} {a b : D.Dart}
    (hab : D.edge (a.1, a.2 + 1) = b) (hba : D.edge (b.1, b.2 + 1) = a)
    (hoa : D.isOver a = true) (hob : D.isOver b = false) (hb : (b.1 : ℕ) = 0)
    (ha : (a.1 : ℕ) = 1) {a' : (D.resolve b.1 true).Crossing} (ha' : (a' : ℕ) = 0)
    {o' : D.Orientation} {o : ((D.resolve b.1 true).resolve a' false).Orientation}
    (ho : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r)) (i j : ℤ) :
    ∃ e : homology R ((D.resolve b.1 true).resolve a' false) o i j ≃ₗ[R] homology R D o' i j,
      ∀ z : shiftedCycles R ((D.resolve b.1 true).resolve a' false) o i j,
        let v := resolveIncl R D b.1 true (resolveIncl R (D.resolve b.1 true) a' false z.1)
        ∃ h, e (cycleClass R _ o i j z) = cycleClass R D o' i j
          ⟨(i.negOnePow : ℤ) • (v - splitOff R D b.1 a false (differentialComponent R D a.1 v)),
            h⟩ := by
  have hD := D.isPlanar
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  obtain ⟨hp, hd, htm, hu⟩ := structure_equations_differential (R := R) hD hab hba hoa hob hb ha
  have hskip : PD.skip b.1 a' = a.1 :=
    Fin.ext ((skip_val_of_eq_zero b.1 a' hb).trans (by omega))
  obtain ⟨δ, -, -, -, c1, -, -, -, -, -, -, -, key⟩ :=
    exists_splitting hp hd htm hu (fun i j => bracketPiece R D i j) iSup_bracketPiece
      (fun j => isGraded_bracketPiece (R := R) hD hab hba hoa hob hb ha j)
      (splitOff R D b.1 a false) (fun y => splitOff_conj_part hab hba hoa hob hne y)
      (resolveIncl R D b.1 false ∘ₗ resolveIncl R (D.resolve b.1 false) a' false)
      (resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false)
      (resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' true)
      (range_resolveIncl_comp a.1 hskip) (range_resolveIncl_comp a.1 hskip)
      (range_resolveIncl_comp a.1 hskip)
      ((resolveIncl_injective R).comp (resolveIncl_injective R))
      ((resolveIncl_injective R).comp (resolveIncl_injective R))
      (differential R ((D.resolve b.1 true).resolve a' false))
      (fun z => part_differential_resolveIncl_comp (isMergeSplit_of_isPlanar hD)
        (fun k' => Fin.le_def.2 (by rw [hb]; exact Nat.zero_le _)) a'
        (fun k' => Fin.le_def.2 (by rw [ha']; exact Nat.zero_le _)) a.1 hskip z)
      (fun i j => bracketPiece R ((D.resolve b.1 true).resolve a' false) i j)
      (fun i j z => by
        have := resolveIncl_comp_mem_bracketPiece_iff (R := R) (c := b.1) a' z (i - 1) j
        rwa [sub_add_cancel] at this)
  have hκ : ∀ z, differentialComponent R D a.1
      ((resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false) z) =
        (resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' true) (δ z) := fun z =>
    differentialComponent_eq_of_differential_eq R
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 ⟨z, rfl⟩ S hS).2)
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 ⟨δ z, rfl⟩ S hS).2)
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 (c1 z) S hS).2) (add_sub_cancel _ _).symm
  have hneg := card_sign_bigon hab hba hoa hob hb ha a' ha' o' o ho (-1) (Or.inr rfl)
  have hpos := card_sign_bigon hab hba hoa hob hb ha a' ha' o' o ho 1 (Or.inl rfl)
  have shifted : ∀ I J I' J' : ℤ, I = I' - 1 → J' = J + 1 →
      ∃ e : bracketHomology R ((D.resolve b.1 true).resolve a' false) I J ≃ₗ[R]
          bracketHomology R D I' J',
        ∀ z : ↥(LinearMap.ker (differential R ((D.resolve b.1 true).resolve a' false)) ⊓
            bracketPiece R ((D.resolve b.1 true).resolve a' false) I J),
          let v := resolveIncl R D b.1 true (resolveIncl R (D.resolve b.1 true) a' false z.1)
          ∃ h, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk
            ⟨(i.negOnePow : ℤ) • (v - splitOff R D b.1 a false (differentialComponent R D a.1 v)),
              h⟩ := by
    rintro I J I' J' rfl rfl
    obtain ⟨e, he⟩ := key (Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow) I' J
    refine ⟨e, fun z => ?_⟩
    obtain ⟨h, hz⟩ := he z
    revert h hz
    rw [← hκ z.1]
    intro h hz
    have hx : ∀ x : EnhancedState D → R,
        ((Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow : Rˣ) : R) • x =
          (i.negOnePow : ℤ) • x := fun x => Int.cast_smul_eq_zsmul R _ x
    exact ⟨hx _ ▸ h, hz.trans (congrArg Submodule.Quotient.mk (Subtype.ext (hx _)))⟩
  exact shifted _ _ _ _ (by rw [hneg]; push_cast; ring) (by rw [hneg, hpos]; push_cast; ring)

end KhovanovB
