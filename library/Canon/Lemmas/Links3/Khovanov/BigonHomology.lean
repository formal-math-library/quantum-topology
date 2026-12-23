/-
The chain map of a second Reidemeister move in homology.
-/
import Canon.Khovanov.CycleClass
import Canon.Lemmas.Khovanov.DifferentialComponent
import Canon.Lemmas.Khovanov.ReidemeisterIIDiagram
import Canon.Published3.Khovanov.BigonMap

/-!
# The chain map of a second Reidemeister move in homology

## Main results

* `Published3.Khovanov.exists_homologyEquiv_bigonMap`: the chain map of a second Reidemeister move
  sends cycles to cycles and induces an isomorphism of Khovanov homology.
-/

namespace Published3.Khovanov

open Diagram KhovanovB ReidemeisterII

/-- For a second Reidemeister move, the map `bigonMap` sends cycles to cycles, and the map that it
induces in homology is an isomorphism in every bidegree. -/
theorem exists_homologyEquiv_bigonMap {R : Type*} [CommRing R] {D : PD} {a b : D.Dart}
    {a' : (D.resolve b.1 true).Crossing} (h : IsBigon D a b a')
    (o' : D.Orientation) (o : ((D.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r)) (i j : ℤ) :
    ∃ e : homology R ((D.resolve b.1 true).resolve a' false) o i j ≃ₗ[R] homology R D o' i j,
      ∀ z : shiftedCycles R ((D.resolve b.1 true).resolve a' false) o i j,
        ∃ hz, e (cycleClass R _ o i j z) = cycleClass R D o' i j ⟨bigonMap R h o z.1, hz⟩ := by
  obtain ⟨hab, hba, hoa, hob, hb, ha, ha'⟩ := h
  have hD := D.isPlanar
  have hne : a.1 ≠ b.1 := fun h => by
    have := congrArg Fin.val h
    omega
  have hskip : PD.skip b.1 a' = a.1 :=
    Fin.ext ((skip_val_of_eq_zero b.1 a' hb).trans (by omega))
  obtain ⟨hp, hd, htm, hu⟩ := structure_equations_differential (R := R) hD hab hba hoa hob hb ha
  obtain ⟨δ, -, -, -, c1, -, -, -, -, -, -, -, c9⟩ :=
    exists_splitting hp hd htm hu (fun i j => bracketPiece R D i j) iSup_bracketPiece
      (fun j => isGraded_bracketPiece hD hab hba hoa hob hb ha j)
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
  -- on the chains without the two crossings the component of the differential at `a` is `δ`
  have hκ : ∀ z, differentialComponent R D a.1
      ((resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false) z) =
        (resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' true) (δ z) :=
    fun z => differentialComponent_eq_of_differential_eq R
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 ⟨z, rfl⟩ S hS).2)
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 ⟨δ z, rfl⟩ S hS).2)
      (fun S hS => hskip ▸ (mem_range_resolveIncl_comp.1 (c1 z) S hS).2) (add_sub_cancel _ _).symm
  have hneg := card_sign_bigon hab hba hoa hob hb ha a' ha' o' o ho (-1) (Or.inr rfl)
  have hpos := card_sign_bigon hab hba hoa hob hb ha a' ha' o' o ho 1 (Or.inl rfl)
  have key : ∀ I J I' J' : ℤ, I = I' - 1 → J' = J + 1 →
      i = I - (Finset.univ.filter fun c => PD.sign _ o c = -1).card →
      ∃ e : bracketHomology R ((D.resolve b.1 true).resolve a' false) I J ≃ₗ[R]
          bracketHomology R D I' J',
        ∀ z : ↥(LinearMap.ker (differential R ((D.resolve b.1 true).resolve a' false)) ⊓
            bracketPiece R ((D.resolve b.1 true).resolve a' false) I J),
          ∃ hz, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk
            ⟨bigonMap R ⟨hab, hba, hoa, hob, hb, ha, ha'⟩ o z.1, hz⟩ := by
    rintro I J I' J' rfl rfl hi
    obtain ⟨e, he⟩ := c9 (Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow) I' J
    refine ⟨e, fun z => ?_⟩
    obtain ⟨hz, hez⟩ := he z
    have hs : (LinearMap.pi fun S => ((S.homologicalDegree o).negOnePow : ℤ) • LinearMap.proj S :
        (EnhancedState ((D.resolve b.1 true).resolve a' false) → R) →ₗ[R] _) z.1 =
          (i.negOnePow : ℤ) • z.1 := by
      funext S
      by_cases hS : z.1 S = 0
      · simp [hS]
      · have h2 : S.homologicalDegree o = i := by
          rw [hi]
          exact congrArg (· - ((Finset.univ.filter fun c => PD.sign _ o c = -1).card : ℤ))
            (z.2.2 S hS).1
        simp [h2]
    have hx : ((Units.map ((Int.castRingHom R : ℤ →+* R) : ℤ →* R) i.negOnePow : Rˣ) : R) •
        ((resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false) z.1 -
          splitOff R D b.1 a false ((resolveIncl R D b.1 true ∘ₗ
            resolveIncl R (D.resolve b.1 true) a' true) (δ z.1))) =
        bigonMap R ⟨hab, hba, hoa, hob, hb, ha, ha'⟩ o z.1 := by
      rw [← hκ]
      simp only [bigonMap, LinearMap.comp_apply, hs, map_zsmul, LinearMap.sub_apply,
        LinearMap.id_apply]
      exact Int.cast_smul_eq_zsmul R _ _
    exact ⟨hx ▸ hz, hez.trans (congrArg Submodule.Quotient.mk (Subtype.ext hx))⟩
  exact key _ _ _ _ (by rw [hneg]; push_cast; ring) (by rw [hneg, hpos]; push_cast; ring)
    (add_sub_cancel_right i _).symm

end Published3.Khovanov
