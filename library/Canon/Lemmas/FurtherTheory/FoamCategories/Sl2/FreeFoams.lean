/-
The foams from the shifted identity webs to a sum of closed webs.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.StateSpaceRank
import Canon.Lemmas.FurtherTheory.Homology.FreeComplex

/-!
# Free groups of foams

The foams from the shifted identity webs to a sum of closed webs have finitely many coordinates,
each for foams of one degree.

* `FurtherTheory.Sl2Foam.exists_coordinates`: the coordinates.
* `FurtherTheory.Sl2Foam.free_hom`: the foams from one of these identity webs form a free abelian
  group of finite rank.
* `FurtherTheory.Sl2Foam.finite_setOf_nontrivial_hom`: only finitely many of these groups are not
  zero.
-/

open CategoryTheory PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Foam

variable {m : ℕ} {ℓ : Labels m}

/-- Coordinates of the foams from the shifted identity webs to a sum of closed webs. -/
theorem exists_coordinates (hℓ : IsClosedLabels ℓ)
    (W : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :
    ∃ (S : Type) (_ : Finite S) (deg : S → ℤ), ∀ t : ℤ,
      ∃ J : ((FoamZero.web [] t rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ W) →+
        (S → ℤ), Function.Injective J ∧ ∀ η s, J η s ≠ 0 → deg s = t := by
  have h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2 := fun j => by
    have := hℓ j
    generalize ℓ j = v at this ⊢
    revert this
    fin_cases v <;> simp
  choose n ψ hψ using fun i : W.ι => exists_checkerCube h02 (W.X i).1.2
  choose q p h using fun i => exists_dottedCups Colouring.genericVar_ne Colouring.genericVar_add
    (fun f => Colouring.eq_zero_of_eval₂_genericVar) h02 (W.X i).1.2 (hψ i).isCube
  choose J hJ hr _ using fun i t => (h i).exists_chainHom h02 (W.X i).1.2 t (W.X i).2
  let c (t : ℤ) (i : W.ι) (η : (FoamZero.web [] t rfl :
      FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶ W) : (FoamZero.web [] t rfl :
        FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
          FoamZero.web (W.X i).1.1 (W.X i).2 (W.X i).1.2 := fun _ _ => η PUnit.unit i
  refine ⟨Σ i : W.ι, Fin (n i) → Bool, inferInstance,
    fun s => 2 * (xCount s.2 : ℤ) - n s.1 + (W.X s.1).2, fun t =>
      ⟨AddMonoidHom.mk' (fun η s => J s.1 t (c t s.1 η) s.2)
        fun η η' => funext fun s => congrFun (map_add (J s.1 t) (c t s.1 η) _) s.2,
      fun η η' he => funext fun _ => funext fun i => ?_, fun η s hs => ?_⟩⟩
  · have := @hJ i t (c t i η) (c t i η') (funext fun L => congrFun he ⟨i, L⟩)
    exact congrFun (congrFun this PUnit.unit) PUnit.unit
  · exact eq_sub_iff_add_eq.1 ((hr s.1 t _).1 ⟨_, rfl⟩ s.2 hs)

/-- The foams from a shifted identity web to a sum of closed webs form a free abelian group of
finite rank. -/
theorem free_hom (hℓ : IsClosedLabels ℓ) (t : ℤ)
    (W : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :
    let X : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ) := FoamZero.web [] t rfl
    Module.Free ℤ (X ⟶ W) ∧ Module.Finite ℤ (X ⟶ W) := by
  obtain ⟨S, _, deg, h⟩ := exists_coordinates hℓ W
  obtain ⟨J, hJ, -⟩ := h t
  exact FreeComplex.free_of_injective J hJ

/-- Only finitely many shifted identity webs have foams to a sum of closed webs that are not
zero. -/
theorem finite_setOf_nontrivial_hom (hℓ : IsClosedLabels ℓ)
    (W : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) :
    {t : ℤ | Nontrivial ((FoamZero.web [] t rfl : FoamZero.obj m (some ℓ) ⟶
      FoamZero.obj m (some ℓ)) ⟶ W)}.Finite := by
  obtain ⟨S, _, deg, h⟩ := exists_coordinates hℓ W
  refine (Set.finite_range deg).subset fun t ht => ?_
  obtain ⟨J, hJ, hd⟩ := h t
  obtain ⟨η, hη⟩ := @exists_ne _ ht 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 ((map_ne_zero_iff J hJ).2 hη)
  exact ⟨s, hd η s hs⟩

end FurtherTheory.Sl2Foam

end
