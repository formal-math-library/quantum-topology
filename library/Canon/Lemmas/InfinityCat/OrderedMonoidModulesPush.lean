import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.OrderedMonoidPush
import Canon.Lemmas.InfinityCat.OrderedMonoidSteps

/-!
# The coCartesian edges of left modules in an ordered commutative monoid

In an ordered commutative monoid as a module over itself the family of a left module is carried by a
coCartesian edge to its image under the map of marked sets, at every interval.

## Main definitions and results

* `InfinityCat.OrderedMonoidModule.modulesOver`: the left modules over an element.
* `InfinityCat.OrderedMonoidModule.exists_pushed_value`
* `InfinityCat.OrderedMonoidModule.map_addSteps_marked`: the image of a family when all its points
  go to the marked one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.OrderedMonoidModule

variable {G : Type u}

/-- The last element of a family with steps. -/
theorem stepsFamily_last {a : G} {m k : ℕ} (w : Fin (m + 1) → G) :
    stepsFamily a k w (Fin.last (m + k)) = w (Fin.last m) :=
  Fin.lastCases_last

/-- The other elements of a family with steps. -/
theorem stepsFamily_castSucc {a : G} {m k : ℕ} (w : Fin (m + 1) → G) (i : Fin (m + k)) :
    stepsFamily a k w i.castSucc = Fin.addCases (fun i => w i.castSucc) (fun _ => a) i :=
  Fin.lastCases_castSucc i

variable [CommMonoid G]

/-- Letting all points act on the marked one multiplies the elements. -/
theorem map_addSteps_marked {n : ℕ} (k : ℕ) {a : G} (w : Fin (n + 1) → G) (j : Fin (0 + k + 1)) :
    ∏ i with MarkedPos.keepMap
      (MarkedPos.sumMap () (fun _ : Fin n => (MarkedPos.marked () : MarkedPos Unit 0))
        MarkedPos.elem) i = some j, stepsFamily a k w i =
      stepsFamily a k ![∏ i, w i] j := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  simp only [MarkedPos.keepMap, MarkedPos.sumMap, stepsFamily, Fin.lastCases_last,
    Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
    exact (Fin.prod_univ_castSucc w).symm
  | cast j =>
    rw [Fin.lastCases_castSucc]
    have hj : Fin.last (0 + k) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    have hs (i : Fin k) : (((MarkedPos.elem i : MarkedPos Unit k).relabel
        fun _ => some ()).mapElem (Fin.natAdd 0)).keep = some (Fin.natAdd 0 i).castSucc := rfl
    have hm : (((MarkedPos.marked () : MarkedPos Unit 0).mapElem (Fin.castAdd k)).keep :
        Option (Fin (0 + k + 1))) = some (Fin.last (0 + k)) := rfl
    simp only [hs, hm, Option.some_inj, hj, if_false, Finset.prod_const_one, one_mul, mul_one]
    induction j using Fin.addCases with
    | left i => exact i.elim0
    | right i =>
      rw [Fin.addCases_right]
      exact (Finset.prod_eq_single i (fun b _ hb => if_neg fun e => hb (by
        simpa [Fin.ext_iff] using e)) (by simp)).trans (if_pos rfl)

variable [PartialOrder G] [MulLeftMono G] {a : G} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a)

/-- The left modules over `a` in `G` as a module over itself. -/
noncomputable abbrev modulesOver : SSet.{u} :=
  leftModuleFamily (proj G) (toBase G) (toAlgebra G) (algebraVertex h₁ h₂)

/-- A coCartesian edge of left modules goes from a family to its image, at every interval. -/
theorem exists_pushed_value {e : (modulesOver h₁ h₂) _⦋1⦌}
    (he : IsCoCartesianEdge (leftModuleFamily.toBase _ _ _ _) e) {n n' : ℕ}
    {f : (MarkedFin.of n : MarkedFin.{u} Unit) ⟶ MarkedFin.of n'}
    (hf : (leftModuleFamily.toBase _ _ _ _).app _ e = ComposableArrows.mk₁ f)
    (X : (DeltaN.{u} 1)ᵒᵖ) :
    ∃ v : (actionFunctor G).obj (MarkedFin.of (n + (MarkedFin.cut.obj X).card)),
      ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (modulesOver h₁ h₂).δ 1 e)).1 =
        nerveEquiv.symm ⟨_, v⟩ ∧
      ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
          ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (modulesOver h₁ h₂).δ 0 e)).1 =
        nerveEquiv.symm ⟨MarkedFin.of (n' + (MarkedFin.cut.obj X).card),
          (actionFunctor G).map (MarkedPos.sumMap () f MarkedPos.elem) v⟩ := by
  let z : (NDelta.{u} 1 ⊗ modulesOver h₁ h₂ : SSet.{u}) _⦋1⦌ :=
    ((NDelta.{u} 1).σ 0 (nerveEquiv.symm X), e)
  have hz₁ : (NDelta.{u} 1 ⊗ modulesOver h₁ h₂ : SSet.{u}).δ 1 z =
      ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (modulesOver h₁ h₂).δ 1 e) := by
    refine Prod.ext ?_ rfl
    change (NDelta.{u} 1).δ 1 ((NDelta.{u} 1).σ 0 _) = _
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hz₀ : (NDelta.{u} 1 ⊗ modulesOver h₁ h₂ : SSet.{u}).δ 0 z =
      ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), (modulesOver h₁ h₂).δ 0 e) := by
    refine Prod.ext ?_ rfl
    change (NDelta.{u} 1).δ 0 ((NDelta.{u} 1).σ 0 _) = _
    exact δ_comp_σ_self_apply (0 : Fin 1) _
  replace he := leftModuleFamily.isCoCartesianEdge_value (algebraVertex h₁ h₂)
    (isCommutativeModule G) e he (nerveEquiv.symm X)
  let φ : (MarkedFin.addSteps ()).obj (MarkedFin.of n, X) ⟶
      (MarkedFin.addSteps ()).obj (MarkedFin.of n', X) := MarkedPos.sumMap () f MarkedPos.elem
  have hφ : (MarkedFin.addSteps ()).map (f, 𝟙 X) = φ :=
    congrArg (MarkedPos.sumMap () f) (MarkedFin.cut.map_id X)
  have hs : (toBase G).app _ ((leftModuleFamily.value _ _ _ _).app _ z) =
      ComposableArrows.mk₁ φ := by
    refine (congrArg (fun φ : NDelta.{u} 1 ⊗ modulesOver h₁ h₂ ⟶ NMarked.{u} Unit => φ.app _ z)
      (leftModuleFamily.value_comp (algebraVertex h₁ h₂))).trans ?_
    rw [leftModuleFamily.uncurry_addSteps]
    refine (congrArg₂ (fun x y => (nervePair (MarkedFin.{u} Unit) (DeltaN.{u} 1)ᵒᵖ ≫
      nerveMap (MarkedFin.addSteps ())).app (op ⦋1⦌) (x, y)) hf (nerve.σ₀_mk₀_eq X)).trans ?_
    exact hφ ▸ ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨⟨b', v⟩, ⟨c', v'⟩, g, hg⟩ := ComposableArrows.mk₁_surjective
    ((leftModuleFamily.value _ _ _ _).app _ z)
  rw [hg] at hs he
  replace hs := (nerveMap_app_mk₁ (OrderedElements.π (actionFunctor G)) g).symm.trans hs
  obtain rfl : b' = _ := congrArg (fun s : ComposableArrows (MarkedFin Unit) 1 => s.obj 0) hs
  obtain rfl : c' = _ := congrArg (fun s : ComposableArrows (MarkedFin Unit) 1 => s.obj 1) hs
  have hgf : g.1 = _ :=
    eq_of_heq (congr_arg_heq (fun s : ComposableArrows (MarkedFin Unit) 1 => s.hom) hs)
  have hv : v' = (actionFunctor G).map φ v :=
    ((OrderedElements.isCoCartesianEdge_iff _ g).1 he).symm.trans
      (congrArg (fun h => (actionFunctor G).map h v) hgf)
  refine ⟨v, ?_, ?_⟩
  · refine (congrArg ((leftModuleFamily.value _ _ _ _).app _) hz₁).symm.trans ?_
    rw [δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ rfl
  · refine (congrArg ((leftModuleFamily.value _ _ _ _).app _) hz₀).symm.trans ?_
    rw [δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ (congrArg (OrderedElements.mk _) hv)

end InfinityCat.OrderedMonoidModule
