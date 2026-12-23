import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction

/-!
# Maps of arrows and commutative squares of the homotopy category

A commutative square in the homotopy category of an ∞-category is the image of a map in the
homotopy category of arrows, and a map there is invertible when both its ends are.

## Main results

* `InfinityCat.exists_map_arrows_of_comm`: a map of arrows with given classes of ends.
* `InfinityCat.isIso_of_isIso_ends`: conservativity of the two ends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

variable (C) in
/-- The natural map from the start of an arrow to its end. -/
def arrowHom : (hoFunctor.map (arrowEnd C 0)).toFunctor ⟶ (hoFunctor.map (arrowEnd C 1)).toFunctor :=
  hoNatTrans (evalHomotopy C (𝟙 _)) (ι₀_evalHomotopy (C := C) (𝟙 (Δ[1] : SSet.{u})))
    (ι₁_evalHomotopy (C := C) (𝟙 (Δ[1] : SSet.{u})))

/-- A commutative square in the homotopy category comes from a map of arrows. -/
theorem exists_map_arrows_of_comm {A A' : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)}
    (u : (hoFunctor.map (arrowEnd C 0)).toFunctor.obj A ⟶
      (hoFunctor.map (arrowEnd C 0)).toFunctor.obj A')
    (v : (hoFunctor.map (arrowEnd C 1)).toFunctor.obj A ⟶
      (hoFunctor.map (arrowEnd C 1)).toFunctor.obj A')
    (h : (arrowHom C).app A ≫ v = u ≫ (arrowHom C).app A') :
    ∃ m : A ⟶ A', (hoFunctor.map (arrowEnd C 0)).toFunctor.map m = u ∧
      (hoFunctor.map (arrowEnd C 1)).toFunctor.map m = v := by
  obtain ⟨A, rfl⟩ : ∃ w, A = hoObj w := ⟨A.as.as, rfl⟩
  obtain ⟨A', rfl⟩ : ∃ w, A' = hoObj w := ⟨A'.as.as, rfl⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq u
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq v
  obtain ⟨z, htop, hright, hleft, hbot⟩ := exists_square_of_homMk_eq _ b a _ h
  have hA : ∀ (B : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (j : Fin 2),
      z.app _ (unitSquareEdge 0 j 1 j (by decide) le_rfl).edge =
        SSet.yonedaEquiv (lift (SSet.const B) (𝟙 _) ≫ evalHomotopy C (𝟙 _)) →
      (MonoidalClosed.curry z).app _ (stdSimplex.obj₀Equiv.symm j) = B := fun B j hB => by
    refine (homVertexEquiv _ C).symm.injective ?_
    rw [homVertexEquiv_symm_eq_lift_ev, homVertexEquiv_symm_eq_lift_ev,
      ← homVertexEquiv_symm_eq_lift_ev, Monadicity.homVertexEquiv_symm_curry_app]
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hB.trans (congrArg SSet.yonedaEquiv ?_)))
    · exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · rw [evalHomotopy, comp_lift_assoc, ← Category.assoc (lift _ _), lift_snd, lift_fst,
        Category.comp_id]
  let ε : Edge (X := (ihom (Δ[1] : SSet.{u})).obj C) A A' :=
    Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry z))
      ((InfinityCat.δ_one_yonedaEquiv _).trans (hA A 0 htop))
      ((InfinityCat.δ_zero_yonedaEquiv _).trans (hA A' 1 hbot))
  have hev : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, (SSet.evalAt C k).app _ ε.edge =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ z) := fun k => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    conv_rhs => rw [← MonoidalClosed.uncurry_curry z, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp]
    rw [SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  refine ⟨HomotopyCategory.homMk ε.toTruncated, ?_, ?_⟩
  · refine congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e)) (Edge.ext ?_ :
      ε.map (arrowEnd C 0) = a)
    refine (hev _).trans (Eq.trans ?_ hleft)
    exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  · refine congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e)) (Edge.ext ?_ :
      ε.map (arrowEnd C 1) = b)
    refine (hev _).trans (Eq.trans ?_ hright)
    exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- A map of arrows with invertible ends is invertible. -/
theorem isIso_of_isIso_ends {A A' : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)} (m : A ⟶ A')
    (h₀ : IsIso ((hoFunctor.map (arrowEnd C 0)).toFunctor.map m))
    (h₁ : IsIso ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m)) : IsIso m := by
  obtain ⟨A, rfl⟩ : ∃ w, A = hoObj w := ⟨A.as.as, rfl⟩
  obtain ⟨A', rfl⟩ : ∃ w, A' = hoObj w := ⟨A'.as.as, rfl⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine (isInvertibleEdge_iff_isIso_homMk e).1 (isInvertibleEdge_of_components e fun k => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases j
  · exact (isInvertibleEdge_iff_isIso_homMk (e.map (arrowEnd C 0))).2 h₀
  · exact (isInvertibleEdge_iff_isIso_homMk (e.map (arrowEnd C 1))).2 h₁

end InfinityCat
