import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Vertices with a common universal arrow are initial over the comparison map

Let `q : D ⟶ M` be an inner fibration of quasicategories and `U : M ⟶ C` a map.  If one edge
`x ⟶ U (q d)` is a universal arrow both to `q ≫ U` and to `U`, then `d` is initial over `q`: the
vertices of `x / (q ≫ U)` and of `x / U` that it gives are strongly initial, the map between
these simplicial sets is a base change of `q`, and `x / U ⟶ M` is a left fibration.

## Main results

* `InfinityCat.isInitialOver_of_isUniversalArrow`.

See more: Lurie, *Higher algebra*, proof of Theorem 4.7.3.5: free objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D M : SSet.{u}}

/-- An edge that is a universal arrow to `q ≫ U` and to `U` makes its object initial over `q`. -/
theorem isInitialOver_of_isUniversalArrow [Quasicategory C] [Quasicategory D] [Quasicategory M]
    (q : D ⟶ M) [InnerFibration q] (U : M ⟶ C) {x : C _⦋0⦌} {d : D _⦋0⦌}
    (e : Edge x ((q ≫ U).app _ d)) (hD : IsUniversalArrow (q ≫ U) e)
    (hM : IsUniversalArrow U (d := q.app _ d) e) : IsInitialOver q d := by
  let eM : Edge x (U.app _ (q.app _ d)) := e
  let X := underObjects (q ≫ U) x
  let Y := underObjects U x
  let bX : X ⟶ D := underObjects.base (q ≫ U) x
  let bY : Y ⟶ M := underObjects.base U x
  let Q : X ⟶ Y := underObjects.mk (bX ≫ q) (underObjects.homotopy (𝟙 X))
    (underObjects.homotopy_ends _).1
    (by rw [(underObjects.homotopy_ends _).2, Category.id_comp, Category.assoc])
  have hQb : Q ≫ bY = bX ≫ q := underObjects.mk_base _ _ _ _
  have hQh : ∀ {Z : SSet.{u}} (f : Z ⟶ X),
      underObjects.homotopy (f ≫ Q) = underObjects.homotopy f := fun f => by
    rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← underObjects.homotopy_comp,
      Category.comp_id]
  have sq : IsPullback bX Q q bY := ⟨⟨hQb.symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => underObjects.mk s.fst (underObjects.homotopy s.snd)
      (underObjects.homotopy_ends _).1
      (by
        rw [(underObjects.homotopy_ends _).2]
        exact (congrArg (· ≫ U) s.condition.symm).trans (Category.assoc _ _ _)))
    (fun s => underObjects.mk_base _ _ _ _)
    (fun s => underObjects.hom_ext
      (by
        rw [Category.assoc]
        exact (congrArg (_ ≫ ·) hQb).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ q) (underObjects.mk_base _ _ _ _)).trans s.condition)))
      ((hQh _).trans (underObjects.homotopy_mk _ _ _ _)))
    (fun s m h₁ h₂ => underObjects.hom_ext (h₁.trans (underObjects.mk_base _ _ _ _).symm)
      (((hQh m).symm.trans (congrArg underObjects.homotopy h₂)).trans
        (underObjects.homotopy_mk _ _ _ _).symm))⟩⟩
  have : InnerFibration Q := ⟨MorphismProperty.of_isPullback (P := innerHornInclusions.{u}.rlp)
    sq (mem_innerFibrations q)⟩
  have : Quasicategory Y := underObjects.quasicategory U x
  have hQe : Q.app _ (underObjects.ofEdge e) = underObjects.ofEdge eM := by
    rw [underObjects.ofEdge, underObjects.ofEdge, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_)
    · rw [Category.assoc, hQb, ← Category.assoc, underObjects.mk_base, underObjects.mk_base,
        const_comp]
    · rw [hQh, underObjects.homotopy_mk, underObjects.homotopy_mk]
      rfl
  have hgood : IsInitialOver Q (underObjects.ofEdge e) := IsStronglyInitial.isInitialOver
    (underObjects.isStronglyInitial_of_isUniversalArrow hD)
    (hQe ▸ underObjects.isStronglyInitial_of_isUniversalArrow hM)
  intro n σ τ hστ hσ
  have hτ₀ : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = q.app _ d := by
    rw [← hσ]
    exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ M => φ.app _ (boundaryVertex n 0)) hστ).symm
  have := leftAnodyne_vertexZero (n + 1) _ (underObjects.leftFibrations_base U x)
  have sq₀ : CommSq (SSet.const (underObjects.ofEdge eM))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) bY τ := ⟨by
    rw [const_comp, const_comp, hτ₀]
    exact congrArg SSet.const (underObjects.base_ofEdge eM)⟩
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ X := sq.lift σ (∂Δ[n + 1].ι ≫ sq₀.lift)
    (by rw [Category.assoc, sq₀.fac_right, hστ])
  have hσ' : σ'.app _ (boundaryVertex n 0) = underObjects.ofEdge e := by
    refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_) <;>
      refine SSet.yonedaEquiv.injective ?_ <;>
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · rw [underObjects.base_ofEdge]
      refine (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ D => φ.app _ (boundaryVertex n 0))
        (sq.lift_fst _ _ _)).trans ?_
      exact hσ
    · rw [hQe]
      refine (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Y => φ.app _ (boundaryVertex n 0))
        (sq.lift_snd _ _ _)).trans ?_
      have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app _ (stdSimplex.obj₀Equiv.symm 0))
        sq₀.fac_left
      refine Eq.trans ?_ (h.trans (SSet.const_app_vertex _ _))
      refine congrArg (sq₀.lift.app _) ?_
      exact (SSet.const_app_vertex _ _).symm
  obtain ⟨l, hl, hlQ⟩ := hgood n σ' sq₀.lift (sq.lift_snd _ _ _) hσ'
  refine ⟨l ≫ bX, ?_, ?_⟩
  · rw [← Category.assoc, hl, sq.lift_fst]
  · rw [Category.assoc, sq.w, ← Category.assoc, hlQ, sq₀.fac_right]

end InfinityCat
