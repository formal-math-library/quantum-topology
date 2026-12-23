import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# CoCartesian edges out of local objects are Cartesian

Let `p` be a coCartesian fibration and suppose that transport `T` along an edge `f` has a right
adjoint `R` that is fully faithful, as restriction to an open part has the direct image.  A
coCartesian edge over `f` out of an object isomorphic to a value of `R` is then also Cartesian
(compare Lurie, *Higher topos theory*, Corollary 5.2.2.5).

## Main results

* `CategoryTheory.Adjunction.map_bijective_of_iso_rightAdjoint`: morphisms into local objects.
* `InfinityCat.isCartesianEdge_of_isCoCartesianEdge_of_iso`: the criterion.
-/

universe v₁ v₂ u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace CategoryTheory.Adjunction

/-- For a reflection, the left adjoint is bijective on morphisms into the objects isomorphic to
values of the right adjoint. -/
theorem map_bijective_of_iso_rightAdjoint {C D : Type*} [Category.{v₁} C] [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [IsIso adj.counit] {A : C} {B : D} (i : A ≅ R.obj B)
    (X : C) : Function.Bijective (L.map : (X ⟶ A) → _) := by
  have := adj.fullyFaithfulROfIsIsoCounit.full
  have := adj.fullyFaithfulROfIsIsoCounit.faithful
  have : IsIso (adj.unit.app A) := adj.isIso_unit_app_of_iso i
  have h : (L.map : (X ⟶ A) → _) =
      (adj.homEquiv X (L.obj A)).symm ∘ fun φ => φ ≫ adj.unit.app A := by
    funext φ
    simp [Adjunction.homEquiv_counit]
  rw [h]
  exact (adj.homEquiv X (L.obj A)).symm.bijective.comp
    ⟨fun _ _ e => (cancel_mono (adj.unit.app A)).1 e,
      fun ψ => ⟨ψ ≫ inv (adj.unit.app A), by simp⟩⟩

end CategoryTheory.Adjunction

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- **A coCartesian edge out of a local object is Cartesian**, when transport along its image has
a fully faithful right adjoint. -/
theorem isCartesianEdge_of_isCoCartesianEdge_of_iso [Quasicategory S]
    (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌} (f : Edge s t)
    (hC : Quasicategory (fibre p s : SSet.{u})) (hD : Quasicategory (fibre p t : SSet.{u}))
    {T : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩} {R : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hC⟩}
    (hT : IsAssociatedFunctor p f T.hom) (adj : InfinityCat.Adjunction T R)
    [IsIso adj.homotopyCategoryAdjunction.counit] {ε : X _⦋1⦌} (hεp : p.app _ ε = f.edge)
    (hε : IsCoCartesianEdge p ε) {a : (fibre p s : SSet.{u}) _⦋0⦌} (ha : X.δ 1 ε = a.1)
    {b : (fibre p t : SSet.{u}) _⦋0⦌}
    (i : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{u})) a ≅
      (HoCat.functor R).obj (Truncated.HomotopyCategory.mk b)) :
    SSet.IsCartesianEdge p ε := by
  have := hp.1
  obtain ⟨h, hh, hh₀, hh₁⟩ := hT
  -- the coCartesian edge of the transport is Cartesian
  let α : Edge (T.hom.app _ a) (T.hom.app _ a) := Edge.id _
  have hu : IsHomUniversal T.hom α := fun x => by
    refine Eq.mpr (congrArg Function.Bijective (funext fun φ => ?_))
      (adj.homotopyCategoryAdjunction.map_bijective_of_iso_rightAdjoint i
        (Truncated.HomotopyCategory.mk x))
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  have hα : IsTerminalArrow T.hom a α.edge := hu.isTerminalArrow_of_hasTerminalArrows
    (hasTerminalArrows_of_isStronglyFinal adj.exists_isStronglyFinal_overObjects)
  let l : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const a) (𝟙 Δ[1]) ≫ h
  have hl₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ l =
      SSet.const (T.hom.app _ a).1 := by
    have e : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
        lift (SSet.const a) (𝟙 Δ[1]) = SSet.const a ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd, Category.comp_id,
          SSet.comp_const]
    rw [← Category.assoc, e, Category.assoc, hh₁, const_comp]
    rfl
  have hlp : l ≫ p = SSet.yonedaEquiv.symm f.edge := by
    rw [Category.assoc, hh.1, lift_snd_assoc, Category.id_comp]
  have hl : SSet.IsCartesianEdge p (SSet.yonedaEquiv l) := by
    have := CartesianLifts.isCartesianEdge_of_isTerminalArrow hp f h hh hh₀ hh₁ a α.edge hα
      (stdSimplex.σ 1 ≫ l)
      (by rw [← Category.assoc, edge_δ_two_σ_one, Category.id_comp])
      (by
        rw [← Category.assoc, edge_δ_zero_σ_one, hl₁]
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const_one]
        rfl)
      (by rw [Category.assoc, hlp])
    rwa [← Category.assoc, edge_δ_one_σ_one, Category.id_comp] at this
  -- the given edge differs from it by an invertible one
  have hl₀ : X.δ 1 (SSet.yonedaEquiv l) = a.1 := by
    refine (δ_one_component h a).trans ?_
    rw [hh₀]
    rfl
  have hlp' : p.app _ (SSet.yonedaEquiv l) = f.edge := by
    rw [← SSet.yonedaEquiv_comp, hlp, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := IsCoCartesianEdge.exists_two_simplex (hh.2 a) ε
    (ha.trans hl₀.symm) (S.σ 1 f.edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) f.edge).trans hlp'.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) f.edge).trans hεp.symm)
  have hθ : p.app _ (X.δ 0 σ) = S.σ 0 t := by
    rw [δ_naturality_apply, hσp]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl f.edge).trans
      (congrArg (S.σ 0) f.tgt_eq)
  have hθc : IsCoCartesianEdge p (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp.1 σ (hσ₂.symm ▸ hh.2 a) (hσ₁.symm ▸ hε)
  obtain ⟨I⟩ := hθc.invStruct_of_degenerate hθ
  have : Quasicategory X := quasicategory_of_innerFibration p
  rw [← hσ₁]
  exact IsCartesianEdge.long_of_triangle hp.1 σ
    (isCartesianEdge_of_isInvertibleEdge hp.1 (Edge.mk' (X.δ 0 σ))
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩) (hσ₂.symm ▸ hl)

end InfinityCat
