import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.Chart.InjectiveAlong
import Canon.Lemmas.LanglandsSpectral.LS.HomotopyTransport

/-!
# Unique transports from injective restrictions to the end of an edge

When restriction of the points of a left fibration over an edge, seen as a cylinder on a point, to
the end of the cylinder is injective on components, two points over the source with transports in
one component lie in one component.

## Main results

* `LanglandsSpectral.π₀_mk_eq_of_injectiveAlong`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open SSet (ι₁ leftFibrations edgeClass hoObj)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {W : Over B} {Y Y' : SSet.{u}} {b b' : B _⦋0⦌}

/-- Injectivity, at any presentation of the smaller diagram. -/
theorem InjectiveAlong.injective {i : Y' ⟶ Y} {Φ : Y ⟶ B} (h : InjectiveAlong W i Φ)
    {X : Y' ⟶ B} (hX : i ≫ Φ = X) :
    Function.Injective (SSet.mapπ₀ (mapOver.precomp i hX W.hom)) := by
  subst hX
  exact h

/-- Injectivity from that at any presentation of the smaller diagram. -/
theorem InjectiveAlong.of_injective {i : Y' ⟶ Y} {Φ : Y ⟶ B} {X : Y' ⟶ B} (hX : i ≫ Φ = X)
    (h : Function.Injective (SSet.mapπ₀ (mapOver.precomp i hX W.hom))) : InjectiveAlong W i Φ := by
  subst hX
  exact h

/-- Restriction to a vertex injective on components makes the value there injective. -/
theorem InjectiveAlong.injective_evalTo {v : Y _⦋0⦌} {Φ : Y ⟶ B}
    (h : InjectiveAlong W (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Y) Φ) (hv : Φ.app _ v = b) :
    Function.Injective (SSet.mapπ₀ (mapOver.evalTo W.hom hv)) := by
  intro x y hxy
  rw [mapOver.evalTo, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply] at hxy
  exact h.injective _ ((HigherCat.isWeakEquivalence_of_isIso _).bijective_mapπ₀.1 hxy)

/-- **Transports into one component start in one component** when restriction to the end of the
edge is injective on components. -/
theorem π₀_mk_eq_of_injectiveAlong [SSet.Quasicategory B] (hW : leftFibrations W.hom)
    (e : SSet.Edge b b')
    (h : InjectiveAlong W (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
      (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge))
    {x x' : (pullback W.hom (SSet.const (X := Δ[0]) b)) _⦋0⦌}
    {y : (pullback W.hom (SSet.const (X := Δ[0]) b')) _⦋0⦌}
    (hx : Transports (edgeClass e) x y) (hx' : Transports (edgeClass e) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  let i : (Δ[0] : SSet.{u}) ⊗ Δ[1] ≅ Δ[1] :=
    { hom := snd _ _
      inv := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      inv_hom_id := lift_snd _ _ }
  have h₁ : InjectiveAlong W (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) (SSet.yonedaEquiv.symm e.edge) :=
    (injectiveAlong_iff_of_commSq (g := i.hom) (g' := 𝟙 (Δ[0] : SSet.{u}))
      ((SSet.ι₁_snd _).trans (Category.id_comp _).symm) (rfl : i.hom ≫ _ = _)
      (mapOver.isWeakEquivalence_precomp_iso i rfl _)
      (mapOver.isWeakEquivalence_precomp_iso (Iso.refl _) rfl _)).2 h
  obtain ⟨z, hz, ht⟩ := exists_mapOver_point hW e x
  obtain ⟨z', hz', ht'⟩ := exists_mapOver_point hW e x'
  rw [← hz, ← hz', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  refine congrArg _ (h₁.injective_evalTo (edge_app_one e) ?_)
  exact (SSet.mapπ₀_mk _ z).trans (((ht.π₀_mk_eq hW hx).trans (ht'.π₀_mk_eq hW hx').symm).trans
    (SSet.mapπ₀_mk _ z').symm)

end LanglandsSpectral

end
