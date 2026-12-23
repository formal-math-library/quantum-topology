import Canon.InfinityCat.CompactGenerator
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Compact generators along equivalences

A class of objects that is closed under small colimits is closed under equivalence, and an
equivalence of infinity-categories carries compact generators to compact generators.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `FurtherTheory.prop_of_iso_of_colimits`
* `FurtherTheory.isCompactGenerator_of_isEquivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory

variable {X Y : SSet.{u}}

/-- A class of objects closed under the vertices of small colimit cocones, given as cylinders. -/
theorem prop_of_isColimitCocone [Quasicategory X] {P : X _⦋0⦌ → Prop}
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
      (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c))
    {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) (hv : ∀ v, P ((ι₀ ≫ h).app _ v)) : P x := by
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ha ▸ hP K hK _ c hv hh.sset

/-- **A class of objects closed under small colimits is closed under equivalence.** -/
theorem prop_of_iso_of_colimits [Quasicategory X] {P : X _⦋0⦌ → Prop}
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
      (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c))
    {a b : X _⦋0⦌} (i : hoObj a ≅ hoObj b) (ha : P a) : P b := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := X) i.hom
  have hinv : IsInvertibleEdge e := (isInvertibleEdge_iff_isIso_class e).2
    ((congrArg (fun g => IsIso g) he).mpr i.isIso_hom)
  have hcol : InfinityCat.IsColimitCocone (constEdge (Δ[0] : SSet.{u}) e) b :=
    (isColimitCocone_const_stdSimplex_zero a).of_cls_comp_constCls_eq (comp_const _ _)
      (comp_const _ _) (ι₀_constEdge e) (ι₁_constEdge e) e hinv <| by
        have h : MapEdge.cls (SSet.const a : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) (comp_const _ _)
            (comp_const _ _) = 𝟙 _ := by
          rw [← MapEdge.cls_fst (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) (ι₀_fst_assoc _ _)
            (ι₁_fst_assoc _ _)]
          congr 1
        rw [h, Category.id_comp]
        rfl
  refine prop_of_isColimitCocone hP (fun n => small_of_injective
    (f := fun _ : (Δ[0] : SSet.{u}).obj n => (PUnit.unit : PUnit.{w + 1})) fun _ _ _ =>
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _) hcol fun v => ?_
  rw [ι₀_constEdge, SSet.const_app_vertex]
  exact ha

/-- **An equivalence carries a compact generator to compact generators.** -/
theorem isCompactGenerator_of_isEquivalence {Ψ : X ⟶ Y} (hΨ : IsEquivalence Ψ) {x : X _⦋0⦌}
    {y : Y _⦋0⦌} (i : hoObj (Ψ.app _ x) ≅ hoObj y) (hx : IsCompactGenerator.{w} x) :
    IsCompactGenerator.{w} y := by
  have := hΨ.1
  have := hΨ.2.1
  refine ⟨isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩
    ((hΨ.isCardinalCompact_iff _ _).2 hx.1), fun P h₀ hcol hfib z => ?_⟩
  have := isEquivalence_hoFunctor_map hΨ
  obtain ⟨z', hz'⟩ := Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map Ψ).toFunctor.objPreimage (hoObj z))
  refine prop_of_iso_of_colimits hcol (a := Ψ.app _ z')
    (eqToIso (congrArg (hoFunctor.map Ψ).toFunctor.obj hz') ≪≫
      (hoFunctor.map Ψ).toFunctor.objObjPreimageIso (hoObj z)) ?_
  refine hx.2 (fun x => P (Ψ.app _ x)) (prop_of_iso_of_colimits hcol i.symm h₀)
    (fun K hK p c hv hc => ?_) (fun a b z v f'' g g'' f h τ₁ τ₂ hz hsq hb hv => ?_) _
  · have hh := isColimitCocone_of_sset hc
    refine prop_of_isColimitCocone hcol hK ((hΨ.isColimitCocone_comp_iff hh.1).2 hh) fun j => ?_
    rw [← Category.assoc, ι₀_coconeCylinder]
    exact hv j
  · obtain ⟨q, q₁, q₂⟩ := exists_square_map τ₁ τ₂
    refine hfib _ _ _ _ _ _ _ _ _ (τ₁.map Ψ) (τ₂.map Ψ) (hΨ.isZeroVertex_app hz) ?_ hb hv
    refine (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (q ≫ Ψ))
      (τ₂ := (unitSquareTriangle 1 0).map (q ≫ Ψ)) (σ₁ := τ₁.map Ψ) (σ₂ := τ₂.map Ψ)
      (congrArg (Ψ.app _) q₁) (congrArg (Ψ.app _) q₂)).1 ((hΨ.isPullbackSquare_comp_iff q).2 ?_)
    exact (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map q)
      (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂).2 hsq

end FurtherTheory
