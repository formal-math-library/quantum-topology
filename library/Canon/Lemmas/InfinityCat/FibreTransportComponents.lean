import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Transport on the components of the fibres of a left fibration

Two edges of the total space of a left fibration over one edge of the base whose sources are in
one component of their fibre have targets in one component.

## Main result

* `InfinityCat.π₀_mk_eq_of_edges`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}} {W : Over B}

/-- **Transport on components**: two edges over one edge whose sources are in one component of
the fibre have targets in one component. -/
theorem π₀_mk_eq_of_edges [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom) {x y : B _⦋0⦌}
    (e : SSet.Edge x y) {x₁ y₁ x₂ y₂ : W.left _⦋0⦌} (E₁ : SSet.Edge x₁ y₁)
    (E₂ : SSet.Edge x₂ y₂) (h₁ : W.hom.app _ E₁.edge = e.edge)
    (h₂ : W.hom.app _ E₂.edge = e.edge)
    (a₁ a₂ : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) x))
    (b₁ b₂ : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) y))
    (ha₁ : a₁ ≫ pullback.fst _ _ = SSet.const x₁) (ha₂ : a₂ ≫ pullback.fst _ _ = SSet.const x₂)
    (hb₁ : b₁ ≫ pullback.fst _ _ = SSet.const y₁) (hb₂ : b₂ ≫ pullback.fst _ _ = SSet.const y₂)
    (h : SSet.π₀.mk (SSet.yonedaEquiv a₁) = SSet.π₀.mk (SSet.yonedaEquiv a₂)) :
    SSet.π₀.mk (SSet.yonedaEquiv b₁) = SSet.π₀.mk (SSet.yonedaEquiv b₂) := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have h₀K : SSet.ι₀ ≫ K = SSet.const x := by
    rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
  have h₁K : SSet.ι₁ ≫ K = SSet.const y := by
    rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
  let pt (E : W.left _⦋1⦌) (hE : W.hom.app _ E = e.edge) : (mapOver K W.hom) _⦋0⦌ :=
    ⟨fst _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm E, by
      rw [Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, hE]⟩
  have key : ∀ {z : B _⦋0⦌} {i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]} (hi : i ≫ K = SSet.const z)
      (E : W.left _⦋1⦌) (hE : W.hom.app _ E = e.edge) (w : W.left _⦋0⦌)
      (_ : i ≫ snd _ _ ≫ SSet.yonedaEquiv.symm E = SSet.const w)
      (b : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) z))
      (_ : b ≫ pullback.fst _ _ = SSet.const w),
      (mapOver.pointIso W.hom z).hom.app _ ((mapOver.precomp i hi W.hom).app _ (pt E hE)) =
        SSet.yonedaEquiv b := by
    intro z i hi E hE w hw b hb
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hb, ← SSet.yonedaEquiv.apply_eq_iff_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_const, ← NatTrans.comp_app_apply, mapOver.pointIso]
    erw [pullback.lift_fst]
    let v : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    refine Eq.trans ?_ (const_app_vertex w v)
    exact congrArg (fun F => F.app (op ⦋0⦌) v) hw
  have := hW.kanComplex_mapOver K
  have := hW.kanComplex_mapOver (SSet.const x : Δ[0] ⟶ B)
  have := kanComplex_fibre_of_leftFibration hW x
  have hx := ((SSet.isEquivalence_iff_isWeakEquivalence _).1
    (isEquivalence_precomp_cylinder_zero hW K h₀K)).comp
      (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso W.hom x).hom)
  have hm : SSet.π₀.mk (pt E₁.edge h₁) = SSet.π₀.mk (pt E₂.edge h₂) := by
    refine hx.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
      key h₀K _ h₁ x₁ (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, E₁.src_eq]) a₁ ha₁,
      key h₀K _ h₂ x₂ (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, E₂.src_eq]) a₂ ha₂, h]
  have := congrArg (SSet.mapπ₀ (mapOver.precomp SSet.ι₁ h₁K W.hom ≫
    (mapOver.pointIso W.hom y).hom)) hm
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    key h₁K _ h₁ y₁ (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, E₁.tgt_eq]) b₁ hb₁,
    key h₁K _ h₂ y₂ (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, E₂.tgt_eq]) b₂ hb₂] at this

end InfinityCat

end
