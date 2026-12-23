import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesComposite
import Canon.Lemmas.FurtherNotions.CompositeChains.BarFactorisations
import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.ChainAlgebra
import Canon.Models.FoundationalLemmas.RelativeTensor.BalancedColimit

/-!
# The values of the algebra of composition of chains as colimits

In the types with the cartesian product, the algebra of composition of chains is composite at a
morphism `ξ` from the corolla exactly when its value at `ξ` is the colimit of the products of its
values at the factorisations of `ξ`.  At a cellular morphism this always holds.  At the morphism
onto the end points of `[2]` the colimit is that of the two-sided bar construction.

## Main results

* `FurtherNotions.CompositeChains.exists_composite_iff`: the colimit at a morphism from the corolla.
* `FurtherNotions.CompositeChains.nonempty_isColimit_of_isCellular`: the case of a cellular morphism.
* `FurtherNotions.CompositeChains.nonempty_isColimit_pushCocone_iff`: the case of the end points of
  `[2]`.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat FoundationalLemmas.Chain

noncomputable section

namespace FurtherNotions.CompositeChains

section Value

variable {K : Type} [Category.{0} K] {I : Fin 1 → SimplexCategory} (v : Fin ((I 0).len + 1) → K)
  (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I)

/-- The values of the algebra of chains at the factorisations of `ξ`, with the maps to its value
at `ξ`. -/
abbrev actCocone : Cocone ((DeltaN.ActCell.toOver ξ).op ⋙ functor v) :=
  (functor v).mapCocone (DeltaN.ActCell.cocone ξ)

/-- The prism of the pushed cocone lies over the prism of the active morphisms. -/
theorem prismFunctor_actCocone_comp_index :
    prismFunctor (toPushDiagram (actCocone v ξ))
        ((TypeProd.fam (actCocone v ξ).pt.card).mapCocone
          (pushCocone (actCocone v ξ))).ι ⋙ TypeProd.index =
      prismFunctor ((Over.forget (DeltaN.of.{1} I)).op.mapCocone (DeltaN.ActCell.cocone ξ)).ι
        (𝟙 ((Functor.const (DeltaN.ActCell ξ)ᵒᵖ).obj (op (DeltaN.corolla.{1} 1)))) ⋙
          DeltaN.cut 1 := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    have hid : (some : Fin (actCocone v ξ).pt.card → Option (Fin (actCocone v ξ).pt.card)) =
        (DeltaN.cut.{1} 1).map (𝟙 (op (DeltaN.corolla.{1} 1)) ≫ 𝟙 _) := by
      rw [Category.comp_id, (DeltaN.cut 1).map_id]
      rfl
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      exact congrArg (fun φ => (DeltaN.cut 1).map φ) (Category.id_comp _).symm
    · refine heq_of_eq ?_
      exact (funext fun _ => Option.bind_fun_some _).trans
        (congrArg (fun φ => (DeltaN.cut 1).map φ) (Category.comp_id _).symm)
    · refine heq_of_eq ?_
      exact (funext fun _ => (Option.bind_fun_some _).trans (Option.bind_fun_some _)).trans
        (congrArg (fun φ => (DeltaN.cut 1).map φ)
          ((Category.comp_id _).trans (Category.comp_id _)).symm)
    · exact absurd (show (1 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq hid
    · exact heq_of_eq hid
    · exact absurd (show (2 : Fin 3) ≤ 0 from leOfHom f) (by decide)
    · exact absurd (show (2 : Fin 3) ≤ 1 from leOfHom f) (by decide)
    · exact heq_of_eq hid

/-- **The algebra of chains is composite at `ξ`** exactly when its value at `ξ` is the colimit of
the products of its values at the factorisations of `ξ`. -/
theorem exists_composite_iff :
    (∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1))
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶
        (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}))
      (x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ overAlg v ∧
        IsActivePushforward (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
          ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G =
          h ≫ (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))).ι ∧
        IsColimitCocone h x) ↔
      Nonempty (IsColimit (pushCocone (actCocone v ξ))) := by
  have sq := IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1)
  have hfst : nerveCocone (DeltaN.ActCell.cocone ξ) ≫ overAlg v ≫ pullback.fst _ _ =
      nerveCocone (actCocone v ξ) :=
    (congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·) (overAlg_fst v)).trans
      (nerveCocone_comp_nerveMap _ _)
  have hsnd : nerveCocone (DeltaN.ActCell.cocone ξ) ≫ overAlg v ≫ pullback.snd _ _ =
      nerveCocone ((Over.forget (DeltaN.of.{1} I)).op.mapCocone (DeltaN.ActCell.cocone ξ)) :=
    (congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·) (isDeltaAlg_overAlg v).1).trans
      (nerveCocone_comp_nerveMap _ _)
  constructor
  · rintro ⟨G, h, x, h₁, h₂, h₀, hcol⟩
    have : Nonempty (DeltaN.ActCell ξ)ᵒᵖ := ⟨op (DeltaN.ActCell.padded ξ)⟩
    exact nonempty_isColimit_pushCocone sq (actCocone v ξ)
      (TypeFam.nerveMap_app_symm (Φ := DeltaN.cut 1) (op (DeltaN.corolla.{1} 1)))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) h₁).trans
        ((Category.assoc _ _ _).trans hfst)))
      (fun j => (h₂ (nerveEquiv.symm j)).1) h₀ hcol
  · rintro ⟨hc⟩
    obtain ⟨G, h, x, h₁, h₁', h₂, h₀, hcol⟩ := exists_prism_of_isColimit sq
      (actCocone v ξ)
      ((Over.forget (DeltaN.of.{1} I)).op.mapCocone (DeltaN.ActCell.cocone ξ))
      (TypeFam.nerveMap_app_symm (Φ := DeltaN.cut 1) (op (DeltaN.corolla.{1} 1)))
      (prismFunctor_actCocone_comp_index v ξ) hc
    refine ⟨G, h, x, sq.hom_ext ?_ ?_, fun w => ?_, h₀, hcol⟩
    · exact (Category.assoc _ _ _).trans (h₁.trans (hfst.symm.trans (Category.assoc _ _ _).symm))
    · exact (Category.assoc _ _ _).trans (h₁'.trans (hsnd.symm.trans (Category.assoc _ _ _).symm))
    · obtain ⟨j, rfl⟩ : ∃ j, w = nerveEquiv.symm j :=
        ⟨nerveEquiv w, (nerveEquiv.symm_apply_apply w).symm⟩
      exact ⟨(h₂ j).1, (congrArg NDelta.IsActiveEdge (h₂ j).2).mpr j.unop.2.1⟩

/-- The algebra of chains is composite at every cellular morphism: the factorisation through the
corolla is initial. -/
theorem nonempty_isColimit_of_isCellular (hξ : DeltaN.IsCellular ξ) :
    Nonempty (IsColimit (pushCocone (actCocone v ξ))) := by
  let T : DeltaN.ActCell ξ := DeltaN.ActCell.ofCellular ξ hξ
  let hT : IsInitial T := IsInitial.ofUniqueHom (fun a => ⟨a.act, Category.id_comp _, a.fac⟩)
    fun a g => Subtype.ext ((Category.id_comp _).symm.trans g.2.1)
  have h₀ : (actCocone v ξ).ι.app (op T) = 𝟙 _ := (functor v).map_id (op (Over.mk ξ))
  have h₁ : IsIso ((actCocone v ξ).ι.app (op T)) := h₀ ▸ IsIso.id _
  have h₂ : IsIso ((pushCocone (actCocone v ξ)).ι.app (op T)) :=
    (isIso_pi_iff _).2 fun k => (isIso_iff_bijective _).2 (TypeProd.bijective_map_of_isIso _ k)
  exact ⟨(colimitOfDiagramTerminal (terminalOpOfInitial hT) _).ofIsoColimit
    (Cocone.ext (asIso ((pushCocone (actCocone v ξ)).ι.app (op T))) fun j =>
      (pushCocone (actCocone v ξ)).w _)⟩

end Value

/-- For an index set with one element, evaluation is an equivalence. -/
theorem isEquivalence_eval {ι : Type} [Unique ι] :
    (Pi.eval (fun _ : ι => Type) default).IsEquivalence where
  faithful := ⟨fun h => funext fun k => by
    obtain rfl := Subsingleton.elim default k
    exact h⟩
  full := ⟨fun f => ⟨fun k => by
    obtain rfl := Subsingleton.elim default k
    exact f, rfl⟩⟩
  essSurj := ⟨fun A => ⟨fun _ => A, ⟨Iso.refl _⟩⟩⟩

section Ends

variable {K : Type} [Category.{0} K] (v : Fin 3 → K)

/-- The one member of a family over the corolla. -/
abbrev evalEnds : (Fin (actCocone (I := DeltaN.two) v endPoints).pt.card → Type) ⥤
    Type :=
  Pi.eval _ (0 : Fin 1)

/-- Taking the one member of a family over the corolla is an equivalence. -/
instance isEquivalence_evalEnds : (evalEnds v).IsEquivalence :=
  isEquivalence_eval (ι := Fin 1)

/-- The chains of the bar construction are the products over the fibres. -/
def barProdIso : barProd v ≅ (barActCell.{1}.op ⋙ pushDiagram
    (actCocone (I := DeltaN.two) v endPoints)) ⋙ evalEnds v :=
  NatIso.ofComponents (fun X => Equiv.toIso
    { toFun := fun x i _ => x i
      invFun := fun y i => y i (cut_barEnds X i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The pushed cocone at the end points of `[2]`, restricted to the bar construction, is the
cocone of the composites of whole chains. -/
def chainCoconeIso : (Cocone.precompose (barProdIso v).inv).obj (chainCocone v) ≅
    (evalEnds v).mapCocone ((pushCocone
      (actCocone (I := DeltaN.two) v endPoints)).whisker
        barActCell.{1}.op) :=
  Cocone.ext (eqToIso (by rfl)) fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    (Category.id_comp _).trans (Category.comp_id _)

/-- The value of the algebra of chains at the end points of `[2]` is the colimit over all
factorisations exactly when it is the colimit of the bar construction. -/
theorem nonempty_isColimit_pushCocone_iff :
    Nonempty (IsColimit (pushCocone
        (actCocone (I := DeltaN.two) v endPoints))) ↔
      Nonempty (IsColimit (chainCocone v)) := by
  let e := (IsColimit.precomposeInvEquiv (barProdIso v) (chainCocone v)).symm.trans
    (IsColimit.equivIsoColimit (chainCoconeIso v))
  let e' := Functor.Final.isColimitWhiskerEquiv barActCell.{1}.op
    (pushCocone (actCocone (I := DeltaN.two) v endPoints))
  exact ⟨fun ⟨h⟩ => ⟨e.symm (isColimitOfPreserves (evalEnds v) (e'.symm h))⟩,
    fun ⟨h⟩ => ⟨e' (isColimitOfReflects (evalEnds v) (e h))⟩⟩

end Ends

end FurtherNotions.CompositeChains
