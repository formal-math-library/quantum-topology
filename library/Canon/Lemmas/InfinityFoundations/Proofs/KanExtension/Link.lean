import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.CommaInitial
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.LocalizationBelowAdjunction
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityFoundations.Proofs.KanExtension.Universal

/-!
# The two notions of a left Kan extension

A pointwise left Kan extension of `Φ` along `f` is a left Kan extension: it is the value at `Φ` of
the partially defined left adjoint of restriction along `f`.  The converse holds when the diagrams
of `Φ` on the slices of `f` have colimits.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.17.

## Main results

* `InfinityFoundations.isUniversalUnit_iff_exists_isUniversalArrow`: universal units are universal
  arrows.
* `InfinityFoundations.IsPointwiseLeftKanExtension.isLeftKanExtension`: pointwise left Kan
  extensions are left Kan extensions.
* `InfinityFoundations.isLeftKanExtension_iff_isPointwiseLeftKanExtension`: the converse, where the
  colimits exist.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open MonoidalClosed (curry uncurry pre)
open InfinityCat hiding mapVertex pre_app_mapVertex
open InfinityCat.KanExtensions
open InfinityCat.TwoCells (funSimplex funSimplex_injective)
open InfinityCat.MapEdge (cls mapVertex mapVertex_injective)

universe u

noncomputable section

namespace InfinityFoundations

variable {B C D E : SSet.{u}}

/-- The vertex of an arrow `e` in the comma object of `x` and `G` is initial exactly when `e` is a
universal arrow. -/
theorem isHomInitial_comma_iff [Quasicategory B] [Quasicategory D] {G : D ⟶ B} {x : B _⦋0⦌}
    {d : D _⦋0⦌} (e : Edge x (G.app _ d))
    {v : (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) _⦋0⦌}
    (hd : SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = SSet.const d)
    (he : commaCylinder (SSet.yonedaEquiv.symm v) =
      snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) :
    IsHomInitial _ v ↔ IsUniversalArrow G e := by
  obtain ⟨q, hq, hb, hh⟩ := ComplementaryLemmas.Retract.exists_isIso_comma_to_underObjects G x
  have := underObjects.quasicategory G x
  have := quasicategory_of_iso (asIso q).symm
  have hv : q.app _ v = underObjects.ofEdge e := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp, underObjects.ofEdge, Equiv.symm_apply_apply]
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, hb, hd, underObjects.mk_base]
    · rw [underObjects.homotopy_comp, hh, ← commaCylinder_comp, Category.comp_id, he,
        underObjects.homotopy_mk]
  exact ⟨fun h => underObjects.isUniversalArrow_of_isStronglyInitial
      (hv ▸ (isStronglyInitial_app_iff_of_isIso q v).2 (isStronglyInitial_of_isHomInitial h)),
    fun h => ((isStronglyInitial_app_iff_of_isIso q v).1
      (hv ▸ underObjects.isStronglyInitial_of_isUniversalArrow h)).isHomInitial⟩

/-- An arrow from `x` to a value of `G` is a vertex of their comma object. -/
theorem exists_commaCylinder_edge {G : D ⟶ B} {x : B _⦋0⦌} {d : D _⦋0⦌} (e : Edge x (G.app _ d)) :
    ∃ v : (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) _⦋0⦌,
      SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = SSet.const d ∧
        commaCylinder (SSet.yonedaEquiv.symm v) =
          snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  obtain ⟨k, hk, hk'⟩ := exists_commaCylinder_eq (p := SSet.const (X := (Δ[0] : SSet.{u})) x)
    (q := G) (lift (𝟙 Δ[0]) (SSet.const d)) (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    ((ι₀_snd_edge e _).trans (by simp only [SSet.comp_const]))
    ((ι₁_snd_edge e _).trans (by rw [CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]))
  refine ⟨SSet.yonedaEquiv k, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply, reassoc_of% hk', CartesianMonoidalCategory.lift_snd]
  · rw [Equiv.symm_apply_apply, hk]

/-- A vertex of the comma object of `x` and `G` is an arrow from `x` to a value of `G`. -/
theorem exists_edge_commaCylinder {G : D ⟶ B} {x : B _⦋0⦌} {d : D _⦋0⦌}
    {v : (comma (SSet.const (X := (Δ[0] : SSet.{u})) x) G) _⦋0⦌}
    (hd : SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = SSet.const d) :
    ∃ e : Edge x (G.app _ d), commaCylinder (SSet.yonedaEquiv.symm v) =
      snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  have h₀ : ι₀ ≫ commaCylinder (SSet.yonedaEquiv.symm v) = SSet.const x := by
    rw [ι₀_commaCylinder]
    simp only [SSet.comp_const]
  have h₁ : ι₁ ≫ commaCylinder (SSet.yonedaEquiv.symm v) = SSet.const (G.app _ d) := by
    rw [ι₁_commaCylinder, reassoc_of% hd, SSet.const_comp]
  refine ⟨(MapEdge.component _ h₀ h₁ (stdSimplex.obj₀Equiv.symm 0)).ofEq
    (SSet.const_app_vertex _ _) (SSet.const_app_vertex _ _), ?_⟩
  refine Eq.trans ?_ (congrArg (snd Δ[0] Δ[1] ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).symm
  refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

variable [Quasicategory E] {f : C ⟶ D} {Φ : C ⟶ E} {Ψ : D ⟶ E} {η : C ⊗ Δ[1] ⟶ E}

/-- **Universal units are universal arrows** to restriction. -/
theorem isUniversalUnit_iff_exists_isUniversalArrow :
    IsUniversalUnit f Φ Ψ (lift (snd _ _) (fst _ _) ≫ η) ↔
      ∃ e : Edge (X := (ihom C).obj E) (mapVertex Φ) (((pre f).app E).app _ (mapVertex Ψ)),
        e.edge = funSimplex η ∧ IsUniversalArrow ((pre f).app E) e := by
  have key (v : (comma (SSet.const (X := (Δ[0] : SSet.{u})) (mapVertex Φ)) ((pre f).app E)) _⦋0⦌) :
      SSet.yonedaEquiv.symm v ≫ comma.toArrow _ _ =
          curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ lift (snd _ _) (fst _ _) ≫ η)) ↔
        commaCylinder (SSet.yonedaEquiv.symm v) = snd Δ[0] Δ[1] ≫ curry η := by
    have hs : curry (lift (snd C (Δ[1] ⊗ Δ[0]) ≫ fst _ _) (fst _ _) ≫
        lift (snd Δ[1] C) (fst Δ[1] C) ≫ η) = fst Δ[1] Δ[0] ≫ curry η := by
      rw [← MonoidalClosed.curry_natural_left]
      rfl
    rw [hs]
    refine (MonoidalClosed.eq_curry_iff _ _).trans ⟨fun h =>
      (congrArg (lift (snd Δ[0] Δ[1]) (fst Δ[0] Δ[1]) ≫ ·) h).trans
        (CartesianMonoidalCategory.lift_fst_assoc _ _ _), fun h => ?_⟩
    refine (Category.id_comp _).symm.trans (Eq.trans ?_
      ((congrArg (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ ·) h).trans
        (CartesianMonoidalCategory.lift_snd_assoc _ _ _)))
    exact (congrArg (· ≫ _) (by simp)).trans (Category.assoc _ _ _)
  have gen (q : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj E) (hq : q = SSet.const (mapVertex Φ)) :
      (∃ v : (comma q ((pre f).app E)) _⦋0⦌,
        SSet.yonedaEquiv.symm v ≫ comma.toArrow _ _ =
            curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ lift (snd _ _) (fst _ _) ≫ η)) ∧
          SSet.yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = curry (fst D Δ[0] ≫ Ψ) ∧
          IsHomInitial _ v) ↔
      ∃ e : Edge (X := (ihom C).obj E) (mapVertex Φ) (((pre f).app E).app _ (mapVertex Ψ)),
        e.edge = funSimplex η ∧ IsUniversalArrow ((pre f).app E) e := by
    subst hq
    refine ⟨fun ⟨v, hA, hP, hv⟩ => ?_, fun ⟨e, he, h⟩ => ?_⟩
    · have hP := hP.trans (curry_fst_eq_const Ψ)
      obtain ⟨e, he⟩ := exists_edge_commaCylinder hP
      refine ⟨e, ?_, (isHomInitial_comma_iff e hP he).1 hv⟩
      have h := congrArg (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ ·)
        (he.symm.trans ((key v).1 hA))
      simp only [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] at h
      exact ((Equiv.symm_apply_eq _).1 h).trans (yonedaEquiv_curry_eq_funSimplex η)
    · obtain ⟨v, hP, hA⟩ := exists_commaCylinder_edge e
      have hη := (Equiv.symm_apply_eq _).2 (he.trans (yonedaEquiv_curry_eq_funSimplex η).symm)
      exact ⟨v, (key v).2 (hA.trans (congrArg (snd Δ[0] Δ[1] ≫ ·) hη)),
        hP.trans (curry_fst_eq_const Ψ).symm, (isHomInitial_comma_iff e hP hA).2 h⟩
  rw [IsUniversalUnit, FoundationalLemmas.SpectrificationBelow.eHomWhiskerRight_eq_pre]
  exact gen _ (curry_fst_eq_const Φ)

variable [Quasicategory C] [Quasicategory D]

/-- **A pointwise left Kan extension is a left Kan extension**: the value of the left adjoint of
restriction. -/
theorem IsPointwiseLeftKanExtension.isLeftKanExtension
    (hη : IsPointwiseLeftKanExtension f Φ Ψ η) :
    IsLeftKanExtension f Φ Ψ (lift (snd _ _) (fst _ _) ≫ η) :=
  ⟨‹_›, ‹_›, ‹_›, isUniversalUnit_iff_exists_isUniversalArrow.2
    ⟨(MapEdge.mapEdge η hη.1 hη.2.1).ofEq rfl (pre_app_mapVertex f Ψ).symm, rfl,
      hη.isUniversalArrow _ rfl⟩⟩

/-- **The two notions of a left Kan extension.** When the diagrams of `Φ` on the slices of `f` have
colimits, the left Kan extension of `Φ` along `f` is the pointwise one. -/
theorem isLeftKanExtension_iff_isPointwiseLeftKanExtension (hΦ : HasColimitsAlong f Φ) :
    IsLeftKanExtension f Φ Ψ (lift (snd _ _) (fst _ _) ≫ η) ↔
      IsPointwiseLeftKanExtension f Φ Ψ η := by
  refine ⟨fun h => ?_, fun h => h.isLeftKanExtension⟩
  obtain ⟨e, he, hu⟩ := isUniversalUnit_iff_exists_isUniversalArrow.1 h.2.2.2
  obtain ⟨Ψ', η', hη'⟩ := (Published2.Links.KanExtension.hasColimitsAlong_iff f Φ).1 hΦ
  obtain ⟨h₀, h₁⟩ := ends_of_funSimplex_eq rfl (pre_app_mapVertex f Ψ).symm e he.symm
  let e' : Edge (X := (ihom C).obj E) (mapVertex Φ) (((pre f).app E).app _ (mapVertex Ψ')) :=
    (MapEdge.mapEdge η' hη'.1 hη'.2.1).ofEq rfl (pre_app_mapVertex f Ψ').symm
  obtain ⟨γ, hγ, hc⟩ := (hη'.isUniversalArrow e' rfl).exists_iso hu
  obtain ⟨θ, hθ⟩ := TwoCells.exists_funSimplex_eq (X := D) (Y := E) γ.edge
  obtain ⟨θ₀, θ₁⟩ := ends_of_funSimplex_eq rfl rfl γ hθ
  refine isPointwiseLeftKanExtension_of_isInvertibleTransformation hη' θ θ₀ θ₁
    (isInvertibleTransformation_of_funSimplex_eq hγ hθ) h₀ h₁ ?_
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e' (γ.map ((pre f).app E)) e).2 hc
  obtain ⟨σ, hσ⟩ := TwoCells.exists_funSimplex_eq (X := C) (Y := E) s.simplex
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨σ, funSimplex_injective ?_, funSimplex_injective ?_, funSimplex_injective ?_⟩
  · rw [← TwoCells.δ_funSimplex, hσ]
    exact s.d₂
  · rw [← TwoCells.δ_funSimplex, hσ, ← KanExtensions.pre_app_funSimplex, hθ]
    exact s.d₀
  · rw [← TwoCells.δ_funSimplex, hσ, ← he]
    exact s.d₁

end InfinityFoundations
