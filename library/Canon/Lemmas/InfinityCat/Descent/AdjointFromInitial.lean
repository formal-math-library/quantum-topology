import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.GeneratedEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Left adjoints with invertible unit

If every objects-under category `c / G` has a strongly initial vertex whose arrow is invertible,
then `G` has a left adjoint with invertible unit, and such a left adjoint is fully faithful; if
moreover `G` detects invertible edges it is an equivalence.

## Main results

* `InfinityCat.underObjects.isInvertibleEdge_of_isStronglyInitial`: initial arrows out of one
  vertex are invertible together.
* `InfinityCat.exists_adjunction_of_invertible_initial`.
* `InfinityCat.Adjunction.isFullyFaithful_of_unit`,
  `InfinityCat.Adjunction.isEquivalence_right_of_unit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace underObjects

variable {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌}

/-- Two strongly initial vertices of `c / G` have invertible arrows together. -/
theorem isInvertibleEdge_of_isStronglyInitial [Quasicategory C] {d d' : D _⦋0⦌}
    {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')} (he : IsStronglyInitial (ofEdge e))
    (he' : IsStronglyInitial (ofEdge e')) (hi : IsInvertibleEdge e) : IsInvertibleEdge e' := by
  obtain ⟨ε, ⟨inv⟩⟩ := he.exists_invStruct he'
  let f : Δ[1] ⟶ underObjects G c := SSet.yonedaEquiv.symm ε.edge
  have hfe : SSet.yonedaEquiv f = ε.edge := Equiv.apply_symm_apply _ _
  let H : Δ[1] ⊗ Δ[1] ⟶ C := homotopy f
  let i₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let p : Edge i₀ i₁ := (edgeOfHom (𝟙 (Δ[1] : SSet.{u}))).ofEq rfl rfl
  have hp : p.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := rfl
  have happ : ∀ {Y : SSet.{u}} (φ : (Δ[1] : SSet.{u}) ⟶ Y),
      φ.app _ p.edge = SSet.yonedaEquiv φ := fun φ => by
    rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  -- the sides
  have hside : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌) {b : D _⦋0⦌} (g : Edge c (G.app _ b)),
      f.app _ k = ofEdge g → ((pairEdge (Edge.id k) p).map H).edge = g.edge := fun k b g hk => by
    have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = SSet.yonedaEquiv.symm g.edge := by
      rw [show lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            (SSet.const k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] by
          rw [lift_whiskerRight, comp_const],
        Category.assoc, ← homotopy_comp, const_comp, hk, homotopy_const_ofEdge, lift_snd_assoc,
        Category.id_comp]
    refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
    rw [← happ]
    exact congrArg (fun z => H.app _ (z, p.edge))
      ((const_app_one_eq_σ k p.edge).trans (Edge.id_edge k).symm).symm
  have hend : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌) (φ : (Δ[1] : SSet.{u}) ⟶ C),
      lift (𝟙 Δ[1]) (SSet.const k) ≫ H = φ →
        ((pairEdge p (Edge.id k)).map H).edge = SSet.yonedaEquiv φ := fun k φ hφ => by
    rw [← hφ, ← happ]
    exact congrArg (fun z => H.app _ (p.edge, z))
      ((const_app_one_eq_σ k p.edge).trans (Edge.id_edge k).symm).symm
  have hbot : IsInvertibleEdge ((pairEdge p (Edge.id i₀)).map H) := by
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id c)
    refine Eq.trans ?_ (hend i₀ (SSet.const c) (homotopy_ends f).1).symm
    rw [← happ, const_app_one_eq_σ, Edge.id_edge]
  have htop : IsInvertibleEdge ((pairEdge p (Edge.id i₁)).map H) := by
    have hb : IsInvertibleEdge ((ε.map (base G c)).map G) :=
      IsInvertibleEdge.map
        (IsInvertibleEdge.map ⟨inv.inv, inv.inv, ⟨inv.homInvId⟩, ⟨inv.invHomId⟩⟩ (base G c)) G
    refine isInvertibleEdge_of_edge_eq ?_ hb
    refine Eq.trans ?_ (hend i₁ ((f ≫ base G c) ≫ G) (homotopy_ends f).2).symm
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hfe]
    rfl
  have hf₀ : f.app _ i₀ = ofEdge e := by
    rw [← δ_one_yonedaEquiv, hfe, ε.src_eq]
  have hf₁ : f.app _ i₁ = ofEdge e' := by
    rw [← δ_zero_yonedaEquiv, hfe, ε.tgt_eq]
  have h₀ : IsInvertibleEdge ((pairEdge (Edge.id i₀) p).map H) :=
    isInvertibleEdge_of_edge_eq (hside i₀ e hf₀).symm hi
  refine isInvertibleEdge_of_edge_eq (hside i₁ e' hf₁) ?_
  rw [isInvertibleEdge_iff_isIso_class] at h₀ hbot htop ⊢
  exact IsIso.of_isIso_fac_left (homMk_square H p p)

end underObjects

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A functor `G` has a left adjoint with invertible unit when every `c / G` has a strongly
initial vertex with invertible arrow. -/
theorem exists_adjunction_of_invertible_initial (G : D ⟶ C)
    (h : ∀ c : C.obj _⦋0⦌, ∃ (d : D.obj _⦋0⦌) (e : Edge c (G.hom.app _ d)),
      IsStronglyInitial (underObjects.ofEdge e) ∧ IsInvertibleEdge e) :
    ∃ (F : C ⟶ D) (adj : Adjunction F G), IsInvertibleTransformation adj.unit := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G fun c =>
    have ⟨_, e, he, _⟩ := h c
    ⟨_, he⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hF
  refine ⟨F, adj, fun x => ?_⟩
  obtain ⟨-, -, hu⟩ := adj.isUnitTransformation
  obtain ⟨e', he', hu'⟩ := hu x
  obtain ⟨d, e, he, hi⟩ := h x
  exact isInvertibleEdge_of_edge_eq he' (underObjects.isInvertibleEdge_of_isStronglyInitial he
    (underObjects.isStronglyInitial_of_isUniversalArrow hu') hi)

namespace Adjunction

attribute [local instance] TwoCells.homCategoryQCat

/-- A left adjoint with invertible unit is fully faithful. -/
theorem isFullyFaithful_of_unit (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.unit) : IsFullyFaithful F.hom :=
  have := C.property
  have := D.property
  isFullyFaithful_of_bijective F.hom fun K x y => by
    have h' : IsInvertibleTransformation (adj.funQCat K).unit :=
      isInvertibleTransformation_postcompTransformation K (f := 𝟙 C) (g := F ≫ G) adj.ι₀_unit
        adj.ι₁_unit h
    obtain ⟨ff⟩ := (adj.funQCat K).isInvertibleTransformation_unit_iff_fullyFaithful.1 h'
    exact ff.map_bijective _ _

/-- A right adjoint that detects invertible edges, with invertible unit, is an equivalence. -/
theorem isEquivalence_right_of_unit (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.unit)
    (hG : ∀ ⦃x y : D.obj _⦋0⦌⦄ (e : Edge x y), IsInvertibleEdge (e.map G.hom) →
      IsInvertibleEdge e) : IsEquivalence G.hom :=
  have := C.property
  have := D.property
  have hε := adj.isInvertibleTransformation_counit_of_reflects h fun e he => hG e he
  ⟨D.property, C.property, F.hom,
    AreNaturallyEquivalent.symm ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, hε⟩,
    AreNaturallyEquivalent.symm ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, h⟩⟩

end Adjunction

end InfinityCat
