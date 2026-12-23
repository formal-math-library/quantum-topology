import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Right adjoints with invertible counit

If every objects-over category `F / d` has a strongly final vertex whose arrow is invertible,
then `F` has a right adjoint with invertible counit; if moreover `F` detects invertible edges it
is an equivalence.

## Main results

* `InfinityCat.overObjects.isInvertibleEdge_of_isStronglyFinal`: final arrows into one vertex are
  invertible together.
* `InfinityCat.exists_adjunction_of_invertible_final`.
* `InfinityCat.Adjunction.isInvertibleTransformation_unit_of_reflects`,
  `InfinityCat.Adjunction.isEquivalence_left_of_counit`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace overObjects

variable {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}

/-- Two strongly final objects over `d` have invertible arrows together. -/
theorem isInvertibleEdge_of_isStronglyFinal [Quasicategory D]
    {v w : (Δ[0] : SSet.{u}) ⟶ overObjects F d} {φ ψ : Δ[1] ⟶ D}
    (hv : IsStronglyFinal (SSet.yonedaEquiv v)) (hw : IsStronglyFinal (SSet.yonedaEquiv w))
    (hφ : homotopy v = snd _ _ ≫ φ) (hψ : homotopy w = snd _ _ ≫ ψ)
    (hi : IsInvertibleEdge (edgeOfHom φ)) : IsInvertibleEdge (edgeOfHom ψ) := by
  obtain ⟨e⟩ := hw.nonempty_edge (SSet.yonedaEquiv v)
  have he : IsInvertibleEdge e := hv.isInvertibleEdge hw e
  let f : Δ[1] ⟶ overObjects F d := SSet.yonedaEquiv.symm e.edge
  have hfe : SSet.yonedaEquiv f = e.edge := Equiv.apply_symm_apply _ _
  let H : Δ[1] ⊗ Δ[1] ⟶ D := homotopy f
  let i₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let p : Edge i₀ i₁ := (edgeOfHom (𝟙 (Δ[1] : SSet.{u}))).ofEq rfl rfl
  have happ : ∀ {Y : SSet.{u}} (φ : (Δ[1] : SSet.{u}) ⟶ Y),
      φ.app _ p.edge = SSet.yonedaEquiv φ := fun φ => by
    rw [show p.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from rfl,
      ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hside : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌) {z : Δ[0] ⟶ overObjects F d} {χ : Δ[1] ⟶ D},
      f.app _ k = SSet.yonedaEquiv z → homotopy z = snd _ _ ≫ χ →
        ((pairEdge (Edge.id k) p).map H).edge = (edgeOfHom χ).edge := fun k z χ hk hz => by
    have h : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = χ := by
      rw [show lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
            (SSet.const k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] by
          rw [lift_whiskerRight, comp_const],
        Category.assoc, ← homotopy_comp, const_comp, hk,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, hz, lift_snd_assoc,
        Category.id_comp]
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h)
    rw [← happ]
    exact congrArg (fun z => H.app _ (z, p.edge))
      ((const_app_one_eq_σ k p.edge).trans (Edge.id_edge k).symm).symm
  have hend : ∀ (k : (Δ[1] : SSet.{u}) _⦋0⦌) (χ : (Δ[1] : SSet.{u}) ⟶ D),
      lift (𝟙 Δ[1]) (SSet.const k) ≫ H = χ →
        ((pairEdge p (Edge.id k)).map H).edge = SSet.yonedaEquiv χ := fun k χ hχ => by
    rw [← hχ, ← happ]
    exact congrArg (fun z => H.app _ (p.edge, z))
      ((const_app_one_eq_σ k p.edge).trans (Edge.id_edge k).symm).symm
  have hbot : IsInvertibleEdge ((pairEdge p (Edge.id i₀)).map H) := by
    refine isInvertibleEdge_of_edge_eq ?_ ((he.map (base F d)).map F)
    refine Eq.trans ?_ (hend i₀ ((f ≫ base F d) ≫ F) (ι₀_homotopy f)).symm
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hfe]
    rfl
  have htop : IsInvertibleEdge ((pairEdge p (Edge.id i₁)).map H) := by
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id d)
    refine Eq.trans ?_ (hend i₁ (SSet.const d) (ι₁_homotopy f)).symm
    rw [← happ, const_app_one_eq_σ, Edge.id_edge]
  have h₀ : IsInvertibleEdge ((pairEdge (Edge.id i₀) p).map H) :=
    isInvertibleEdge_of_edge_eq
      (hside i₀ (by rw [← δ_one_yonedaEquiv, hfe, e.src_eq]) hφ).symm hi
  refine isInvertibleEdge_of_edge_eq
    (hside i₁ (by rw [← δ_zero_yonedaEquiv, hfe, e.tgt_eq]) hψ) ?_
  rw [isInvertibleEdge_iff_isIso_class] at h₀ hbot htop ⊢
  exact IsIso.of_isIso_fac_left (homMk_square H p p)

end overObjects

variable {C D : SSet.QCat.{u}}

/-- A functor `F` has a right adjoint with invertible counit when every `F / d` has a strongly
final vertex with invertible arrow. -/
theorem exists_adjunction_of_invertible_final (F : C ⟶ D)
    (h : ∀ d : D.obj _⦋0⦌, ∃ (v : (Δ[0] : SSet.{u}) ⟶ overObjects F.hom d) (φ : Δ[1] ⟶ D.obj),
      IsStronglyFinal (SSet.yonedaEquiv v) ∧ overObjects.homotopy v = snd _ _ ≫ φ ∧
        IsInvertibleEdge (edgeOfHom φ)) :
    ∃ (G : D ⟶ C) (adj : Adjunction F G), IsInvertibleTransformation adj.counit := by
  have : Quasicategory D.obj := D.property
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects F fun d =>
    have ⟨_, _, hv, _⟩ := h d
    ⟨_, hv⟩
  refine ⟨G, adj, fun d => ?_⟩
  obtain ⟨v, φ, hv, hφv, hφ⟩ := h d
  refine isInvertibleEdge_of_edge_eq
    (f := edgeOfHom (lift (SSet.const d) (𝟙 _) ≫ adj.counit)) rfl
    (overObjects.isInvertibleEdge_of_isStronglyFinal hv
      (w := SSet.yonedaEquiv.symm (adj.counitObject d))
      (ψ := lift (SSet.const d) (𝟙 _) ≫ adj.counit)
      (by rw [Equiv.apply_symm_apply]; exact adj.isStronglyFinal_counitObject d) hφv ?_ hφ)
  rw [Adjunction.counitObject, Equiv.symm_apply_apply, overObjects.homotopy_mk, ← Category.assoc,
    comp_lift, comp_const, Category.comp_id]
  exact congrArg (· ≫ _)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

namespace Adjunction

variable {F : C ⟶ D} {G : D ⟶ C}

/-- If the counit is invertible and the left adjoint reflects invertible edges, the unit is
invertible. -/
theorem isInvertibleTransformation_unit_of_reflects (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.counit)
    (hF : ∀ ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y), IsInvertibleEdge (e.map F.hom) →
      IsInvertibleEdge e) :
    IsInvertibleTransformation adj.unit := by
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory D.obj := D.property
  rw [adj.isInvertibleTransformation_unit_iff, NatTrans.isIso_iff_isIso_app]
  have := adj.isInvertibleTransformation_counit_iff.1 h
  intro X
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  have tri := adj.homotopyCategoryAdjunction.left_triangle_components
    (Truncated.HomotopyCategory.mk x)
  have hFη : IsIso ((HoCat.functor F).map
      (adj.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk x))) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) tri
  exact (isInvertibleEdge_iff_isIso_class _).1
    (hF _ ((isInvertibleEdge_iff_isIso_class _).2 hFη))

/-- A left adjoint that detects invertible edges, with invertible counit, is an equivalence. -/
theorem isEquivalence_left_of_counit (adj : InfinityCat.Adjunction F G)
    (h : IsInvertibleTransformation adj.counit)
    (hF : ∀ ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y), IsInvertibleEdge (e.map F.hom) →
      IsInvertibleEdge e) : IsEquivalence F.hom :=
  ⟨C.property, D.property, G.hom,
    ⟨adj.unit, adj.ι₀_unit, adj.ι₁_unit, adj.isInvertibleTransformation_unit_of_reflects h hF⟩,
    ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, h⟩⟩

end Adjunction

end InfinityCat
