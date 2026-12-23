import Canon.Lemmas.DerivedGeometry.Laft.SplitInduction
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsLegs
import Canon.Lemmas.LanglandsSpectral.LS.SplitPieces

/-!
# Points over the legs of the squares of split extensions

When deformations along `T ⊕ N[m + 1]` are connected, every point over the base of the square of
`T ⊕ N[m]` is, over either leg, the end of an edge from a point over the foot: the composite of
the leg with the retraction to `T` is invertible and transport along the retraction is injective.

## Main results

* `LanglandsSpectral.exists_edge_strictDiagram_of_retraction`: the general statement.
* `LanglandsSpectral.exists_leftLeg_extension`, `exists_rightLeg_extension`: the two legs, as
  asked by `DerivedGeometry.isWeakEquivalence_start_shifts`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry InfinityCat SSet

noncomputable section

namespace LanglandsSpectral

/-- Beside a square with invertible verticals, transport along the second horizontal reaches
every point when the first has a retraction up to isomorphism with injective transport. -/
theorem exists_left_of_square {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {v₀ v₁ w₀ w₁ a₀ b₀ z : B _⦋0⦌} (ca : hoObj v₀ ⟶ hoObj w₀)
    (cb : hoObj v₁ ⟶ hoObj w₁) (hca : IsIso ca) (hcb : IsIso cb) (er : hoObj v₀ ⟶ hoObj v₁)
    (es : hoObj w₀ ⟶ hoObj w₁) (nat : er ≫ cb = ca ≫ es) (p : hoObj v₀ = hoObj a₀)
    (q : hoObj b₀ = hoObj v₁) (r : hoObj a₀ ⟶ hoObj b₀)
    (hr : er = eqToHom p ≫ r ≫ eqToHom q) (g : hoObj b₀ ⟶ hoObj z) (hiso : IsIso (r ≫ g))
    (hinj : ∀ x x' y, Transports (W := W) g x y → Transports g x' y →
      SSet.π₀.mk x = SSet.π₀.mk x')
    (y : (pullback W.hom (SSet.const (X := Δ[0]) w₁)) _⦋0⦌) : ∃ x, Transports es x y := by
  have hs : es ≫ (inv cb ≫ eqToHom q.symm ≫ g) ≫ (inv (r ≫ g) ≫ eqToHom p.symm ≫ ca) = 𝟙 _ := by
    rw [show es = inv ca ≫ er ≫ cb by rw [nat, IsIso.inv_hom_id_assoc], hr]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc r g, IsIso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, IsIso.inv_hom_id]
  refine Transports.exists_left_of_retraction hW hs (fun {_ _ _} h h' => ?_) y
  exact injective_transports_comp hW (injective_transports_comp hW
    (injective_transports_of_isIso hW _) (injective_transports_comp hW
      (injective_transports_of_isIso hW _) hinj)) (injective_transports_of_isIso hW _) _ _ _ h h'

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Points over the end of an arrow of a diagram of algebras come from edges** over it, when a
map out of the end makes the arrow invertible and has injective transport. -/
theorem exists_edge_strictDiagram_of_retraction {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom) {J : Type} [SmallCategory J] (D : J ⥤ CommDGAlgCat.{u} k)
    (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥) {a b : J} (φ : a ⟶ b)
    {E : CommDGAlgCat.{u} k} (g : D.obj b ⟶ E) (hiso : IsIso (resolvedClass (D.map φ ≫ g)))
    (hinj : ∀ x x' z, Transports (W := W) (resolvedClass g) x z →
      Transports (resolvedClass g) x' z → SSet.π₀.mk x = SSet.π₀.mk x')
    (y : W.left _⦋0⦌)
    (hy : W.hom.app _ y = (strictDiagram D).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj b))) :
    ∃ (y' : W.left _⦋0⦌) (δ : Edge y' y), W.hom.app _ δ.edge =
      (strictDiagram D).app _ (nerve.edgeMk (AsSmall.up.map φ)).edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_resolvedDiagram D hD
  let va : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj a)
  let vb : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj b)
  let e : Edge va vb := nerve.edgeMk (AsSmall.up.map φ)
  let ca := edgeClass (MapEdge.component H h₀ h₁ va)
  let cb := edgeClass (MapEdge.component H h₀ h₁ vb)
  have hi : ∀ v, IsIso (edgeClass (MapEdge.component H h₀ h₁ v)) := fun v =>
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const v) (𝟙 _) ≫ H))) rfl (hH v)))
  obtain ⟨p, q, hpq⟩ := exists_edgeClass_resolvedDiagram D φ e rfl
  obtain ⟨y₀, rfl⟩ := exists_fibre_point y hy
  obtain ⟨x, hx⟩ := exists_left_of_square hW ca cb (hi va) (hi vb) _
    (edgeClass (e.map (strictDiagram D))) (MapEdge.edgeClass_component_natural H h₀ h₁ e) p q
    (resolvedClass (D.map φ)) hpq (resolvedClass g) (resolvedClass_comp (D.map φ) g ▸ hiso) hinj y₀
  obtain ⟨δ, hδ⟩ := (transports_id_self x).div hW hx (e.map (strictDiagram D)) (Category.id_comp _)
  exact ⟨_, δ, hδ⟩

/-- The augmentation of a foot of the square of a split extension has an invertible class. -/
theorem isIso_resolvedClass_cornerAugment (T : Type u) [CommRing T] [Algebra k T] (N : Type u)
    [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (m : ℕ) {z : WalkingCospan} (hz : z ≠ WalkingCospan.one) :
    IsIso (resolvedClass (cornerAugment k T N (m : ℤ) (WithInitial.of z))) := by
  have hb := quotientAugment_bijective k T N (m : ℤ)
  match z, hz with
  | WalkingCospan.right, _ => exact isIso_resolvedClass_quotientAugment T N (m : ℤ)
  | WalkingCospan.left, _ =>
    obtain ⟨h, h₁, h₂⟩ := exists_inv_resolvedClass
      (SquareZeroIdeals.cover_connective (splitSquareZero k T N (m : ℤ))
        (squareZeroShift_connective k T N (Int.natCast_nonneg m)))
      (ofAlgebra_connective (k := k) T) (cornerAugment k T N (m : ℤ) (WithInitial.of .left))
      (fun t => by
        obtain ⟨q, rfl⟩ := hb.2 t
        obtain ⟨c, hc⟩ := (splitSquareZero k T N (m : ℤ)).toQuot_surjective q
        exact ⟨c, congrArg (quotientAugment k T N (m : ℤ)).hom.toAlgHom hc⟩)
      fun a ha hda => by
        obtain ⟨c, hc, hdc⟩ := SquareZeroIdeals.exists_toQuot_primitive' _
          (hb.1 (ha.trans (map_zero _).symm)) hda
        exact ⟨c, (congrArg _ hc).trans (map_zero (quotientAugment k T N (m : ℤ)).hom.toAlgHom),
          hdc⟩
    exact ⟨h, h₁, h₂⟩
  | WalkingCospan.one, hz => exact absurd rfl hz

variable {Y : Prestack k} (m : ℕ) (hinj : InjectiveOnShift Y.obj ((m : ℤ) + 1))
  (X : AlgebraModule.{u} k)

include hinj

/-- Every point over the base of a square is the end of an edge over either leg. -/
theorem exists_edge_legArrow {z : WalkingCospan} (f : z ⟶ WalkingCospan.one)
    (hz : z ≠ WalkingCospan.one) (y : Y.points _⦋0⦌)
    (hy : Y.proj.app _ y = (strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of WalkingCospan.one)))) :
    ∃ (y' : Y.points _⦋0⦌) (δ : Edge y' y), Y.proj.app _ δ.edge =
      (strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _
        (nerve.edgeMk (AsSmall.up.map (WithInitial.incl.map f))).edge := by
  have := animatedAlgebras.quasicategory k
  let D := (AlgebraModule.cones (m : ℤ)).obj X
  have hD := fun l => AlgebraModule.cones_connective m l X
  refine exists_edge_strictDiagram_of_retraction (W := Y.obj) Y.property D hD
    (WithInitial.incl.map f) (cornerAugment k X.algebra X.module (m : ℤ) (WithInitial.of _)) ?_ ?_
    y hy
  · erw [map_cornerAugment]
    exact isIso_resolvedClass_cornerAugment X.algebra X.module m hz
  · have := isIso_resolvedClass_splitBaseMap (k := k) X.algebra X.module m
    show ∀ x x' z, Transports (W := Y.obj) (resolvedClass
        ((splitSquareZero k X.algebra X.module (m : ℤ)).baseRetraction ≫
          quotientAugment k X.algebra X.module (m : ℤ))) x z →
      Transports (resolvedClass ((splitSquareZero k X.algebra X.module (m : ℤ)).baseRetraction ≫
        quotientAugment k X.algebra X.module (m : ℤ))) x' z → SSet.π₀.mk x = SSet.π₀.mk x'
    rw [baseRetraction_quotientAugment, resolvedClass_comp]
    exact injective_transports_comp Y.property (injective_transports_of_isIso Y.property _)
      (hinj.injective_transports X.algebra X.module Y.property)

/-- The extensions over one leg. -/
theorem exists_legExtension_cones {P : Set WalkingCospan} {z : WalkingCospan} (hz : z ∈ P)
    (hne : z ≠ WalkingCospan.one) (hone : WalkingCospan.one ∈ P)
    (ha : ∀ q ∈ P, Nonempty (z ⟶ q)) (f : z ⟶ WalkingCospan.one) (y : Y.points _⦋0⦌)
    (p : (objectSubcomplex.{u + 1} P : SSet.{u + 1}) _⦋0⦌)
    (hp : p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    (hy : Y.proj.app _ y = (nerveMap (shapeIncl.{u} WalkingCospan) ≫
      strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _ p.1) :
    ∃ τ : (objectSubcomplex.{u + 1} P : SSet.{u + 1}) ⟶ Y.points,
      τ ≫ Y.proj = (objectSubcomplex P).ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) ≫
        strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X) ∧ τ.app _ p = y := by
  have := animatedAlgebras.quasicategory k
  rw [hp] at hy
  obtain ⟨y', δ, hδ⟩ := exists_edge_legArrow m hinj X f hne y
    (hy.trans (congrArg ((strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _)
      (ComposableArrows.ext₀ rfl)))
  obtain ⟨τ, hτ, hτp⟩ := SSet.Eventual.exists_leg_extension (W := Y.obj)
    (B := (Δ[0] : SSet.{u + 1}))
    (ψ := fst _ _ ≫ strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X))
    (D := nerveMap (shapeIncl.{u} WalkingCospan)) Y.property hz hone ha f
    (SSet.stdSimplex.obj₀Equiv.symm 0) y p hp δ (hδ.trans
      (congrArg ((strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _)
        (ComposableArrows.ext₁ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  exact ⟨τ, hτ.trans (by rw [lift_fst_assoc, Category.id_comp]), hτp⟩

/-- **The left legs.** -/
theorem exists_leftLeg_extension (y : Y.points _⦋0⦌)
    (p : (leftLeg : SSet.{u + 1}) _⦋0⦌)
    (hp : p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    (hy : Y.proj.app _ y = (nerveMap (shapeIncl.{u} WalkingCospan) ≫
      strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _ p.1) :
    ∃ τ : (leftLeg : SSet.{u + 1}) ⟶ Y.points,
      τ ≫ Y.proj = leftLeg.ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) ≫
        strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X) ∧ τ.app _ p = y :=
  exists_legExtension_cones m hinj X (P := {c | c ≠ WalkingCospan.right})
    (z := WalkingCospan.left) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
    (fun c hc => match c, hc with
      | WalkingCospan.left, _ => ⟨𝟙 _⟩
      | WalkingCospan.one, _ => ⟨WalkingCospan.Hom.inl⟩
      | WalkingCospan.right, hc => absurd rfl hc) WalkingCospan.Hom.inl y p hp hy

/-- **The right legs.** -/
theorem exists_rightLeg_extension (y : Y.points _⦋0⦌)
    (p : (rightLeg : SSet.{u + 1}) _⦋0⦌)
    (hp : p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    (hy : Y.proj.app _ y = (nerveMap (shapeIncl.{u} WalkingCospan) ≫
      strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X)).app _ p.1) :
    ∃ τ : (rightLeg : SSet.{u + 1}) ⟶ Y.points,
      τ ≫ Y.proj = rightLeg.ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) ≫
        strictDiagram ((AlgebraModule.cones (m : ℤ)).obj X) ∧ τ.app _ p = y :=
  exists_legExtension_cones m hinj X (P := {c | c ≠ WalkingCospan.left})
    (z := WalkingCospan.right) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
    (fun c hc => match c, hc with
      | WalkingCospan.right, _ => ⟨𝟙 _⟩
      | WalkingCospan.one, _ => ⟨WalkingCospan.Hom.inr⟩
      | WalkingCospan.left, hc => absurd rfl hc) WalkingCospan.Hom.inr y p hp hy

end LanglandsSpectral

end
