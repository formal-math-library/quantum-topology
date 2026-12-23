import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.InvertibleEdges
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyLaws

/-!
# Right adjoints of tensoring with a half-twisted D-module

Tensoring complexes with a half-twisted D-module `A` sends the ground ring to `A`, so the classes of
the value at `B` of a right adjoint are the classes of maps from `A` to `B`.

## Main results

* `LanglandsStatement.exists_invertibleEdge_of_isTensorWith`: tensoring the ground ring.
* `LanglandsStatement.nonempty_homEquiv_of_isRightAdjointOn`: the values of a right adjoint.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

/-- A functor right adjoint in the pointwise sense to `Ψ` is its right adjoint. -/
theorem nonempty_adjunction_of_isRightAdjointOn {C D : SSet.QCat.{u}} {Ψ : C ⟶ D} {c : D ⟶ C}
    (h : IsRightAdjointOn Ψ.hom (𝟙 _) c.hom) : Nonempty (InfinityCat.Adjunction Ψ c) :=
  (isRightAdjointOn_id_iff Ψ c).1 h

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Tensoring with `A` sends the ground ring to `A`. -/
theorem exists_invertibleEdge_of_isTensorWith {Z : Prestack k}
    {A : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {T : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : IsTensorWith A (Prestack.underlyingPullback (Prestack.toPoint Z)) T) :
    ∃ e : Edge (T.app _ (Prestack.structureSheaf (Prestack.point k))) A, IsInvertibleEdge e := by
  have := Prestack.quasicategory_qcoh Z
  let z := Prestack.structureSheaf (Prestack.point k)
  have hz : (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
      Prestack.underlyingPullback (Prestack.toPoint Z) = SSet.const (Prestack.structureSheaf Z) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      (Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))))
  obtain ⟨h, h₀, h₁, hh⟩ := (hT.comp_left (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ _)).unique
    (isSymmetricMonoidal_sheaves Z) (isTensorWith_structureSheaf_left A)
      (hz ▸ areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨(MapEdge.component h h₀ h₁ o).ofEq
    (congrArg (T.app _) (SSet.const_app_vertex z o)) (SSet.const_app_vertex A o), ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const o) (𝟙 Δ[1]) ≫ h))) rfl (hh o)

variable {X : ClassicalPrestack k} {L : StackLine X}

/-- Half-twisted D-modules form a quasicategory. -/
instance quasicategory_halfTwisted : Quasicategory (halfTwisted L : SSet.{u + 1}) :=
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  quasicategory_fullSubcomplex _

/-- An invertible edge between half-twisted crystals is invertible among them. -/
theorem exists_isIso_homMk_halfTwisted {a b : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (e : Edge a.1 b.1) (he : IsInvertibleEdge e) :
    ∃ i : Edge a b, IsIso (HomotopyCategory.homMk i.toTruncated) := by
  let e' : (halfTwisted L : SSet.{u + 1}) _⦋1⦌ := ⟨e.edge, mem_fullSubcomplex_of_edge e
    ((vertex_mem_fullSubcomplex_iff _).1 a.2) ((vertex_mem_fullSubcomplex_iff _).1 b.2)⟩
  have he' : IsInvertibleEdge (Edge.mk' e') :=
    isInvertibleEdge_fullSubcomplex e' (isInvertibleEdge_of_edge_eq (f := e) rfl he)
  let i : Edge a b := Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  exact ⟨i, (isInvertibleEdge_iff_isIso_class i).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e') rfl he')⟩

/-- A right adjoint of tensoring `A` with complexes has at `B` the maps from `A` to `B`. -/
theorem nonempty_homEquiv_of_isRightAdjointOn {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hT : IsTensorWith A.1
      (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
      (Ψ ≫ (halfTwisted L).ι))
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hR : IsRightAdjointOn Ψ (𝟙 _) c) (B : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj (c.app _ B)) ≃
      (hoObj A ⟶ hoObj B)) := by
  let P : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
    Prestack.quasicategory_qcoh _⟩
  let H : SSet.QCat.{u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), quasicategory_halfTwisted⟩
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P) (D := H)
    (Ψ := ObjectProperty.homMk Ψ) (c := ObjectProperty.homMk c) hR
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hT
  obtain ⟨i, hi⟩ := exists_isIso_homMk_halfTwisted
    (a := Ψ.app _ (Prestack.structureSheaf (Prestack.point k))) (b := A) e he
  exact ⟨(adj.homotopyCategoryAdjunction.homEquiv _ (hoObj B)).symm.trans
    ((asIso (HomotopyCategory.homMk i.toTruncated)).homCongr (Iso.refl _))⟩

end LanglandsStatement

end
