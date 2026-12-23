import Canon.AlgebraicTopology.Quasicategory.TwoCategory.SymmetricMonoidal.Cartesian
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.InfinityCat.CartesianProduct.Proofs.Segal
import Canon.Lemmas.Supplements.StablyMonoidal.TensorFunctor

/-!
# Cartesian symmetric monoidal structures exist

Every infinity-category `D` with finite products has a Cartesian symmetric monoidal structure: the
product diagrams in `D` on the parts of pointed finite sets, with the functor that sends such a
diagram to its value at the part of all points.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.5.

## Main results

* `InfinityCat.isCartesianStructure_of_isSymmetricMonoidal`: the conditions over `N(Fin_*)`.
* `InfinityCat.nonempty_cartesianSymmetricMonoidalStructure`
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

section Recognition

variable {O D : SSet.{u}} {p : O ⟶ NFin.{u}} {π : O ⟶ D}

/-- A functor on a symmetric monoidal infinity-category is a Cartesian structure if it sends every
family to the product of its members, inverts the coCartesian edges over active maps to `{*, 1}`,
and is an equivalence on the underlying infinity-category. -/
theorem isCartesianStructure_of_isSymmetricMonoidal [hp : IsSymmetricMonoidal p] [Quasicategory D]
    (h₁ : ∀ {n : ℕ} {x : O _⦋0⦌} {c : Fin n → O _⦋0⦌} (e : ∀ i, Edge x (c i)),
      p.app _ x = NFin.pt n → (∀ i, p.app _ (e i).edge = (NFin.rho n i).edge) →
      (∀ i, IsCoCartesianEdge p (e i).edge) →
      IsProductCone (ComplementaryLemmas.edgeFan fun i => (e i).map π))
    (h₂ : ∀ {n : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of 1), (∀ i, α i ≠ none) → ∀ e : O _⦋1⦌,
      p.app _ e = (nerve.edgeMk α).edge → IsCoCartesianEdge p e → D.IsInvertibleEdge (π.app _ e))
    (h₃ : IsEquivalence ((underlying p).ι ≫ π)) :
    IsCartesianStructure (p ≫ nfinIso.hom) π := by
  have w : (Iso.refl O).hom ≫ p ≫ nfinIso.hom = p ≫ nfinIso.hom := Category.id_comp _
  have hp' := Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff.1 hp
  refine ⟨⟨⟨hp'.2, inferInstance, fun n x c e hx he => ?_⟩, hp', fun n α hα e he hc => ?_⟩, ?_⟩
  · refine h₁ e ?_ (fun i => ?_) fun i => isCoCartesianEdge_of_iso (Iso.refl O) nfinIso w (he i).2
    · rw [← nfinIso_inv_finStarVertex, ← hx, NatTrans.comp_app_apply, inv_hom_app]
    · rw [← nfinIso_inv_finStarEdge_proj, ← (he i).1, NatTrans.comp_app_apply, inv_hom_app]
  · refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (h₂ (FinPtd.ofFinPointed.map α)
      (fun i hi => Option.some_ne_none i (hα _ hi)) e ?_
      (isCoCartesianEdge_of_iso (Iso.refl O) nfinIso w hc))
    refine (inv_hom_app nfinIso _).symm.trans ((congrArg (nfinIso.inv.app _) he).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · let e := Supplements.StablyMonoidal.underlyingIso (p ≫ nfinIso.hom)
    have h₄ : IsEquivalence ((underlying ((p ≫ nfinIso.hom) ≫ nfinIso.inv)).ι ≫ π) := by
      rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have := h₄.1
    have : Quasicategory (underlyingCategory (p ≫ nfinIso.hom)) := quasicategory_of_iso e.symm
    rw [ComplementaryLemmas.isCategoricalEquivalence_iff_isEquivalence,
      ← Supplements.StablyMonoidal.underlyingIso_hom_ι, Category.assoc]
    exact (isEquivalence_of_isIso_map e.hom).comp h₄

end Recognition

/-- The class of an edge of a diagram that is a composite with an invertible edge. -/
theorem exists_iso_homMk_eq {J : Type u} [Category.{0} J] {X : SSet.{u}} [Quasicategory X]
    (G : nerve J ⟶ X) {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (hg : IsInvertibleEdge ((nerve.edgeMk g).map G)) {x x' y z : X _⦋0⦌} (h : x = x')
    (a : Edge x' y) (e : Edge x z) (ha : a.edge = ((nerve.edgeMk f).map G).edge)
    (he : e.edge = ((nerve.edgeMk (f ≫ g)).map G).edge) :
    ∃ t : hoObj y ≅ hoObj z, Truncated.HomotopyCategory.homMk e.toTruncated =
      (eqToIso (congrArg hoObj h)).hom ≫
        Truncated.HomotopyCategory.homMk a.toTruncated ≫ t.hom := by
  subst h
  obtain rfl : G.app (op ⦋0⦌) (nerveEquiv.symm i) = x :=
    ((nerve.edgeMk f).map G).src_eq.symm.trans ((congrArg (X.δ 1) ha.symm).trans a.src_eq)
  obtain rfl : G.app (op ⦋0⦌) (nerveEquiv.symm j) = y :=
    ((nerve.edgeMk f).map G).tgt_eq.symm.trans ((congrArg (X.δ 0) ha.symm).trans a.tgt_eq)
  obtain rfl : G.app (op ⦋0⦌) (nerveEquiv.symm k) = z :=
    ((nerve.edgeMk (f ≫ g)).map G).tgt_eq.symm.trans ((congrArg (X.δ 0) he.symm).trans e.tgt_eq)
  obtain rfl : (nerve.edgeMk f).map G = a := SSet.Edge.ext ha.symm
  obtain rfl : (nerve.edgeMk (f ≫ g)).map G = e := SSet.Edge.ext he.symm
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class _).1 hg),
    ((diagramOfNerve G).map_comp f g).trans (Category.id_comp _).symm⟩

namespace FinPart

open SatakeTheory OrderedElements

variable {D : SSet.{u}}

/-- The part of all points of a pointed finite set. -/
def full : FinPtd.{u} ⥤ FinPart.{u} where
  obj m := of m Set.univ
  map α := hom α fun _ _ _ _ => trivial

variable (D) in
/-- The value of a diagram at the part of all points. -/
def product : diagrams D ⟶ D := value (𝟙 _) (diagramsProj D ≫ nerveMap full) rfl

/-- The part of all points, in the category of parts of a pointed finite set. -/
def fullPart (m : FinPtd.{u}) : Fibre partsFunctor m := ⟨⟨OrderDual.toDual Set.univ⟩⟩

/-- The set `{*, 1}` has one point. -/
theorem fullPart_one : fullPart.{u} (FinPtd.of 1) = point (FinPtd.of 1) (0 : Fin 1) :=
  congrArg (fun S : Set (Fin 1) => (⟨⟨OrderDual.toDual S⟩⟩ : Fibre partsFunctor _))
    (Set.ext fun k => iff_of_true trivial (Subsingleton.elim k 0))

/-- The product is the value at the part of all points. -/
theorem product_app_vertex {m : FinPtd.{u}} {x : (diagrams D) _⦋0⦌}
    (hx : (diagramsProj D).app _ x = nerveEquiv.symm m) :
    (product D).app _ x = (diagramOf x hx).app (op ⦋0⦌) (nerveEquiv.symm (fullPart m)) :=
  value_app_congr (const_app_vertex _ _).symm
    ((congrArg ((nerveMap full).app _) hx).trans (ComposableArrows.ext₀ rfl))

/-- The product of a coCartesian edge is, up to an invertible edge, the projection from the part of
all points to the inverse image of this part. -/
theorem exists_iso_product [Quasicategory D] {m n : FinPtd.{u}} {α : m ⟶ n}
    {x y : (diagrams D) _⦋0⦌} (e : Edge x y)
    (he : (diagramsProj D).app _ e.edge = ComposableArrows.mk₁ α)
    (hc : IsCoCartesianEdge (diagramsProj D) e.edge)
    (hx : (diagramsProj D).app _ x = nerveEquiv.symm m) {c : Fibre partsFunctor m}
    (h : (inverseImage α).obj (fullPart n) = c) (f : fullPart m ⟶ c) :
    ∃ t : hoObj ((diagramOf x hx).app (op ⦋0⦌) (nerveEquiv.symm c)) ≅ hoObj ((product D).app _ y),
      Truncated.HomotopyCategory.homMk (e.map (product D)).toTruncated =
        (eqToIso (congrArg hoObj (product_app_vertex hx))).hom ≫
          Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map (diagramOf x hx)).toTruncated ≫
            t.hom := by
  obtain ⟨e, rfl, rfl⟩ := e
  subst h
  refine exists_iso_homMk_eq (edgeDiagram e he) ((source α).map f) ((cross α).app (fullPart n))
    (isInvertibleEdge_cross he hc _) (product_app_vertex hx) _ _ ?_ ?_
  · exact (congrArg (fun G => G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (nerveMap_source_edgeDiagram he)).symm.trans
        (congrArg ((edgeDiagram e he).app _) (nerveMap_app_mk₁ _ _))
  · refine value_app_congr (toSimplex_app_edge e _).symm
      ((congrArg ((nerveMap full).app _) he).trans ?_)
    have h : full.map α = (fibreIncl _ m).map f ≫ pullback α Set.univ :=
      Subtype.ext (Category.id_comp α).symm
    exact (nerveMap_app_mk₁ full α).trans (ComposableArrows.ext₁ rfl rfl
      (h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The product is a Cartesian structure on the family of product diagrams. -/
theorem isCartesianStructure_product [Quasicategory D]
    (hD : ∀ {ι : Type} [Finite ι] (a : ι → D _⦋0⦌), ∃ (x : D _⦋0⦌) (e : ∀ i, Edge x (a i)),
      IsProductCone (ComplementaryLemmas.edgeFan e)) :
    IsCartesianStructure (productsProj D ≫ nfinIso.hom) ((products D).ι ≫ product D) := by
  have := isSymmetricMonoidal_productsProj hD
  refine isCartesianStructure_of_isSymmetricMonoidal (p := productsProj D)
    (fun {n x c} e hx he hc => ?_) (fun {n} α hα e he hc => ?_) ?_
  · have hc' (i : Fin n) : IsCoCartesianEdge (diagramsProj D) ((e i).map (products D).ι).edge :=
      isCoCartesianEdge_of_fullSubfamily isCoCartesianFibration_diagramsProj
        isPushforwardClosed_productDiagrams (hc i)
    have hx' := (vertex_mem_fullSubcomplex_iff _).1 x.2 (FinPtd.of n) hx (fullPart (FinPtd.of n))
    have hf (i : Fin n) : Nonempty (fullPart (FinPtd.of.{u} n) ⟶ point (FinPtd.of n) i) :=
      (nonempty_hom_point_iff _ _).2 trivial
    let σ : Fin n ≃ CellUnder (point (FinPtd.of.{u} n)) (fullPart (FinPtd.of n)) :=
      (Equiv.subtypeUnivEquiv hf).symm
    choose t ht using fun i => exists_iso_product ((e i).map (products D).ι) (he i) (hc' i) hx
      ((congrArg _ fullPart_one).trans (inverseImage_rho n i)) (hf i).some
    exact ComplementaryLemmas.CartesianStructure.isProductCone_of_iso
      (c := ComplementaryLemmas.edgeFan fun i => (e i).map ((products D).ι ≫ product D))
      (c' := ComplementaryLemmas.edgeFan fun i : CellUnder (point _) (fullPart _) =>
        (nerve.edgeMk i.2.some).map (diagramOf x.1 hx)) σ
      (eqToIso (congrArg hoObj (product_app_vertex hx))) t ht hx'
  · refine isInvertibleEdge_value (𝟙 _) _ _ (isCoCartesianEdge_of_fullSubfamily
      isCoCartesianFibration_diagramsProj isPushforwardClosed_productDiagrams hc) ?_
    refine Set.mem_of_eq_of_mem (s := {y | IsCoCartesianEdge _ (opObjEquiv.symm y)})
      ((congrArg ((nerveMap full).app _) he).trans (nerveMap_app_mk₁ full α))
      (isCartesianEdge_hom α _ fun i _ => ?_)
    exact (Option.ne_none_iff_exists'.1 (hα i)).imp fun _ h => ⟨trivial, h⟩
  · have e : (underlying (productsProj D)).ι ≫ (products D).ι ≫ product D =
        valueAt (point (FinPtd.of 1) (0 : Fin 1)) := by
      refine (congrArg ((underlying (productsProj D)).ι ≫ ·) (comp_value _ _ _ _)).trans
        ((comp_value _ _ _ _).trans (value_congr rfl ?_ _ _))
      refine (congrArg (· ≫ nerveMap full) (fibre_ι_comp (productsProj D) _)).trans
        ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ ?_)))
      exact congrArg (fibreIncl partsFunctor (FinPtd.of 1)).obj fullPart_one
    rw [e]
    exact isEquivalence_of_isEquivalence_lift (isEquivalence_valueAt hD (FinPtd.of 1))

end FinPart

/-- **Every infinity-category with finite products has a Cartesian symmetric monoidal
structure.** -/
theorem nonempty_cartesianSymmetricMonoidalStructure {D : SSet.{u}} [Quasicategory D]
    (hD : ∀ {ι : Type} [Finite ι] (a : ι → D _⦋0⦌), ∃ (x : D _⦋0⦌) (e : ∀ i, Edge x (a i)),
      IsProductCone (ComplementaryLemmas.edgeFan e)) :
    Nonempty (CartesianSymmetricMonoidalStructure D) :=
  ⟨⟨_, _, _, FinPart.isCartesianStructure_product hD⟩⟩

end InfinityCat
