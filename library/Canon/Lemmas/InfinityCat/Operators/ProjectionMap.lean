import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfSquare
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Operators.PointwiseFunctors
import Canon.Lemmas.InfinityCat.Operators.Retract
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Projection maps in homotopy categories

For a symmetric monoidal functor whose functor of underlying infinity-categories has a right
adjoint, the class of a projection map is the projection map of the strong monoidal functor of
homotopy categories, read through the comparisons of tensor products.  So it is invertible at
dualisable objects.

See more: Ben-Zvi, Francis and Nadler, proof of Proposition 3.10 (projection formula).

## Main results

* `InfinityCat.Operators.exists_class_of_isProjectionMap`: the class of a projection map;
* `InfinityCat.Operators.exists_projection_of_isProjectionMap`: the map of colours it gives;
* `InfinityCat.Operators.isInvertibleEdge_projectionMap`: projection maps at dualisable objects
  are equivalences.
* `InfinityCat.Operators.isInvertibleEdge_iff_of_isProjectionMap`: whether a projection map is an
  equivalence does not depend on the choices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- The colour of an object of the underlying infinity-category. -/
noncomputable abbrev colourAt (C : SymmetricMonoidalInfinityCategory.{u})
    (a : (underlying C.proj : SSet.{u}) _⦋0⦌) : Colours (isOperatorCategory_homotopyIndex C) :=
  (underlyingToColours C).obj (Truncated.HomotopyCategory.mk a)

/-- The class of an edge into the underlying infinity-category, as an operation. -/
abbrev opClass (C : SymmetricMonoidalInfinityCategory.{u}) {x : C.total _⦋0⦌}
    {a : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge x a.1) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶ (colourAt C a).1 :=
  edgeClass C e

/-- The selection of an edge over a pointed map. -/
theorem selection_edgeClass {x : C.total _⦋0⦌} {a : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : Edge x a.1) {n : ℕ} (φ : FinPtd.of.{u} n ⟶ FinPtd.of 1)
    (h : C.proj.app _ e.edge = ComposableArrows.mk₁ φ) :
    ∃ hx : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk x) = FinPtd.of n,
      selection (x := colourAt C a) (opClass C e) = eqToHom hx ≫ φ := by
  have : (homotopyIndex C.proj).IsHomLift φ (edgeClass C e) :=
    isHomLift_homMk (projNerve C) e φ h
  refine ⟨IsHomLift.domain_eq (homotopyIndex C.proj) φ (edgeClass C e), ?_⟩
  refine (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (homotopyIndex C.proj) φ (edgeClass C e))).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (φ ≫ ·) (eqToHom_trans _ _)))).trans ?_))
  exact congrArg (eqToHom _ ≫ ·) (Category.comp_id φ)

/-- A tensor triple gives an isomorphism of the tensor product with the third object that sends
the combination of the two projections to the third edge. -/
theorem exists_iso_of_isTensorTriple {x : C.total _⦋0⦌}
    {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
    {t : Edge x w.1} (h : C.IsTensorTriple r₀ r₁ t) :
    ∃ (H : Disjoint (selection (x := colourAt C a) (opClass C r₀))
        (selection (x := colourAt C b) (opClass C r₁)))
      (θ : tensorColour (isOperatorCategory_homotopyIndex C) (colourAt C a) (colourAt C b) ≅
        colourAt C w),
      IsUniversalArrow (homotopyIndex C.proj) (combine (isOperatorCategory_homotopyIndex C)
          (x := colourAt C a) (y := colourAt C b) (opClass C r₀) (opClass C r₁) H) ∧
        combine (isOperatorCategory_homotopyIndex C)
          (x := colourAt C a) (y := colourAt C b) (opClass C r₀) (opClass C r₁) H ≫ θ.hom.1 =
            opClass C t := by
  obtain ⟨⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, ⟨ht, ct⟩⟩ := h
  obtain ⟨hx, s₀⟩ := selection_edgeClass r₀ (FinPtd.rho.{u} 2 0) hr₀
  obtain ⟨_, s₁⟩ := selection_edgeClass r₁ (FinPtd.rho.{u} 2 1) hr₁
  obtain ⟨_, sw⟩ := selection_edgeClass t (FinPtd.fold.{u} 2) ht
  have H : Disjoint (selection (x := colourAt C a) (opClass C r₀))
      (selection (x := colourAt C b) (opClass C r₁)) := by
    exact (congrArg₂ Disjoint s₀ s₁).mpr ((disjoint_rho (by decide)).comp _)
  have hu := isUniversalArrow_combine (isOperatorCategory_homotopyIndex C) H
    (isUniversalArrow_edgeClass C cr₀) (isUniversalArrow_edgeClass C cr₁)
  refine ⟨H, descIso (g := opClass C t) hu (isUniversalArrow_edgeClass C ct) ?_, hu, fac_descIso⟩
  refine (selection_combine (isOperatorCategory_homotopyIndex C) (x := colourAt C a)
    (y := colourAt C b) _ _ H).trans ((congrArg₂ union s₀ s₁).trans ?_)
  refine (comp_union _ _ _).symm.trans (Eq.trans ?_ sw.symm)
  exact congrArg _ fold_two.symm

/-- The map of categories of operators of a symmetric monoidal functor. -/
noncomputable def ofSymMon {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) :
    OperatorMap (homotopyIndex C.proj) (homotopyIndex D.proj) :=
  ofMap f hf.1 fun x g hg =>
    let ⟨e, h₁, h₂, h₃⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x g hg
    ⟨e, h₁, h₂, h₃, hf.2 e h₃⟩

variable {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)

/-- The functor of homotopy categories of underlying infinity-categories is that of colours. -/
noncomputable def underlyingToColoursIso :
    underlyingToColours C ⋙
        colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
          (ofSymMon hf) ≅
      HoCat.functor (underlyingFunctor hf) ⋙ underlyingToColours D :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y g
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact Subtype.ext rfl)

theorem isLeftAdjoint_colourFunctor {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction (underlyingFunctor hf) G) :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)).IsLeftAdjoint :=
  isLeftAdjoint_of_transport (Adjunction.homotopyCategoryAdjunction adj)
    (underlyingToColoursIso hf)

variable {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)

/-- The class of the counit at an object, between colours. -/
noncomputable abbrev colourCounit (M : (underlyingQCat D).obj _⦋0⦌) :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).obj (colourAt C (G.hom.app _ M)) ⟶ colourAt D M :=
  (underlyingToColoursIso hf).hom.app _ ≫ (underlyingToColours D).map
    ((Adjunction.homotopyCategoryAdjunction adj).counit.app (Truncated.HomotopyCategory.mk M))

/-- The class of the counit is universal. -/
theorem bijective_colourCounit (M : (underlyingQCat D).obj _⦋0⦌)
    (V : Colours (isOperatorCategory_homotopyIndex C)) :
    Function.Bijective fun x : V ⟶ colourAt C (G.hom.app _ M) =>
      (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map x ≫ colourCounit hf adj M :=
  bijective_transport_counit (Adjunction.homotopyCategoryAdjunction adj)
    (underlyingToColoursIso hf) (Truncated.HomotopyCategory.mk M) V

/-- The class of a projection map, read through comparisons of the tensor products, is adjunct
to the counit tensored with the image of the object of the source. -/
theorem exists_class_of_isProjectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    (hd : IsProjectionMap hf adj M N d) :
    let Φ := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)
    ∃ (θ : colourAt C (G.hom.app _ M) ⊗ colourAt C N ≅ colourAt C P)
      (θ' : colourAt D M ⊗ Φ.obj (colourAt C N) ≅ colourAt D Q),
      Φ.map (θ.hom ≫ (underlyingToColours C).map
          (Truncated.HomotopyCategory.homMk d.toTruncated)) ≫ colourCounit hf adj Q ≫ θ'.inv =
        δ Φ (colourAt C (G.hom.app _ M)) (colourAt C N) ≫
          colourCounit hf adj M ▷ Φ.obj (colourAt C N) := by
  intro Φ
  obtain ⟨x, r₀, r₁, t, y, s₀, s₁, t', v, c, e, m, hr, hs, -, ⟨h₁⟩, ⟨h₂⟩, ⟨h₃⟩, ⟨h₄⟩, ⟨h₅⟩,
    ⟨h₆⟩⟩ := hd
  let hP := isOperatorCategory_homotopyIndex C
  let hP' := isOperatorCategory_homotopyIndex D
  let R := ofSymMon hf
  let fN := (underlyingFunctor hf).hom.app _ N
  obtain ⟨H, θ, hu, hθ⟩ := exists_iso_of_isTensorTriple (a := G.hom.app _ M) (b := N) (w := P) hr
  obtain ⟨H', θ', -, hθ'⟩ := exists_iso_of_isTensorTriple (a := M) (b := fN) (w := Q) hs
  have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩
  have e₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₃⟩
  have e₄ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₄⟩
  have e₅ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₅⟩
  have e₆ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₆⟩
  let d' : colourAt C P ⟶ colourAt C (G.hom.app _ Q) :=
    (underlyingToColours C).map (Truncated.HomotopyCategory.homMk d.toTruncated)
  refine ⟨θ, θ', ?_⟩
  refine colourHom_ext (R.preservesUniversal _ hu) ?_
  let r : (ofSymMon hf).functor.obj (Truncated.HomotopyCategory.mk x) ⟶ _ :=
    combine hP' (x := Φ.obj (colourAt C (G.hom.app _ M))) (y := Φ.obj (colourAt C N))
      (R.op (opClass C r₀)) (R.op (opClass C r₁)) (disjoint_op R H)
  have hr' : R.op (combine hP (x := colourAt C (G.hom.app _ M)) (y := colourAt C N)
      (opClass C r₀) (opClass C r₁) H) ≫
      (δ Φ (colourAt C (G.hom.app _ M)) (colourAt C N)).1 = r := by
    refine (congrArg (· ≫ _) (combine_tensorComparison hP hP' R _ _ H).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) ?_).trans (Category.comp_id _))
    exact congrArg Subtype.val (tensorComparison hP hP' R _ _).hom_inv_id
  have hR : R.op (combine hP (x := colourAt C (G.hom.app _ M)) (y := colourAt C N)
      (opClass C r₀) (opClass C r₁) H) ≫
      (δ Φ (colourAt C (G.hom.app _ M)) (colourAt C N) ≫
        colourCounit hf adj M ▷ Φ.obj (colourAt C N)).1 =
      edgeClass D v ≫ combine hP' (x := colourAt D M) (y := colourAt D fN)
        (opClass D s₀) (opClass D s₁) H' := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr').trans ?_)
    refine (combine_tensorMap hP' _ _ _ (colourCounit hf adj M) (𝟙 _)).trans
      (Eq.trans ?_ (comp_combine hP' (edgeClass D v) _ _ H').symm)
    refine combine_congr hP' ?_ ?_ _
    · exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans e₁).trans e₂.symm
    · exact (Category.comp_id _).trans e₃.symm
  refine Eq.trans ?_ hR.symm
  have hl : R.op (combine hP (x := colourAt C (G.hom.app _ M)) (y := colourAt C N)
      (opClass C r₀) (opClass C r₁) H) ≫ (Φ.map (θ.hom ≫ d') ≫ colourCounit hf adj Q).1 =
      edgeClass D v ≫ opClass D t' := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((R.functor.map_comp _ _).symm.trans
      ((congrArg R.functor.map ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hθ))).trans
        (R.functor.map_comp _ _)))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (e₅.trans e₆.symm))
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans e₄)
  refine (congrArg (_ ≫ ·) (congrArg Subtype.val (Category.assoc (Φ.map (θ.hom ≫ d'))
    (colourCounit hf adj Q) θ'.inv).symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ'.inv.1) hl).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine ((congrArg (· ≫ θ'.inv.1) hθ'.symm).trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (congrArg Subtype.val θ'.hom_inv_id)).trans (Category.comp_id _)

/-- A projection map gives a map of colours whose adjunct is the counit tensored with an
identity, and is an equivalence exactly when that map is invertible. -/
theorem exists_projection_of_isProjectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    (hd : IsProjectionMap hf adj M N d) :
    let Φ := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)
    ∃ (x : colourAt C (G.hom.app _ M) ⊗ colourAt C N ⟶ colourAt C (G.hom.app _ Q))
      (c' : Φ.obj (colourAt C (G.hom.app _ Q)) ⟶ colourAt D M ⊗ Φ.obj (colourAt C N)),
      (∀ V, Function.Bijective fun z : V ⟶ colourAt C (G.hom.app _ Q) => Φ.map z ≫ c') ∧
      Φ.map x ≫ c' = δ Φ (colourAt C (G.hom.app _ M)) (colourAt C N) ≫
        colourCounit hf adj M ▷ Φ.obj (colourAt C N) ∧
      (IsIso x ↔ IsInvertibleEdge d) := by
  intro Φ
  obtain ⟨θ, θ', hθ⟩ := exists_class_of_isProjectionMap hf adj hd
  refine ⟨_, colourCounit hf adj Q ≫ θ'.inv, fun V => ?_, hθ, ?_⟩
  · suffices h : (fun z : V ⟶ colourAt C (G.hom.app _ Q) =>
        Φ.map z ≫ colourCounit hf adj Q ≫ θ'.inv) =
        ⇑θ'.symm.homToEquiv ∘ fun z => Φ.map z ≫ colourCounit hf adj Q from
      h ▸ θ'.symm.homToEquiv.bijective.comp (bijective_colourCounit hf adj Q V)
    exact funext fun z => (Category.assoc _ _ _).symm
  rw [isInvertibleEdge_iff_isIso_class d,
    ← isIso_iff_of_reflects_iso (Truncated.HomotopyCategory.homMk d.toTruncated)
      (underlyingToColours C)]
  exact isIso_comp_left_iff θ.hom _

/-- A projection map at an object with a dual is an equivalence. -/
theorem isInvertibleEdge_projectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    (hd : IsProjectionMap hf adj M N d) (hN : IsDualisable C.proj N) : IsInvertibleEdge d := by
  obtain ⟨x, c', hc', hx, hiff⟩ := exists_projection_of_isProjectionMap hf adj hd
  obtain ⟨N', hN'⟩ := hN
  obtain ⟨hp⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (colourAt C N) (colourAt C N') hN'
  let _ : ExactPairing (colourAt C N') (colourAt C N) := BraidedCategory.exactPairing_swap _ _
  have := isLeftAdjoint_colourFunctor hf adj
  exact hiff.1 (isIso_of_universal_counit (colourAt C N) (colourAt C N') (colourCounit hf adj M) c'
    (bijective_colourCounit hf adj M) hc' x hx)

/-- Whether a projection map is an equivalence does not depend on the choices. -/
theorem isInvertibleEdge_iff_of_isProjectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P P' : (underlyingQCat C).obj _⦋0⦌}
    {Q Q' : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    {d' : Edge P' (G.hom.app _ Q')} (hd : IsProjectionMap hf adj M N d)
    (hd' : IsProjectionMap hf adj M N d') : IsInvertibleEdge d ↔ IsInvertibleEdge d' := by
  obtain ⟨x, c, hc, hx, hiff⟩ := exists_projection_of_isProjectionMap hf adj hd
  obtain ⟨x', c', hc', hx', hiff'⟩ := exists_projection_of_isProjectionMap hf adj hd'
  rw [← hiff, ← hiff']
  exact isIso_iff_of_universal c c' hc hc' x x' (hx.trans hx'.symm)

end Operators

end InfinityCat
