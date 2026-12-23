import Canon.InfinityCat.LeftProjectionMap
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Operators.TensorTriple

/-!
# Left projection maps in homotopy categories

For a symmetric monoidal functor `f` whose functor of underlying infinity-categories has a left
adjoint, the class of a left projection map carries the universal arrow out of the tensor product
`M ⊗ f N` to the unit at `M` tensored with `f N`.  So the left projection formula holds as soon
as, in the monoidal homotopy categories, universal arrows tensored with values of `f` stay
universal.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `InfinityCat.Operators.isUniversalArrowTo_colourUnit`: the class of the unit is universal.
* `InfinityCat.Operators.exists_class_of_isLeftProjectionMap`: the class of a left projection map.
* `InfinityCat.Operators.exists_isLeftProjectionMap`: left projection maps exist.
* `InfinityCat.Operators.satisfiesLeftProjectionFormula_of_isUniversalArrowTo`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction L (underlyingFunctor hf))

/-- The class of the unit at an object, between colours. -/
noncomputable abbrev colourUnit (M : (underlyingQCat D).obj _⦋0⦌) :
    colourAt D M ⟶ (colourMap hf).obj (colourAt C (L.hom.app _ M)) :=
  (underlyingToColours D).map
      ((Adjunction.homotopyCategoryAdjunction adj).unit.app (Truncated.HomotopyCategory.mk M)) ≫
    (underlyingToColoursIso hf).inv.app _

/-- The class of the unit is universal. -/
theorem isUniversalArrowTo_colourUnit (M : (underlyingQCat D).obj _⦋0⦌) :
    (colourMap hf).IsUniversalArrowTo (colourUnit hf adj M) :=
  (Functor.IsUniversalArrowTo.map_equivalence_iff (underlyingToColoursIso hf).symm _).2
    ((Adjunction.homotopyCategoryAdjunction adj).isUniversalArrowTo_unit _)

/-- The class of a left projection map, read through comparisons of the tensor products, carries
the unit at the tensor product to the unit tensored with a value of the functor. -/
theorem exists_class_of_isLeftProjectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P : (underlyingQCat D).obj _⦋0⦌}
    {Q : (underlyingQCat C).obj _⦋0⦌} {d : Edge (L.hom.app _ P) Q}
    (hd : IsLeftProjectionMap hf adj M N d) :
    ∃ (θ : colourAt D M ⊗ (colourMap hf).obj (colourAt C N) ≅ colourAt D P)
      (θ' : colourAt C (L.hom.app _ M) ⊗ colourAt C N ≅ colourAt C Q),
      θ.hom ≫ colourUnit hf adj P ≫ (colourMap hf).map ((underlyingToColours C).map
          (Truncated.HomotopyCategory.homMk d.toTruncated)) =
        (colourUnit hf adj M ▷ (colourMap hf).obj (colourAt C N) ≫
          μ (colourMap hf) (colourAt C (L.hom.app _ M)) (colourAt C N)) ≫
            (colourMap hf).map θ'.hom := by
  obtain ⟨y, s₀, s₁, t', x, r₀, r₁, t, v, c, e, m, hs, hr, -, ⟨h₁⟩, ⟨h₂⟩, ⟨h₃⟩, ⟨h₄⟩, ⟨h₅⟩,
    ⟨h₆⟩⟩ := hd
  let hP := isOperatorCategory_homotopyIndex C
  let hP' := isOperatorCategory_homotopyIndex D
  let R := ofSymMon hf
  let fN := (underlyingFunctor hf).hom.app _ N
  obtain ⟨H, θ, hu, hθ⟩ := exists_iso_of_isTensorTriple (a := M) (b := fN) (w := P) hs
  obtain ⟨H', θ', -, hθ'⟩ := exists_iso_of_isTensorTriple (a := L.hom.app _ M) (b := N) (w := Q) hr
  have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩
  have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩
  have e₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₃⟩
  have e₄ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₄⟩
  have e₅ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₅⟩
  have e₆ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₆⟩
  refine ⟨θ, θ', colourHom_ext hu ?_⟩
  refine Eq.trans (b := edgeClass D m) ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans ?_)
    refine Eq.trans ?_ e₅
    refine congrArg (opClass D t' ≫ ·) (Eq.trans ?_ e₄)
    exact congrArg (· ≫ _) (Category.comp_id _)
  · refine e₆.symm.trans (Eq.symm ?_)
    have hv : combine hP' (x := colourAt D M) (y := colourAt D fN) (opClass D s₀) (opClass D s₁)
        H ≫ (colourUnit hf adj M ▷ (colourMap hf).obj (colourAt C N)).1 =
        edgeClass D v ≫ combine hP' (x := (colourMap hf).obj (colourAt C (L.hom.app _ M)))
          (y := (colourMap hf).obj (colourAt C N)) (R.op (opClass C r₀)) (R.op (opClass C r₁))
          (disjoint_op R H') := by
      refine (combine_tensorMap hP' _ _ _ (colourUnit hf adj M) (𝟙 _)).trans
        (Eq.trans ?_ (comp_combine hP' (edgeClass D v) _ _ (disjoint_op R H')).symm)
      refine combine_congr hP' ?_ ?_ _
      · exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans e₁).trans e₂.symm
      · exact (Category.comp_id _).trans e₃.symm
    refine (congrArg (_ ≫ ·) (congrArg Subtype.val (Category.assoc
      (colourUnit hf adj M ▷ (colourMap hf).obj (colourAt C N))
      (μ (colourMap hf) (colourAt C (L.hom.app _ M)) (colourAt C N)) 
      ((colourMap hf).map θ'.hom)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (edgeClass D v ≫ ·) ?_)
    refine (combine_tensorComparison_assoc hP hP' R (x := colourAt C (L.hom.app _ M))
      (y := colourAt C N) _ _ H' _).trans ?_
    exact (R.functor.map_comp _ _).symm.trans (congrArg R.functor.map hθ')

/-- Left projection maps exist at all pairs of objects. -/
theorem exists_isLeftProjectionMap (M : (underlyingQCat D).obj _⦋0⦌)
    (N : (underlyingQCat C).obj _⦋0⦌) :
    ∃ (P : (underlyingQCat D).obj _⦋0⦌) (Q : (underlyingQCat C).obj _⦋0⦌)
      (d : Edge (L.hom.app _ P) Q), IsLeftProjectionMap hf adj M N d := by
  let hP' := isOperatorCategory_homotopyIndex D
  let R := ofSymMon hf
  let fN := (underlyingFunctor hf).hom.app _ N
  let fLM := (underlyingFunctor hf).hom.app _ (L.hom.app _ M)
  obtain ⟨y, P, s₀, s₁, t', hs⟩ := exists_isTensorTriple (C := D) M fN
  obtain ⟨x, Q, r₀, r₁, t, hr⟩ := exists_isTensorTriple (C := C) (L.hom.app _ M) N
  obtain ⟨hy, -⟩ := isOperatorTuple_of_isTensorTriple hs
  obtain ⟨hx, -⟩ := isOperatorTuple_of_isTensorTriple hr
  have hfx : (homotopyIndex D.proj).obj (Truncated.HomotopyCategory.mk (f.app _ x)) =
      FinPtd.of 2 := (R.obj_eq (Truncated.HomotopyCategory.mk x)).trans hx
  have hmap : ∀ {z : C.total _⦋0⦌} (r : Edge x z) (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1),
      C.proj.app _ r.edge = ComposableArrows.mk₁ φ →
        (homotopyIndex D.proj).IsHomLift φ (edgeClass D (r.map f)) := fun r φ h =>
    isHomLift_homMk (projNerve D) (r.map f) φ ((congrArg (fun ψ => ψ.app _ r.edge) hf.1).trans h)
  have h₀ := hmap r₀ (FinPtd.rho.{u} 2 0) hr.1.1
  have h₁ := hmap r₁ (FinPtd.rho.{u} 2 1) hr.2.1.1
  have hσ : IsOperatorTuple (homotopyIndex D.proj)
      (Fin.cons (α := fun i : Fin 2 => Truncated.HomotopyCategory.mk (f.app _ x) ⟶
          (![colourAt D fLM, colourAt D fN] i).1) (edgeClass D (r₀.map f))
        (Fin.cons (edgeClass D (r₁.map f)) fun i => i.elim0)) :=
    Fin.forall_fin_two.2
      ⟨(isUniversalArrow_edgeClass D (e := r₀.map f) (hf.2 _ hr.1.2)).isStronglyCocartesian h₀,
        (isUniversalArrow_edgeClass D (e := r₁.map f) (hf.2 _ hr.2.1.2)).isStronglyCocartesian h₁⟩
  let η := fun X => TwoCells.componentEdge (f := 𝟙 _) (g := L ≫ underlyingFunctor hf) adj.unit
    adj.ι₀_unit adj.ι₁_unit X
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := D.total)
    (edgeClass D s₀ ≫ edgeClass D ((η M).map (underlying D.proj).ι))
  have hs₀ : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 0) (edgeClass D s₀) :=
    isHomLift_homMk (projNerve D) s₀ _ hs.1.1
  have hs₁ : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 1) (edgeClass D s₁) :=
    isHomLift_homMk (projNerve D) s₁ _ hs.2.1.1
  have hc' : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 0) (edgeClass D c) := by
    have := (colourUnit hf adj M).2
    rw [show edgeClass D c = edgeClass D s₀ ≫ (colourUnit hf adj M).1 from
      hc.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)]
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (homotopyIndex D.proj) _ _ _ _ _ _ _ hs₀ _ this
  obtain ⟨v₀, ⟨hv₀, hv⟩, -⟩ := hP'.existsUnique_components _ hfx hσ
    (Truncated.HomotopyCategory.mk y) (eqToHom hy)
    (Fin.cons (α := fun i : Fin 2 => Truncated.HomotopyCategory.mk y ⟶
      (![colourAt D fLM, colourAt D fN] i).1) (edgeClass D c)
      (Fin.cons (edgeClass D s₁) fun i => i.elim0))
    (Fin.forall_fin_two.2 ⟨(IsHomLift.lift_eqToHom_comp_iff _ _ _ hy).2 hc',
      (IsHomLift.lift_eqToHom_comp_iff _ _ _ hy).2 hs₁⟩)
  obtain ⟨v, hv'⟩ := TwoCells.exists_homMk_eq (E := D.total) v₀
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (E := D.total)
    (edgeClass D v ≫ edgeClass D (t.map f))
  have hv₂ : (homotopyIndex D.proj).IsHomLift (𝟙 (FinPtd.of.{u} 2)) (edgeClass D v) := by
    refine (IsHomLift.lift_eqToHom_comp_iff _ _ _ hy).1 ?_
    rw [Category.comp_id]
    rw [show edgeClass D v = v₀ from hv']
    exact hv₀
  have ht := hmap t (FinPtd.fold.{u} 2) hr.2.2.1
  have ht' : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{u} 2) (edgeClass D t') :=
    isHomLift_homMk (projNerve D) t' _ hs.2.2.1
  let ē : colourAt D P ⟶ (colourMap hf).obj (colourAt C Q) :=
    desc (x := colourAt D P) (f := opClass D t') (isUniversalArrow_edgeClass D hs.2.2.2)
      (edgeClass D v ≫ edgeClass D (t.map f)) (by
        have : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{u} 2)
            (edgeClass D v ≫ edgeClass D (t.map f)) := inferInstance
        refine (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (homotopyIndex D.proj)
          (FinPtd.fold.{u} 2) (edgeClass D t'))).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (homotopyIndex D.proj)
          (FinPtd.fold.{u} 2) (edgeClass D v ≫ edgeClass D (t.map f)))).symm
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_
          (Category.assoc _ _ _).symm))
        exact congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))
  obtain ⟨d', hd'⟩ := (isUniversalArrowTo_colourUnit hf adj P _).2 ē
  obtain ⟨d₀, rfl⟩ := (underlyingToColours C).map_surjective d'
  obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq d₀
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := D.total) ē.1
  refine ⟨P, Q, d, y, s₀, s₁, t', x, r₀, r₁, t, v, c, e, m, hs, hr,
    (app_edge_eq_of_isHomLift v (𝟙 (FinPtd.of.{u} 2))).trans (mk₁_id_eq (NFin.pt.{u} 2)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (· ≫ _) hv').trans (hv 0))
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (· ≫ _) hv').trans (hv 1))
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ he.symm)
    exact (congrArg (· ≫ _) (Category.comp_id _).symm).trans (congrArg Subtype.val hd')
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hm.symm)
    exact (congrArg (_ ≫ ·) he).trans (fac_desc (f := opClass D t'))
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hm.symm

/-- **The left projection formula from universality in homotopy categories.** -/
theorem satisfiesLeftProjectionFormula_of_isUniversalArrowTo
    (h : ∀ (A : Colours (isOperatorCategory_homotopyIndex D))
      (R B : Colours (isOperatorCategory_homotopyIndex C)) (v : A ⟶ (colourMap hf).obj R),
      (colourMap hf).IsUniversalArrowTo v →
        (colourMap hf).IsUniversalArrowTo (v ▷ (colourMap hf).obj B ≫ μ (colourMap hf) R B)) :
    SatisfiesLeftProjectionFormula hf adj := by
  refine fun M N => ⟨exists_isLeftProjectionMap hf adj M N, fun P Q d hd => ?_⟩
  obtain ⟨θ, θ', hθ⟩ := exists_class_of_isLeftProjectionMap hf adj hd
  rw [isInvertibleEdge_iff_isIso_class d,
    ← isIso_iff_of_reflects_iso (Truncated.HomotopyCategory.homMk d.toTruncated)
      (underlyingToColours C)]
  have hu : (colourMap hf).IsUniversalArrowTo (θ.hom ≫ colourUnit hf adj P) :=
    (Functor.IsUniversalArrowTo.precomp_iff θ.hom _).2 (isUniversalArrowTo_colourUnit hf adj P)
  have hR := h _ _ (colourAt C N) _ (isUniversalArrowTo_colourUnit hf adj M)
  have hw := (Functor.IsUniversalArrowTo.postcomp_iff θ'.hom _).2 hR
  obtain ⟨x, hx⟩ := (hu (colourAt C Q)).2
    ((colourUnit hf adj M ▷ (colourMap hf).obj (colourAt C N) ≫
      μ (colourMap hf) (colourAt C (L.hom.app _ M)) (colourAt C N)) ≫ (colourMap hf).map θ'.hom)
  have hd' : (underlyingToColours C).map (Truncated.HomotopyCategory.homMk d.toTruncated) = x :=
    (hu (colourAt C Q)).1 (((Category.assoc _ _ _).trans hθ).trans hx.symm)
  rw [hd']
  refine isIso_of_coyoneda_map_bijective _ fun W => ?_
  refine (Function.Bijective.of_comp_iff' (hu W) _).1 ?_
  convert hw W using 1
  exact funext fun φ => by
    simp only [Function.comp_apply, Functor.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (colourMap hf).map φ) hx)

end Operators

end InfinityCat
