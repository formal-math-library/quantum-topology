import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# Tensor triples and projection maps exist

An edge whose class is a universal arrow is coCartesian: it is a coCartesian lift followed by an
equivalence.  So the tuples and tensor products of the homotopy category are tensor triples of
edges, and projection maps exist at all pairs of objects.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.7 and Proposition 2.4.1.5.

## Main results

* `InfinityCat.Operators.exists_isTensorTriple`: tensor triples exist.
* `InfinityCat.Operators.exists_isProjectionMap`: projection maps exist.
* `InfinityCat.Operators.exists_isProjectionMap_isInvertibleEdge`: some is an equivalence at a
  dualisable object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- An edge whose class lifts a pointed map lies over the edge of that map. -/
theorem app_edge_eq_of_isHomLift {a b : C.total _⦋0⦌} (e : Edge a b) {R S : FinPtd.{u}}
    (φ : R ⟶ S) [(homotopyIndex C.proj).IsHomLift φ (edgeClass C e)] :
    C.proj.app _ e.edge = ComposableArrows.mk₁ φ :=
  (mk₁_arrowBelow (projNerve C) e).symm.trans (congrArg ComposableArrows.arrowEquiv.symm
    ((congrArg Arrow.mk (homotopyIndex_map_edgeClass C e)).symm.trans
      (arrowMk_eq_of_isHomLift (homotopyIndex C.proj) φ (edgeClass C e))))

/-- An edge with universal class is coCartesian. -/
theorem isCoCartesianEdge_of_isUniversalArrow {a b : C.total _⦋0⦌} (e : Edge a b)
    (h : IsUniversalArrow (homotopyIndex C.proj) (edgeClass C e)) :
    IsCoCartesianEdge C.proj e.edge := by
  have hq : InnerFibration (projNerve C) := C.isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨e₁, hsrc, hpe, he₁⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 a
    (C.proj.app _ e.edge) ((e.map (projNerve C)).src_eq)
  let e' : Edge a (C.total.δ 0 e₁) := Edge.mk e₁ hsrc rfl
  have he' : IsCoCartesianEdge (projNerve C) e'.edge := he₁
  obtain ⟨hb, hφ⟩ := homEquiv_comp_eqToHom (e'.map (projNerve C)) (e.map (projNerve C)) hpe
  obtain ⟨s, hs, ⟨t⟩⟩ := he'.exists_comp_eq e _ hφ
  have hc : edgeClass C e' ≫ edgeClass C s = edgeClass C e :=
    Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated
  have hs' := (homotopyIndex_map_edgeClass C s).trans hs
  have : IsIso ((homotopyIndex C.proj).map (edgeClass C s)) := by
    rw [hs']
    exact (eqToIso (congrArg nerveEquiv hb)).isIso_hom
  obtain ⟨χ, ⟨hχ, hχe⟩, -⟩ := h _ (edgeClass C e')
    (inv ((homotopyIndex C.proj).map (edgeClass C s))) (by
      rw [← hc, Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have : IsIso (edgeClass C s) := by
    refine ⟨χ, (isUniversalArrow_edgeClass C (e := e') he₁).hom_ext (by simp [hχ]) ?_,
      h.hom_ext (by simp [hχ]) ?_⟩
    · rw [← Category.assoc, hc, hχe, Category.comp_id]
    · rw [← Category.assoc, hχe, hc, Category.comp_id]
  have hsc : IsCoCartesianEdge (projNerve C) s.edge :=
    isCoCartesianEdge_of_isInvertibleEdge hq s ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 this)
  have := IsCoCartesianEdge.comp_triangle hq t.simplex (t.d₂.symm ▸ he') (t.d₀.symm ▸ hsc)
  rwa [t.d₁] at this

/-- The classes of the first two edges of a tensor triple exhibit a pair. -/
theorem isOperatorTuple_of_isTensorTriple {x : C.total _⦋0⦌}
    {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌} {r₀ : Edge x a.1} {r₁ : Edge x b.1}
    {t : Edge x w.1} (h : C.IsTensorTriple r₀ r₁ t) :
    (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk x) = FinPtd.of 2 ∧
      IsOperatorTuple (homotopyIndex C.proj)
        (Fin.cons (α := fun i : Fin 2 => Truncated.HomotopyCategory.mk x ⟶
          (![colourAt C a, colourAt C b] i).1) (edgeClass C r₀)
          (Fin.cons (edgeClass C r₁) fun i => i.elim0)) := by
  obtain ⟨⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, -⟩ := h
  have l₀ : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u} 2 0) (edgeClass C r₀) :=
    isHomLift_homMk (projNerve C) r₀ _ hr₀
  have l₁ : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u} 2 1) (edgeClass C r₁) :=
    isHomLift_homMk (projNerve C) r₁ _ hr₁
  refine ⟨IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.rho.{u} 2 0) (edgeClass C r₀),
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact (isUniversalArrow_edgeClass C cr₀).isStronglyCocartesian l₀
  · exact (isUniversalArrow_edgeClass C cr₁).isStronglyCocartesian l₁

/-- Tensor triples exist. -/
theorem exists_isTensorTriple (a b : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ∃ (x : C.total _⦋0⦌) (w : (underlying C.proj : SSet.{u}) _⦋0⦌) (r₀ : Edge x a.1)
      (r₁ : Edge x b.1) (t : Edge x w.1), C.IsTensorTriple r₀ r₁ t := by
  let hP := isOperatorCategory_homotopyIndex C
  obtain ⟨hx, hπ⟩ := pairObj_spec hP (colourAt C a) (colourAt C b)
  obtain ⟨x, hxv⟩ := Truncated.HomotopyCategory.mk_surjective
    (pairObj hP (colourAt C a) (colourAt C b))
  obtain ⟨w, hw⟩ := exists_fibreObj_eq C
    (tensorColour hP (colourAt C a) (colourAt C b)).1 (tensorColour hP _ _).2
  let π₀ := eqToHom hxv ≫ pairFst hP (colourAt C a) (colourAt C b)
  let π₁ := eqToHom hxv ≫ pairSnd hP (colourAt C a) (colourAt C b)
  let μ := eqToHom hxv ≫ mul hP (colourAt C a) (colourAt C b) ≫ eqToHom hw.symm
  obtain ⟨r₀, hr₀⟩ := TwoCells.exists_homMk_eq π₀
  obtain ⟨r₁, hr₁⟩ := TwoCells.exists_homMk_eq π₁
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq μ
  have key : ∀ {y : C.total _⦋0⦌} (e : Edge x y) (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1)
      (g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶
        Truncated.HomotopyCategory.mk y),
      edgeClass C e = g → (homotopyIndex C.proj).IsHomLift φ g →
      IsUniversalArrow (homotopyIndex C.proj) g →
      C.proj.app _ e.edge = ComposableArrows.mk₁ φ ∧ IsCoCartesianEdge C.proj e.edge := by
    rintro y e φ _ rfl _ hu
    exact ⟨app_edge_eq_of_isHomLift e φ, isCoCartesianEdge_of_isUniversalArrow e hu⟩
  have h₀ : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u} 2 0)
      (pairFst hP (colourAt C a) (colourAt C b)) := (hπ 0).toIsHomLift
  have h₁ : (homotopyIndex C.proj).IsHomLift (FinPtd.rho.{u} 2 1)
      (pairSnd hP (colourAt C a) (colourAt C b)) := (hπ 1).toIsHomLift
  have hm : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u} 2)
      (mul hP (colourAt C a) (colourAt C b)) := by
    refine IsHomLift.of_fac' _ _ _ hx (tensorColour hP _ _).2 ?_
    have h := selection_liftOp hP (pairObj hP (colourAt C a) (colourAt C b))
      (eqToHom hx ≫ FinPtd.fold.{u} 2)
    rw [← Category.assoc, ← cancel_mono (eqToHom (tensorColour hP (colourAt C a)
      (colourAt C b)).2), Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact h
  refine ⟨x, w, r₀, r₁, t, key r₀ _ π₀ hr₀ ((IsHomLift.comp_eqToHom_lift_iff _ _ _ hxv).2 h₀) ?_,
    key r₁ _ π₁ hr₁ ((IsHomLift.comp_eqToHom_lift_iff _ _ _ hxv).2 h₁) ?_,
    key t _ μ ht ((IsHomLift.comp_eqToHom_lift_iff _ _ _ hxv).2
      ((IsHomLift.eqToHom_comp_lift_iff _ _ _ hw.symm).2 hm)) ?_⟩
  · exact (isUniversalArrow_of_isIso _).comp (hπ.isUniversalArrow 0)
  · exact (isUniversalArrow_of_isIso _).comp (hπ.isUniversalArrow 1)
  · exact (isUniversalArrow_of_isIso _).comp
      ((isUniversalArrow_mul hP _ _).comp (isUniversalArrow_of_isIso _))

variable {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
  {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)

/-- Projection maps exist at all pairs of objects. -/
theorem exists_isProjectionMap (M : (underlyingQCat D).obj _⦋0⦌)
    (N : (underlyingQCat C).obj _⦋0⦌) :
    ∃ (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
      (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M N d := by
  let hP := isOperatorCategory_homotopyIndex C
  let hP' := isOperatorCategory_homotopyIndex D
  let R := ofSymMon hf
  let fN := (underlyingFunctor hf).hom.app _ N
  obtain ⟨x, P, r₀, r₁, t, hr⟩ := exists_isTensorTriple (C := C) (G.hom.app _ M) N
  obtain ⟨y, Q, s₀, s₁, t', hs⟩ := exists_isTensorTriple (C := D) M fN
  obtain ⟨hx, hρ⟩ := isOperatorTuple_of_isTensorTriple hr
  obtain ⟨hy, hσ⟩ := isOperatorTuple_of_isTensorTriple hs
  let εM := TwoCells.componentEdge (f := G ≫ underlyingFunctor hf) (g := 𝟙 _) adj.counit
    adj.ι₀_counit adj.ι₁_counit M
  let εQ := TwoCells.componentEdge (f := G ≫ underlyingFunctor hf) (g := 𝟙 _) adj.counit
    adj.ι₀_counit adj.ι₁_counit Q
  have hfx : (homotopyIndex D.proj).obj (Truncated.HomotopyCategory.mk (f.app _ x)) =
      FinPtd.of 2 := (R.obj_eq (Truncated.HomotopyCategory.mk x)).trans hx
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := D.total) (edgeClass D (r₀.map f) ≫
    edgeClass D (εM.map (underlying D.proj).ι))
  have h₀ : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 0)
      (edgeClass D (r₀.map f)) := isHomLift_homMk (projNerve D) (r₀.map f) _
    ((congrArg (fun φ => φ.app _ r₀.edge) hf.1).trans hr.1.1)
  have h₁ : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 1)
      (edgeClass D (r₁.map f)) := isHomLift_homMk (projNerve D) (r₁.map f) _
    ((congrArg (fun φ => φ.app _ r₁.edge) hf.1).trans hr.2.1.1)
  have hc' : (homotopyIndex D.proj).IsHomLift (FinPtd.rho.{u} 2 0) (edgeClass D c) := by
    have := (colourCounit hf adj M).2
    rw [show edgeClass D c = edgeClass D (r₀.map f) ≫ (colourCounit hf adj M).1 from
      hc.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)]
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (homotopyIndex D.proj) _ _ _ _ _ _ _ h₀ _ this
  obtain ⟨v₀, ⟨hv₀, hv⟩, -⟩ := hP'.existsUnique_components _ hy hσ
    (Truncated.HomotopyCategory.mk (f.app _ x)) (eqToHom hfx)
    (Fin.cons (α := fun i : Fin 2 => Truncated.HomotopyCategory.mk (f.app _ x) ⟶
      (![colourAt D M, colourAt D fN] i).1) (edgeClass D c)
      (Fin.cons (edgeClass D (r₁.map f)) fun i => i.elim0))
    (Fin.forall_fin_two.2 ⟨(IsHomLift.lift_eqToHom_comp_iff _ _ _ hfx).2 hc',
      (IsHomLift.lift_eqToHom_comp_iff _ _ _ hfx).2 h₁⟩)
  obtain ⟨v, hv'⟩ := TwoCells.exists_homMk_eq (E := D.total) v₀
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (E := D.total) (edgeClass D v ≫ edgeClass D t')
  have hv₂ : (homotopyIndex D.proj).IsHomLift (𝟙 (FinPtd.of.{u} 2)) (edgeClass D v) := by
    refine (IsHomLift.lift_eqToHom_comp_iff _ _ _ hfx).1 ?_
    rw [Category.comp_id]
    rw [show edgeClass D v = v₀ from hv']
    exact hv₀
  have ht : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{u} 2) (edgeClass D (t.map f)) :=
    isHomLift_homMk (projNerve D) (t.map f) _
      ((congrArg (fun φ => φ.app _ t.edge) hf.1).trans hr.2.2.1)
  have ht' : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{u} 2) (edgeClass D t') :=
    isHomLift_homMk (projNerve D) t' _ hs.2.2.1
  let ē : (colourFunctor hP hP' R).obj (colourAt C P) ⟶ colourAt D Q :=
    desc (f := R.op (x := colourAt C P) (edgeClass C t))
      (R.preservesUniversal _ (isUniversalArrow_edgeClass C hr.2.2.2))
      (edgeClass D v ≫ edgeClass D t') (by
        have : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{u} 2)
            (edgeClass D v ≫ edgeClass D t') := inferInstance
        refine (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (homotopyIndex D.proj)
          (FinPtd.fold.{u} 2) (edgeClass D (t.map f)))).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) (IsHomLift.fac' (homotopyIndex D.proj)
          (FinPtd.fold.{u} 2) (edgeClass D v ≫ edgeClass D t'))).symm
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_
          (Category.assoc _ _ _).symm))
        exact congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))
  obtain ⟨d', hd'⟩ := (bijective_colourCounit hf adj Q (colourAt C P)).2 ē
  obtain ⟨d₀, hd₀⟩ := (underlyingToColours C).map_surjective d'
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq d₀
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := D.total) ē.1
  refine ⟨P, Q, d, x, r₀, r₁, t, y, s₀, s₁, t', v, c, e, m, hr, hs,
    (app_edge_eq_of_isHomLift v (𝟙 (FinPtd.of.{u} 2))).trans (mk₁_id_eq (NFin.pt.{u} 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hc.symm
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (· ≫ _) hv').trans (hv 0))
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (· ≫ _) hv').trans (hv 1))
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ he.symm)
    subst hd hd₀
    exact (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (congrArg Subtype.val hd')
  · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ hm.symm)
    refine (congrArg (_ ≫ ·) he).trans ?_
    exact fac_desc (f := R.op (x := colourAt C P) (edgeClass C t))
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 hm.symm

/-- At a dualisable object some projection map is an equivalence. -/
theorem exists_isProjectionMap_isInvertibleEdge (M : (underlyingQCat D).obj _⦋0⦌)
    {N : (underlyingQCat C).obj _⦋0⦌} (hN : IsDualisable C.proj N) :
    ∃ (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
      (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M N d ∧ IsInvertibleEdge d :=
  let ⟨P, Q, d, hd⟩ := exists_isProjectionMap hf adj M N
  ⟨P, Q, d, hd, isInvertibleEdge_projectionMap hf adj hd hN⟩

end Operators

end InfinityCat
