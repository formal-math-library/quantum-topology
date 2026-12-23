import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Cocomplete
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.UniversalSquares
import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialObject
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.NerveSquare

/-!
# The derived infinity-category is stable

The comparison of a square with the universal data on its span is a homotopy equivalence exactly
when that with the universal data on its cospan is, and then the square is a pushout square and a
pullback square.  The universal data with a zero corner are fibres and cofibres, and the cofibre of
a chain map has the homology of its mapping cone.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_comparisons`: the two comparisons.
* `FurtherTheory.DerivedInfinityCategory.isStableCategory_derivedInfinityCategory`.
* `FurtherTheory.DerivedInfinityCategory.hasConeCofibres_derived`: cofibres are mapping cones.
-/

universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory CochainComplex.HomComplex InfinityCat InfinityCat.DGNerve
  InfinityCat.DerivedHo

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory DGNerve DGNerve.Simplex

variable {A : Type u} [Category.{v} A] [Abelian A]

variable {a b c d : ChainComplex A ℤ}

/-- Cycles of degree `0` are chain maps. -/
theorem exists_eq_ofHom (x : (hom (k := ℤ) a b).X 0)
    (hx : ((hom (k := ℤ) a b).d 0 (-1)).hom x = 0) :
    ∃ φ : reindexUp A a ⟶ reindexUp A b, x = (Cochain.ofHom φ : Cochain _ _ 0) :=
  ⟨Cocycle.homOf (Cocycle.mk x 1 (by omega) hx),
    (Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk x 1 (by omega) hx)).symm⟩

/-- An edge is invertible exactly when its chain map is a homotopy equivalence. -/
theorem exists_edgeMap (e : (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) _⦋1⦌)
    {T V : ChainComplex A ℤ} (h₀ : Simplex.obj e.1 0 = T) (h₁ : Simplex.obj e.1 1 = V) :
    ∃ q : reindexUp A T ⟶ reindexUp A V,
      e.1.valueAt 0 h₀ h₁ Fin.elim0 = (Cochain.ofHom q : Cochain _ _ 0) ∧
      (SSet.IsInvertibleEdge (X := (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v})) e ↔
        IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q)) := by
  subst h₀ h₁
  let E := Edge.mk' (X := derivedInfinityCategory A) e
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge E
  refine ⟨φ, ?_, ?_⟩
  · refine eq_of_heq ((valueAt_heq _ _ _ _).trans ?_)
    exact (rawValue_heq hφ rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq (rawValue_eq _ DerivedRectification.isChain_zero_one))
  · rw [show SSet.IsInvertibleEdge
        (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}) e ↔
      IsIso (Truncated.HomotopyCategory.homMk E.toTruncated) from
        SSet.isInvertibleEdge_iff_isIso_homMk E]
    rw [← isIso_iff_of_reflects_iso _ (toHomotopy A), toHomotopy_map E hφ]
    exact Iff.rfl

/-- A chain map followed or preceded by an isomorphism. -/
theorem isIso_quotient_comp_iff {K L M N : CochainComplex A ℤ} (i : K ≅ L) (q : L ⟶ M)
    (j : M ≅ N) :
    IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (i.hom ≫ q ≫ j.hom)) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) := by
  rw [Functor.map_comp, Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The corners of a square are fibrant. -/
theorem obj_mem (z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶
    (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v})) (i j : Fin 2) :
    IsFibrantComplex A (Simplex.obj (z.app _ (unitSquareVertex i j)).1 0) :=
  (mem_objectsIn_iff _).1 (z.app _ (unitSquareVertex i j)).2 0

/-- **The two comparisons of a square.**  A square has a chain map from the universal corner of its
span and one to the universal corner of its cospan.  One is a homotopy equivalence exactly when the
other is, and then the square is a pushout square and a pullback square. -/
theorem exists_comparisons {D : SquareData ℤ a b c d}
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶
      (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v})} (hD : D.IsValuesOf z)
    (φ : reindexUp A a ⟶ reindexUp A b) (γ : reindexUp A a ⟶ reindexUp A c)
    (g : reindexUp A b ⟶ reindexUp A d) (f : reindexUp A c ⟶ reindexUp A d)
    (hφ : D.top = (Cochain.ofHom φ : Cochain _ _ 0)) (hγ : D.left = (Cochain.ofHom γ : Cochain _ _ 0))
    (hg : D.right = (Cochain.ofHom g : Cochain _ _ 0))
    (hf : D.bottom = (Cochain.ofHom f : Cochain _ _ 0)) :
    ∃ (q : reindexUp A (spanCorner φ γ) ⟶ reindexUp A d)
      (q' : reindexUp A a ⟶ reindexUp A (cospanCorner g f)),
      ((comp (k := ℤ) 0 0 0 (add_zero _) (Cochain.ofHom q : Cochain _ _ 0) (spanData φ γ).diag =
          D.diag ∧
        comp (k := ℤ) 0 0 0 (add_zero _) (Cochain.ofHom q : Cochain _ _ 0) (spanData φ γ).right =
          D.right ∧
        comp (k := ℤ) 0 0 0 (add_zero _) (Cochain.ofHom q : Cochain _ _ 0) (spanData φ γ).bottom =
          D.bottom ∧
        comp (k := ℤ) 0 1 1 (zero_add _) (Cochain.ofHom q : Cochain _ _ 0)
          (spanData φ γ).upperCell = D.upperCell ∧
        comp (k := ℤ) 0 1 1 (zero_add _) (Cochain.ofHom q : Cochain _ _ 0)
          (spanData φ γ).lowerCell = D.lowerCell) ∧
        (comp (k := ℤ) 0 0 0 (add_zero _) (cospanData g f).diag (Cochain.ofHom q' : Cochain _ _ 0) =
          D.diag ∧
        comp (k := ℤ) 0 0 0 (add_zero _) (cospanData g f).top (Cochain.ofHom q' : Cochain _ _ 0) =
          D.top ∧
        comp (k := ℤ) 0 0 0 (add_zero _) (cospanData g f).left (Cochain.ofHom q' : Cochain _ _ 0) =
          D.left ∧
        comp (k := ℤ) 1 0 1 (add_zero _) (cospanData g f).upperCell
          (Cochain.ofHom q' : Cochain _ _ 0) = D.upperCell ∧
        comp (k := ℤ) 1 0 1 (add_zero _) (cospanData g f).lowerCell
          (Cochain.ofHom q' : Cochain _ _ 0) = D.lowerCell)) ∧
      (IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) ↔
        IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q')) ∧
      (IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) := by
  obtain ⟨h, hh⟩ := exists_eq_ofHom D.diag D.d_diag
  have ha : IsFibrantComplex A a := hD.obj₀₀ ▸ obj_mem z 0 0
  have hb : IsFibrantComplex A b := hD.obj₁₀ ▸ obj_mem z 1 0
  have hc : IsFibrantComplex A c := hD.obj₀₁ ▸ obj_mem z 0 1
  have hd : IsFibrantComplex A d := hD.obj₁₁ ▸ obj_mem z 1 1
  obtain ⟨ψ, e, h₀, h₁, hψ, p₀, p₁, p₂, p₃, p₄, hpo⟩ := SquareData.exists_tail
    (P := {M | IsFibrantComplex A M}) ha hb hc
    (isFibrantComplex_spanCorner φ γ ha hb hc)
    (isUniversal_spanData φ γ) hD hφ.symm hγ.symm
  obtain ⟨θ, e', h₀', h₁', hθ, r₀, r₁, r₂, r₃, r₄, hpb⟩ := SquareData.exists_cotail
    (P := {M | IsFibrantComplex A M}) hb hc hd
    (isFibrantComplex_cospanCorner g f hb hc hd)
    (isUniversal_cospanData g f) hD hg.symm hf.symm
  obtain ⟨q, hq, hqiso⟩ := exists_edgeMap e h₀ h₁
  obtain ⟨q', hq', hqiso'⟩ := exists_edgeMap e' h₀' h₁'
  obtain rfl := hψ.symm.trans hq
  obtain rfl := hθ.symm.trans hq'
  have key : IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q') := by
    rw [← isIso_quotient_comp_iff (upIso _).symm q (Iso.refl _),
      ← isIso_quotient_comp_iff (Iso.refl _) q' (upIso _)]
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    refine CochainComplex.isIso_quotient_comparison_iff (h := h) (H := D.upperCell)
      (K := D.lowerCell) (φ := φ) (γ := γ) (g := g) (f := f) ?_ ?_ _ ?_ ?_ ?_ ?_ _ ?_ ?_ ?_ ?_
    · refine D.d_upperCell.trans ?_
      rw [hφ, hg, hh, Cochain.ofHom_comp]
      rfl
    · refine D.d_lowerCell.trans ?_
      rw [hγ, hf, hh, Cochain.ofHom_comp]
      rfl
    · refine Cochain.ofHom_injective ?_
      rw [← hg, ← p₁, ← Category.assoc, Cochain.ofHom_comp]
      rfl
    · refine Cochain.ofHom_injective ?_
      rw [← hf, ← p₂, ← Category.assoc, Cochain.ofHom_comp]
      rfl
    · rw [← p₃, Cochain.ofHom_comp]
      exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
    · rw [← p₄, Cochain.ofHom_comp]
      exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
    · refine Cochain.ofHom_injective ?_
      rw [← hφ, ← r₁, Category.assoc, Cochain.ofHom_comp]
      rfl
    · refine Cochain.ofHom_injective ?_
      rw [← hγ, ← r₂, Category.assoc, Cochain.ofHom_comp]
      rfl
    · rw [← r₃, Cochain.ofHom_comp]
      exact Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _
    · rw [← r₄, Cochain.ofHom_comp]
      exact Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _
  exact ⟨q, q', ⟨⟨p₀, p₁, p₂, p₃, p₄⟩, r₀, r₁, r₂, r₃, r₄⟩, key, fun hi =>
    ⟨hpo (hqiso.2 hi), hpb (hqiso'.2 (key.1 hi))⟩⟩

/-- The zero complex is fibrant. -/
theorem isFibrantComplex_ofUp_zero : IsFibrantComplex A (ofUp (0 : CochainComplex A ℤ)) :=
  have h := (CochainComplex.rlp_zero_iff_isKInjective (0 : CochainComplex A ℤ)).1
    fun _ _ _ _ => ⟨fun {_ _} _ =>
      ⟨⟨⟨0, (isZero_zero _).eq_of_tgt _ _, (isZero_zero _).eq_of_tgt _ _⟩⟩⟩⟩
  isFibrantComplex_ofUp _ h.1 h.2

/-- The terms of a zero complex. -/
theorem isZero_X {K : CochainComplex A ℤ} (hK : IsZero K) (n : ℤ) : IsZero (K.X n) :=
  (HomologicalComplex.eval A (ComplexShape.up ℤ) n).map_isZero hK

/-- **An object with zero complex is a zero object.** -/
theorem isZeroVertex_of_isZero {x : (derivedInfinityCategory A) _⦋0⦌}
    (hx : IsZero (complexOf x)) : IsZeroVertex (derivedInfinityCategory A) x := by
  refine ⟨IsStronglyInitial.isHomInitial (isStronglyInitial_of_subsingleton_hom
    (P := {M | IsFibrantComplex A M}) (fun V p => ⟨fun s s' => ?_⟩) rfl), ?_⟩
  · exact Cochain.ext _ _ fun i j _ => (isZero_X hx i).eq_of_src _ _
  · let X : SSet.{max u v} := objectsIn ℤ {M | IsFibrantComplex A M}
    have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
    have : Quasicategory
        (objectsIn ℤ (unop ⁻¹' {M | IsFibrantComplex A M}) : SSet.{max u v}) :=
      quasicategory_of_iso (objectsInOpIso ℤ _)
    refine (isHomTerminal_iff_isHomInitial_op X x).2
      ((isHomInitial_iff_of_iso (objectsInOpIso ℤ {M | IsFibrantComplex A M}) _).1 ?_)
    refine IsStronglyInitial.isHomInitial (isStronglyInitial_of_subsingleton_hom
      (T := Opposite.op (derivedUnderlying A x)) (fun V p => ⟨fun s s' => ?_⟩) rfl)
    exact Cochain.ext _ _ fun i j _ => (isZero_X hx j).eq_of_tgt _ _

/-- Corners carrying a zero complex are zero objects. -/
theorem isZeroVertex_of_obj_eq {x : (derivedInfinityCategory A) _⦋0⦌}
    (h : derivedUnderlying A x = ofUp (0 : CochainComplex A ℤ)) :
    IsZeroVertex (derivedInfinityCategory A) x := by
  refine isZeroVertex_of_isZero ((isZero_zero (CochainComplex A ℤ)).of_iso ?_)
  exact eqToIso (congrArg (reindexUp A) h) ≪≫ upIso 0

/-- The side of a square with given data. -/
theorem topSide_eq {P : Set (ChainComplex A ℤ)} {D : SquareData ℤ a b c d}
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn ℤ P : SSet.{max u v})}
    (h : D.IsValuesOf z) {s : Simplex ℤ (ChainComplex A ℤ) 1} (h₀ : s.obj 0 = a) (h₁ : s.obj 1 = b)
    (hs : HEq (s.rawValue 0 0 1 Fin.elim0) D.top) :
    (z.app _ (unitSquareEdge 0 0 1 0).edge).1 = s := by
  have e : ((unitSquareTriangle 1 0).map z).simplex.1.map (SimplexCategory.δ 2).toOrderHom =
      (z.app _ (unitSquareEdge 0 0 1 0).edge).1 :=
    congrArg Subtype.val ((unitSquareTriangle 1 0).map z).d₂
  rw [← e]
  refine edge_ext (funext fun w => ?_) ?_
  · show Simplex.obj (z.app _ (unitSquareTriangle 1 0).simplex).1 _ = _
    rw [h.upper_eq]
    fin_cases w
    · exact h₀.symm
    · exact h₁.symm
  · refine HEq.trans ?_ hs.symm
    refine (rawValue_heq (c' := Fin.elim0) (congrArg (fun t => Simplex.map t
      (SimplexCategory.δ 2).toOrderHom) h.upper_eq) rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq (rawValue_eq _ ?_))
    exact ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩

/-- The right side of a square with given data. -/
theorem rightSide_eq {P : Set (ChainComplex A ℤ)} {D : SquareData ℤ a b c d}
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn ℤ P : SSet.{max u v})}
    (h : D.IsValuesOf z) {s : Simplex ℤ (ChainComplex A ℤ) 1} (h₀ : s.obj 0 = b) (h₁ : s.obj 1 = d)
    (hs : HEq (s.rawValue 0 0 1 Fin.elim0) D.right) :
    (z.app _ (unitSquareEdge 1 0 1 1).edge).1 = s := by
  have e : ((unitSquareTriangle 1 0).map z).simplex.1.map (SimplexCategory.δ 0).toOrderHom =
      (z.app _ (unitSquareEdge 1 0 1 1).edge).1 :=
    congrArg Subtype.val ((unitSquareTriangle 1 0).map z).d₀
  rw [← e]
  refine edge_ext (funext fun w => ?_) ?_
  · show Simplex.obj (z.app _ (unitSquareTriangle 1 0).simplex).1 _ = _
    rw [h.upper_eq]
    fin_cases w
    · exact h₀.symm
    · exact h₁.symm
  · refine HEq.trans ?_ hs.symm
    refine (rawValue_heq (c' := Fin.elim0) (congrArg (fun t => Simplex.map t
      (SimplexCategory.δ 0).toOrderHom) h.upper_eq) rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq (rawValue_eq _ ?_))
    exact ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩

/-- **Cofibre squares.**  The square of the span data with zero lower left corner is a pushout
square and a pullback square. -/
theorem exists_cofibreSquare {x y : (derivedInfinityCategory A) _⦋0⦌} (g : Edge x y)
    (φ : complexOf x ⟶ complexOf y) (hφ : g.edge.1 = chainEdge φ) :
    ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A,
      z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
      IsZeroVertex (derivedInfinityCategory A) (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      derivedUnderlying A (z.app _ (unitSquareVertex 1 1)) =
        spanCorner φ (0 : complexOf x ⟶ reindexUp A (ofUp 0)) := by
  let γ : complexOf x ⟶ reindexUp A (ofUp (0 : CochainComplex A ℤ)) := 0
  have ha := isFibrantComplex_derivedUnderlying x
  have hb := isFibrantComplex_derivedUnderlying y
  have hc : IsFibrantComplex A (ofUp (0 : CochainComplex A ℤ)) := isFibrantComplex_ofUp_zero
  have hd := isFibrantComplex_spanCorner φ γ ha hb hc
  obtain ⟨z, hz⟩ := (spanData φ γ).exists_square (P := {M | IsFibrantComplex A M}) ha hb hc hd
  obtain ⟨q, q', ⟨⟨p₀, p₁, p₂, p₃, p₄⟩, -⟩, -, hq⟩ := exists_comparisons hz φ γ _ _ rfl rfl rfl rfl
  have key : (upIso _).inv ≫ q = (upIso _).inv := by
    refine Cochain.ofHom_injective
      (CochainComplex.spanApex.ext (φ := φ) (γ := γ) (show (-1 : ℤ) + 1 = 0 by lia) ?_ ?_ ?_ ?_ ?_)
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Category.assoc, Cochain.ofHom_comp]
      exact p₀
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Category.assoc, Cochain.ofHom_comp]
      exact p₁
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, ← Category.assoc, Cochain.ofHom_comp]
      exact p₂
    · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain]
      exact p₃
    · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain]
      exact p₄
  have hiso : IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) := by
    rw [← isIso_quotient_comp_iff (upIso _).symm q (Iso.refl _)]
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, key]
    infer_instance
  exact ⟨z, Subtype.ext (topSide_eq hz (s := g.edge.1) (by rw [hφ]; rfl) (by rw [hφ]; rfl)
    ((rawValue_heq hφ rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq (rawValue_eq _ DerivedRectification.isChain_zero_one)))),
    isZeroVertex_of_obj_eq hz.obj₀₁, (hq hiso).1, (hq hiso).2, hz.obj₁₁⟩

/-- **Fibre squares.**  The square of the cospan data with zero lower left corner is a pushout
square and a pullback square. -/
theorem exists_fibreSquare {x y : (derivedInfinityCategory A) _⦋0⦌} (f : Edge x y)
    (g : complexOf x ⟶ complexOf y) (hg : f.edge.1 = chainEdge g) :
    ∃ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ derivedInfinityCategory A,
      z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      IsZeroVertex (derivedInfinityCategory A) (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  let k : reindexUp A (ofUp (0 : CochainComplex A ℤ)) ⟶ complexOf y := 0
  have hb := isFibrantComplex_derivedUnderlying x
  have hd := isFibrantComplex_derivedUnderlying y
  have hc : IsFibrantComplex A (ofUp (0 : CochainComplex A ℤ)) := isFibrantComplex_ofUp_zero
  have ha := isFibrantComplex_cospanCorner g k hb hc hd
  obtain ⟨z, hz⟩ := (cospanData g k).exists_square (P := {M | IsFibrantComplex A M}) ha hb hc hd
  obtain ⟨q', q, ⟨-, p₀, p₁, p₂, p₃, p₄⟩, hqq, hq⟩ := exists_comparisons hz _ _ g k rfl rfl rfl rfl
  have key : q ≫ (upIso _).hom = (upIso _).hom := by
    refine Cochain.ofHom_injective
      (CochainComplex.cospanApex.ext (g := g) (f := k) (show (-1 : ℤ) + 1 = 0 by lia) ?_ ?_ ?_ ?_ ?_)
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, Category.assoc, Cochain.ofHom_comp]
      exact p₀
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, Category.assoc, Cochain.ofHom_comp]
      exact p₁
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, Category.assoc, Cochain.ofHom_comp]
      exact p₂
    · rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]
      exact p₃
    · rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]
      exact p₄
  have hiso : IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map q) := by
    rw [← isIso_quotient_comp_iff (Iso.refl _) q (upIso _)]
    simp only [Iso.refl_hom, Category.id_comp, key]
    infer_instance
  exact ⟨z, Subtype.ext (rightSide_eq hz (s := f.edge.1) (by rw [hg]; rfl) (by rw [hg]; rfl)
    ((rawValue_heq hg rfl rfl rfl fun t => t.elim0).trans
      (heq_of_eq (rawValue_eq _ DerivedRectification.isChain_zero_one)))),
    isZeroVertex_of_obj_eq hz.obj₀₁, hq (hqq.2 hiso)⟩

/-- The cone of a map into a sum with a zero complex is the cone of the map. -/
def mappingConeLiftIso {K L M : CochainComplex A ℤ} (φ : K ⟶ L) (γ : K ⟶ M) (hM : IsZero M) :
    CochainComplex.mappingCone (biprod.lift φ γ) ≅ CochainComplex.mappingCone φ where
  hom := CochainComplex.mappingCone.map _ _ (𝟙 K) biprod.fst (by simp)
  inv := CochainComplex.mappingCone.map _ _ (𝟙 K) biprod.inl
    (biprod.hom_ext _ _ (by simp) (hM.eq_of_tgt _ _))
  hom_inv_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    convert CochainComplex.mappingCone.map_id (biprod.lift φ γ) using 2
    · exact Category.comp_id _
    · exact biprod.hom_ext _ _ (by simp) (hM.eq_of_tgt _ _)
  inv_hom_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    convert CochainComplex.mappingCone.map_id φ using 2
    · exact Category.comp_id _
    · exact biprod.inl_fst

variable (A) in
/-- **Cofibres are mapping cones.** -/
theorem hasConeCofibres_derived : HasConeCofibres A := by
  intro x y g φ hφ
  obtain ⟨z, htop, hz, hpo, -, hcorner⟩ := exists_cofibreSquare g φ hφ
  refine ⟨z, htop, hz, hpo, fun i => ⟨?_⟩⟩
  let K : CochainComplex A ℤ := reindexUp A (ofUp 0)
  let u : complexOf x ⟶ complexOf y ⊞ K := biprod.lift φ (-0)
  exact (HomologicalComplex.homologyFunctor A _ i).mapIso
      (eqToIso (congrArg (reindexUp A) hcorner) ≪≫ upIso _) ≪≫
    ((CochainComplex.spanApex.homotopyEquivCone φ (0 : complexOf x ⟶ K)).toHomologyIso i).symm ≪≫
    (HomologicalComplex.homologyFunctor A _ i).mapIso (mappingConeLiftIso φ (-0)
      ((isZero_zero (CochainComplex A ℤ)).of_iso (upIso 0)))

variable (A) in
/-- **The derived infinity-category is stable.** -/
theorem isStableCategory_derivedInfinityCategory :
    IsStableCategory (derivedInfinityCategory A) := by
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  refine isStableCategory_of_biCartesian ?_ (fun {x y} g => ?_) fun {x y} f => ?_
  · exact ⟨⟨(nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ZeroCycles.mk (ofUp 0))), fun _ => isFibrantComplex_ofUp_zero⟩,
      isZeroVertex_of_obj_eq rfl⟩
  · obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
    obtain ⟨z, hg, hz, hpo, hpb, -⟩ := exists_cofibreSquare g φ hφ
    exact ⟨z, hz, hpo, hpb, (Edge.id _).ofEq rfl (by rw [hg]),
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
  · obtain ⟨φ, hφ⟩ := exists_eq_chainEdge f
    obtain ⟨z, hf, hz, hpo, hpb⟩ := exists_fibreSquare f φ hφ
    exact ⟨z, hz, hpo, hpb, (Edge.id _).ofEq rfl (by rw [hf]),
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩

end FurtherTheory.DerivedInfinityCategory
