/-
The associator of stacking consists of isotopies.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackAssociator

/-!
# The associator of stacking consists of isotopies

An isotopy between two shifted smoothings is a morphism which is the class of a cobordism without
dots that has a two-sided inverse cobordism.  Product cobordisms of renamings of loops are
isotopies, and isotopies are closed under composition and under the operations of planar arc
diagrams.  So the associativity of stacking of smoothings is an isotopy, and every entry of the
associator of stacked complexes is zero or an isotopy.

## Main results

* `FoamCat.isIsotopy_stackAssoc`: the associativity of stacking of smoothings is an isotopy.
* `FoamCat.stackComplexAssocIso_inv_isotopic`: so is every nonzero entry of the associator.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R]

/-- A morphism of shifted smoothings which is the class of a cobordism without dots with a
two-sided inverse. -/
def IsIsotopy {n : ℕ} {X Y : ShiftedDotted R n} (f : X ⟶ Y) : Prop :=
  ∃ (C : Cobordism (Cob3Dotl.smoothing R X.obj.obj) (Cob3Dotl.smoothing R Y.obj.obj))
    (C' : Cobordism (Cob3Dotl.smoothing R Y.obj.obj) (Cob3Dotl.smoothing R X.obj.obj)),
    C.comp C' = Cobordism.id _ ∧ C'.comp C = Cobordism.id _ ∧
      f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C)

variable {n : ℕ} {X Y Z : ShiftedDotted R n}

theorem isIsotopy_id (X : ShiftedDotted R n) : IsIsotopy (𝟙 X) :=
  ⟨Cobordism.id _, Cobordism.id _, Cobordism.id_comp _, Cobordism.id_comp _,
    (Cob3Dotl.homMk_id R _).symm⟩

theorem IsIsotopy.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsIsotopy f) (hg : IsIsotopy g) :
    IsIsotopy (f ≫ g) := by
  obtain ⟨C, C', h, h', e⟩ := hf
  obtain ⟨D, D', k, k', e'⟩ := hg
  refine ⟨C.comp D, D'.comp C', ?_, ?_, ?_⟩
  · rw [Cobordism.comp_assoc, ← Cobordism.comp_assoc D, k, Cobordism.id_comp, h]
  · rw [Cobordism.comp_assoc, ← Cobordism.comp_assoc C', h', Cobordism.id_comp, k']
  · rw [DottedCobordism.ofCobordism_comp]
    exact (congrArg₂ (· ≫ ·) e e').trans (Cob3Dotl.homMk_comp R _ _)

/-- The inverse of an isotopy is an isotopy. -/
theorem IsIsotopy.inv {e : X ≅ Y} (he : IsIsotopy e.hom) : IsIsotopy e.inv := by
  obtain ⟨C, C', h, h', he⟩ := he
  refine ⟨C', C, h', h, ?_⟩
  have h₁ : Cob3Dotl.homMk R (DottedCobordism.ofCobordism C') ≫ e.hom.hom = 𝟙 _ := by
    rw [he]
    refine (Cob3Dotl.homMk_comp R _ _).trans ?_
    rw [← DottedCobordism.ofCobordism_comp, h']
    exact Cob3Dotl.homMk_id R _
  have h₂ : e.hom.hom ≫ e.inv.hom = 𝟙 X.obj.obj :=
    congrArg InducedWideCategory.Hom.hom e.hom_inv_id
  exact (((Category.comp_id _).symm.trans (congrArg _ h₂.symm)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv.hom) h₁).trans
      (Category.id_comp _)))).symm

theorem isIsotopy_eqToHom (h : X = Y) : IsIsotopy (eqToHom h) := by
  subst h
  exact isIsotopy_id X

/-- The product cobordism of a renaming of loops is an isotopy. -/
theorem isIsotopy_isoOfIso {O O' : Smoothing n} (a : O.Iso O') {m m' : ℤ} (h : m = m') :
    IsIsotopy (ShiftedDotted.isoOfIso R a h).hom :=
  ⟨Cobordism.ofIso a, Cobordism.ofIso a.symm, Cobordism.ofIso_comp_ofIso_symm a,
    Cobordism.ofIso_symm_comp_ofIso a, rfl⟩

/-- The operation of a planar arc diagram takes isotopies to an isotopy. -/
theorem isIsotopy_map {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks n) (hD : D.IsDrawable) {P Q : ∀ i, ShiftedDotted R (ks i)} (f : P ⟶ Q)
    (hf : ∀ i, IsIsotopy (f i)) : IsIsotopy ((D.shiftedDotOp (R := R) hD).map f) := by
  choose C C' h h' e using hf
  obtain ⟨t, ht⟩ :=
    hD.exists_isCheckerboard fun i => (Cob3Dotl.smoothing R (P i).obj.obj).even
  refine ⟨D.map C, D.map C', ?_, ?_, ?_⟩
  · exact (D.map_comp t ht (hD.smoothing_pair _) (hD.smoothing_pair _) (hD.smoothing_pair _)
      C C').symm.trans ((congrArg D.map (funext h)).trans (D.map_id (hD.smoothing_pair _)))
  · exact (D.map_comp t ht (hD.smoothing_pair _) (hD.smoothing_pair _) (hD.smoothing_pair _)
      C' C).symm.trans ((congrArg D.map (funext h')).trans (D.map_id (hD.smoothing_pair _)))
  · exact ((congrArg (D.dotlMap R hD) (funext e)).trans (D.dotlMap_homMk R hD _)).trans
      (congrArg (Cob3Dotl.homMk R) (D.dotMap_ofCobordism C))

theorem isIsotopy_stackMap {a b c : ℕ} {X X' : ShiftedDotted R (b + c)}
    {Y Y' : ShiftedDotted R (a + b)} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsIsotopy f)
    (hg : IsIsotopy g) : IsIsotopy (stackMap f g) :=
  isIsotopy_map _ _ _ fun
    | ⟨0, _⟩ => hf
    | ⟨1, _⟩ => hg

section Compose

variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι'] {ks' : ι' → ℕ}

/-- The composite of operations is the operation of the composite diagram through isotopies. -/
theorem isIsotopy_composeIso (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (ArcDiagram.joinEnd e h x) =
      ArcDiagram.joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) (P : ∀ x : Σ i, κ i, ShiftedDotted R (ls x.1 x.2)) :
    IsIsotopy
      ((ArcDiagram.shiftedDotOpComposeIso R D hD E hE e h T hT hp hl).hom.app P) := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  obtain rfl := ArcDiagram.eq_reindex_subst_of_joinEnd D E e T hp hl
  exact ((isIsotopy_isoOfIso _ _).comp (isIsotopy_isoOfIso _ _)).comp (isIsotopy_id _)

end Compose

variable {a b c d : ℕ}

theorem isIsotopy_lowerNestOpIso (F : ∀ i, ShiftedDotted R (tripleSizes a b c d i)) :
    IsIsotopy ((lowerNestOpIso R a b c d).hom.app F) :=
  (isIsotopy_composeIso (k := a + d) _ _ _ _ _ _ _ _ _ _ _).comp
    ((isIsotopy_id _).comp ((isIsotopy_map _ _ _ fun
      | ⟨0, _⟩ => isIsotopy_id _
      | ⟨1, _⟩ => isIsotopy_id _
      | ⟨2, _⟩ => isIsotopy_id _).comp (isIsotopy_id _)))

theorem isIsotopy_upperNestOpIso (F : ∀ i, ShiftedDotted R (tripleSizes a b c d i)) :
    IsIsotopy ((upperNestOpIso R a b c d).hom.app F) :=
  (isIsotopy_composeIso (k := a + d) _ _ _ _ _ _ _ _ _ _ _).comp
    ((isIsotopy_id _).comp ((isIsotopy_map _ _ _ fun
      | ⟨0, _⟩ => isIsotopy_id _
      | ⟨1, _⟩ => isIsotopy_id _
      | ⟨2, _⟩ => isIsotopy_id _).comp (isIsotopy_id _)))

theorem isIsotopy_radialObjIso {k : ℕ} {h : (ArcDiagram.radial k).IsDrawable}
    (P : ShiftedDotted R k) : IsIsotopy (radialObjIso (h := h) P).hom := by
  unfold radialObjIso ArcDiagram.shiftedDotOpRadialIso
  simp only [NatIso.ofComponents_hom_app, Iso.app_hom]
  exact (isIsotopy_id _).comp (isIsotopy_isoOfIso _ _)

/-- **The associativity of stacking of smoothings is an isotopy.** -/
theorem isIsotopy_stackAssoc (P : ShiftedDotted R (c + d)) (Q : ShiftedDotted R (b + c))
    (T : ShiftedDotted R (a + b)) : IsIsotopy (stackAssoc P Q T).hom := by
  have hl : IsIsotopy (lowerNestObjIso P Q T).hom := isIsotopy_map _ _ _ fun
    | ⟨0, _⟩ => isIsotopy_radialObjIso P
    | ⟨1, _⟩ => isIsotopy_map _ _ _ fun
      | ⟨0, _⟩ => isIsotopy_id Q
      | ⟨1, _⟩ => isIsotopy_id T
  have hu : IsIsotopy (upperNestObjIso P Q T).hom := isIsotopy_map _ _ _ fun
    | ⟨0, _⟩ => isIsotopy_map _ _ _ fun
      | ⟨0, _⟩ => isIsotopy_id P
      | ⟨1, _⟩ => isIsotopy_id Q
    | ⟨1, _⟩ => isIsotopy_radialObjIso T
  exact hl.inv.comp (((isIsotopy_lowerNestOpIso _).comp
    (IsIsotopy.inv (e := (upperNestOpIso R a b c d).app (tripleSlots P Q T))
      (isIsotopy_upperNestOpIso _))).comp hu)

variable {sh : ComplexShape ℤ}

theorem isIsotopy_stackSummandIso {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
    (z : ∀ i, ComplexSummand (stackFamily X Y i)) : IsIsotopy (stackSummandIso z).hom :=
  isIsotopy_map _ _ _ fun
    | ⟨0, _⟩ => isIsotopy_id _
    | ⟨1, _⟩ => isIsotopy_id _

/-- **Every entry of the associator of stacked complexes is zero or an isotopy.** -/
theorem stackComplexAssocIso_inv_isotopic (hc : StepsByOne sh)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (c + d))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Z : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (hZ : boundedAbove Z) (i : ℤ)
    (z : ((stackComplex hc (stackComplex hc X Y hX hY) Z (boundedAbove_stackComplex hc hX hY)
      hZ).X i).ι)
    (w : ((stackComplex hc X (stackComplex hc Y Z hY hZ) hX
      (boundedAbove_stackComplex hc hY hZ)).X i).ι) :
    (stackComplexAssocIso hc hX hY hZ).inv.f i z w = 0 ∨
      IsIsotopy ((stackComplexAssocIso hc hX hY hZ).inv.f i z w) := by
  unfold stackComplexAssocIso HomologicalComplex.isoOfSummandCorrespondence
  simp only [HomologicalComplex.Hom.isoOfComponents_inv_f]
  unfold HomologicalComplex.correspondenceMat
  split_ifs with h
  · refine Or.inr (IsIsotopy.comp ?_ ((isIsotopy_eqToHom _).comp (IsIsotopy.inv ?_)))
    · exact (isIsotopy_stackSummandIso _).comp
        ((isIsotopy_stackMap (isIsotopy_stackSummandIso _) (isIsotopy_id _)).comp
          (isIsotopy_stackAssoc _ _ _).inv)
    · exact (isIsotopy_stackSummandIso _).comp
        (isIsotopy_stackMap (isIsotopy_id _) (isIsotopy_stackSummandIso _))
  · exact Or.inl rfl

end FoamCat

end
