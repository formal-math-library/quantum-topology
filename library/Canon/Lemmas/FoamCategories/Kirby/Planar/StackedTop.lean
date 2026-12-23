/-
Stacked surfaces between maps of the greatest degree.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStack
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamCircle
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlock

/-!
# Stacked surfaces and the greatest degree

If the circles of two smoothings are at most one more than the degree between them, every map
between them is a multiple of the bare disks, and it vanishes unless these have that degree.  So
such a map followed by two stacked surfaces that reach out is not zero as long as the degree is
still that large, and the same the other way round.

## Main results

* `FoamCat.isTopPair_of_ne_zero`: a map that is not zero in that degree.
* `FoamCat.comp_stackClass_ne_zero`, `FoamCat.stackClass_comp_ne_zero`: stacked surfaces after and
  before a map.
* `FoamCat.exists_conj_whiskerRight`, `FoamCat.exists_conj_whiskerLeft`: maps of smoothings
  beside planar stages.
-/

open CategoryTheory Limits BarNatan Finset Bicategory

noncomputable section

namespace FoamCat

section Degree

variable {R : Type} [CommRing R] {N : ℕ}

/-- **A map that is not zero in the degree of the circles** is in the greatest degree. -/
theorem isTopPair_of_ne_zero {X Y : ShiftedDotted R N} {f : X ⟶ Y} (hf : f ≠ 0)
    (hl : (Fintype.card X.smoothing.Loop + Fintype.card Y.smoothing.Loop : ℤ) ≤
      X.shift - Y.shift + 1) : IsTopPair X Y := by
  by_contra hne
  refine hf (eq_zero_of_deg_bareDisks_sub X Y (fun d e => ?_) f)
  have h := degree_bareDisks_le X.smoothing Y.smoothing
  rw [deg_bareDisks_eq_degree] at e
  exact hne (show X.shift - Y.shift = _ by omega)

end Degree

section Stack

variable {R : Type} [CommRing R] [Nontrivial R] {a b c : ℕ} {P P' : ShiftedDotted R (b + c)}
  {Q Q' : ShiftedDotted R (a + b)} {f : P ⟶ P'} {g : Q ⟶ Q'}
  {C : Cobordism P.smoothing P'.smoothing} {C' : Cobordism Q.smoothing Q'.smoothing}
  (hf : f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C))
  (hg : g.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C'))
  (hd : C.degree = P.shift - P'.shift) (hd' : C'.degree = Q.shift - Q'.shift)

omit [Nontrivial R] in
include hf hg hd hd' in
/-- The stack of two surfaces is one surface of the summed degree. -/
theorem exists_surface_stackMap :
    ∃ S : Cobordism (stackObj P Q).smoothing (stackObj P' Q').smoothing,
      (stackMap f g).hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism S) ∧
        S.degree = (stackObj P Q).shift - (stackObj P' Q').shift ∧
        (ReachesTop C → ReachesTop C' → ReachesTop S) ∧
        (ReachesBottom C → ReachesBottom C' → ReachesBottom S) := by
  let D : ∀ i, Cobordism (stackSlots P Q i).smoothing (stackSlots P' Q' i).smoothing := fun i =>
    match i with
    | ⟨0, _⟩ => C
    | ⟨1, _⟩ => C'
  refine ⟨(stackArcs a b c).map D, ?_, ?_, fun h h' => ReachesTop.map _ fun i => ?_,
    fun h h' => ReachesBottom.map _ fun i => ?_⟩
  · refine Eq.trans (congrArg ((stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c))
      (funext fun i => ?_)) ((ArcDiagram.dotlMap_homMk (R := R) (stackArcs a b c)
        (isDrawable_stackArcs a b c) fun i => DottedCobordism.ofCobordism (D i)).trans
        (congrArg (Cob3Dotl.homMk R) ((stackArcs a b c).dotMap_ofCobordism D)))
    match i with
    | ⟨0, _⟩ => exact hf
    | ⟨1, _⟩ => exact hg
  · refine (ArcDiagram.degree_map _ (isDrawable_stackArcs a b c) D).trans
      ((Fin.sum_univ_two fun i => (D i).degree).trans ?_)
    rw [shift_stackObj, shift_stackObj]
    exact (congrArg₂ (· + ·) hd hd').trans (by omega)
  · match i with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ => exact h'
  · match i with
    | ⟨0, _⟩ => exact h
    | ⟨1, _⟩ => exact h'

include hf hg hd hd'

/-- **Stacked surfaces after a canonical map** are canonical where the degree is large. -/
theorem topMap_comp_stackMap_ne_zero (hC : ReachesTop C) (hC' : ReachesTop C')
    {A : ShiftedDotted R (a + c)} (h : IsTopPair A (stackObj P Q))
    (hl : (Fintype.card A.smoothing.Loop +
        Fintype.card (stackObj P' Q').smoothing.Loop : ℤ) ≤
      A.shift - (stackObj P' Q').shift + 1) :
    topMap A (stackObj P Q) h ≫ stackMap f g ≠ 0 := by
  obtain ⟨S, hS, hSd, hSt, -⟩ := exists_surface_stackMap hf hg hd hd'
  obtain ⟨ht, e⟩ := exists_eq_topMap_of_loops_le (X := A) (Y := stackObj P' Q')
    (f := topMap A (stackObj P Q) h ≫ stackMap f g)
    (ShiftedDotted.hom_comp_eq_homMk _ _ (hom_topMap_ofCobordism h) hS rfl)
    (closed_comp_of_reachesTop rfl (hSt hC hC'))
    ((Cobordism.degree_comp _ _).trans ((congrArg₂ (· + ·) h.symm hSd).trans (by omega))) hl
  exact e ▸ topMap_ne_zero ht

/-- **Stacked surfaces before a canonical map** are canonical where the degree is large. -/
theorem stackMap_comp_topMap_ne_zero (hC : ReachesBottom C) (hC' : ReachesBottom C')
    {A : ShiftedDotted R (a + c)} (h : IsTopPair (stackObj P' Q') A)
    (hl : (Fintype.card (stackObj P Q).smoothing.Loop +
        Fintype.card A.smoothing.Loop : ℤ) ≤
      (stackObj P Q).shift - A.shift + 1) :
    stackMap f g ≫ topMap (stackObj P' Q') A h ≠ 0 := by
  obtain ⟨S, hS, hSd, -, hSb⟩ := exists_surface_stackMap hf hg hd hd'
  obtain ⟨ht, e⟩ := exists_eq_topMap_of_loops_le (X := stackObj P Q) (Y := A)
    (f := stackMap f g ≫ topMap (stackObj P' Q') A h)
    (ShiftedDotted.hom_comp_eq_homMk _ _ hS (hom_topMap_ofCobordism h) rfl)
    (closed_comp_of_reachesBottom (hSb hC hC') rfl)
    ((Cobordism.degree_comp _ _).trans ((congrArg₂ (· + ·) hSd h.symm).trans (by omega))) hl
  exact e ▸ topMap_ne_zero ht

end Stack

section Class

variable {K : Type} [Field K] {N : ℕ}

/-- Maps of one summand that vanish as classes vanish. -/
theorem map_oneSummandHom_ne_zero {X Y : ShiftedDotted K N} {f : X ⟶ Y} (hf : f ≠ 0) (r : ℤ) :
    toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r f) ≠ 0 := fun e =>
  hf ((map_oneSummandHom_bijective r).1 (e.trans
    ((congrArg toHtpy.map (HomologicalComplex.hom_ext
      (oneSummandHom (c := ComplexShape.up ℤ) r (0 : X ⟶ Y)) 0 fun _ => rfl)).trans
        (toHtpy.map_zero _ _)).symm))

/-- Composites of maps of one summand. -/
theorem map_oneSummandHom_comp {X Y Z : ShiftedDotted K N} (f : X ⟶ Y) (g : Y ⟶ Z) (r : ℤ) :
    toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r f) ≫
        toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r g) =
      toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r (f ≫ g)) :=
  (toHtpy.map_comp _ _).symm.trans (congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun p =>
    funext fun x => funext fun _ => Fintype.sum_subsingleton (fun _ : PLift (p = r) => f ≫ g) x))

/-- A class that is not zero between two summands in the degree of the circles is a multiple of
the canonical one. -/
theorem exists_topMap_of_class_ne_zero {X Y : ShiftedDotted K N} {r : ℤ}
    {φ : toHtpy.obj (summandKom r X).1 ⟶ toHtpy.obj (summandKom r Y).1} (hφ : φ ≠ 0)
    (hl : (Fintype.card X.smoothing.Loop + Fintype.card Y.smoothing.Loop : ℤ) ≤
      X.shift - Y.shift + 1) :
    ∃ (h : IsTopPair X Y) (s : Kˣ),
      φ = toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r ((s : K) • topMap X Y h)) := by
  obtain ⟨f, hf⟩ := (map_oneSummandHom_bijective r).2 φ
  beta_reduce at hf
  have hf0 : f ≠ 0 := fun e => hφ (by
    rw [← hf, e]
    exact (congrArg toHtpy.map (HomologicalComplex.hom_ext _ 0 fun _ => rfl)).trans
      (toHtpy.map_zero _ _))
  obtain ⟨h, c, rfl⟩ : ∃ (h : IsTopPair X Y) (c : K), f = c • topMap X Y h :=
    ⟨_, exists_eq_smul_topMap (isTopPair_of_ne_zero hf0 hl) f⟩
  exact ⟨h, Units.mk0 c fun e => hf0 (by rw [e, zero_smul]), hf.symm⟩

variable {a b c : ℕ} {P P' : ShiftedDotted K (b + c)}
  {Q Q' : ShiftedDotted K (a + b)} {f : P ⟶ P'} {g : Q ⟶ Q'}
  {C : Cobordism P.smoothing P'.smoothing} {C' : Cobordism Q.smoothing Q'.smoothing}
  (hf : f.hom = Cob3Dotl.homMk K (DottedCobordism.ofCobordism C))
  (hg : g.hom = Cob3Dotl.homMk K (DottedCobordism.ofCobordism C'))
  (hd : C.degree = P.shift - P'.shift) (hd' : C'.degree = Q.shift - Q'.shift)
  {A : ShiftedDotted K (a + c)} {r : ℤ}

include hf hg hd hd'

/-- **Two stacked surfaces after a map that is not zero.** -/
theorem comp_stackClass_ne_zero (hC : ReachesTop C) (hC' : ReachesTop C')
    (hl : (Fintype.card A.smoothing.Loop + Fintype.card (stackObj P Q).smoothing.Loop : ℤ) ≤
      A.shift - (stackObj P Q).shift + 1)
    (hl' : (Fintype.card A.smoothing.Loop +
        Fintype.card (stackObj P' Q').smoothing.Loop : ℤ) ≤
      A.shift - (stackObj P' Q').shift + 1)
    {φ : toHtpy.obj (summandKom r A).1 ⟶ toHtpy.obj (summandKom r (stackObj P Q)).1} (hφ : φ ≠ 0) :
    φ ≫ toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r (stackMap f g)) ≠ 0 := by
  obtain ⟨h, s, rfl⟩ := exists_topMap_of_class_ne_zero hφ hl
  rw [map_oneSummandHom_comp]
  refine map_oneSummandHom_ne_zero (fun e => ?_) r
  rw [Linear.smul_comp, IsUnit.smul_eq_zero s.isUnit] at e
  exact topMap_comp_stackMap_ne_zero hf hg hd hd' hC hC' h hl' e

/-- **Two stacked surfaces before a map that is not zero.** -/
theorem stackClass_comp_ne_zero (hC : ReachesBottom C) (hC' : ReachesBottom C')
    (hl : (Fintype.card (stackObj P' Q').smoothing.Loop + Fintype.card A.smoothing.Loop : ℤ) ≤
      (stackObj P' Q').shift - A.shift + 1)
    (hl' : (Fintype.card (stackObj P Q).smoothing.Loop + Fintype.card A.smoothing.Loop : ℤ) ≤
      (stackObj P Q).shift - A.shift + 1)
    {φ : toHtpy.obj (summandKom r (stackObj P' Q')).1 ⟶ toHtpy.obj (summandKom r A).1}
    (hφ : φ ≠ 0) :
    toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r (stackMap f g)) ≫ φ ≠ 0 := by
  obtain ⟨h, s, rfl⟩ := exists_topMap_of_class_ne_zero hφ hl
  rw [map_oneSummandHom_comp]
  refine map_oneSummandHom_ne_zero (fun e => ?_) r
  rw [Linear.comp_smul, IsUnit.smul_eq_zero s.isUnit] at e
  exact stackMap_comp_topMap_ne_zero hf hg hd hd' hC hC' h hl' e

end Class

section Whisker

variable {K : Type} [Field K] {n m c : ℕ} {x x' p p' : List PlanarPiece} {r r' q q' t t' : ℤ}

/-- **A map of smoothings below a planar stage** is the stacked map. -/
theorem exists_conj_whiskerRight {hx : IsPlanarWord n m x} {hx' : IsPlanarWord n m x'}
    (hp : IsPlanarWord m c p) (f : planarObj K hx q ⟶ planarObj K hx' q')
    (h₀ : 𝟙 (stackObj (planarObj K hp t) (planarObj K hx q)) ≠ 0)
    (h₁ : 𝟙 (stackObj (planarObj K hp t) (planarObj K hx' q')) ≠ 0) :
    ∃ (i : towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t, p)] hp.after ≅
        komArrow (summandKom (r + r') (stackObj (planarObj K hp t) (planarObj K hx q))))
      (i' : towerArrow K n [(r', q', x')] hx'.after ≫ towerArrow K m [(r, t, p)] hp.after ≅
        komArrow (summandKom (r + r') (stackObj (planarObj K hp t) (planarObj K hx' q')))),
      stageClass hx hx' r' f ▷ towerArrow K m [(r, t, p)] hp.after =
        i.hom ≫ toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) (r + r')
          (stackMap (𝟙 (planarObj K hp t)) f)) ≫ i'.inv := by
  obtain ⟨j, j', e⟩ := exists_conj_stackHom (𝟙 (planarObj K hp t)) f r r' h₀ h₁
  let χ := fun {y : List PlanarPiece} (hy : IsPlanarWord n m y) (s : ℤ) =>
    whiskerRightIso (planarStageIso (k := K) hy r' s) (towerArrow K m [(r, t, p)] hp.after) ≪≫
      whiskerLeftIso (komArrow (summandKom r' (planarObj K hy s)))
        (planarStageIso (k := K) hp r t)
  refine ⟨χ hx q ≪≫ tangleKomIso j, χ hx' q' ≪≫ tangleKomIso j', ?_⟩
  let g₀ : komArrow (summandKom r' (planarObj K hx q)) ⟶
      komArrow (summandKom r' (planarObj K hx' q')) :=
    toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r' f)
  have e₁ : g₀ ▷ komArrow (summandKom r (planarObj K hp t)) =
      toHtpy.map (stackHom (X := summandKom r (planarObj K hp t))
        (X' := summandKom r (planarObj K hp t)) (Y := summandKom r' (planarObj K hx q))
        (Y' := summandKom r' (planarObj K hx' q'))
        (oneSummandHom r (𝟙 (planarObj K hp t))) (oneSummandHom r' f)) := by
    rw [oneSummandHom_id]
    exact (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)
  have e₂ : stageClass hx hx' r' f ▷ towerArrow K m [(r, t, p)] hp.after ≫ (χ hx' q').hom =
      (χ hx q).hom ≫ g₀ ▷ komArrow (summandKom r (planarObj K hp t)) := by
    simp only [χ, g₀, stageClass, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← comp_whiskerRight_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [comp_whiskerRight_assoc]
    exact congrArg (_ ≫ ·) (whisker_exchange _ _).symm
  rw [e₁, e] at e₂
  rw [← cancel_mono (χ hx' q').hom, e₂]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **A map of smoothings above a planar stage** is the stacked map. -/
theorem exists_conj_whiskerLeft {hp : IsPlanarWord m c p} {hp' : IsPlanarWord m c p'}
    (hx : IsPlanarWord n m x) (f : planarObj K hp t ⟶ planarObj K hp' t')
    (h₀ : 𝟙 (stackObj (planarObj K hp t) (planarObj K hx q)) ≠ 0)
    (h₁ : 𝟙 (stackObj (planarObj K hp' t') (planarObj K hx q)) ≠ 0) :
    ∃ (i : towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t, p)] hp.after ≅
        komArrow (summandKom (r + r') (stackObj (planarObj K hp t) (planarObj K hx q))))
      (i' : towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t', p')] hp'.after ≅
        komArrow (summandKom (r + r') (stackObj (planarObj K hp' t') (planarObj K hx q)))),
      towerArrow K n [(r', q, x)] hx.after ◁ stageClass hp hp' r f =
        i.hom ≫ toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) (r + r')
          (stackMap f (𝟙 (planarObj K hx q)))) ≫ i'.inv := by
  obtain ⟨j, j', e⟩ := exists_conj_stackHom f (𝟙 (planarObj K hx q)) r r' h₀ h₁
  let χ := fun {y : List PlanarPiece} (hy : IsPlanarWord m c y) (s : ℤ) =>
    whiskerRightIso (planarStageIso (k := K) hx r' q) (towerArrow K m [(r, s, y)] hy.after) ≪≫
      whiskerLeftIso (komArrow (summandKom r' (planarObj K hx q)))
        (planarStageIso (k := K) hy r s)
  refine ⟨χ hp t ≪≫ tangleKomIso j, χ hp' t' ≪≫ tangleKomIso j', ?_⟩
  let g₀ : komArrow (summandKom r (planarObj K hp t)) ⟶
      komArrow (summandKom r (planarObj K hp' t')) :=
    toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r f)
  have e₁ : komArrow (summandKom r' (planarObj K hx q)) ◁ g₀ =
      toHtpy.map (stackHom (X := summandKom r (planarObj K hp t))
        (X' := summandKom r (planarObj K hp' t')) (Y := summandKom r' (planarObj K hx q))
        (Y' := summandKom r' (planarObj K hx q))
        (oneSummandHom r f) (oneSummandHom r' (𝟙 (planarObj K hx q)))) := by
    rw [oneSummandHom_id]
    exact (congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)
  have e₂ : towerArrow K n [(r', q, x)] hx.after ◁ stageClass hp hp' r f ≫ (χ hp' t').hom =
      (χ hp t).hom ≫ komArrow (summandKom r' (planarObj K hx q)) ◁ g₀ := by
    simp only [χ, g₀, stageClass, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [whisker_exchange_assoc, ← whiskerLeft_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [whiskerLeft_comp]
  rw [e₁, e] at e₂
  rw [← cancel_mono (χ hp' t').hom, e₂]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Whisker

end FoamCat

end
