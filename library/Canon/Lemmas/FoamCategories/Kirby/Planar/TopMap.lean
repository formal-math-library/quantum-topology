/-
The maps of shifted smoothings in the degree of the bare disks.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Canon.Lemmas.FoamCategories.Kirby.Planar.Reaching

/-!
# Maps in the greatest degree

If the shifts of two smoothings differ by the degree of the bare disks, the bare disks are the
canonical map between them.  Composites and stacks of these maps are the canonical ones again
where the degree is still the greatest, so they do not vanish and commute exactly.  The canonical
saddle and the saddle back are the dot on the one arc plus the dot on the other.

## Main definitions

* `FoamCat.IsTopPair`: the shifts differ by the degree of the bare disks.
* `FoamCat.topMap`: the bare disks between them.

## Main results

* `FoamCat.topMap_comp_of_loops_le`, `FoamCat.topMap_comp_of_pair_ne`: composites.
* `FoamCat.topMap_stack_of_loops_le`: stacks.
* `FoamCat.hom_topMap_comp_back`: a saddle and the saddle back.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {R : Type} [CommRing R] {n : ℕ} {X Y Z : ShiftedDotted R n}

/-- The shifts differ by the degree of the bare disks between the two smoothings. -/
def IsTopPair (X Y : ShiftedDotted R n) : Prop :=
  X.shift - Y.shift = (bareDisks X.smoothing Y.smoothing).toCobordism.degree

/-- The degree of the bare disks, dots counted or not. -/
theorem deg_bareDisks_eq_degree (O O' : Smoothing n) :
    (bareDisks O O').deg = (bareDisks O O').toCobordism.degree := by
  rw [degree_bareDisks, deg_bareDisks]

/-- The degree of a surface that is the bare disks. -/
theorem degree_eq_of_eq_bareDisks {O O' : Smoothing n} {C : Cobordism O O'}
    (e : DottedCobordism.ofCobordism C = bareDisks O O') :
    C.degree = (bareDisks O O').toCobordism.degree :=
  (C.degree_eq_sub.trans ((DottedCobordism.deg_ofCobordism C).symm.trans
    (congrArg DottedCobordism.deg e))).trans (deg_bareDisks_eq_degree O O')

/-- The bare disks are an undotted surface. -/
theorem ofCobordism_toCobordism_bareDisks (O O' : Smoothing n) :
    DottedCobordism.ofCobordism (bareDisks O O').toCobordism = bareDisks O O' :=
  eq_bareDisks_of_degree_eq _ rfl rfl

/-- **The bare disks as a map.** -/
def topMap (X Y : ShiftedDotted R n) (h : IsTopPair X Y) : X ⟶ Y :=
  (exists_generator_bareDisks X Y (h.trans (deg_bareDisks_eq_degree _ _).symm)).choose

/-- The class of the map is that of the bare disks. -/
theorem hom_topMap (h : IsTopPair X Y) :
    (topMap X Y h).hom = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing) :=
  (exists_generator_bareDisks X Y
    (h.trans (deg_bareDisks_eq_degree _ _).symm)).choose_spec.1

/-- The class of the map as one surface. -/
theorem hom_topMap_ofCobordism (h : IsTopPair X Y) :
    (topMap X Y h).hom = Cob3Dotl.homMk R
      (DottedCobordism.ofCobordism (bareDisks X.smoothing Y.smoothing).toCobordism) := by
  rw [ofCobordism_toCobordism_bareDisks, hom_topMap]

/-- Every map is a multiple of it. -/
theorem exists_eq_smul_topMap (h : IsTopPair X Y) (f : X ⟶ Y) :
    ∃ c : R, f = c • topMap X Y h :=
  exists_eq_smul_of_hom_eq_bareDisks (h.trans (deg_bareDisks_eq_degree _ _).symm)
    (hom_topMap h) f

/-- It has no torsion. -/
theorem eq_zero_of_smul_topMap (h : IsTopPair X Y) {c : R} (hc : c • topMap X Y h = 0) : c = 0 :=
  eq_zero_of_smul_of_hom_eq_bareDisks (hom_topMap h) hc

/-- It is not zero. -/
theorem topMap_ne_zero [Nontrivial R] (h : IsTopPair X Y) : topMap X Y h ≠ 0 := fun e =>
  one_ne_zero (eq_zero_of_smul_topMap h (c := (1 : R)) (by rw [e, smul_zero]))

/-- A map with the class of the bare disks is the canonical one. -/
theorem eq_topMap (h : IsTopPair X Y) {f : X ⟶ Y}
    (hf : f.hom = Cob3Dotl.homMk R (bareDisks X.smoothing Y.smoothing)) : f = topMap X Y h :=
  WideSubcategory.hom_ext _ (hf.trans (hom_topMap h).symm)

/-- Over a smoothing without circles it is the identity. -/
theorem topMap_self [IsEmpty X.smoothing.Loop] (h : IsTopPair X X) : topMap X X h = 𝟙 X := by
  refine (eq_topMap h ?_).symm
  rw [bareDisks_self]
  rfl

/-- **An undotted surface without closed component in the greatest degree** is the canonical
map. -/
theorem exists_eq_topMap_of_loops_le {f : X ⟶ Y} {C : Cobordism X.smoothing Y.smoothing}
    (hf : f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C)) (hc : C.closed = 0)
    (hd : C.degree = X.shift - Y.shift)
    (h : (Fintype.card X.smoothing.Loop + Fintype.card Y.smoothing.Loop : ℤ) ≤
      X.shift - Y.shift + 1) :
    ∃ ht : IsTopPair X Y, f = topMap X Y ht := by
  have e := eq_bareDisks_of_loops_le C hc (hd.symm ▸ h)
  have ht : IsTopPair X Y :=
    hd.symm.trans (degree_eq_of_eq_bareDisks e)
  exact ⟨ht, eq_topMap ht (hf.trans (congrArg _ e))⟩

/-- Between different pairings the greatest degree is one lower. -/
theorem exists_eq_topMap_of_pair_ne {f : X ⟶ Y} {C : Cobordism X.smoothing Y.smoothing}
    (hf : f.hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C)) (hc : C.closed = 0)
    (hd : C.degree = X.shift - Y.shift) (hne : X.smoothing.pair ≠ Y.smoothing.pair)
    (h : (Fintype.card X.smoothing.Loop + Fintype.card Y.smoothing.Loop : ℤ) ≤
      X.shift - Y.shift + 2) :
    ∃ ht : IsTopPair X Y, f = topMap X Y ht := by
  have e := eq_bareDisks_of_pair_ne C hc hne (hd.symm ▸ h)
  have ht : IsTopPair X Y :=
    hd.symm.trans (degree_eq_of_eq_bareDisks e)
  exact ⟨ht, eq_topMap ht (hf.trans (congrArg _ e))⟩

/-! ### Composites -/

/-- The composite of two canonical maps through a smoothing without circles is one surface of
the summed degree. -/
theorem exists_surface_topMap_comp [IsEmpty Y.smoothing.Loop] (h : IsTopPair X Y)
    (h' : IsTopPair Y Z) :
    ∃ C : Cobordism X.smoothing Z.smoothing,
      (topMap X Y h ≫ topMap Y Z h').hom = Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∧
        C.closed = 0 ∧ C.degree = X.shift - Z.shift :=
  ⟨_, ShiftedDotted.hom_comp_eq_homMk _ _ (hom_topMap_ofCobordism h)
      (hom_topMap_ofCobordism h') rfl,
    closed_comp_of_reachesTop rfl (@reachesTop_of_isEmpty _ _ _ ‹_› _ rfl),
    (Cobordism.degree_comp _ _).trans ((congrArg₂ (· + ·) h.symm h'.symm).trans (by omega))⟩

/-- **Composites of canonical maps**, with few circles at the ends. -/
theorem topMap_comp_of_loops_le [IsEmpty Y.smoothing.Loop] (h : IsTopPair X Y)
    (h' : IsTopPair Y Z)
    (hl : (Fintype.card X.smoothing.Loop + Fintype.card Z.smoothing.Loop : ℤ) ≤
      X.shift - Z.shift + 1) :
    ∃ ht : IsTopPair X Z, topMap X Y h ≫ topMap Y Z h' = topMap X Z ht :=
  let ⟨_, hf, hc, hd⟩ := exists_surface_topMap_comp h h'
  exists_eq_topMap_of_loops_le hf hc hd hl

/-- **Composites of canonical maps** between different pairings. -/
theorem topMap_comp_of_pair_ne [IsEmpty Y.smoothing.Loop] (h : IsTopPair X Y)
    (h' : IsTopPair Y Z) (hne : X.smoothing.pair ≠ Z.smoothing.pair)
    (hl : (Fintype.card X.smoothing.Loop + Fintype.card Z.smoothing.Loop : ℤ) ≤
      X.shift - Z.shift + 2) :
    ∃ ht : IsTopPair X Z, topMap X Y h ≫ topMap Y Z h' = topMap X Z ht :=
  let ⟨_, hf, hc, hd⟩ := exists_surface_topMap_comp h h'
  exists_eq_topMap_of_pair_ne hf hc hd hne hl

/-- **A saddle and the saddle back** are the dot on the one arc plus the dot on the other. -/
theorem hom_topMap_comp_back [IsEmpty X.smoothing.Loop] [IsEmpty Y.smoothing.Loop]
    (hXY : IsTopPair X Y) (hYZ : IsTopPair Y Z) (hZ : Z.smoothing = X.smoothing)
    (hs : X.shift - Y.shift = -1) (hs' : Y.shift - Z.shift = -1) {i j : Fin n}
    (hr : (bareDisks X.smoothing Y.smoothing).rel.r (.inl i) (.inl j)) (hij : j ≠ i)
    (hij' : j ≠ X.smoothing.pair i) :
    HEq (topMap X Y hXY ≫ topMap Y Z hYZ).hom
      (Cob3Dotl.homMk R (dotAt X.smoothing (.inl i)) +
        Cob3Dotl.homMk R (dotAt X.smoothing (.inl j))) := by
  rw [← homMk_saddle_comp_saddle R (bareDisks X.smoothing Y.smoothing).toCobordism
    (bareDisks Y.smoothing X.smoothing).toCobordism rfl rfl (hXY.symm.trans hs)
    ((congrArg (fun O => (bareDisks Y.smoothing O).toCobordism.degree) hZ.symm).trans
      (hYZ.symm.trans hs')) hr hij hij',
    ← DottedCobordism.ofCobordism_comp]
  obtain ⟨t, rfl⟩ : ∃ t, Z = ShiftedDotted.of R X.smoothing t :=
    ⟨Z.shift, congrArg (fun O => ShiftedDotted.of R O Z.shift) hZ⟩
  exact heq_of_eq (ShiftedDotted.hom_comp_eq_homMk _ _ (hom_topMap_ofCobordism hXY)
    (hom_topMap_ofCobordism hYZ) rfl)

/-! ### Stacks -/

variable {a b c : ℕ} {P P' : ShiftedDotted R (b + c)} {Q Q' : ShiftedDotted R (a + b)}

/-- The stack of two canonical maps is one surface of the summed degree. -/
theorem exists_surface_topMap_stack (h : IsTopPair P P') (h' : IsTopPair Q Q') :
    ∃ C : Cobordism (stackObj P Q).smoothing (stackObj P' Q').smoothing,
      (stackMap (topMap P P' h) (topMap Q Q' h')).hom =
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism C) ∧
        C.closed = 0 ∧ C.degree = (stackObj P Q).shift - (stackObj P' Q').shift := by
  let C : ∀ i, Cobordism (stackSlots P Q i).smoothing (stackSlots P' Q' i).smoothing := fun i =>
    (bareDisks (stackSlots P Q i).smoothing (stackSlots P' Q' i).smoothing).toCobordism
  refine ⟨(stackArcs a b c).map C, ?_,
    (Finset.sum_eq_zero fun i _ => (rfl : (C i).closed = 0) : (∑ i, (C i).closed) = 0), ?_⟩
  · refine Eq.trans (congrArg ((stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c))
      (funext fun i => ?_)) ((ArcDiagram.dotlMap_homMk (R := R) (stackArcs a b c)
        (isDrawable_stackArcs a b c) fun i => DottedCobordism.ofCobordism (C i)).trans
        (congrArg (Cob3Dotl.homMk R) ((stackArcs a b c).dotMap_ofCobordism C)))
    match i with
    | ⟨0, _⟩ => exact hom_topMap_ofCobordism h
    | ⟨1, _⟩ => exact hom_topMap_ofCobordism h'
  · refine (ArcDiagram.degree_map _ (isDrawable_stackArcs a b c) C).trans
      ((Fin.sum_univ_two fun i => (C i).degree).trans ?_)
    rw [shift_stackObj, shift_stackObj]
    exact (congrArg₂ (· + ·) h.symm h'.symm).trans (by omega)

/-- **Stacks of canonical maps**, with few circles. -/
theorem topMap_stack_of_loops_le (h : IsTopPair P P') (h' : IsTopPair Q Q')
    (hl : (Fintype.card (stackObj P Q).smoothing.Loop +
        Fintype.card (stackObj P' Q').smoothing.Loop : ℤ) ≤
      (stackObj P Q).shift - (stackObj P' Q').shift + 1) :
    ∃ ht : IsTopPair (stackObj P Q) (stackObj P' Q'),
      stackMap (topMap P P' h) (topMap Q Q' h') = topMap (stackObj P Q) (stackObj P' Q') ht :=
  let ⟨_, hf, hc, hd⟩ := exists_surface_topMap_stack h h'
  exists_eq_topMap_of_loops_le hf hc hd hl

end FoamCat

end
