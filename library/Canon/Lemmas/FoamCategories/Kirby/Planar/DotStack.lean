/-
Dots slide through stacked complexes.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotSlide
import Canon.Lemmas.FoamCategories.Kirby.Planar.SplitShift
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear

/-!
# Dots on stacked complexes

A dot at a boundary point of a factor of a stack is a dot on the stack: at an outer point the dot
at that boundary point, and at two points of the factors joined by the seam the same dot.  So
slides through the factors compose to slides through the stack.

## Main definitions

* `FoamCat.upperDotClass`, `FoamCat.lowerDotClass`: dots of the factors on the shifted stack.

## Main results

* `FoamCat.upperDotClass_of_outer`, `FoamCat.lowerDotClass_of_outer`: at outer points.
* `FoamCat.upperDotClass_eq_lower`: at the seam.
* `FoamCat.DotSlides.upperDotClass_eq`, `FoamCat.DotSlides.lowerDotClass_eq`: slides.
* `FoamCat.DotSlides.stack_through`, `FoamCat.DotSlides.shift`: slides of stacks and of shifts.
-/

open CategoryTheory Limits BarNatan HomologicalComplex

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- Fillings of the holes that are renamed on both sides. -/
theorem homMk_dotMap_renamed {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {n : ℕ}
    (D : ArcDiagram ι ks n) {O O' O₀ : ∀ i, Smoothing (ks i)} (h : O = O₀) (h' : O₀ = O')
    {C : ∀ i, DottedCobordism (O i) (O' i)} {C₀ : ∀ i, DottedCobordism (O₀ i) (O₀ i)}
    (hC : ∀ i, HEq (C i) (C₀ i)) :
    Cob3Dotl.homMk k (D.dotMap C) =
      eqToHom (congrArg (fun F => Cob3Dotl.of k (D.smoothing F)) h) ≫
        Cob3Dotl.homMk k (D.dotMap C₀) ≫
        eqToHom (congrArg (fun F => Cob3Dotl.of k (D.smoothing F)) h') := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact homMk_dotMap_of_eq D h' hC

section Entries

variable {q q' Q : ℤ}

/-- The image of a composite of a renamed morphism and a renaming back. -/
theorem renaming_around {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B B' : C}
    {f : A ⟶ B} {g : B ⟶ B'} {U : D} {e : F.obj A = U} {v : U ⟶ F.obj B'}
    {e₁ : F.obj B' = F.obj B} {e₂ : F.obj B = F.obj B'}
    (hf : F.map f = eqToHom e ≫ v ≫ eqToHom e₁) (hg : F.map g = eqToHom e₂) :
    ∃ e', F.map (f ≫ g) = eqToHom e' ≫ v :=
  ⟨e, by rw [F.map_comp, hf, hg, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]⟩

/-- A dot in the upper of two moved smoothings, seen on the moved stack. -/
theorem forget_upperDot_split (x : Fin (b + c)) (eq : q + 2 + q' = Q + 2)
    (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)) :
    ∃ e, (ShiftedDotted.forget k (a + c)).map
        (stackMap ((boundaryDot k x q).app P) (𝟙 ((ShiftedDotted.shiftBy k (a + b) q').obj P')) ≫
          (splitObjIso eq P P').hom) =
      eqToHom e ≫ Cob3Dotl.homMk k
        (stackDot (dotAt P.smoothing (Sum.inl x)) (DottedCobordism.id P'.smoothing)) := by
  obtain ⟨e, he⟩ := forget_splitObjIso eq P P'
  have hO : ∀ m, (fun i => (stackSlots ((ShiftedDotted.shiftBy k (b + c) m).obj P)
      ((ShiftedDotted.shiftBy k (a + b) q').obj P') i).smoothing) =
      fun i => (stackSlots P P' i).smoothing := fun m => funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hL := ((stackMap_hom_of_eq (f := (boundaryDot k x q).app P)
      (g := 𝟙 ((ShiftedDotted.shiftBy k (a + b) q').obj P')) (boundaryDot_app_hom x q P)
      (Cob3Dotl.homMk_id k P'.smoothing).symm).trans
    (homMk_dotMap_renamed (stackArcs a b c) (hO q) (hO (q + 2)).symm
      (C₀ := slotsCob (X := P) (X' := P) (Y := P') (Y' := P')
        (dotAt P.smoothing (Sum.inl x)) (DottedCobordism.id P'.smoothing)) fun i => match i with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl))
  exact renaming_around (ShiftedDotted.forget k (a + c)) hL he

/-- A dot in the lower of two moved smoothings, seen on the moved stack. -/
theorem forget_lowerDot_split (y : Fin (a + b)) (eq : q + (q' + 2) = Q + 2)
    (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)) :
    ∃ e, (ShiftedDotted.forget k (a + c)).map
        (stackMap (𝟙 ((ShiftedDotted.shiftBy k (b + c) q).obj P)) ((boundaryDot k y q').app P') ≫
          (splitObjIso eq P P').hom) =
      eqToHom e ≫ Cob3Dotl.homMk k
        (stackDot (DottedCobordism.id P.smoothing) (dotAt P'.smoothing (Sum.inl y))) := by
  obtain ⟨e, he⟩ := forget_splitObjIso eq P P'
  have hO : ∀ m, (fun i => (stackSlots ((ShiftedDotted.shiftBy k (b + c) q).obj P)
      ((ShiftedDotted.shiftBy k (a + b) m).obj P') i).smoothing) =
      fun i => (stackSlots P P' i).smoothing := fun m => funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hL := ((stackMap_hom_of_eq (f := 𝟙 ((ShiftedDotted.shiftBy k (b + c) q).obj P))
      (g := (boundaryDot k y q').app P') (Cob3Dotl.homMk_id k P.smoothing).symm
      (boundaryDot_app_hom y q' P')).trans
    (homMk_dotMap_renamed (stackArcs a b c) (hO q') (hO (q' + 2)).symm
      (C₀ := slotsCob (X := P) (X' := P) (Y := P') (Y' := P')
        (DottedCobordism.id P.smoothing) (dotAt P'.smoothing (Sum.inl y))) fun i => match i with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl))
  exact renaming_around (ShiftedDotted.forget k (a + c)) hL he

/-- A renaming before two morphisms that agree. -/
theorem eq_of_renaming {n : ℕ} {A B C : ShiftedDotted k n} {f : A ⟶ C} {u : A ⟶ B} {g : B ⟶ C}
    {e e'} {v} (hf : (ShiftedDotted.forget k n).map f = eqToHom e ≫ v)
    (hu : (ShiftedDotted.forget k n).map u = eqToHom e')
    (hg : (ShiftedDotted.forget k n).map g = v) : f = u ≫ g := by
  refine (ShiftedDotted.forget k n).map_injective ?_
  rw [Functor.map_comp, hu, hg, hf]

end Entries

variable (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) {h h' H q q' Q : ℤ}

/-- The summand under one of a moved complex. -/
abbrev baseSummand {n : ℕ} (Z : TangleKom k n) {h q : ℤ} (u : ComplexSummand (Z.shift h q).1) :
    ComplexSummand Z.1 :=
  unshiftSummand (Φ := ShiftedDotted.shiftBy k n q) (a := h) (hc := Or.inl rfl) u

/-- The entry of a moved dot. -/
theorem slotEntry_movedDot {n : ℕ} (Z : TangleKom k n) (x : Fin n) (h q : ℤ)
    (u : ComplexSummand (Z.shift h q).1) (v : ComplexSummand (Z.shift h (q + 2)).1) :
    slotEntry (slotHom (movedDot Z x h q)) u v =
      (ShiftedDotted.shiftBy k n q).map (summandId Z.1 (baseSummand Z u) (baseSummand Z v)) ≫
        (boundaryDot k x q).app ((Z.1.X (v.1 - h)).X v.2) := by
  rw [summandId_eq_slotEntry]
  obtain ⟨⟨p, hp⟩, i⟩ := u
  obtain ⟨⟨p', hp'⟩, j⟩ := v
  by_cases he : p = p'
  · subst he
    exact (congrFun (congrFun (slotHom_self _ p) i) j).trans (congrArg
      (fun g => (ShiftedDotted.shiftBy k n q).map g ≫ _)
      (congrFun (congrFun (slotHom_self (𝟙 Z.1) (p - h)) i) j).symm)
  · refine (congrFun (congrFun (slotHom_of_ne _ he) i) j).trans ?_
    have h0 : slotEntry (slotHom (𝟙 Z.1)) (baseSummand Z ⟨⟨p, hp⟩, i⟩)
        (baseSummand Z ⟨⟨p', hp'⟩, j⟩) = 0 :=
      congrFun (congrFun (slotHom_of_ne _ (show p - h ≠ p' - h by omega)) i) j
    exact ((congrArg (fun g => (ShiftedDotted.shiftBy k n q).map g ≫ _) h0).trans
      ((congrArg (· ≫ _) (Functor.map_zero _ _ _)).trans zero_comp)).symm

/-- The entry of an identity of a moved complex. -/
theorem slotEntry_id_shift {n : ℕ} (Z : TangleKom k n) (h q : ℤ)
    (u v : ComplexSummand (Z.shift h q).1) :
    slotEntry (slotHom (𝟙 (Z.shift h q).1)) u v =
      (ShiftedDotted.shiftBy k n q).map (summandId Z.1 (baseSummand Z u) (baseSummand Z v)) :=
  (summandId_eq_slotEntry _ _ _).symm.trans (summandId_shiftedComplex u v)

/-- A dot on the pairs of stacked summands, as one on the summands of the stack. -/
def stackedSummandDot (Q : ℤ)
    (β : ∀ (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)),
      (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P') ⟶
        (ShiftedDotted.shiftBy k (a + c) (Q + 2)).obj (stackObj P P'))
    (r : ℤ) (t : SharedSummand X Y H r) :
    sharedObj X Y H Q r t ⟶ sharedObj X Y H (Q + 2) r t :=
  (ShiftedDotted.shiftBy k (a + c) Q).map (stackSummandIso t.1).hom ≫ β _ _ ≫
    (ShiftedDotted.shiftBy k (a + c) (Q + 2)).map (stackSummandIso t.1).inv

/-- The entries of a dot of the whole stack. -/
def sharedDotEntry (Q : ℤ)
    (β : ∀ (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)),
      (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P') ⟶
        (ShiftedDotted.shiftBy k (a + c) (Q + 2)).obj (stackObj P P'))
    (r : ℤ) (t t' : SharedSummand X Y H r) :
    sharedObj X Y H Q r t ⟶ sharedObj X Y H (Q + 2) r t' :=
  (ShiftedDotted.shiftBy k (a + c) Q).map ((𝟙 ((X.stack Y).1.X (r - H))) t t') ≫
    stackedSummandDot X Y Q β r t'

/-- The identity of a stack on its summands. -/
theorem stackMap_summandId_eq (r : ℤ) (t t' : AboveIndex (stackFamily X.1 Y.1) r) :
    (𝟙 ((X.stack Y).1.X r)) t t' ≫ (stackSummandIso t'.1).hom =
      (stackSummandIso t.1).hom ≫
        stackMap (summandId X.1 (upperSummand t.1) (upperSummand t'.1))
          (summandId Y.1 (lowerSummand t.1) (lowerSummand t'.1)) := by
  rw [summandId_eq_slotEntry, summandId_eq_slotEntry]
  refine Eq.trans (congrArg (· ≫ _) ?_) (stackHom_summand (𝟙 X.1) (𝟙 Y.1) t t')
  exact (congrArg (fun f : (X.stack Y).1 ⟶ (X.stack Y).1 => f.f r t t') (stackHom_id X Y)).symm

/-- A map of the moved factors with the entries of a dot of the stack. -/
theorem sharedDotEntry_spec {qT qT' : ℤ} (eh : h + h' = H) (eq : q + q' = Q)
    (eq' : qT + qT' = Q + 2)
    {β : ∀ (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)),
      (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P') ⟶
        (ShiftedDotted.shiftBy k (a + c) (Q + 2)).obj (stackObj P P')}
    (f : (X.shift h q).1 ⟶ (X.shift h qT).1) (g : (Y.shift h' q').1 ⟶ (Y.shift h' qT').1)
    (δ : ∀ P, (ShiftedDotted.shiftBy k (b + c) q).obj P ⟶
      (ShiftedDotted.shiftBy k (b + c) qT).obj P)
    (δ' : ∀ P', (ShiftedDotted.shiftBy k (a + b) q').obj P' ⟶
      (ShiftedDotted.shiftBy k (a + b) qT').obj P')
    (hf : ∀ u v, slotEntry (slotHom f) u v = (ShiftedDotted.shiftBy k (b + c) q).map
      (summandId X.1 (baseSummand X u) (baseSummand X v)) ≫ δ _)
    (hg : ∀ u v, slotEntry (slotHom g) u v = (ShiftedDotted.shiftBy k (a + b) q').map
      (summandId Y.1 (baseSummand Y u) (baseSummand Y v)) ≫ δ' _)
    (hβ : ∀ P P', stackMap (δ P) (δ' P') ≫ (splitObjIso eq' P P').hom =
      (splitObjIso eq P P').hom ≫ β P P')
    (r : ℤ) (z : AboveIndex (stackFamily (X.shift h q).1 (Y.shift h' q').1) r)
    (w : AboveIndex (stackFamily (X.shift h qT).1 (Y.shift h' qT').1) r) :
    (stackHom f g).f r z w ≫ (splitSummandIso X Y eh eq' r w).hom =
      (splitSummandIso X Y eh eq r z).hom ≫
        sharedDotEntry X Y Q β r (splitLabel X Y eh r z) (splitLabel X Y eh r w) := by
  refine comp_trans_hom_eq (stackHom_summand f g z w) ?_
  let x := baseUpper X Y z
  let x' := baseUpper X Y w
  let y := baseLower X Y z
  let y' := baseLower X Y w
  let F := ShiftedDotted.shiftBy k (a + c) Q
  let G := ShiftedDotted.shiftBy k (a + c) (Q + 2)
  have step : F.map (stackSummandIso (splitLabel X Y eh r z).1).inv ≫
        sharedDotEntry X Y Q β r (splitLabel X Y eh r z) (splitLabel X Y eh r w) =
      F.map (stackMap (summandId X.1 x x') (summandId Y.1 y y')) ≫ β _ _ ≫
        G.map (stackSummandIso (splitLabel X Y eh r w).1).inv := by
    have core : F.map (stackSummandIso (splitLabel X Y eh r z).1).inv ≫
        F.map ((𝟙 ((X.stack Y).1.X (r - H))) (splitLabel X Y eh r z) (splitLabel X Y eh r w)) ≫
          F.map (stackSummandIso (splitLabel X Y eh r w).1).hom =
        F.map (stackMap (summandId X.1 x x') (summandId Y.1 y y')) :=
      (congrArg (_ ≫ ·) (F.map_comp _ _).symm).trans ((F.map_comp _ _).symm.trans (congrArg F.map
        ((congrArg (_ ≫ ·) (stackMap_summandId_eq X Y (r - H) _ _)).trans
          (Iso.inv_hom_id_assoc _ _))))
    have three : ∀ {A B C D E : ShiftedDotted k (a + c)} {f : A ⟶ B} {g : B ⟶ C} {i : C ⟶ D}
        {u : A ⟶ D} (v : D ⟶ E), f ≫ g ≫ i = u → f ≫ g ≫ i ≫ v = u ≫ v := by
      intro A B C D E f g i u v huv
      rw [← huv, Category.assoc, Category.assoc]
    exact three _ core
  rw [hf, hg]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) step)).symm
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine (congrArg (fun v => (v ≫ _) ≫ _) (stackMap_comp _ _ _ _).symm).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  have n₁ : stackMap ((ShiftedDotted.shiftBy k (b + c) q).map (summandId X.1 x x'))
      ((ShiftedDotted.shiftBy k (a + b) q').map (summandId Y.1 y y')) ≫
      (stackMap (δ _) (δ' _) ≫ (splitObjIso eq' _ _).hom) =
    (splitObjIso eq _ _).hom ≫ F.map (stackMap (summandId X.1 x x') (summandId Y.1 y y')) ≫
      β _ _ := by
    rw [hβ, ← Category.assoc, splitObjIso_naturality, Category.assoc]
  have sq : ∀ {A A₁ B C D : ShiftedDotted k (a + c)} {f : A ⟶ A₁} {g : A₁ ⟶ B} {i : B ⟶ D}
      {u : A ⟶ C} {v : C ⟶ D} (m n : ℤ), (m = n ∨ f = 0 ∧ v = 0) → f ≫ g ≫ i = u ≫ v →
        (f ≫ g) ≫ (m • i) = (n • u) ≫ v := by
    rintro A A₁ B C D f g i u v m n (rfl | ⟨rfl, rfl⟩) hfg
    · rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc, hfg]
    · simp
  refine Eq.trans (sq _ _ ?_ n₁) (Category.assoc _ _ _).symm
  by_cases he : y = y'
  · exact Or.inl (congrArg (fun t : ComplexSummand Y.1 => ((h * (t.1 : ℤ)).negOnePow : ℤ))
      he.symm)
  · have h0 : summandId Y.1 y y' = 0 := dif_neg he
    exact Or.inr ⟨(congrArg (stackMap _) ((congrArg _ h0).trans (Functor.map_zero _ _ _))).trans
        (stackMap_zero_right _),
      (congrArg (· ≫ _) ((congrArg F.map ((congrArg (stackMap _) h0).trans
        (stackMap_zero_right _))).trans (F.map_zero _ _))).trans zero_comp⟩

/-- The dot of the stack at a boundary point, on pairs of summands. -/
theorem sharedDotEntry_boundaryDot (y : Fin (a + c)) (r : ℤ) (t t' : SharedSummand X Y H r) :
    sharedDotEntry X Y Q (fun P P' => (boundaryDot k y Q).app (stackObj P P')) r t t' =
      (movedDot (X.stack Y) y H Q).f r t t' := by
  refine congrArg (_ ≫ ·) ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((boundaryDot k y Q).naturality _)).trans ((Category.assoc _ _ _).trans ?_)))
  exact (congrArg (_ ≫ ·) ((((ShiftedDotted.shiftBy k (a + c) (Q + 2)).mapIso
    (stackSummandIso t'.1))).hom_inv_id)).trans (Category.comp_id _)

variable {X Y}

/-- **A dot at an outer point of the upper factor** is the dot of the stack. -/
theorem stackHom_movedDot_upper (eh : h + h' = H) (eq : q + q' = Q) (eq' : q + 2 + q' = Q + 2)
    {x : Fin (b + c)} {y : Fin (a + c)}
    (hxy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨0, x⟩) :
    stackHom (movedDot X x h q) (𝟙 (Y.shift h' q').1) ≫ (splitShiftIso X Y eh eq').hom =
      (splitShiftIso X Y eh eq).hom ≫ movedDot (X.stack Y) y H Q := by
  symm
  refine isoOfSummandCorrespondence_naturality (T := SharedSummand X Y H)
    (T' := SharedSummand X Y H) (O := sharedObj X Y H Q) (O' := sharedObj X Y H (Q + 2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sharedDotEntry X Y Q fun P P' => (boundaryDot k y Q).app (stackObj P P')) _ _
    (fun r z w => sharedDotEntry_spec X Y eh eq eq' _ _ (fun P => (boundaryDot k x q).app P)
      (fun _ => 𝟙 _) (slotEntry_movedDot X x h q) (fun u v => (slotEntry_id_shift Y h' q' u v).trans
        (Category.comp_id _).symm) (fun P P' => ?_) r z w)
    fun r t t' => ?_
  · obtain ⟨e, he⟩ := forget_upperDot_split (k := k) x eq' P P'
    obtain ⟨e', he'⟩ := forget_splitObjIso (k := k) eq P P'
    exact eq_of_renaming he he' (congrArg (Cob3Dotl.homMk k) (stackDot_dotAt_upper P P' hxy)).symm
  · exact (Category.comp_id _).trans
      ((sharedDotEntry_boundaryDot X Y y r t t').symm.trans (Category.id_comp _).symm)

/-- **A dot at an outer point of the lower factor** is the dot of the stack. -/
theorem stackHom_movedDot_lower (eh : h + h' = H) (eq : q + q' = Q) (eq' : q + (q' + 2) = Q + 2)
    {x : Fin (a + b)} {y : Fin (a + c)}
    (hxy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨1, x⟩) :
    stackHom (𝟙 (X.shift h q).1) (movedDot Y x h' q') ≫ (splitShiftIso X Y eh eq').hom =
      (splitShiftIso X Y eh eq).hom ≫ movedDot (X.stack Y) y H Q := by
  symm
  refine isoOfSummandCorrespondence_naturality (T := SharedSummand X Y H)
    (T' := SharedSummand X Y H) (O := sharedObj X Y H Q) (O' := sharedObj X Y H (Q + 2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sharedDotEntry X Y Q fun P P' => (boundaryDot k y Q).app (stackObj P P')) _ _
    (fun r z w => sharedDotEntry_spec X Y eh eq eq' _ _ (fun _ => 𝟙 _)
      (fun P' => (boundaryDot k x q').app P') (fun u v => (slotEntry_id_shift X h q u v).trans
        (Category.comp_id _).symm) (slotEntry_movedDot Y x h' q') (fun P P' => ?_) r z w)
    fun r t t' => ?_
  · obtain ⟨e, he⟩ := forget_lowerDot_split (k := k) x eq' P P'
    obtain ⟨e', he'⟩ := forget_splitObjIso (k := k) eq P P'
    exact eq_of_renaming he he' (congrArg (Cob3Dotl.homMk k) (stackDot_dotAt_lower P P' hxy)).symm
  · exact (Category.comp_id _).trans
      ((sharedDotEntry_boundaryDot X Y y r t t').symm.trans (Category.id_comp _).symm)

/-- Points joined by the seam carry one dot. -/
theorem stackDot_seam (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b))
    {x : Fin (b + c)} {y : Fin (a + b)}
    (hxy : (stackArcs a b c).pair (Sum.inr ⟨0, x⟩) = Sum.inr ⟨1, y⟩) :
    stackDot (dotAt P.smoothing (Sum.inl x)) (DottedCobordism.id P'.smoothing) =
      stackDot (DottedCobordism.id P.smoothing) (dotAt P'.smoothing (Sum.inl y)) := by
  let O : ∀ i, Smoothing (stackSizes a b c i) := fun i => (stackSlots P P' i).smoothing
  refine (congrArg (stackArcs a b c).dotMap (funext fun j => ?_)).trans
    ((dotMap_dotInHole_congr (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (p := Sum.inl x) (p' := Sum.inl y)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inr ⟨0, x⟩, rfl,
        (congrArg ((stackArcs a b c).endVertex O O) hxy).symm⟩)))).trans
      (congrArg (stackArcs a b c).dotMap (funext fun j => ?_)))
  · match j with
    | ⟨0, _⟩ => exact (dotInHole_self O (0 : Fin 2) (Sum.inl x)).symm
    | ⟨1, _⟩ => exact (dotInHole_of_ne O (show (1 : Fin 2) ≠ 0 by decide) (Sum.inl x)).symm
  · match j with
    | ⟨0, _⟩ => exact dotInHole_of_ne O (show (0 : Fin 2) ≠ 1 by decide) (Sum.inl y)
    | ⟨1, _⟩ => exact dotInHole_self O (1 : Fin 2) (Sum.inl y)

variable {g g' r r' : ℤ}

/-- **At the seam the dot of the upper factor is that of the lower.** -/
theorem stackHom_movedDot_seam (eh : h + h' = H) (eq : q + q' = Q) (eq' : q + 2 + q' = Q + 2)
    (eg : g + g' = H) (er : r + r' = Q) (er' : r + (r' + 2) = Q + 2) {x : Fin (b + c)}
    {y : Fin (a + b)} (hxy : (stackArcs a b c).pair (Sum.inr ⟨0, x⟩) = Sum.inr ⟨1, y⟩) :
    stackHom (movedDot X x h q) (𝟙 (Y.shift h' q').1) ≫
        (reshareShiftIso X Y eh eq' eg er').hom =
      (reshareShiftIso X Y eh eq eg er).hom ≫
        stackHom (𝟙 (X.shift g r).1) (movedDot Y y g' r') := by
  symm
  let β : ∀ (P : ShiftedDotted k (b + c)) (P' : ShiftedDotted k (a + b)),
      (ShiftedDotted.shiftBy k (a + c) Q).obj (stackObj P P') ⟶
        (ShiftedDotted.shiftBy k (a + c) (Q + 2)).obj (stackObj P P') := fun P P' =>
    (splitObjIso eq P P').inv ≫ stackMap ((boundaryDot k x q).app P) (𝟙 _) ≫
      (splitObjIso eq' P P').hom
  refine isoOfSummandCorrespondence_naturality (T := SharedSummand X Y H)
    (T' := SharedSummand X Y H) (O := sharedObj X Y H Q) (O' := sharedObj X Y H (Q + 2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sharedDotEntry X Y Q β) _ _
    (fun i z w => sharedDotEntry_spec X Y eh eq eq' _ _ (fun P => (boundaryDot k x q).app P)
      (fun _ => 𝟙 _) (slotEntry_movedDot X x h q) (fun u v => (slotEntry_id_shift Y h' q' u v).trans
        (Category.comp_id _).symm) (fun P P' => (Iso.hom_inv_id_assoc _ _).symm) i z w)
    (fun i z w => sharedDotEntry_spec X Y eg er er' _ _ (fun _ => 𝟙 _)
      (fun P' => (boundaryDot k y r').app P') (fun u v => (slotEntry_id_shift X g r u v).trans
        (Category.comp_id _).symm) (slotEntry_movedDot Y y g' r') (fun P P' => ?_) i z w)
  obtain ⟨e, he⟩ := forget_lowerDot_split (k := k) y er' P P'
  obtain ⟨e₁, he₁⟩ := forget_splitObjIso (k := k) er P P'
  refine eq_of_renaming he he₁ ?_
  obtain ⟨e₂, he₂⟩ := forget_upperDot_split (k := k) x eq' P P'
  obtain ⟨e₃, he₃⟩ := forget_splitObjIso (k := k) eq P P'
  let F := ShiftedDotted.forget k (a + c)
  have hβ : F.map (splitObjIso eq P P').hom ≫ F.map (β P P') = _ :=
    ((F.map_comp _ _).symm.trans (congrArg F.map (Iso.hom_inv_id_assoc _ _))).trans he₂
  rw [he₃, stackDot_seam P P' hxy] at hβ
  exact (cancel_epi (eqToHom e₂)).1 hβ

/-- A dot of the upper factor, as a class of maps of the shifted stack. -/
def upperDotClass (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (x : Fin (b + c))
    (H Q : ℤ) :
    toHtpy.obj ((X.stack Y).shift H Q).1 ⟶ toHtpy.obj ((X.stack Y).shift H (Q + 2)).1 :=
  toHtpy.map (splitShiftIso X Y (add_zero H) (add_zero Q)).inv ≫
    stackClass (toHtpy.map (movedDot X x H Q)) (toHtpy.map (𝟙 (Y.shift 0 0).1)) ≫
    toHtpy.map (splitShiftIso X Y (add_zero H) (add_zero (Q + 2))).hom

/-- A dot of the lower factor, as a class of maps of the shifted stack. -/
def lowerDotClass (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (x : Fin (a + b))
    (H Q : ℤ) :
    toHtpy.obj ((X.stack Y).shift H Q).1 ⟶ toHtpy.obj ((X.stack Y).shift H (Q + 2)).1 :=
  toHtpy.map (splitShiftIso X Y (zero_add H) (zero_add Q)).inv ≫
    stackClass (toHtpy.map (𝟙 (X.shift 0 0).1)) (toHtpy.map (movedDot Y x H Q)) ≫
    toHtpy.map (splitShiftIso X Y (zero_add H) (zero_add (Q + 2))).hom

/-- At an outer point the class of the upper factor is the dot of the stack. -/
theorem upperDotClass_of_outer {x : Fin (b + c)} {y : Fin (a + c)}
    (hxy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨0, x⟩) (H Q : ℤ) :
    upperDotClass X Y x H Q = toHtpy.map (movedDot (X.stack Y) y H Q) := by
  rw [upperDotClass, stackClass_map, ← Functor.map_comp, ← Functor.map_comp,
    stackHom_movedDot_upper (add_zero H) (add_zero Q) (add_zero (Q + 2)) hxy, Iso.inv_hom_id_assoc]

/-- At an outer point the class of the lower factor is the dot of the stack. -/
theorem lowerDotClass_of_outer {x : Fin (a + b)} {y : Fin (a + c)}
    (hxy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨1, x⟩) (H Q : ℤ) :
    lowerDotClass X Y x H Q = toHtpy.map (movedDot (X.stack Y) y H Q) := by
  rw [lowerDotClass, stackClass_map, ← Functor.map_comp, ← Functor.map_comp,
    stackHom_movedDot_lower (zero_add H) (zero_add Q) (zero_add (Q + 2)) hxy,
    Iso.inv_hom_id_assoc]

/-- **At the seam the classes of the two factors agree.** -/
theorem upperDotClass_eq_lower {x : Fin (b + c)} {y : Fin (a + b)}
    (hxy : (stackArcs a b c).pair (Sum.inr ⟨0, x⟩) = Sum.inr ⟨1, y⟩) (H Q : ℤ) :
    upperDotClass X Y x H Q = lowerDotClass X Y y H Q := by
  have h := stackHom_movedDot_seam (X := X) (Y := Y) (add_zero H) (add_zero Q) (add_zero (Q + 2))
    (zero_add H) (zero_add Q) (zero_add (Q + 2)) hxy
  rw [reshareShiftIso_eq, reshareShiftIso_eq, ← Category.assoc, Iso.comp_inv_eq] at h
  rw [upperDotClass, lowerDotClass, stackClass_map, stackClass_map, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A slide in the upper factor. -/
theorem DotSlides.upperDotClass_eq {x x' : Fin (b + c)} {s : ℤ} (hd : DotSlides X x x' s)
    (H Q : ℤ) : upperDotClass X Y x H Q = s • upperDotClass X Y x' H Q := by
  rw [upperDotClass, upperDotClass, hd H Q,
    show ∀ u v, stackClass (s • u) v = s • stackClass u v from fun u v => map_zsmul
      (AddMonoidHom.mk' (stackClass · v) fun f f' => stackClass_add_left f f' v) s u,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- A slide in the lower factor. -/
theorem DotSlides.lowerDotClass_eq {x x' : Fin (a + b)} {s : ℤ} (hd : DotSlides Y x x' s)
    (H Q : ℤ) : lowerDotClass X Y x H Q = s • lowerDotClass X Y x' H Q := by
  rw [lowerDotClass, lowerDotClass, hd H Q,
    show ∀ u v, stackClass u (s • v) = s • stackClass u v from fun u v => map_zsmul
      (AddMonoidHom.mk' (stackClass u ·) (stackClass_add_right u)) s v,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- **A slide through both factors**: along the lower one to the seam and along the upper one. -/
theorem DotSlides.stack_through {y m : Fin (a + b)} {m' x : Fin (b + c)} {s t : ℤ}
    {y₀ x₀ : Fin (a + c)} (hY : DotSlides Y y m s) (hX : DotSlides X m' x t)
    (hm : (stackArcs a b c).pair (Sum.inr ⟨0, m'⟩) = Sum.inr ⟨1, m⟩)
    (hy : (stackArcs a b c).pair (Sum.inl y₀) = Sum.inr ⟨1, y⟩)
    (hx : (stackArcs a b c).pair (Sum.inl x₀) = Sum.inr ⟨0, x⟩) :
    DotSlides (X.stack Y) y₀ x₀ (s * t) := fun H Q => by
  rw [← lowerDotClass_of_outer hy H Q, ← upperDotClass_of_outer hx H Q, hY.lowerDotClass_eq H Q,
    ← upperDotClass_eq_lower hm H Q, hX.upperDotClass_eq H Q, smul_smul]

/-- A slide along the upper factor alone. -/
theorem DotSlides.stack_upper {x x' : Fin (b + c)} {s : ℤ} {y y' : Fin (a + c)}
    (hX : DotSlides X x x' s) (hy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨0, x⟩)
    (hy' : (stackArcs a b c).pair (Sum.inl y') = Sum.inr ⟨0, x'⟩) :
    DotSlides (X.stack Y) y y' s := fun H Q => by
  rw [← upperDotClass_of_outer hy H Q, ← upperDotClass_of_outer hy' H Q, hX.upperDotClass_eq H Q]

/-- A slide along the lower factor alone. -/
theorem DotSlides.stack_lower {x x' : Fin (a + b)} {s : ℤ} {y y' : Fin (a + c)}
    (hY : DotSlides Y x x' s) (hy : (stackArcs a b c).pair (Sum.inl y) = Sum.inr ⟨1, x⟩)
    (hy' : (stackArcs a b c).pair (Sum.inl y') = Sum.inr ⟨1, x'⟩) :
    DotSlides (X.stack Y) y y' s := fun H Q => by
  rw [← lowerDotClass_of_outer hy H Q, ← lowerDotClass_of_outer hy' H Q, hY.lowerDotClass_eq H Q]

/-- Isomorphic complexes have the same slides. -/
theorem DotSlides.of_iso {n : ℕ} {Z Z' : TangleKom k n} (e : Z.1 ≅ Z'.1) {x y : Fin n} {s : ℤ}
    (hd : DotSlides Z x y s) : DotSlides Z' x y s := by
  intro h q
  have nat : ∀ w, (shiftMapIso e h q).hom ≫ movedDot Z' w h q =
      movedDot Z w h q ≫ (shiftMapIso e h (q + 2)).hom := fun w =>
    HomologicalComplex.hom_ext _ _ fun r => (matNatTrans (boundaryDot k w q)).naturality _
  rw [← cancel_epi (toHtpy.map (shiftMapIso e h q).hom), Preadditive.comp_zsmul,
    ← Functor.map_comp, ← Functor.map_comp, nat, nat, Functor.map_comp, Functor.map_comp, hd h q,
    Preadditive.zsmul_comp]

open TemperleyLiebB (Diagram)

/-- On shifted straight strands below, every point of the complex is a point of the stack. -/
theorem upperDotClass_straight (X : TangleKom k (b + c)) (h₀ q₀ : ℤ) (x : Fin (b + c))
    (H Q : ℤ) :
    upperDotClass X (shiftedStraightKom k b h₀ q₀) x H Q =
      toHtpy.map (movedDot (X.stack (shiftedStraightKom k b h₀ q₀)) x H Q) := by
  by_cases hx : (x : ℕ) < b
  swap
  · refine upperDotClass_of_outer ?_ H Q
    refine (dif_neg hx).trans (congrArg (fun z : Fin (stackSizes b b c 0) =>
      (Sum.inr ⟨0, z⟩ : ArcEnd (Fin 2) (stackSizes b b c) (b + c))) (Fin.ext ?_))
    change b + ((x : ℕ) - b) = x
    omega
  let j : Fin b := ⟨x, hx⟩
  have hv : (boundaryEquiv b b (Sum.inr j) : ℕ) = b + (b - (x + 1)) := by
    rw [val_boundaryEquiv]
    simp [TemperleyLiebB.boundaryPos, j]
    omega
  have hseam : (stackArcs b b c).pair (Sum.inr ⟨0, x⟩) =
      Sum.inr ⟨1, boundaryEquiv b b (Sum.inr j)⟩ :=
    (dif_pos hx).trans (congrArg (fun z : Fin (stackSizes b b c 1) =>
      (Sum.inr ⟨1, z⟩ : ArcEnd (Fin 2) (stackSizes b b c) (b + c))) (Fin.ext (by
        change b + (b - 1 - (x : ℕ)) = _
        rw [hv]
        omega)))
  have hs : DotSlides (shiftedStraightKom k b h₀ q₀) (boundaryEquiv b b (Sum.inl j))
      (boundaryEquiv b b (Sum.inr j)) 1 :=
    dotSlides_ofDiagram (Diagram.id b) h₀ q₀ (Sum.inl j)
  rw [upperDotClass_eq_lower hseam H Q,
    (hs.symm (one_mul 1)).lowerDotClass_eq H Q, one_smul]
  exact lowerDotClass_of_outer ((dif_pos hx).trans (congrArg
    (fun z : Fin (stackSizes b b c 1) =>
      (Sum.inr ⟨1, z⟩ : ArcEnd (Fin 2) (stackSizes b b c) (b + c))) (Fin.ext rfl))) H Q

/-- **A moved complex has the same slides.** -/
theorem DotSlides.shift {X : TangleKom k (b + c)} {x y : Fin (b + c)} {s : ℤ}
    (hd : DotSlides X x y s) (h₀ q₀ : ℤ) : DotSlides (X.shift h₀ q₀) x y s :=
  DotSlides.of_iso (Z := X.stack (shiftedStraightKom k b h₀ q₀)) (belowShiftIso X h₀ q₀)
    fun H Q => by
      rw [← upperDotClass_straight X h₀ q₀ x H Q, ← upperDotClass_straight X h₀ q₀ y H Q,
        hd.upperDotClass_eq H Q]

end FoamCat

end
