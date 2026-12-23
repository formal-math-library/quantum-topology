/-
Canonical classes of planar stages whiskered with planar stages.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarArrows

/-!
# Canonical classes beside planar stages

A stack of two maps of smoothings vanishes as a class only if it vanishes as a map.  So a
canonical class stays nonzero under whiskering with a planar stage as soon as the two longer
words are still apart in the greatest degree, for example when neither closes a circle.

## Main results

* `FoamCat.map_stackHom_oneSummand_ne_zero`: stacks of maps of smoothings.
* `FoamCat.topClass_whiskerRight_ne_zero`, `FoamCat.whiskerLeft_topClass_ne_zero`: whiskers.
-/

open CategoryTheory Limits BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k]

/-- **A stack of maps of smoothings that is not zero is not zero as a class.** -/
theorem map_stackHom_oneSummand_ne_zero {a b c : ℕ} {P P' : ShiftedDotted k (b + c)}
    {Q Q' : ShiftedDotted k (a + b)} {f : P ⟶ P'} {g : Q ⟶ Q'} (r r' : ℤ)
    (h : stackMap f g ≠ 0) :
    toHtpy.map (stackHom (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
      (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g)) ≠ 0 := by
  classical
  intro e
  obtain ⟨i⟩ : Nonempty (((summandKom r P).stack (summandKom r' Q)).1 ≅
      oneSummand (ComplexShape.up ℤ) (r + r') (stackObj P Q)) :=
    nonempty_stack_oneSummand (Or.inl rfl) r r' P Q
  obtain ⟨i'⟩ : Nonempty (((summandKom r P').stack (summandKom r' Q')).1 ≅
      oneSummand (ComplexShape.up ℤ) (r + r') (stackObj P' Q')) :=
    nonempty_stack_oneSummand (Or.inl rfl) r r' P' Q'
  set F := stackHom (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
    (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g)
  obtain ⟨φ, hφ⟩ : ∃ φ, i.inv ≫ F ≫ i'.hom = oneSummandHom (r + r') φ := by
    refine ⟨(i.inv ≫ F ≫ i'.hom).f (r + r') ⟨rfl⟩ ⟨rfl⟩,
      HomologicalComplex.hom_ext _ _ fun p => funext fun x => funext fun y => ?_⟩
    obtain rfl : p = r + r' := x.down
    rfl
  have hφ0 : φ = 0 := (map_oneSummandHom_bijective (r + r')).1 (by
    refine (congrArg toHtpy.map hφ).symm.trans ?_
    rw [toHtpy.map_comp, toHtpy.map_comp, show toHtpy.map F = 0 from e, zero_comp, comp_zero]
    exact ((congrArg toHtpy.map (HomologicalComplex.hom_ext (oneSummandHom _ _) 0 fun _ =>
      rfl)).trans (toHtpy.map_zero _ _)).symm)
  have hF : F = 0 := by
    rw [← cancel_epi i.inv, ← cancel_mono i'.hom, Category.assoc, hφ, hφ0, comp_zero, zero_comp]
    exact HomologicalComplex.hom_ext _ _ fun _ => rfl
  -- the summands in degree `r + r'` are there, as the maps are not zero
  have hz : ∀ {O : ShiftedDotted k (b + c)} {O₁ : ShiftedDotted k (a + b)},
      (𝟙 (stackObj O O₁) ≠ 0) →
      ∃ z : AboveIndex (stackFamily (summandKom r O).1 (summandKom r' O₁).1) (r + r'),
        ((upperSummand z.1).1 : ℤ) = r ∧ ((lowerSummand z.1).1 : ℤ) = r' := by
    intro O O₁ hne
    refine ⟨⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨r, fun hz => hne (id_stackObj_eq_zero (Or.inl
          (id_eq_zero_of_isZero r O hz)))⟩, ⟨rfl⟩⟩
      | ⟨1, _⟩ => ⟨⟨r', fun hz => hne (id_stackObj_eq_zero (Or.inr
          (id_eq_zero_of_isZero r' O₁ hz)))⟩, ⟨rfl⟩⟩, Fin.sum_univ_two _⟩, rfl, rfl⟩
  obtain ⟨z, hz₀, hz₁⟩ := hz (O := P) (O₁ := Q) fun h0 => h (by
    rw [← Category.id_comp (stackMap f g), h0, zero_comp])
  obtain ⟨w, hw₀, hw₁⟩ := hz (O := P') (O₁ := Q') fun h0 => h (by
    rw [← Category.comp_id (stackMap f g), h0, comp_zero])
  have hs := stackHom_summand (X := summandKom r P) (X' := summandKom r P')
    (Y := summandKom r' Q) (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g) z w
  have hslot : ∀ {N : ℕ} {t : ℤ} {A A' : ShiftedDotted k N} (u : A ⟶ A')
      (x : ComplexSummand (oneSummand (ComplexShape.up ℤ) t A))
      (x' : ComplexSummand (oneSummand (ComplexShape.up ℤ) t A')),
      (x.1 : ℤ) = t → (x'.1 : ℤ) = t →
        slotEntry (slotHom (oneSummandHom (c := ComplexShape.up ℤ) t u)) x x' = u := by
    rintro N t A A' u ⟨⟨p, _⟩, x⟩ ⟨⟨p', _⟩, x'⟩ h₁ h₂
    simp only at h₁ h₂
    subst h₁ h₂
    exact congrFun (congrFun (slotHom_self _ _) x) x'
  rw [hslot f _ _ hz₀ hw₀, hslot g _ _ hz₁ hw₁] at hs
  refine h ?_
  refine (cancel_epi (stackSummandIso z.1).hom).1 ((hs.symm.trans ?_).trans comp_zero.symm)
  exact (congrArg (· ≫ _) (show F.f (r + r') z w = 0 by rw [hF]; rfl)).trans zero_comp

variable {n b c : ℕ} {w w' p : List PlanarPiece} [Nontrivial k]

/-- In a longer word without circles neither part has one, and the seam closes none. -/
theorem isEmpty_loop_of_append {D : Diagram n c} (hw : IsPlanarWord n b w)
    (hp : IsPlanarWord b c p) (h : HasSmoothing k n (w ++ p) D 0) :
    IsEmpty (planarSmoothing k hw).Loop ∧ IsEmpty (planarSmoothing k hp).Loop ∧
      (planarSmoothing k hw).toDiagram.loops
        ((planarSmoothing k hp).toDiagram (m := b) (n := c)) = 0 := by
  obtain ⟨-, e⟩ :=
    h.unique ((hasSmoothing_planarSmoothing hw).append (hasSmoothing_planarSmoothing hp))
  exact ⟨Fintype.card_eq_zero_iff.1 (show (planarSmoothing k hw).loopCount = 0 by omega),
    Fintype.card_eq_zero_iff.1 (show (planarSmoothing k hp).loopCount = 0 by omega), by omega⟩

/-- A stack of two smoothings without circles and seams has none. -/
theorem card_loop_stackObj (hw : IsPlanarWord n b w) (hp : IsPlanarWord b c p)
    {D : Diagram n c} (h : HasSmoothing k n (w ++ p) D 0) (q t : ℤ) :
    Fintype.card (stackObj (planarObj k hp t) (planarObj k hw q)).smoothing.Loop = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := isEmpty_loop_of_append hw hp h
  have := loopCount_stackObj (planarObj k hp t) (planarObj k hw q)
  rw [show (planarObj k hp t).smoothing.loopCount = 0 from Fintype.card_eq_zero_iff.2 h₂,
    show (planarObj k hw q).smoothing.loopCount = 0 from Fintype.card_eq_zero_iff.2 h₁] at this
  exact this.trans ((Nat.zero_add _).trans h₃)

/-- **A canonical class below a planar stage is not zero** when the longer words close no
circle and the degree is at least that of a saddle. -/
theorem topClass_whiskerRight_ne_zero {hw : IsPlanarWord n b w} {hw' : IsPlanarWord n b w'}
    (hp : IsPlanarWord b c p) (h h' : ℤ) {q q' t : ℤ}
    (ht : IsTopPair (planarObj k hw q) (planarObj k hw' q')) {D D' : Diagram n c}
    (hs : HasSmoothing k n (w ++ p) D 0) (hs' : HasSmoothing k n (w' ++ p) D' 0)
    (hq : -1 ≤ q - q') :
    topClass h ht ▷ towerArrow k b [(h', t, p)] hp.after ≠ 0 := by
  intro e
  have hE := (isEmpty_loop_of_append hw hp hs).2.1
  have : IsEmpty (planarObj k hp t).smoothing.Loop := hE
  have hP : IsTopPair (planarObj k hp t) (planarObj k hp t) :=
    isTopPair_planarObj (hasSmoothing_planarSmoothing hp) (hasSmoothing_planarSmoothing hp)
      (isApart_birth _ _ _) (by
        rw [show (planarSmoothing k hp).loopCount = 0 from Fintype.card_eq_zero_iff.2 hE]
        simp)
  obtain ⟨htt, hst⟩ := topMap_stack_of_loops_le hP ht (by
    rw [card_loop_stackObj hw hp hs, card_loop_stackObj hw' hp hs', shift_stackObj,
      shift_stackObj]
    simp only [ShiftedDotted.shift_of]
    omega)
  refine map_stackHom_oneSummand_ne_zero h' h (hst ▸ topMap_ne_zero htt) ?_
  rw [topMap_self]
  let i := planarStageIso (k := k) hp h' t
  have e' : (planarStageIso (k := k) hw h q).inv ▷ _ ≫
      (topClass h ht ▷ towerArrow k b [(h', t, p)] hp.after) ≫
        (planarStageIso (k := k) hw' h q').hom ▷ _ = 0 := by
    rw [e, zero_comp, comp_zero]
  simp only [topClass, stageClass, ← comp_whiskerRight, Category.assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id] at e'
  have e'' := congrArg (fun u => _ ◁ i.inv ≫ u ≫ _ ◁ i.hom) e'
  simp only [zero_comp, comp_zero] at e''
  rw [← whisker_exchange, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp] at e''
  rw [oneSummandHom_id]
  exact ((congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)).symm.trans e''

/-- **A canonical class above a planar stage is not zero** when the longer words close no
circle and the degree is at least that of a saddle. -/
theorem whiskerLeft_topClass_ne_zero {v v' : List PlanarPiece} {hv : IsPlanarWord b c v}
    {hv' : IsPlanarWord b c v'} (hp : IsPlanarWord n b p) (h h' : ℤ) {q q' t : ℤ}
    (ht : IsTopPair (planarObj k hv q) (planarObj k hv' q')) {D D' : Diagram n c}
    (hs : HasSmoothing k n (p ++ v) D 0) (hs' : HasSmoothing k n (p ++ v') D' 0)
    (hq : -1 ≤ q - q') :
    towerArrow k n [(h', t, p)] hp.after ◁ topClass h ht ≠ 0 := by
  intro e
  have hE := (isEmpty_loop_of_append hp hv hs).1
  have : IsEmpty (planarObj k hp t).smoothing.Loop := hE
  have hP : IsTopPair (planarObj k hp t) (planarObj k hp t) :=
    isTopPair_planarObj (hasSmoothing_planarSmoothing hp) (hasSmoothing_planarSmoothing hp)
      (isApart_birth _ _ _) (by
        rw [show (planarSmoothing k hp).loopCount = 0 from Fintype.card_eq_zero_iff.2 hE]
        simp)
  obtain ⟨htt, hst⟩ := topMap_stack_of_loops_le ht hP (by
    rw [card_loop_stackObj hp hv hs, card_loop_stackObj hp hv' hs', shift_stackObj,
      shift_stackObj]
    simp only [ShiftedDotted.shift_of]
    omega)
  refine map_stackHom_oneSummand_ne_zero h h' (hst ▸ topMap_ne_zero htt) ?_
  rw [topMap_self]
  let i := planarStageIso (k := k) hp h' t
  have e' : _ ◁ (planarStageIso (k := k) hv h q).inv ≫
      (towerArrow k n [(h', t, p)] hp.after ◁ topClass h ht) ≫
        _ ◁ (planarStageIso (k := k) hv' h q').hom = 0 := by
    rw [e, zero_comp, comp_zero]
  simp only [topClass, stageClass, ← whiskerLeft_comp, Category.assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, Category.comp_id] at e'
  have e'' := congrArg (fun u => i.inv ▷ _ ≫ u ≫ i.hom ▷ _) e'
  simp only [zero_comp, comp_zero] at e''
  rw [whisker_exchange, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp] at e''
  rw [oneSummandHom_id]
  exact ((congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)).symm.trans e''

end FoamCat

end
