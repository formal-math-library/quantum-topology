/-
Dots on all circles of a closed stack of two smoothings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.FoamCategories.Kirby.DottedSlide
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamCircle
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.SeamLoops

/-!
# Dots on different circles of a closed stack

Disks are born under the circles of a closed stack, and the upper smoothing gets dots at points of
the seam on different circles.  These are disks with one dot or none, so they are not zero.

## Main definitions

* `FoamCat.upperDots`: dots of a smoothing at some of its lower points.

## Main results

* `FoamCat.exists_comp_stackMap_ne_zero`: the dots do not vanish on the stack.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- Disks with one more dot. -/
theorem dotDisks_comp_dotAt {O₀ O' : Smoothing 0} [IsEmpty O₀.Loop]
    (T : Finset O'.Loop) {l : O'.Loop} (hl : l ∉ T) :
    (DottedCobordism.dotDisks O₀ O' T).comp (dotAt O' (.inr (.inl l))) =
      DottedCobordism.dotDisks O₀ O' (insert l T) := by
  rw [comp_dotAt]
  refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) rfl
  rcases x with i | m | m
  · exact i.elim0
  · exact isEmptyElim m
  · have e := DottedCobordism.dotDisks_rel (O₀ := O₀) T (.inr (.inr l)) (.inr (.inr m))
    refine (congrArg (_ + ·) (if_congr e rfl rfl)).trans ?_
    change (if m ∈ T then 1 else 0) + _ = if m ∈ insert l T then 1 else 0
    by_cases h : m = l
    · subst h
      simp [hl]
    · simp [h, Ne.symm h]

variable {k : Type} [CommRing k] {b : ℕ}

/-- Dots of a smoothing at some of its lower points. -/
def upperDots (O : Smoothing (b + 0)) (L : List (Fin b)) : DottedCobordism O O :=
  L.foldr (fun i C => (dotAt O (.inl (boundaryEquiv b 0 (.inl i)))).comp C) (DottedCobordism.id O)

/-- Disks under a closed stack with dots at points of the seam on different circles are disks with
one dot or none. -/
theorem exists_dotDisks_comp_upperDots (X : ShiftedDotted k (b + 0)) (Y : ShiftedDotted k (0 + b))
    {O₀ : Smoothing 0} [IsEmpty O₀.Loop] : ∀ (L : List (Fin b))
      (T : Finset (stackObj X Y).smoothing.Loop), (L.map (seamLoop X Y)).Nodup →
      (∀ i ∈ L, seamLoop X Y i ∉ T) → ∃ T', (DottedCobordism.dotDisks O₀
          (stackObj X Y).smoothing T).comp (stackDot (upperDots X.smoothing L)
            (DottedCobordism.id Y.smoothing)) =
        DottedCobordism.dotDisks O₀ (stackObj X Y).smoothing T'
  | [], T, _, _ => ⟨T, (congrArg _ (stackDot_id X Y)).trans (DottedCobordism.comp_id _)⟩
  | i :: L, T, hL, hT => by
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨T', h⟩ := exists_dotDisks_comp_upperDots X Y (O₀ := O₀) L (insert (seamLoop X Y i) T) hL
      fun j hj hm => by
        rcases Finset.mem_insert.1 hm with e | hm
        · exact hi (e ▸ List.mem_map_of_mem hj)
        · exact hT j (List.mem_cons_of_mem _ hj) hm
    refine ⟨T', Eq.trans ?_ h⟩
    rw [← dotDisks_comp_dotAt T (hT i (List.mem_cons_self ..)), DottedCobordism.comp_assoc,
      ← stackDot_seamLoop]
    refine congrArg _ (Eq.trans ?_ (stackDot_comp _ _ _ _).symm)
    exact congrArg (stackDot _) (DottedCobordism.id_comp _).symm

/-- A composite that vanishes with a renaming at its end vanishes. -/
theorem comp_eq_zero_of_eqToHom {C : Type*} [Category C] [Preadditive C] {A B D D' : C} {u : A ⟶ B}
    {v : B ⟶ D} {w : B ⟶ D'} {e : D = D'} (hw : w = v ≫ eqToHom e) (h : u ≫ w = 0) : u ≫ v = 0 := by
  subst e hw
  simpa using h

/-- **Dots on different circles of a closed stack** do not kill the disks that are born there. -/
theorem exists_comp_stackMap_ne_zero [Nontrivial k] {O : Smoothing (b + 0)} {q q' : ℤ}
    {φ : ShiftedDotted.of k O q ⟶ ShiftedDotted.of k O q'} {L : List (Fin b)}
    (hφ : φ.hom = Cob3Dotl.homMk k (upperDots O L)) (Y : ShiftedDotted k (0 + b))
    (hL : (L.map (seamLoop (ShiftedDotted.of k O q) Y)).Nodup) {s : ℤ}
    (hs : s = q + Y.shift + (stackObj (ShiftedDotted.of k O q) Y).smoothing.loopCount) :
    ∃ u : ShiftedDotted.emptyShifted k s ⟶ stackObj (ShiftedDotted.of k O q) Y,
      u ≫ stackMap φ (𝟙 Y) ≠ 0 := by
  let X := ShiftedDotted.of k O q
  let O₀ := Smoothing.circles 0
  have hdeg : (DottedCobordism.dotDisks O₀ (stackObj X Y).smoothing ∅).deg =
      s - (stackObj X Y).shift := by
    rw [DottedCobordism.deg_dotDisks, shift_stackObj, hs]
    simp only [Smoothing.stateDegree, Finset.card_empty, X, ShiftedDotted.shift_of,
      Smoothing.loopCount]
    ring
  let u : ShiftedDotted.emptyShifted k s ⟶ stackObj X Y :=
    ShiftedDotted.homMk k
      (Cob3Dotl.homMk k (DottedCobordism.dotDisks O₀ (stackObj X Y).smoothing ∅))
      (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ hdeg)
  refine ⟨u, fun h => ?_⟩
  obtain ⟨T, hT⟩ := exists_dotDisks_comp_upperDots X Y (O₀ := O₀) L ∅ hL
    fun _ _ => Finset.notMem_empty _
  have hF : (fun z => (stackSlots X Y z).smoothing) =
      fun z => (stackSlots (ShiftedDotted.of k O q') Y z).smoothing :=
    funext fun z => match z with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  have h1 := (stackMap_hom_of_eq (g := 𝟙 Y) hφ (Cob3Dotl.homMk_id k Y.smoothing).symm).trans
    (homMk_dotMap_of_eq (C₀ := slotsCob (X := X) (X' := X) (Y := Y) (Y' := Y) (upperDots O L)
      (DottedCobordism.id Y.smoothing)) _ hF fun z => match z with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl)
  refine (dottedDisksBasis k O₀ (stackObj X Y).smoothing).ne_zero T ?_
  rw [dottedDisksBasis_apply, ← hT]
  exact (Cob3Dotl.homMk_comp k _ _).symm.trans (comp_eq_zero_of_eqToHom (C := Cob3Dotl k (0 + 0))
    (u := Cob3Dotl.homMk k (DottedCobordism.dotDisks O₀ (stackObj X Y).smoothing ∅)) h1
    (congrArg InducedWideCategory.Hom.hom h))

/-- The same for the complexes of the two smoothings up to homotopy. -/
theorem exists_comp_map_stackHom_ne_zero [Nontrivial k] {O : Smoothing (b + 0)} {q q' : ℤ}
    {φ : ShiftedDotted.of k O q ⟶ ShiftedDotted.of k O q'} {L : List (Fin b)}
    (hφ : φ.hom = Cob3Dotl.homMk k (upperDots O L)) (Y : ShiftedDotted k (0 + b))
    (hL : (L.map (seamLoop (ShiftedDotted.of k O q) Y)).Nodup) {s : ℤ}
    (hs : s = q + Y.shift + (stackObj (ShiftedDotted.of k O q) Y).smoothing.loopCount) (r r' : ℤ) :
    ∃ u : toHtpy.obj (summandKom (r + r') (ShiftedDotted.emptyShifted k s)).1 ⟶
        toHtpy.obj ((summandKom r (ShiftedDotted.of k O q)).stack (summandKom r' Y)).1,
      u ≫ toHtpy.map (stackHom (X := summandKom r (ShiftedDotted.of k O q))
        (X' := summandKom r (ShiftedDotted.of k O q')) (Y := summandKom r' Y)
        (Y' := summandKom r' Y) (oneSummandHom r φ) (𝟙 _)) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_comp_stackMap_ne_zero hφ Y hL hs
  obtain ⟨i, i', hi⟩ := exists_conj_stackHom φ (𝟙 Y) r r'
    (fun h => hu (by rw [← Category.id_comp (stackMap φ (𝟙 Y)), h]; simp))
    (fun h => hu (by rw [← Category.comp_id (stackMap φ (𝟙 Y)), h]; simp))
  refine ⟨toHtpy.map (oneSummandHom (r + r') u) ≫ i.inv, fun h => hu ?_⟩
  rw [← oneSummandHom_id, hi, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← toHtpy.map_comp] at h
  have h' := congrArg (· ≫ i'.hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Limits.zero_comp] at h'
  refine (map_oneSummandHom_bijective (r + r')).1 (Eq.trans (congrArg toHtpy.map ?_) (h'.trans ?_))
  · exact HomologicalComplex.hom_ext _ _ fun p => funext fun x => funext fun z =>
      (Fintype.sum_subsingleton (fun _ : PLift (p = r + r') => u ≫ stackMap φ (𝟙 Y)) x).symm
  · exact ((congrArg toHtpy.map (HomologicalComplex.hom_ext _ 0 fun _ => rfl)).trans
      (toHtpy.map_zero _ _)).symm

end FoamCat

end
