import Canon.Lemmas.LatticeConjectures.Modular.SheetCombing
import Canon.Lemmas.LatticeConjectures.Modular.VisitWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitPoints

/-!
# The two ends of a visit in the bundles of the darts

At a dart a visit has its exit, its entry or nothing, each a word of at most one point in one of
the sheets. Combing them into the bundle of the visit is putting each in its sheet and
interleaving the two, the exit over in the top sheet and under in the bottom one. At a splitting
vertex these words are the bundles of a string that enters and leaves there.

## Main definitions

* `LatticeConjectures.Modular.sheetIso`: a word of at most one point in the sheets.
* `LatticeConjectures.Modular.exitIso`, `LatticeConjectures.Modular.entryIso`: the bundles of a
  string at a splitting vertex as words of points.

## Main results

* `LatticeConjectures.Modular.splits_endSheets`.
* `LatticeConjectures.Modular.combedVisit_eq`.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

section Sheets

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) {α : Type*}
  (pt : α → M × Bool) (over : α → Bool) {w : List α}

/-- The points of a word in each of two sheets. -/
def sheetsOf (w : List α) (top : Bool) : List α := w.filter fun x => over x == top

/-- A word of at most one point is the word of its two sheets. -/
theorem sheetsOf_append (h : w.length ≤ 1) :
    sheetsOf over w false ++ sheetsOf over w true = w := by
  rcases w with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · cases hx : over x <;> simp [sheetsOf, hx]
  · simp at h

/-- A word of at most one point in the sheets. -/
noncomputable def sheetIso (h : w.length ≤ 1) :
    pointsObj T pt w ≅ wordBundle T pt (sheetsOf over w) :=
  eqToIso (congrArg (pointsObj T pt) (sheetsOf_append over h).symm) ≪≫ appendIso _ _ _

/-- A word of at most one point is combed into itself by nothing. -/
theorem IsCombing.of_length_le_one [BraidedCategory T.Obj] (h : w.length ≤ 1) {v : List α}
    (e : w = v) :
    IsCombing (fun a => pointObj T (pt a)) over w v
      (eqToHom (congrArg (pointsObj T pt) e)) := by
  subst e
  rcases w with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact .nil
  · have h' := (IsCombing.nil (obj := fun a => pointObj T (pt a)) (over := over)).cons x
      (IsInsertion.head (x := x) [])
    convert h' using 1
    simp only [MonoidalCategory.whiskerLeft_id, eqToHom_refl]
    exact (Category.comp_id _).symm
  · simp at h

end Sheets

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {p : P} {dir : E → D}

/-- The exit of a visit at a dart in its sheet. -/
noncomputable abbrev exitSheets (dir : E → D) (p : P) (d : D) (i : ℕ) :
    Bool → List (Γ.SidePoint L.mid L.corner) :=
  sheetsOf (fun x => x.2.2.1) (exitWord L dir p d i)

/-- The entry of a visit at a dart in its sheet. -/
noncomputable abbrev entrySheets (dir : E → D) (p : P) (d : D) (i : ℕ) :
    Bool → List (Γ.SidePoint L.mid L.corner) :=
  sheetsOf (fun x => x.2.2.1) (entryWord L dir p d i)

/-- A visit leaves at a dart once at most. -/
theorem length_exitWord_le (d : D) (i : ℕ) : (exitWord L dir p d i).length ≤ 1 := by
  unfold exitWord
  split_ifs <;> simp

/-- A visit enters at a dart once at most. -/
theorem length_entryWord_le (d : D) (i : ℕ) : (entryWord L dir p d i).length ≤ 1 := by
  unfold entryWord
  split_ifs <;> simp

/-- An entry arrives. -/
theorem pointLabel_entryPoint {S : Type*} (σ : P → S) {i : ℕ} :
    pointLabel L σ (L.entryPoint p i) = (σ p, false) := by
  have h : EntersAt L.chord joinPoint L.start p (L.entryPoint p i) :=
    L.entersAt_iff_mem_loop.2 (L.entryPoint_mem_loop p i)
  have hp : pointCurve L (L.entryPoint p i) = p := eq_pointCurve (Or.inl h)
  refine Prod.ext (congrArg σ hp) ?_
  simp only [pointLabel, isExit, hp, decide_eq_false_iff_not]
  exact L.isCurveFamily.not_entersAt_chord h

/-- An exit departs. -/
theorem pointLabel_exitPoint {S : Type*} (σ : P → S) {i : ℕ} :
    pointLabel L σ (L.exitPoint (L.entryPoint p i)) = (σ p, true) := by
  have h : EntersAt L.chord joinPoint L.start p (L.chord (L.exitPoint (L.entryPoint p i))) := by
    rw [PlaquetteCurves.exitPoint, L.chord_chord]
    exact L.entersAt_iff_mem_loop.2 (L.iterate_next_mem_loop (L.entryPoint_mem_loop p i) _)
  have hp : pointCurve L (L.exitPoint (L.entryPoint p i)) = p := eq_pointCurve (Or.inr h)
  refine Prod.ext (congrArg σ hp) ?_
  simp only [pointLabel, isExit, hp, decide_eq_true_eq]
  exact h

section Combing

variable {L} (hdir : Γ.IsBranching dir) {d : D} {i : ℕ} (hi : i < L.visitCount p)
include hdir hi

open Classical in
/-- **The bundle of a visit at a dart splits** into the exit and the entry, each in its sheet. -/
theorem splits_endSheets (top : Bool) :
    Splits (exitSheets L dir p d i top) (entrySheets L dir p d i top)
      (visitWords L p dir d i top) := by
  have key : ∀ {l₁ l₂ : List (Γ.SidePoint L.mid L.corner)}, l₁.length ≤ 1 → l₁.Perm l₂ →
      l₁ = l₂ := by
    rintro (_ | ⟨a, _ | _⟩) l₂ hl h
    · exact (List.nil_perm.1 h).symm
    · exact (List.perm_singleton.1 h.symm).symm
    · simp at hl
  have hnd := nodup_visitWords (d := d) hdir hi
  obtain ⟨hne, hnn, hdisj⟩ := List.nodup_append.1 ((perm_visitWords hdir hi).nodup_iff.2 hnd)
  have hw : (visitWords L p dir d i top).Nodup := by
    cases top
    exacts [(List.nodup_append.1 hnd).1, (List.nodup_append.1 hnd).2.1]
  refine ⟨fun x => decide (x ∈ exitWord L dir p d i), ?_, ?_⟩
  · refine key ((List.length_filter_le _ _).trans (length_exitWord_le L d i))
      ((List.perm_ext_iff_of_nodup (hne.filter _) (hw.filter _)).2 fun x => ?_)
    simp only [List.mem_filter, beq_iff_eq, decide_eq_true_eq, List.mem_append,
      mem_visitWords_iff hdir hi]
    tauto
  · refine key ((List.length_filter_le _ _).trans (length_entryWord_le L d i))
      ((List.perm_ext_iff_of_nodup (hnn.filter _) (hw.filter _)).2 fun x => ?_)
    simp only [List.mem_filter, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      List.mem_append, mem_visitWords_iff hdir hi]
    have h' : x ∈ entryWord L dir p d i → x ∉ exitWord L dir p d i :=
      fun h h0 => hdisj x h0 x h rfl
    tauto

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)
  (B : T.Braiding) (L)

open Classical in
/-- **Combing a visit at a dart** is putting the exit and the entry each in its sheet and
interleaving the two bundles. -/
theorem combedVisit_eq :
    combedVisit L hdir hi T lab B (d := d) =
      ((sheetIso T (pointLabel L lab) (fun x => x.2.2.1) (length_exitWord_le L d i)).hom ⊗ₘ
        (sheetIso T (pointLabel L lab) (fun x => x.2.2.1) (length_entryWord_le L d i)).hom) ≫
        bundleShuffle B (pointLabel L lab) (exitSheets L dir p d i) (entrySheets L dir p d i)
          (visitWords L p dir d i) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hs := splits_endSheets (d := d) hdir hi
  have hmem : ∀ top, ∀ x ∈ exitSheets L dir p d i top, x.2.2.1 = top := fun top x hx => by
    simpa using (List.mem_filter.1 hx).2
  have hm := (IsCombing.of_length_le_one T (pointLabel L lab) (fun x => x.2.2.1)
      (length_exitWord_le L d i) (sheetsOf_append _ (length_exitWord_le L d i)).symm).merge
    (IsCombing.of_length_le_one T (pointLabel L lab) (fun x => x.2.2.1)
      (length_entryWord_le L d i) (sheetsOf_append _ (length_entryWord_le L d i)).symm)
    rfl (hmem false) (hmem true)
    (@Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) _ _ _ _ (hs false))
    ((hs true).isShuffle)
  have hu := (exists_isCombing_visit hdir hi T lab B).choose_spec.unique
    (nodup_visitWords hdir hi) hm
  rw [eqToHom_refl, Category.comp_id] at hu
  have key : ∀ {X Y N N' Z W : T.Obj} (a : X ≅ Y) (g : Y ⟶ N) (m : N ⟶ N') (k : N' ⟶ W)
      (c : Z ≅ W), a.inv ≫ (a.hom ≫ g ≫ m ≫ k ≫ c.inv) ≫ c.hom = g ≫ m ≫ k := by
    intros
    simp
  rw [combedVisit, ← hu, mergeCombed]
  exact key _ _ _ _ _

end Combing

/-! ### The ends at a splitting vertex -/


section Splitting

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent) {r : D}
  (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r) {i : ℕ}
  (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ

/-- The word of the exit at a leg of a splitting vertex. -/
theorem exitWord_dartOf (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (l : Leg) :
    exitWord L dir p (dartOf Γ r l) i =
      if legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l then
        [edgePoint L dir (L.exitPoint (L.entryPoint p i))] else [] := by
  have hz := (L.vert_exitPoint (L.entryPoint_side p i)).trans hv
  rw [exitWord]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, legOf_dartOf hΓ]
  · rw [← h, dartOf_legOf hΓ hz]

/-- The word of the entry at a leg of a splitting vertex. -/
theorem entryWord_dartOf (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (l : Leg) :
    entryWord L dir p (dartOf Γ r l) i =
      if legOf Γ r (L.entryPoint p i).1 = l then [edgePoint L dir (L.entryPoint p i)] else [] := by
  rw [entryWord]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rw [h, legOf_dartOf hΓ]
  · rw [← h, dartOf_legOf hΓ hv]

include hr hin hv

/-- The bundle of an exit is the string of its point. -/
theorem exitObj_self :
    exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
        (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) =
      pointObj T (pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i)))) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
  rw [dartOf_legOf hΓ ((L.vert_exitPoint (L.entryPoint_side p i)).trans hv)] at h
  unfold edgePoint
  revert h
  generalize legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = o
  intro h
  cases o <;> simp [h, exitObj, pointLabel_exitPoint, pointLabel_joinPoint, pointObj]

/-- The bundle of an entry is the string of its point. -/
theorem entryObj_self :
    entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) (legOf Γ r (L.entryPoint p i).1) =
      pointObj T (pointLabel L lab (edgePoint L b.1 (L.entryPoint p i))) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.entryPoint p i).1)
  rw [dartOf_legOf hΓ hv] at h
  unfold edgePoint
  revert h
  generalize legOf Γ r (L.entryPoint p i).1 = o
  intro h
  cases o <;> simp [h, entryObj, pointLabel_entryPoint, pointLabel_joinPoint, pointObj]

omit hΓ hr hin hv in
/-- The other legs have no bundle. -/
theorem exitObj_of_ne (s : M) : ∀ {o l : Leg}, o ≠ l →
    exitObj T s o l = 𝟙_ T.Obj ∧ entryObj T s o l = 𝟙_ T.Obj := by
  intro o l h
  cases o <;> cases l <;> first | exact absurd rfl h | exact ⟨rfl, rfl⟩

/-- The bundle of the exit on the edge of a leg as the word of points there. -/
noncomputable def exitIso (l : Leg) :
    exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l ≅
      pointsObj T (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r l) i) :=
  if h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l then
    eqToIso ((congrArg (exitObj T (lab p) _) h.symm).trans
      (exitObj_self L T lab hΓ hr hin hv)) ≪≫ (ρ_ _).symm ≪≫
      eqToIso (congrArg (pointsObj T (pointLabel L lab))
        ((exitWord_dartOf L hΓ hv l).trans (if_pos h)).symm)
  else
    eqToIso (((exitObj_of_ne T (lab p) h).1).trans
      (congrArg (pointsObj T (pointLabel L lab))
        ((exitWord_dartOf L hΓ hv l).trans (if_neg h)).symm))

/-- The bundle of the entry on the edge of a leg as the word of points there. -/
noncomputable def entryIso (l : Leg) :
    entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) l ≅
      pointsObj T (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r l) i) :=
  if h : legOf Γ r (L.entryPoint p i).1 = l then
    eqToIso ((congrArg (entryObj T (lab p) _) h.symm).trans
      (entryObj_self L T lab hΓ hr hin hv)) ≪≫ (ρ_ _).symm ≪≫
      eqToIso (congrArg (pointsObj T (pointLabel L lab))
        ((entryWord_dartOf L hΓ hv l).trans (if_pos h)).symm)
  else
    eqToIso (((exitObj_of_ne T (lab p) h).2).trans
      (congrArg (pointsObj T (pointLabel L lab))
        ((entryWord_dartOf L hΓ hv l).trans (if_neg h)).symm))

end Splitting

end LatticeConjectures.Modular
