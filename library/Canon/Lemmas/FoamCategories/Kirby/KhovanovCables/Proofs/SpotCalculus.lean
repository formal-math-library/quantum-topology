/-
Crossings and points of complexes of tangles under composites and stacks of chain maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.BoundaryDot
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Spots

/-!
# Chain maps that keep crossings and points

Composites, inverses and stacks of chain maps that respect the crossings and the points of their
complexes respect them, too, and every chain map respects the points of the boundary.

## Main results

* `FoamCat.KeepsState.comp`, `FoamCat.KeepsState.inv`, `FoamCat.KeepsState.upper`,
  `FoamCat.KeepsState.lower`: crossings.
* `FoamCat.CarriesDot.comp`, `FoamCat.CarriesDot.inv`, `FoamCat.CarriesDot.stack`: points.
* `FoamCat.carriesDot_rimDot`: points of the boundary.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c d : ℕ}

section Passes

/-- The class of a dotted cobordism on a shifted smoothing, without degrees. -/
def dotClass {A B : ShiftedDotted k n} (C : DottedCobordism A.smoothing B.smoothing) :
    (ShiftedDotted.forget k n).obj A ⟶ (ShiftedDotted.forget k n).obj B :=
  Cob3Dotl.homMk k C

/-- The dotted cobordisms `C` and `C'` pass the morphism `f`. -/
def Passes {A B : ShiftedDotted k n} (C : DottedCobordism A.smoothing A.smoothing)
    (C' : DottedCobordism B.smoothing B.smoothing) (f : A ⟶ B) : Prop :=
  dotClass C ≫ (ShiftedDotted.forget k n).map f = (ShiftedDotted.forget k n).map f ≫ dotClass C'

namespace Passes

variable {A B D : ShiftedDotted k n} {C : DottedCobordism A.smoothing A.smoothing}
  {C' : DottedCobordism B.smoothing B.smoothing} {C'' : DottedCobordism D.smoothing D.smoothing}
  {f g : A ⟶ B}

theorem comp (h : Passes C C' f) {g : B ⟶ D} (h' : Passes C' C'' g) : Passes C C'' (f ≫ g) := by
  simp only [Passes, Functor.map_comp, Category.assoc] at *
  rw [← Category.assoc, h, Category.assoc, h']

theorem id (C : DottedCobordism A.smoothing A.smoothing) : Passes C C (𝟙 A) := by
  simp [Passes]

theorem sum {ι : Type*} (S : Finset ι) {f : ι → (A ⟶ B)} (h : ∀ i ∈ S, Passes C C' (f i)) :
    Passes C C' (∑ i ∈ S, f i) := by
  simp only [Passes, Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl h

theorem zero : Passes C C' (0 : A ⟶ B) := by
  simp [Passes]

theorem inv {e : A ≅ B} (h : Passes C C' e.hom) : Passes C' C e.inv := by
  simp only [Passes] at *
  rw [← cancel_epi ((ShiftedDotted.forget k n).map e.hom), ← Category.assoc, ← h, Category.assoc,
    ← Functor.map_comp, ← Category.assoc ((ShiftedDotted.forget k n).map e.hom), ← Functor.map_comp,
    e.hom_inv_id]
  simp

theorem of_comp_iso {e : B ≅ D} (h : Passes C C'' (f ≫ e.hom)) (h' : Passes C' C'' e.hom) :
    Passes C C' f := by
  have := h.comp h'.inv
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at this

/-- Dots pass morphisms placed into the holes of a diagram. -/
theorem map {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (E : ArcDiagram ι ks n)
    (hE : E.IsDrawable) {P Q : ∀ i, ShiftedDotted k (ks i)} {φ : P ⟶ Q}
    {C : ∀ i, DottedCobordism (P i).smoothing (P i).smoothing}
    {C' : ∀ i, DottedCobordism (Q i).smoothing (Q i).smoothing}
    (h : ∀ i, Passes (C i) (C' i) (φ i)) :
    Passes (A := (E.shiftedDotOp hE).obj P) (B := (E.shiftedDotOp hE).obj Q) (E.dotMap C)
      (E.dotMap C') ((E.shiftedDotOp hE).map φ) := by
  have e := E.dotlMap_comp k hE (X := fun i => (P i).obj.obj) (Y := fun i => (P i).obj.obj)
    (Z := fun i => (Q i).obj.obj) (fun i => Cob3Dotl.homMk k (C i)) fun i => (φ i).hom
  have e' := E.dotlMap_comp k hE (X := fun i => (P i).obj.obj) (Y := fun i => (Q i).obj.obj)
    (Z := fun i => (Q i).obj.obj) (fun i => (φ i).hom) fun i => Cob3Dotl.homMk k (C' i)
  have c := E.dotlMap_homMk k hE C
  have c' := E.dotlMap_homMk k hE C'
  refine Eq.trans (congrArg (· ≫ E.dotlMap k hE fun i => (φ i).hom) c.symm) (e.symm.trans
    (Eq.trans (congrArg (E.dotlMap k hE) (funext h)) (e'.trans
      (congrArg ((E.dotlMap k hE fun i => (φ i).hom) ≫ ·) c'))))

/-- Stacks of dots pass stacks of morphisms. -/
theorem stackMap {A A' : ShiftedDotted k (b + c)} {B B' : ShiftedDotted k (a + b)}
    {C : DottedCobordism A.smoothing A.smoothing} {C' : DottedCobordism A'.smoothing A'.smoothing}
    {D : DottedCobordism B.smoothing B.smoothing} {D' : DottedCobordism B'.smoothing B'.smoothing}
    {f : A ⟶ A'} {g : B ⟶ B'} (h : Passes C C' f) (h' : Passes D D' g) :
    Passes (stackDot C D) (stackDot C' D') (BarNatan.stackMap f g) :=
  map (stackArcs a b c) (isDrawable_stackArcs a b c) fun
    | ⟨0, _⟩ => h
    | ⟨1, _⟩ => h'

end Passes

end Passes

section Matrices

variable {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C}

open Classical in
/-- A diagonal matrix of endomorphisms. -/
def diagonalMat (T : ∀ i, M.X i ⟶ M.X i) : M ⟶ M := fun i j =>
  if h : i = j then T i ≫ eqToHom (congrArg M.X h) else 0

theorem diagonalMat_comp_apply (T : ∀ i, M.X i ⟶ M.X i) (f : M ⟶ N) (i j) :
    (diagonalMat T ≫ f) i j = T i ≫ f i j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  · simp [diagonalMat]
  · intro j _ hj
    rw [diagonalMat, dif_neg hj.symm, Limits.zero_comp]
  · simp

theorem comp_diagonalMat_apply (f : M ⟶ N) (T : ∀ i, N.X i ⟶ N.X i) (i j) :
    (f ≫ diagonalMat T) i j = f i j ≫ T j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  · simp [diagonalMat]
  · intro i _ hi
    rw [diagonalMat, dif_neg hi, Limits.comp_zero]
  · simp

/-- The inverse of a matrix that joins equal heights joins equal heights. -/
theorem height_eq_of_inv_ne_zero {α : Type*} (e : M ≅ N) {h : M.ι → α} {h' : N.ι → α}
    (he : ∀ i j, e.hom i j ≠ 0 → h i = h' j) {i : M.ι} {j : N.ι} (hij : e.inv j i ≠ 0) :
    h' j = h i := by
  classical
  by_contra hne
  let g : N ⟶ M := fun j i => if h' j = h i then e.inv j i else 0
  have hg : e.hom ≫ g = 𝟙 M := by
    funext i i'
    rw [Mat_.comp_apply]
    by_cases hi : h i = h i'
    · rw [← e.hom_inv_id, Mat_.comp_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : e.hom i j = 0
      · rw [h0, Limits.zero_comp, Limits.zero_comp]
      · rw [show g j i' = e.inv j i' from if_pos ((he i j h0).symm.trans hi)]
    · rw [Mat_.id_apply_of_ne _ _ _ fun e => hi (congrArg h e)]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h0 : e.hom i j = 0
      · rw [h0, Limits.zero_comp]
      · rw [show g j i' = 0 from if_neg fun e => hi ((he i j h0).trans e), Limits.comp_zero]
  have : g = e.inv := by rw [← cancel_epi e.hom, hg, e.hom_inv_id]
  exact hij (this ▸ if_neg hne)

end Matrices

section Kept

variable {X Y Z : TangleKom k n}

namespace KeepsState

variable {s : SpotState X} {t : SpotState Y} {u : SpotState Z}

theorem id (s : SpotState X) : KeepsState (𝟙 X.1) s s := fun i x y h =>
  congrArg (s i) (not_imp_comm.1 (Mat_.id_apply_of_ne (X.1.X i) x y) h)

theorem comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : KeepsState f s t) (hg : KeepsState g t u) :
    KeepsState (f ≫ g) s u := by
  intro i x y h
  have e : (f ≫ g).f i x y = ∑ z, f.f i x z ≫ g.f i z y := rfl
  rw [e] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hf i x z fun h0 => hz (by rw [h0, Limits.zero_comp])).trans
    (hg i z y fun h0 => hz (by rw [h0, Limits.comp_zero]))

/-- The inverse of an isomorphism keeps the crossing, too. -/
theorem inv {e : X.1 ≅ Y.1} (h : KeepsState e.hom s t) : KeepsState e.inv t s := fun i _ _ =>
  height_eq_of_inv_ne_zero ((HomologicalComplex.eval _ _ i).mapIso e) (h i)

end KeepsState

namespace CarriesDot

variable {A : SpotDot X} {B : SpotDot Y} {C : SpotDot Z}

theorem id (A : SpotDot X) : CarriesDot (𝟙 X.1) A A := by
  intro i x y
  by_cases h : x = y
  · subst h
    have e : (𝟙 X.1 : X.1 ⟶ X.1).f i x x = 𝟙 _ := Mat_.id_apply_self _ _
    rw [e]
    exact Passes.id (A i x)
  · have e : (𝟙 X.1 : X.1 ⟶ X.1).f i x y = 0 := Mat_.id_apply_of_ne _ _ _ h
    rw [e]
    exact Passes.zero

theorem comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : CarriesDot f A B) (hg : CarriesDot g B C) :
    CarriesDot (f ≫ g) A C := fun i x y =>
  Passes.sum (C := A i x) (C' := C i y) Finset.univ fun z _ =>
    (show Passes (A i x) (B i z) _ from hf i x z).comp (hg i z y)

/-- The inverse of an isomorphism carries the dots back. -/
theorem inv {e : X.1 ≅ Y.1} (h : CarriesDot e.hom A B) : CarriesDot e.inv B A := by
  intro i y x
  let ε : X.1.X i ≅ Y.1.X i := (HomologicalComplex.eval _ _ i).mapIso e
  let U := (ShiftedDotted.forget k n).mapMat_
  let T : ∀ x, (U.obj (X.1.X i)).X x ⟶ (U.obj (X.1.X i)).X x := fun x => dotClass (A i x)
  let T' : ∀ y, (U.obj (Y.1.X i)).X y ⟶ (U.obj (Y.1.X i)).X y := fun y => dotClass (B i y)
  have key : diagonalMat T ≫ U.map ε.hom = U.map ε.hom ≫ diagonalMat T' :=
    funext fun x => funext fun y => (diagonalMat_comp_apply T (U.map ε.hom) x y).trans
      ((h i x y).trans (comp_diagonalMat_apply (U.map ε.hom) T' x y).symm)
  have key' : diagonalMat T' ≫ U.map ε.inv = U.map ε.inv ≫ diagonalMat T := by
    rw [← cancel_epi (U.map ε.hom), ← Category.assoc, ← key, Category.assoc, ← U.map_comp,
      ε.hom_inv_id, ← Category.assoc, ← U.map_comp, ε.hom_inv_id]
    simp
  exact (diagonalMat_comp_apply T' (U.map ε.inv) y x).symm.trans
    ((congrFun (congrFun key' y) x).trans (comp_diagonalMat_apply (U.map ε.inv) T y x))

end CarriesDot

end Kept

section Slots

variable {X Y : TangleKom k n}

/-- Entries between summands in any two degrees join equal states. -/
theorem KeepsState.slotEntry {f : X.1 ⟶ Y.1} {s : SpotState X} {t : SpotState Y}
    (h : KeepsState f s t) (x : ComplexSummand X.1) (y : ComplexSummand Y.1)
    (hxy : BarNatan.slotEntry (slotHom f) x y ≠ 0) : s x.1 x.2 = t y.1 y.2 := by
  obtain ⟨⟨p, hp⟩, x⟩ := x
  obtain ⟨⟨q, hq⟩, y⟩ := y
  by_cases e : p = q
  · subst e
    have h1 : BarNatan.slotEntry (slotHom f) ⟨⟨p, hp⟩, x⟩ ⟨⟨p, hq⟩, y⟩ = f.f p x y :=
      congrFun (congrFun (slotHom_self _ p) x) y
    exact h p x y (h1 ▸ hxy)
  · exact absurd (congrFun (congrFun (slotHom_of_ne _ e) x) y) hxy

/-- Dots pass entries between summands in any two degrees. -/
theorem CarriesDot.slotEntry {f : X.1 ⟶ Y.1} {A : SpotDot X} {B : SpotDot Y}
    (h : CarriesDot f A B) (x : ComplexSummand X.1) (y : ComplexSummand Y.1) :
    Passes (A x.1 x.2) (B y.1 y.2) (BarNatan.slotEntry (slotHom f) x y) := by
  obtain ⟨⟨p, hp⟩, x⟩ := x
  obtain ⟨⟨q, hq⟩, y⟩ := y
  by_cases e : p = q
  · subst e
    have h1 : BarNatan.slotEntry (slotHom f) ⟨⟨p, hp⟩, x⟩ ⟨⟨p, hq⟩, y⟩ = f.f p x y :=
      congrFun (congrFun (slotHom_self _ p) x) y
    rw [h1]
    exact h p x y
  · have h1 : BarNatan.slotEntry (slotHom f) ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩ = 0 :=
      congrFun (congrFun (slotHom_of_ne _ e) x) y
    rw [h1]
    exact Passes.zero

end Slots

section Stack

variable {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}

/-- The identification of a summand of a stack. -/
theorem passes_stackSummandIso (A : SpotDot X) (B : SpotDot Y) {i : ℤ}
    (z : ((X.stack Y).1.X i).ι) :
    Passes (A.stack B i z) (stackDot (A _ (upperSummand z.1).2) (B _ (lowerSummand z.1).2))
      (stackSummandIso z.1).hom := by
  refine Passes.map (stackArcs a b c) (isDrawable_stackArcs a b c)
    (φ := (summandSlotsIso z.1).hom) fun
    | ⟨0, _⟩ => ?_
    | ⟨1, _⟩ => ?_
  · exact Passes.id _
  · exact Passes.id _

/-- Stacks of chain maps are zero where one of the factors is. -/
theorem slotEntry_ne_zero_of_stackHom {f : X.1 ⟶ X'.1} {g : Y.1 ⟶ Y'.1} {i : ℤ}
    {z : ((X.stack Y).1.X i).ι} {w : ((X'.stack Y').1.X i).ι} (h : (stackHom f g).f i z w ≠ 0) :
    slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1) ≠ 0 ∧
      slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1) ≠ 0 := by
  have h0 : BarNatan.stackMap (slotEntry (slotHom f) (upperSummand z.1) (upperSummand w.1))
      (slotEntry (slotHom g) (lowerSummand z.1) (lowerSummand w.1)) ≠ 0 := fun h0 =>
    h ((cancel_mono (stackSummandIso w.1).hom).1 ((stackHom_summand f g z w).trans
      (by rw [h0]; exact Limits.comp_zero.trans Limits.zero_comp.symm)))
  exact ⟨fun h1 => h0 (by rw [h1, stackMap_zero_left]),
    fun h1 => h0 (by rw [h1, stackMap_zero_right])⟩

/-- Stacks of chain maps keep the crossings of the upper factor. -/
theorem KeepsState.upper {s : SpotState X} {s' : SpotState X'} {f : X.1 ⟶ X'.1}
    (hf : KeepsState f s s') (g : Y.1 ⟶ Y'.1) :
    KeepsState (stackHom f g) (s.upper Y) (s'.upper Y') := fun _ _ _ h =>
  hf.slotEntry _ _ (slotEntry_ne_zero_of_stackHom h).1

/-- Stacks of chain maps keep the crossings of the lower factor. -/
theorem KeepsState.lower {s : SpotState Y} {s' : SpotState Y'} (f : X.1 ⟶ X'.1) {g : Y.1 ⟶ Y'.1}
    (hg : KeepsState g s s') : KeepsState (stackHom f g) (.lower X s) (.lower X' s') :=
  fun _ _ _ h => hg.slotEntry _ _ (slotEntry_ne_zero_of_stackHom h).2

/-- Stacks of chain maps carry stacks of dots. -/
theorem CarriesDot.stack {A : SpotDot X} {A' : SpotDot X'} {B : SpotDot Y} {B' : SpotDot Y'}
    {f : X.1 ⟶ X'.1} {g : Y.1 ⟶ Y'.1} (hf : CarriesDot f A A') (hg : CarriesDot g B B') :
    CarriesDot (stackHom f g) (A.stack B) (A'.stack B') := by
  intro i z w
  change Passes (A := ((X.stack Y).1.X i).X z) (B := ((X'.stack Y').1.X i).X w) (A.stack B i z)
    (A'.stack B' i w) ((stackHom f g).f i z w)
  refine Passes.of_comp_iso (e := stackSummandIso w.1) ?_ (passes_stackSummandIso A' B' w)
  rw [stackHom_summand f g z w]
  exact (passes_stackSummandIso A B z).comp ((hf.slotEntry _ _).stackMap (hg.slotEntry _ _))

end Stack

section Boundary

variable {X Y : TangleKom k n}

/-- No dot is carried by every chain map. -/
theorem carriesDot_noDot (f : X.1 ⟶ Y.1) : CarriesDot f (noDot X) (noDot Y) := fun i x y => by
  refine (congrArg (· ≫ (f.f i x y).hom) (Cob3Dotl.homMk_id k _)).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_))
  exact congrArg ((f.f i x y).hom ≫ ·) (Cob3Dotl.homMk_id k _).symm

/-- The dots at one boundary point are carried by every chain map. -/
theorem carriesDot_rimDot (f : X.1 ⟶ Y.1) (p : Fin n) : CarriesDot f (rimDot X p) (rimDot Y p) :=
  fun i x y => homMk_dotAt_comp k p (f.f i x y).hom

end Boundary

end FoamCat

end
