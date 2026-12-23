/-
The resolution of a formal direct sum by a finite family of augmented endofunctors.
-/
import Canon.Lemmas.Homology.AugmentedResolution
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Resolutions by a family of augmented functors

A finite family of additive functors `G i` from `C` to `D` gives the functor `M ↦ ⊕ i, G i M` on
formal direct sums, and natural maps from the `G i` to a functor `H`, or back, give a row and a
column.  For endofunctors `F i` with maps to or from the identity the sum is augmented, and if an
additive functor `P` splits the map of one member naturally, the resolution of
`AugmentedResolution` built from the sum becomes contractible under `P`.

* `CategoryTheory.Mat_.familyFunctor`, `familyAug`, `familyCoaug`: the sum and its two maps;
* `CategoryTheory.Mat_.isContractibleOn_familyChain`,
  `CategoryTheory.Mat_.isContractibleOn_familyCochain`: the contractions;
* `CategoryTheory.Mat_.power_induction`: a property of the summands of the powers of the sum.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Mat_

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u} [Category.{v} D] [Preadditive D]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Rows

variable (G : ι → C ⥤ D) {H : C ⥤ D}

/-- The object `⊕ i, G i M`. -/
abbrev familyObj (M : Mat_ C) : Mat_ D := ⟨ι × M.ι, fun p => (G p.1).obj (M.X p.2)⟩

/-- The diagonal matrix of the images of a matrix. -/
def familyMap {M N : Mat_ C} (f : M ⟶ N) : familyObj G M ⟶ familyObj G N :=
  fun p q => if h : p.1 = q.1 then (G p.1).map (f p.2 q.2) ≫ eqToHom (by rw [h]) else 0

/-- The entries on the diagonal. -/
theorem familyMap_self {M N : Mat_ C} (f : M ⟶ N) (i : ι) (a : M.ι) (b : N.ι) :
    familyMap G f (i, a) (i, b) = (G i).map (f a b) :=
  (dif_pos rfl).trans (Category.comp_id _)

/-- The entries off the diagonal. -/
theorem familyMap_of_ne {M N : Mat_ C} (f : M ⟶ N) {i j : ι} (h : i ≠ j) (a : M.ι) (b : N.ι) :
    familyMap G f (i, a) (j, b) = 0 :=
  dif_neg h

variable [H.Additive]

/-- The row of natural maps from the `G i` to `H`. -/
def rowMap (w : ∀ i, G i ⟶ H) (M : Mat_ C) : familyObj G M ⟶ H.mapMat_.obj M :=
  fun p b => (w p.1).app (M.X p.2) ≫ H.map ((𝟙 M : Hom M M) p.2 b)

/-- The column of natural maps from `H` to the `G i`. -/
def colMap (u : ∀ i, H ⟶ G i) (M : Mat_ C) : H.mapMat_.obj M ⟶ familyObj G M :=
  fun a p => H.map ((𝟙 M : Hom M M) a p.2) ≫ (u p.1).app (M.X p.2)

omit [DecidableEq ι] in
/-- The row at a summand and itself. -/
theorem rowMap_self (w : ∀ i, G i ⟶ H) (M : Mat_ C) (i : ι) (a : M.ι) :
    rowMap G w M (i, a) a = (w i).app (M.X a) :=
  (congrArg (_ ≫ ·) ((congrArg H.map (id_apply_self M a)).trans (H.map_id _))).trans
    (Category.comp_id _)

omit [DecidableEq ι] in
/-- The row at two different summands. -/
theorem rowMap_of_ne (w : ∀ i, G i ⟶ H) (M : Mat_ C) (i : ι) {a b : M.ι} (h : a ≠ b) :
    rowMap G w M (i, a) b = 0 :=
  (congrArg (_ ≫ ·) ((congrArg H.map (id_apply_of_ne M a b h)).trans (H.map_zero _ _))).trans
    comp_zero

omit [DecidableEq ι] in
/-- The column at a summand and itself. -/
theorem colMap_self (u : ∀ i, H ⟶ G i) (M : Mat_ C) (i : ι) (a : M.ι) :
    colMap G u M a (i, a) = (u i).app (M.X a) :=
  (congrArg (· ≫ _) ((congrArg H.map (id_apply_self M a)).trans (H.map_id _))).trans
    (Category.id_comp _)

omit [DecidableEq ι] in
/-- The column at two different summands. -/
theorem colMap_of_ne (u : ∀ i, H ⟶ G i) (M : Mat_ C) (i : ι) {a b : M.ι} (h : a ≠ b) :
    colMap G u M a (i, b) = 0 :=
  (congrArg (· ≫ _) ((congrArg H.map (id_apply_of_ne M a b h)).trans (H.map_zero _ _))).trans
    zero_comp

/-- The row is natural. -/
theorem familyMap_comp_rowMap (w : ∀ i, G i ⟶ H) {M N : Mat_ C} (f : M ⟶ N) :
    familyMap G f ≫ rowMap G w N = rowMap G w M ≫ H.mapMat_.map f := by
  classical
  ext ⟨i, a⟩ b
  refine (comp_apply _ _ _ _).trans (Eq.trans ?_ (comp_apply _ _ _ _).symm)
  refine (Fintype.sum_prod_type (α₁ := ι) (α₂ := N.ι) _).trans ?_
  refine ((Fintype.sum_eq_single i fun k hk => Finset.sum_eq_zero fun c _ => ?_).trans
    ((Fintype.sum_eq_single (α := N.ι) b fun m hm => ?_).trans ?_)).trans
    (Fintype.sum_eq_single (α := M.ι) a fun m hm => ?_).symm
  · exact (congrArg (· ≫ _) (familyMap_of_ne G f (Ne.symm hk) a c)).trans zero_comp
  · exact (congrArg (_ ≫ ·) (rowMap_of_ne G w N i hm)).trans comp_zero
  · exact (congrArg₂ (· ≫ ·) (familyMap_self G f i a b) (rowMap_self G w N i b)).trans
      (((w i).naturality (f a b)).trans (congrArg (· ≫ _) (rowMap_self G w M i a).symm))
  · exact (congrArg (· ≫ _) (rowMap_of_ne G w M i (Ne.symm hm))).trans zero_comp

/-- The column is natural. -/
theorem map_comp_colMap (u : ∀ i, H ⟶ G i) {M N : Mat_ C} (f : M ⟶ N) :
    H.mapMat_.map f ≫ colMap G u N = colMap G u M ≫ familyMap G f := by
  classical
  ext a ⟨i, b⟩
  refine (comp_apply _ _ _ _).trans (Eq.trans ?_ (comp_apply _ _ _ _).symm)
  refine Eq.trans ?_ (Fintype.sum_prod_type (α₁ := ι) (α₂ := M.ι) _).symm
  refine ((Fintype.sum_eq_single (α := N.ι) b fun m hm => ?_).trans ?_).trans
    ((Fintype.sum_eq_single i fun k hk => Finset.sum_eq_zero fun c _ => ?_).trans
      (Fintype.sum_eq_single (α := M.ι) a fun m hm => ?_)).symm
  · exact (congrArg (_ ≫ ·) (colMap_of_ne G u N i hm)).trans comp_zero
  · exact (congrArg (_ ≫ ·) (colMap_self G u N i b)).trans (((u i).naturality (f a b)).trans
      (congrArg₂ (· ≫ ·) (colMap_self G u M i a).symm (familyMap_self G f i a b).symm))
  · exact (congrArg (_ ≫ ·) (familyMap_of_ne G f hk c b)).trans comp_zero
  · exact (congrArg (· ≫ _) (colMap_of_ne G u M i (Ne.symm hm))).trans zero_comp

omit [DecidableEq ι] in
/-- A column followed by a row is the identity when their products sum to it. -/
theorem colMap_comp_rowMap (u : ∀ i, H ⟶ G i) (w : ∀ i, G i ⟶ H) (k : ι)
    (h : ∀ X, (u k).app X ≫ (w k).app X = 𝟙 (H.obj X))
    (h0 : ∀ i X, i ≠ k → (u i).app X ≫ (w i).app X = 0) (M : Mat_ C) :
    colMap G u M ≫ rowMap G w M = 𝟙 (H.mapMat_.obj M) := by
  classical
  ext a b
  refine (comp_apply _ _ _ _).trans ((Fintype.sum_prod_type (α₁ := ι) (α₂ := M.ι) _).trans ?_)
  refine (Fintype.sum_eq_single k fun i hi => Finset.sum_eq_zero fun c _ => ?_).trans
    ((Fintype.sum_eq_single (α := M.ι) a fun m hm => ?_).trans ?_)
  · by_cases hc : a = c
    · subst hc
      refine (congrArg (· ≫ _) (colMap_self G u M i a)).trans ?_
      by_cases hab : a = b
      · subst hab
        exact (congrArg (_ ≫ ·) (rowMap_self G w M i a)).trans (h0 i _ hi)
      · exact (congrArg (_ ≫ ·) (rowMap_of_ne G w M i hab)).trans comp_zero
    · exact (congrArg (· ≫ _) (colMap_of_ne G u M i hc)).trans zero_comp
  · exact (congrArg (· ≫ _) (colMap_of_ne G u M k (Ne.symm hm))).trans zero_comp
  · refine (congrArg (· ≫ _) (colMap_self G u M k a)).trans ?_
    by_cases hab : a = b
    · subst hab
      exact ((congrArg (_ ≫ ·) (rowMap_self G w M k a)).trans (h _)).trans
        (id_apply_self (H.mapMat_.obj M) a).symm
    · exact ((congrArg (_ ≫ ·) (rowMap_of_ne G w M k hab)).trans comp_zero).trans
        (id_apply_of_ne (H.mapMat_.obj M) a b hab).symm

end Rows

section Endo

variable (F : ι → C ⥤ C) [∀ i, (F i).Additive]

/-- The functor `M ↦ ⊕ i, F i M` on formal direct sums, summand by summand. -/
def familyFunctor : Mat_ C ⥤ Mat_ C where
  obj := familyObj F
  map f := familyMap F f
  map_id M := by
    classical
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst h
      rw [familyMap_self]
      by_cases hab : a = b
      · subst hab
        rw [id_apply_self]
        exact ((F i).map_id _).trans (id_apply_self (familyObj F M) (i, a)).symm
      · rw [id_apply_of_ne _ _ _ hab, Functor.map_zero]
        exact (id_apply_of_ne (familyObj F M) (i, a) (i, b)
          fun e => hab (Prod.ext_iff.1 e).2).symm
    · rw [familyMap_of_ne F _ h]
      exact (id_apply_of_ne (familyObj F M) (i, a) (j, b) fun e => h (Prod.ext_iff.1 e).1).symm
  map_comp {L M N} f g := by
    classical
    ext ⟨i, a⟩ ⟨j, b⟩
    refine Eq.trans ?_ (comp_apply (familyMap F f) (familyMap F g) (i, a) (j, b)).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type (α₁ := ι) (α₂ := M.ι) _).symm
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h
        simp only [familyMap_self]
        exact ((congrArg (F i).map (comp_apply f g a b)).trans ((F i).map_sum _ _)).trans
          (Finset.sum_congr rfl fun c _ => (F i).map_comp _ _)
      · simp [familyMap_of_ne F _ h]
    · intro k _ hk
      exact Finset.sum_eq_zero fun c _ => by rw [familyMap_of_ne F _ (Ne.symm hk), zero_comp]
    · simp

instance familyFunctor_additive : (familyFunctor F).Additive where
  map_add {M N f g} := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change familyMap F (f + g) (i, a) (j, b) =
      familyMap F f (i, a) (j, b) + familyMap F g (i, a) (j, b)
    by_cases h : i = j
    · subst h
      simp only [familyMap_self]
      exact (F i).map_add
    · simp [familyMap_of_ne F _ h]

/-- The maps `F i ⟶ 𝟭` give a map from the sum to the identity. -/
def familyAug (w : ∀ i, F i ⟶ 𝟭 C) : familyFunctor F ⟶ 𝟭 (Mat_ C) where
  app M := rowMap F w M
  naturality _ _ f := familyMap_comp_rowMap F w f

/-- The maps `𝟭 ⟶ F i` give a map from the identity to the sum. -/
def familyCoaug (u : ∀ i, 𝟭 C ⟶ F i) : 𝟭 (Mat_ C) ⟶ familyFunctor F where
  app M := colMap F u M
  naturality _ _ f := map_comp_colMap F u f

variable (P : C ⥤ D) [P.Additive] [P.mapMat_.Additive] {k : ι}

/-- If `P` splits one coaugmentation naturally, it makes the coresolution contractible. -/
theorem isContractibleOn_familyChain (u : ∀ i, 𝟭 C ⟶ F i) (r : F k ⋙ P ⟶ P)
    (hr : ∀ X, P.map ((u k).app X) ≫ r.app X = 𝟙 (P.obj X)) (I Z : Mat_ C) (hZ : IsZero Z) :
    ((P.mapMat_.mapHomologicalComplex _).obj
      (AugmentedResolution.chain I Z (familyCoaug F u))).IsContractibleOn Set.univ := by
  classical
  let w : ∀ i, F i ⋙ P ⟶ P := fun i =>
    if h : i = k then eqToHom (by rw [h]) ≫ r else { app := fun _ => 0 }
  let u' : ∀ i, P ⟶ F i ⋙ P := fun i =>
    { app := fun X => P.map ((u i).app X)
      naturality := fun X Y f => by
        rw [Functor.comp_map, ← P.map_comp, ← P.map_comp]
        exact congrArg P.map ((u i).naturality f) }
  refine AugmentedResolution.isContractibleOn_chain I Z P.mapMat_ hZ (familyCoaug F u)
    (fun M => rowMap (fun i => F i ⋙ P) w M) (fun {M N} f => ?_) fun M => ?_
  · refine Eq.trans ?_ (familyMap_comp_rowMap (fun i => F i ⋙ P) w f)
    refine congrArg (· ≫ _) ?_
    ext ⟨i, a⟩ ⟨j, b⟩
    change P.map (familyMap F f (i, a) (j, b)) = familyMap (fun i => F i ⋙ P) f (i, a) (j, b)
    by_cases h : i = j
    · subst h
      rw [familyMap_self, familyMap_self]
      rfl
    · rw [familyMap_of_ne F f h, familyMap_of_ne _ f h, P.map_zero]
  · refine Eq.trans (congrArg (· ≫ _) ?_) (colMap_comp_rowMap (fun i => F i ⋙ P) u' w k
      (fun X => ?_) (fun i X hi => ?_) M)
    · ext a ⟨i, b⟩
      exact P.map_comp _ _
    · simpa [w, u'] using hr X
    · simp [w, hi]

/-- If `P` splits one augmentation naturally, it makes the resolution contractible. -/
theorem isContractibleOn_familyCochain (w : ∀ i, F i ⟶ 𝟭 C) (s : P ⟶ F k ⋙ P)
    (hs : ∀ X, s.app X ≫ P.map ((w k).app X) = 𝟙 (P.obj X)) (I Z : Mat_ C) (hZ : IsZero Z) :
    ((P.mapMat_.mapHomologicalComplex _).obj
      (AugmentedResolution.cochain I Z (familyAug F w))).IsContractibleOn Set.univ := by
  classical
  let u : ∀ i, P ⟶ F i ⋙ P := fun i =>
    if h : i = k then s ≫ eqToHom (by rw [h]) else { app := fun _ => 0 }
  let w' : ∀ i, F i ⋙ P ⟶ P := fun i =>
    { app := fun X => P.map ((w i).app X)
      naturality := fun X Y f => by
        rw [Functor.comp_map, ← P.map_comp, ← P.map_comp]
        exact congrArg P.map ((w i).naturality f) }
  refine AugmentedResolution.isContractibleOn_cochain I Z P.mapMat_ hZ (familyAug F w)
    (fun M => colMap (fun i => F i ⋙ P) u M) (fun {M N} f => ?_) fun M => ?_
  · refine (map_comp_colMap (fun i => F i ⋙ P) u f).trans ?_
    refine congrArg (_ ≫ ·) ?_
    ext ⟨i, a⟩ ⟨j, b⟩
    change familyMap (fun i => F i ⋙ P) f (i, a) (j, b) = P.map (familyMap F f (i, a) (j, b))
    by_cases h : i = j
    · subst h
      rw [familyMap_self, familyMap_self]
      rfl
    · rw [familyMap_of_ne F f h, familyMap_of_ne _ f h, P.map_zero]
  · refine Eq.trans (congrArg (_ ≫ ·) ?_) (colMap_comp_rowMap (fun i => F i ⋙ P) u w' k
      (fun X => ?_) (fun i X hi => ?_) M)
    · ext ⟨i, a⟩ b
      exact P.map_comp _ _
    · simpa [u, w'] using hs X
    · simp [u, hi]

/-- A property that holds at the summands of `I` and passes from `X` to every `F i X` holds at
the summands of the powers of the sum. -/
theorem power_induction (I : Mat_ C) (Q : ℕ → C → Prop) (h0 : ∀ a, Q 0 (I.X a))
    (hstep : ∀ k i X, Q k X → Q (k + 1) ((F i).obj X)) :
    ∀ (k : ℕ) (a : (AugmentedResolution.power (familyFunctor F) I k).ι),
      Q k ((AugmentedResolution.power (familyFunctor F) I k).X a)
  | 0, a => h0 a
  | k + 1, ⟨i, a⟩ => hstep k i _ (power_induction I Q h0 hstep k a)

end Endo

end CategoryTheory.Mat_

end
