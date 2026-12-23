import Canon.Lemmas.InfinityCat.CommutativeModules.Labelled
import Canon.Lemmas.InfinityCat.Proofs.BipointedCofinal

/-!
# The star diagram of bar constructions over a labelled semi-inert map

Let `σ` be a chain `m₀ ⟶ m₁` of pointed finite sets and `b` a labelled semi-inert map at the
position `1`, with target `T`; write `γ : m₀ ⟶ T` for the composite.  For an ordinal `⦋k⦌` form the
star over `T`: one point of label `1` over each point of `T` and a segment `⦋k⦌` of points of
label `0` for each point `a` of `m₀` that `γ` does not forget, lying over `γ a`, the last point of
the segment being the image of `a`.  A map of ordinals moves the points by inverse images of
cuts, the empty cut being the centre.  The segments are the bar constructions whose colimit is
the transport of modules from position `0` to position `1`.

## Main definitions

* `InfinityCat.LabelledSemiInert.starBar`: the stars, over `b`, as a simplicial object.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace InfinityCat.LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{w} 1}

variable (b : LabelledSemiInert σ)

/-- The composite of the first map of the chain with the map of `b`. -/
def fromZero : σ.obj 0 ⟶ b.base.obj.right :=
  σ.map (homOfLE (Fin.zero_le _)) ≫ b.base.obj.hom

/-- The points of the star of length `k`: a centre over each point of the target, and a segment
for each point of the first set which is not forgotten. -/
abbrev StarPoint (k : ℕ) : Type :=
  Fin b.base.obj.right.card ⊕ ({a : Fin (σ.obj 0).card // fromZero b a ≠ none} × Fin (k + 1))

variable {b} {k l m : ℕ}

/-- The point of the target over which a point of the segment of `a` lies. -/
def segmentBase (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) :
    Fin b.base.obj.right.card :=
  (fromZero b a.1).get (Option.isSome_iff_ne_none.2 a.2)

/-- The point of the star over the target. -/
def starBase : StarPoint b k → Fin b.base.obj.right.card :=
  Sum.elim id fun x ↦ segmentBase x.1

/-- The label of a point: the segments have label `0`, the centres label `1`. -/
def starLabel : StarPoint b k → Fin 2 :=
  Sum.elim (fun _ ↦ 1) fun _ ↦ 0

/-- The cut `c` of the segment of `a`, the empty cut being the centre. -/
def starCut (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) (c : Fin (k + 2)) :
    StarPoint b k :=
  Fin.cases (Sum.inl (segmentBase a)) (fun i ↦ Sum.inr (a, i)) c

/-- A map of ordinals moves the points of the stars by inverse images of cuts. -/
def starMap (f : Fin (l + 1) →o Fin (k + 1)) : StarPoint b k → StarPoint b l :=
  Sum.elim Sum.inl fun x ↦ starCut x.1 (SimplexCategory.II.map' f x.2.succ)

/-- The empty cut is the centre. -/
@[simp]
theorem starCut_zero (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) :
    starCut (k := k) a 0 = Sum.inl (segmentBase a) :=
  rfl

/-- The other cuts form the segment. -/
@[simp]
theorem starCut_succ (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) (i : Fin (k + 1)) :
    starCut a i.succ = Sum.inr (a, i) :=
  rfl

/-- A map of ordinals acts on cuts by inverse images. -/
@[simp]
theorem starMap_starCut (f : Fin (l + 1) →o Fin (k + 1))
    (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) (c : Fin (k + 2)) :
    starMap f (starCut a c) = starCut a (SimplexCategory.II.map' f c) := by
  induction c using Fin.cases with
  | zero => rw [SimplexCategory.II.map'_zero]; rfl
  | succ i => rfl

/-- The identity moves no point. -/
theorem starMap_id (p : StarPoint b k) : starMap OrderHom.id p = p := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · exact (congrArg (starCut a) (SimplexCategory.II.map'_id i.succ)).trans (starCut_succ a i)

/-- Moves of points compose. -/
theorem starMap_starMap (f : Fin (l + 1) →o Fin (k + 1)) (g : Fin (m + 1) →o Fin (l + 1))
    (p : StarPoint b k) : starMap g (starMap f p) = starMap (f.comp g) p := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · exact (starMap_starCut g a _).trans
      (congrArg (starCut a) (SimplexCategory.II.map'_map' g f i.succ))

/-- Points lie over the same points of the target as before. -/
@[simp]
theorem starBase_starMap (f : Fin (l + 1) →o Fin (k + 1)) (p : StarPoint b k) :
    starBase (starMap f p) = starBase p := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · change starBase (starCut a (SimplexCategory.II.map' f i.succ)) = segmentBase a
    generalize SimplexCategory.II.map' f i.succ = c
    induction c using Fin.cases <;> rfl

/-- No label drops. -/
theorem starLabel_le_starMap (f : Fin (l + 1) →o Fin (k + 1)) (p : StarPoint b k) :
    starLabel p ≤ starLabel (starMap f p) := by
  rcases p with t | ⟨a, i⟩
  · exact le_rfl
  · exact Fin.zero_le _

/-- The image of a point of the first set: the end of its segment. -/
def starEnd (k : ℕ) (i : Fin (σ.obj 0).card) : Option (StarPoint b k) :=
  if h : fromZero b i ≠ none then some (starCut ⟨i, h⟩ (Fin.last (k + 1))) else none

/-- The image of a point lies over its image in the target. -/
theorem map_starBase_starEnd (i : Fin (σ.obj 0).card) :
    (starEnd (b := b) k i).map starBase = fromZero b i := by
  by_cases h : fromZero b i ≠ none
  · rw [starEnd, dif_pos h, ← Fin.succ_last, starCut_succ]
    exact Option.some_get _
  · rw [starEnd, dif_neg h]
    exact (not_not.1 h).symm

/-- Images of points have label `0`. -/
theorem starLabel_starEnd {i : Fin (σ.obj 0).card} {p : StarPoint b k}
    (h : starEnd k i = some p) : starLabel p = 0 := by
  by_cases h' : fromZero b i ≠ none
  · rw [starEnd, dif_pos h', ← Fin.succ_last, starCut_succ] at h
    exact Option.some.inj h ▸ rfl
  · simp [starEnd, h'] at h

/-- Moves of points keep the images. -/
theorem map_starMap_starEnd (f : Fin (l + 1) →o Fin (k + 1)) (i : Fin (σ.obj 0).card) :
    (starEnd (b := b) k i).map (starMap f) = starEnd l i := by
  by_cases h : fromZero b i ≠ none
  · rw [starEnd, dif_pos h, starEnd, dif_pos h, Option.map_some, starMap_starCut,
      SimplexCategory.II.map'_last]
  · rw [starEnd, dif_neg h, starEnd, dif_neg h, Option.map_none]

variable (b) in
/-- The numbering of the points of a star. -/
noncomputable def starEquiv (k : ℕ) :
    StarPoint b k ≃ Fin (FinPtd.of.{w} (Nat.card (StarPoint b k))).card :=
  Finite.equivFin _

variable (b) in
/-- The image of the first set in a star, as a map of pointed sets. -/
noncomputable def starHom (k : ℕ) :
    σ.obj 0 ⟶ FinPtd.of.{w} (Nat.card (StarPoint b k)) :=
  fun i ↦ (starEnd k i).map (starEquiv b k)

variable (b) in
/-- The image of the first set in a star is semi-inert. -/
theorem isSemiInert_starHom (k : ℕ) : FinPtd.IsSemiInert (starHom b k) := by
  intro i i' h hi
  by_cases h₁ : fromZero b i ≠ none
  · by_cases h₂ : fromZero b i' ≠ none
    · simp only [starHom, starEnd, dif_pos h₁, dif_pos h₂, Option.map_some, Option.some.injEq,
        EmbeddingLike.apply_eq_iff_eq, ← Fin.succ_last, starCut_succ, Sum.inr.injEq,
        Prod.mk.injEq, and_true] at h
      exact congrArg Subtype.val h
    · simp [starHom, starEnd, h₁, h₂] at h
  · simp [starHom, starEnd, h₁] at hi

variable (b) in
/-- A star as a labelled map at the position `0`. -/
noncomputable def star (k : ℕ) :
    ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) :=
  ⟨{ base := ⟨{ left := 0, right := FinPtd.of (Nat.card (StarPoint b k)), hom := starHom b k },
        isSemiInert_starHom b k⟩
     label := fun p ↦ starLabel ((starEquiv b k).symm p)
     lev_le_label := fun _ ↦ Fin.zero_le _
     label_eq_of_mem_image := fun i z h ↦ by
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [Equiv.symm_apply_apply]
      exact starLabel_starEnd hp }, .inl rfl⟩

variable (b) in
/-- A move of points as an arrow of labelled maps. -/
noncomputable def starArrow (f : Fin (l + 1) →o Fin (k + 1)) : star b k ⟶ star b l :=
  ObjectProperty.homMk
    { toHom := ObjectProperty.homMk
        { left := 𝟙 _
          right := fun p ↦ some (starEquiv b l (starMap f ((starEquiv b k).symm p)))
          w := by
            refine (congrArg (· ≫ starHom b l) (σ.map_id 0)).trans ((Category.id_comp _).trans ?_)
            funext i
            change _ = ((starEnd k i).map (starEquiv b k)).bind _
            rw [starHom, ← map_starMap_starEnd f i]
            cases starEnd (b := b) k i with
            | none => rfl
            | some q =>
              exact congrArg (fun r ↦ some (starEquiv b l (starMap f r)))
                (Equiv.symm_apply_apply _ q).symm }
      label_le := fun p p' h ↦ by
        obtain rfl := Option.some.inj h
        change starLabel _ ≤ starLabel ((starEquiv b l).symm _)
        rw [Equiv.symm_apply_apply]
        exact starLabel_le_starMap f _ }

variable (hb : SemiInertOver.lev b.base = 1)

include hb in
/-- At the position `1` every label is `1`. -/
theorem label_eq_one (t : Fin b.base.obj.right.card) : b.label t = 1 :=
  le_antisymm (Fin.le_last _) (hb ▸ b.lev_le_label t)

/-- The stars lie over `b`. -/
noncomputable def starToBase (k : ℕ) : (star b k).obj ⟶ b where
  toHom := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := fun p ↦ some (starBase ((starEquiv b k).symm p))
      w := by
        funext i
        change fromZero b i = ((starEnd k i).map (starEquiv b k)).bind _
        rw [← map_starBase_starEnd (k := k) i]
        cases starEnd (b := b) k i with
        | none => rfl
        | some q => exact congrArg (fun r ↦ some (starBase r)) (Equiv.symm_apply_apply _ q).symm }
  label_le _ t _ := (Fin.le_last _).trans (label_eq_one hb t).ge

/-- A point of the star after an arrow, through the numbering. -/
theorem starArrow_hom_right (f : Fin (l + 1) →o Fin (k + 1)) (p : StarPoint b k) :
    (starArrow b f).hom.toHom.hom.right (starEquiv b k p) =
      some (starEquiv b l (starMap f p)) := by
  change some (starEquiv b l (starMap f ((starEquiv b k).symm (starEquiv b k p)))) = _
  rw [Equiv.symm_apply_apply]

/-- The stars over `b`, a simplicial object in the labelled maps of the initial part over `b`. -/
noncomputable def starBar :
    SimplexCategoryᵒᵖ ⥤ CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b where
  obj k := CostructuredArrow.mk (Y := star b k.unop.len) (starToBase hb _)
  map {k l} f := CostructuredArrow.homMk (starArrow b f.unop.toOrderHom) (by
    refine LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _
      (CommaMorphism.ext (Subsingleton.elim _ _) ?_))
    funext p
    change some (starBase ((starEquiv b _).symm (starEquiv b _ _))) = some _
    rw [Equiv.symm_apply_apply, starBase_starMap])
  map_id k := by
    refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (LabelledSemiInert.hom_ext
      (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_))))
    funext p
    exact congrArg some ((congrArg (starEquiv b _) (starMap_id _)).trans
      (Equiv.apply_symm_apply (starEquiv b _) p))
  map_comp {k l m} f g := by
    refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (LabelledSemiInert.hom_ext
      (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_))))
    funext p
    exact congrArg (fun r ↦ some (starEquiv b _ r))
      ((starMap_starMap f.unop.toOrderHom g.unop.toOrderHom _).symm.trans
        (congrArg (starMap g.unop.toOrderHom) (Equiv.symm_apply_apply _ _).symm))

end InfinityCat.LabelledSemiInert
