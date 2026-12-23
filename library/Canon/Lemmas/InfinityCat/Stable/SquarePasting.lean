import Canon.Lemmas.InfinityCat.Filtered.Cells
import Canon.Lemmas.InfinityCat.PrLDuality.Contraction
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.Stable.ConeConverse

/-!
# The pasting law for pushout squares

In a rectangle `Δ[2] ⊗ Δ[1]` whose left square is a pushout square, the right square is a pushout
square exactly when the outer one is (Lurie, *Higher topos theory*, Lemma 4.4.2.1).  Both
conditions say that the rectangle is initial over its upper row and its left column.  That the
left square is a pushout square enters through the cylinder on it: the rectangle is a retract of
that cylinder, whose end `1` is the outer square.

## Main results

* `InfinityCat.isPushoutSquare_outer`: pasting.
* `InfinityCat.isPushoutSquare_right`: cancellation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X B C : SSet.{u}}

/-- Base change of initial extensions to the union with the image of an injective map. -/
theorem IsInitialExtension.sup_range (j : B ⟶ X)
    (hj : ∀ d, Function.Injective (j.app d)) (S : X.Subcomplex) {T : B.Subcomplex}
    (hT : S.preimage j = T) {z : X ⟶ C} (h : IsInitialExtension T.ι (j ≫ z)) :
    IsInitialExtension (Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ Subcomplex.range j))
      ((S ⊔ Subcomplex.range j).ι ≫ z) := by
  subst hT
  exact IsInitialExtension.of_isPushout
    (Subcomplex.isPushout_preimage_sup_range S j fun m _ _ _ e => hj m e) h

/-- Initial extensions along an inclusion of simplicial subsets compose. -/
theorem IsInitialExtension.trans_subset {S T : X.Subcomplex} (hST : S ≤ T) {z : X ⟶ C}
    (hT : IsInitialExtension T.ι z)
    (hS : IsInitialExtension (Subcomplex.homOfLE hST) (T.ι ≫ z)) :
    IsInitialExtension S.ι z := by
  have h := hT.comp hS
  rwa [Subcomplex.homOfLE_ι] at h

/-- The points of the rectangle in its upper row or in its left column. -/
def rectangleRim : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | (∀ l, stdSimplex.asOrderHom x.2 l = 0) ∨ ∀ l, stdSimplex.asOrderHom x.1 l = 0}
  map φ _ hx := hx.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)

/-- The points of the rectangle outside the column `i`. -/
def omitColumn (i : Fin 3) : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.1 l ≠ i}
  map φ _ hx l := hx (φ.unop.toOrderHom l)

/-- The rectangle that leaves out a column is included injectively. -/
theorem injective_columnInclusion (i : Fin 3) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((stdSimplex.δ.{u} i ▷ (Δ[1] : SSet.{u})).app d) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) (congrArg Prod.snd h :)
  exact Fin.succAbove_right_injective (congrArg (fun x => stdSimplex.asOrderHom x.1 l) h :)

/-- The retraction of the rectangle onto the square that leaves out the column `i`. -/
def columnRetraction (i : Fin 3) : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (mapOfPair ⟨fun p => ![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i p.1, fun p q h => by
    have key : ∀ (i a a' : Fin 3), a ≤ a' →
        (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i a : Fin 2) ≤
          ![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i a' := by decide
    exact key i _ _ h.1⟩) (snd _ _)

/-- The retraction is one on the square. -/
theorem columnInclusion_retraction (i : Fin 3) :
    stdSimplex.δ.{u} i ▷ (Δ[1] : SSet.{u}) ≫ columnRetraction i = 𝟙 _ := by
  have key : ∀ (i : Fin 3) (a : Fin 2),
      (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i (i.succAbove a) : Fin 2) = a := by decide
  ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  exacts [key i _, rfl]

/-- Outside the column the retraction has the inclusion as inverse. -/
theorem retraction_columnInclusion {i : Fin 3} {d : SimplexCategoryᵒᵖ}
    {x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d} (hx : x ∈ (omitColumn i).obj d) :
    (stdSimplex.δ.{u} i ▷ (Δ[1] : SSet.{u})).app d ((columnRetraction i).app d x) = x := by
  have key : ∀ i a : Fin 3, a ≠ i →
      i.succAbove (![![0, 0, 1], ![0, 1, 1], ![0, 1, 1]] i a : Fin 2) = a := by decide
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => key i _ (hx l)) rfl

/-- The points outside a column are the image of the square. -/
theorem range_columnInclusion (i : Fin 3) :
    Subcomplex.range (stdSimplex.δ.{u} i ▷ (Δ[1] : SSet.{u})) = omitColumn i := by
  ext d x
  constructor
  · rintro ⟨y, rfl⟩ l
    exact Fin.succAbove_ne i _
  · exact fun h => ⟨_, retraction_columnInclusion h⟩

/-- The square that leaves out the column `i` meets the rim, or the rim with the left square, in
its span. -/
theorem preimage_columnInclusion_eq {i : Fin 3} {S : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex}
    (h : (i ≠ 0 ∧ S = rectangleRim) ∨ (i = 0 ∧ S = rectangleRim ⊔ omitColumn 2)) :
    S.preimage (stdSimplex.δ.{u} i ▷ (Δ[1] : SSet.{u})) = squareSpan := by
  ext d ⟨a, b⟩
  rcases h with ⟨hi, rfl⟩ | ⟨rfl, rfl⟩
  · have key : ∀ (i : Fin 3) (a : Fin 2), i ≠ 0 → (i.succAbove a = 0 ↔ a = 0) := by decide
    exact or_comm.trans (or_congr (forall_congr' fun l => key i _ hi) Iff.rfl)
  · have key : ∀ a : Fin 2, (0 : Fin 3).succAbove a ≠ 0 ∧
        ((0 : Fin 3).succAbove a ≠ 2 ↔ a = 0) := by decide
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr h
      · exact absurd (h 0) (key _).1
      · exact Or.inl fun l => (key _).2.1 (h l)
    · rintro (h | h)
      · exact Or.inr fun l => (key _).2.2 (h l)
      · exact Or.inl (Or.inl h)

variable [Quasicategory C]

/-- Adjoining a square that is a pushout square gives an initial extension. -/
theorem isInitialExtension_sup_omitColumn {i : Fin 3}
    {S : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex}
    (hS : (i ≠ 0 ∧ S = rectangleRim) ∨ (i = 0 ∧ S = rectangleRim ⊔ omitColumn 2))
    {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ i ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ i ▷ Δ[1] ≫ D))) :
    IsInitialExtension (Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ omitColumn i))
      ((S ⊔ omitColumn i).ι ≫ D) := by
  rw [← range_columnInclusion]
  exact ((isPushoutSquare_iff_isInitialExtension _).1 h).sup_range _
    (injective_columnInclusion i) S (preimage_columnInclusion_eq hS)

/-- The upper row, the left column and the two small squares generate the rectangle. -/
theorem innerAnodyneExtensions_rectangleRim_sup :
    innerAnodyneExtensions
      (rectangleRim ⊔ omitColumn 2 ⊔ omitColumn 0 :
        ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex).ι := by
  let P : (Δ[1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {t | ∀ l, stdSimplex.asOrderHom t l = 0}
      map := fun φ _ h l => h (φ.unop.toOrderHom l) }
  have e : (rectangleRim ⊔ omitColumn 2 ⊔ omitColumn 0 :
      ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex) =
        (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).unionProd P := by
    ext d ⟨a, b⟩
    refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ _).symm
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      all_goals refine Or.inr fun hu => ?_
      · rcases (Set.eq_univ_iff_forall.1 hu) 2 with ⟨l, hl⟩ | hl
        · exact absurd ((h l).symm.trans hl) (by decide)
        · exact absurd hl (by decide)
      · rcases (Set.eq_univ_iff_forall.1 hu) 2 with ⟨l, hl⟩ | hl
        · exact h l hl
        · exact absurd hl (by decide)
      · rcases (Set.eq_univ_iff_forall.1 hu) 0 with ⟨l, hl⟩ | hl
        · exact h l hl
        · exact absurd hl (by decide)
    · rintro (h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · by_cases h₂ : ∃ l, stdSimplex.asOrderHom a l = 2
        · obtain ⟨l, hl⟩ := h₂
          refine Or.inr fun m hm => h (Set.eq_univ_of_forall fun k => ?_)
          fin_cases k
          exacts [Or.inl ⟨m, hm⟩, Or.inr rfl, Or.inl ⟨l, hl⟩]
        · exact Or.inl (Or.inr fun l hl => h₂ ⟨l, hl⟩)
  rw [e]
  exact innerAnodyneExtensions_unionProd_ι' _ _
    (fun _ _ _ hg => hg _ (horn_ι_mem_innerHornInclusions (by decide) (by decide)))

/-- A rectangle whose small squares are pushout squares is initial over its rim. -/
theorem isInitialExtension_rectangleRim {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hl : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D)))
    (hr : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))) :
    IsInitialExtension rectangleRim.ι D :=
  ((isInitialExtension_of_innerAnodyne innerAnodyneExtensions_rectangleRim_sup D).trans_subset
    le_sup_left (isInitialExtension_sup_omitColumn (Or.inr ⟨rfl, rfl⟩) hr)).trans_subset
      le_sup_left (isInitialExtension_sup_omitColumn (Or.inl ⟨by decide, rfl⟩) hl)

/-- The rectangle is covered by the cylinder on its left square. -/
def leftCylinder : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
    mapOfPair ⟨fun p => ![![0, 0], ![1, 2]] p.1 p.2, fun p q h => by
      have key : ∀ a a' t t' : Fin 2, a ≤ a' → t ≤ t' →
          (![![0, 0], ![1, 2]] a t : Fin 3) ≤ ![![0, 0], ![1, 2]] a' t' := by decide
      exact key _ _ _ _ h.1 h.2⟩) (fst _ _ ≫ snd _ _)

/-- The rectangle maps into the cylinder on its left square, and the outer square is moved to the
end `1`. -/
def toLeftCylinder :
    Δ[1] ⊗ ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (snd _ _ ≫ columnRetraction 1)
    (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫
      mapOfPair ⟨fun p => max (![0, 0, 1] p.1) p.2, fun p q h => by
        have key : ∀ a a' : Fin 3, a ≤ a' → (![0, 0, 1] a : Fin 2) ≤ ![0, 0, 1] a' := by decide
        exact max_le_max (key _ _ h.1) h.2⟩)

/-- At the time `0` the rectangle is a retract of the cylinder. -/
theorem toLeftCylinder_leftCylinder_zero (d : SimplexCategoryᵒᵖ)
    (x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d) :
    leftCylinder.app d (toLeftCylinder.app d (endSimplex d 0, x)) = x :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ a : Fin 3,
    (![![0, 0], ![1, 2]] (![0, 1, 1] a : Fin 2) (max (![0, 0, 1] a) (0 : Fin 2)) : Fin 3) = a) _) rfl

/-- On the outer square the moving is constant in the rectangle. -/
theorem toLeftCylinder_leftCylinder {d : SimplexCategoryᵒᵖ}
    {x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d} (hx : x ∈ (omitColumn 1).obj d)
    (r : (Δ[1] : SSet.{u}).obj d) :
    leftCylinder.app d (toLeftCylinder.app d (r, x)) = x :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ (a : Fin 3) (r : Fin 2), a ≠ 1 →
    (![![0, 0], ![1, 2]] (![0, 1, 1] a : Fin 2) (max (![0, 0, 1] a) r) : Fin 3) = a) _ _ (hx l)) rfl

/-- The end `0` of the cylinder is the left square, the end `1` the outer one. -/
theorem leftCylinder_end (i : Fin 2) (d : SimplexCategoryᵒᵖ)
    (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d) :
    leftCylinder.app d (p, endSimplex d i) =
      (stdSimplex.δ.{u} (![2, 1] i : Fin 3) ▷ (Δ[1] : SSet.{u})).app d p :=
  Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ i a : Fin 2,
    (![![0, 0], ![1, 2]] a i : Fin 3) = (![2, 1] i : Fin 3).succAbove a) i _) rfl

/-- The cylinder on the span goes into the rim. -/
theorem leftCylinder_mem_rim {d : SimplexCategoryᵒᵖ} {p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d}
    (hp : p ∈ squareSpan.obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    leftCylinder.app d (p, t) ∈ rectangleRim.obj d :=
  hp.symm.imp id fun h l => (congrArg (fun a => (![![0, 0], ![1, 2]] a
    (stdSimplex.asOrderHom t l) : Fin 3)) (h l)).trans ((by decide : ∀ t : Fin 2,
      (![![0, 0], ![1, 2]] 0 t : Fin 3) = 0) _)

/-- The families over the rectangle at the time `r` of the moving. -/
def toLeftFamilies (Y : SSet.{u}) :
    Δ[1] ⊗ (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Y) ⟶
      ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Y) :=
  lift (Δ[1] ◁ fst _ _ ≫ toLeftCylinder ≫ fst _ _)
    (lift (Δ[1] ◁ fst _ _ ≫ toLeftCylinder ≫ snd _ _) (snd _ _ ≫ snd _ _))

/-- The moving keeps the rim over the span. -/
theorem toLeftCylinder_mem_span {d : SimplexCategoryᵒᵖ}
    {x : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj d} (hx : x ∈ rectangleRim.obj d)
    (r : (Δ[1] : SSet.{u}).obj d) : (toLeftCylinder.app d (r, x)).1 ∈ squareSpan.obj d :=
  hx.symm.imp (fun h l => (congrArg (![0, 1, 1] : Fin 3 → Fin 2) (h l)).trans rfl) id

/-- A simplex of a standard simplex outside its boundary starts at `0`. -/
theorem asOrderHom_zero_of_not_mem_boundary {d : SimplexCategoryᵒᵖ} {k : ℕ}
    {y : (Δ[k] : SSet.{u}).obj d}
    (hy : y ∉ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj d) :
    stdSimplex.asOrderHom y 0 = 0 := by
  obtain ⟨l, hl⟩ := (not_not.1 hy : Function.Surjective _) 0
  exact le_antisymm (((stdSimplex.asOrderHom y).monotone (Fin.zero_le l)).trans hl.le)
    (Fin.zero_le _)

/-- A rectangle whose left square is a pushout square is initial over its rim and outer
square. -/
theorem isInitialExtension_rectangleRim_sup_outer {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hl : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))) :
    IsInitialExtension (rectangleRim ⊔ omitColumn 1).ι D := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let U : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex := rectangleRim ⊔ omitColumn 1
  let E : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let P : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    { obj := fun d => {q | (∀ l, stdSimplex.asOrderHom q.1 l = 1) ∨ q.2 ∈ E.obj d}
      map := fun φ _ hq => hq.imp (fun h l => h (φ.unop.toOrderHom l)) fun h => E.map φ h }
  let m : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[n + 1]) ⟶
      ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ leftCylinder) (snd _ _ ≫ snd _ _)
  let f' : (squareSpan.unionProd P : SSet.{u}) ⟶ C :=
    Subcomplex.lift (Subfunctor.ι _ ≫ m) (B := U.unionProd E) (by
      rintro d _ ⟨⟨⟨p, t, y⟩, h⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with (h | h) | h
      · obtain rfl : t = endSimplex d 1 := SSet.stdSimplex.ext _ _ h
        refine Or.inr (Or.inr fun l => ?_)
        refine ne_of_eq_of_ne (congrArg (fun x => stdSimplex.asOrderHom x.1 l)
          (leftCylinder_end 1 d p)) ?_
        exact Fin.succAbove_ne _ _
      · exact Or.inl h
      · exact Or.inr (Or.inl (leftCylinder_mem_rim h t))) ≫ f
  have hP : ∀ q, q ∈ P.obj (op ⦋0⦌) := fun q => Or.inr (by simp [E, boundary_obj_eq_univ])
  obtain ⟨H, hH⟩ := IsInitialExtension.exists_extension P hP f' fun k b _ hb => by
    obtain ⟨hb₁, hb₂⟩ := not_or.1 hb
    have ht : stdSimplex.asOrderHom b.1 0 = 0 := by
      by_contra h
      refine hb₁ fun l => ?_
      have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
      exact key _ _ h ((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le l))
    convert (isPushoutSquare_iff_isInitialExtension _).1 hl using 1
    ext d p
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app d ((stdSimplex.δ.{u} 2 ▷ (Δ[1] : SSet.{u})).app d p)) hf)
    refine congrArg (f.app d) (Subtype.ext (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun l => ?_)))
    · refine Eq.trans ?_ (leftCylinder_end 0 d p)
      exact congrArg (fun t => leftCylinder.app d (p, t))
        (SSet.stdSimplex.ext _ _ fun l => ht)
    · exact asOrderHom_zero_of_not_mem_boundary hb₂
  have hHf : ∀ d r x y (h : (x, y) ∈ (U.unionProd E).obj d),
      leftCylinder.app d (toLeftCylinder.app d (r, x)) = x →
      ((toLeftCylinder.app d (r, x)).1 ∈ squareSpan.obj d ∨
        ((toLeftCylinder.app d (r, x)).2, y) ∈ P.obj d) →
        (toLeftFamilies _ ≫ H).app d (r, (x, y)) = f.app d ⟨(x, y), h⟩ := fun d r x y h e h' =>
    (congrArg (fun φ : (squareSpan.unionProd P : SSet.{u}) ⟶ C => φ.app d
      ⟨(toLeftFamilies _).app d (r, (x, y)),
        (Subcomplex.mem_unionProd_iff _ _ _).2 h'.symm⟩) hH).trans
      (congrArg (f.app d) (Subtype.ext (Prod.ext e rfl)))
  let A : (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := U.unionProd E
  have hA : ∀ b, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [E, boundary_obj_eq_univ]))
  let pr : Δ[1] ⊗ (A : SSet.{u}) ⟶ ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] := snd _ _ ≫ A.ι
  let A₁ := ((omitColumn 1).preimage (fst _ Δ[n + 1])).preimage pr
  let A₂ := (rectangleRim.unionProd E).preimage pr
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue A₁ A₂ ⊤
    (fun d x _ => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.2.2 with h | h | h
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      · exact Or.inl h)
    (A₁.ι ≫ Δ[1] ◁ A.ι ≫ toLeftFamilies _ ≫ H) (A₂.ι ≫ snd _ _ ≫ f)
    (fun d x h₁ h₂ => hHf d x.1 _ _ x.2.2 (toLeftCylinder_leftCylinder h₁ _)
      (((Subcomplex.mem_unionProd_iff _ _ _).1 h₂).symm.imp
        (fun h => toLeftCylinder_mem_span h _) fun h => Or.inr h))
  obtain ⟨L, hL, -⟩ := exists_extension_zero_of_invertible A hA
    ((Subcomplex.topIso _).inv ≫ g)
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ toLeftFamilies _ ≫ H)
    (by
      ext d b
      by_cases h : b.1.1 ∈ (omitColumn 1).obj d
      · exact hg₁ d _ (Set.mem_univ _) h
      · have h₂ := ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2).imp_right
          fun h' => h'.resolve_right h
        refine (hg₂ d (endSimplex d 0, b) (Set.mem_univ _)
          ((Subcomplex.mem_unionProd_iff _ _ _).2 h₂)).trans ?_
        exact (hHf d _ _ _ b.2 (toLeftCylinder_leftCylinder_zero d _)
          (h₂.symm.imp (fun h => toLeftCylinder_mem_span h _) fun h => Or.inr h)).symm)
    (fun k b _ _ => by
      let q : (A : SSet.{u}) _⦋0⦌ := ⟨_, hA ((((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1]).map
        (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b)⟩
      have e : lift (𝟙 Δ[1]) (const q) ≫ (Subcomplex.topIso _).inv ≫ g =
          const (f.app _ q) := by
        ext d r
        refine Eq.trans ?_ (NatTrans.naturality_apply f
          (SimplexCategory.const d.unop ⦋0⦌ 0).op q)
        exact hg₂ d (r, (A : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op q)
          (Set.mem_univ _) ((Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inl (E.map _ (by simp [E, boundary_obj_eq_univ]))))
      rw [e]
      exact isInvertibleEdge_map_const _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L, ?_⟩
  ext d b
  refine (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ C => φ.app d (endSimplex d 1, b)) hL).trans ?_
  by_cases h : b.1.1 ∈ (omitColumn 1).obj d
  · refine (hg₁ d _ (Set.mem_univ _) h).trans ?_
    exact hHf d _ _ _ b.2 (toLeftCylinder_leftCylinder h _)
      (Or.inr (Or.inl fun l => max_eq_right (Fin.le_last _)))
  · have h₂ := ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2).imp_right
      fun h' => h'.resolve_right h
    exact hg₂ d (endSimplex d 1, b) (Set.mem_univ _)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 h₂)

/-- **Pasting**: if the two small squares are pushout squares, so is the outer square. -/
theorem isPushoutSquare_outer {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hl : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D)))
    (hr : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D)) := by
  refine isPushoutSquare_of_fillers _ fun n f hfc hf => ?_
  let j : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] := stdSimplex.δ 1 ▷ Δ[1]
  let E : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let T : SSet.{u} := (E : SSet.{u})
  have hfp : ∀ d p y (h : (p, y) ∈ (squareSpan.unionProd E).obj d), p ∈ squareSpan.obj d →
      f.app d ⟨(p, y), h⟩ = D.app d (j.app d p) := fun d p y h hp =>
    congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d (⟨p, hp⟩, y)) hfc
  have hfy : ∀ d p y (h : (p, y) ∈ (squareSpan.unionProd E).obj d),
      (∀ l, stdSimplex.asOrderHom y l = 0) → f.app d ⟨(p, y), h⟩ = D.app d (j.app d p) := by
    intro d p y h hy
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d p) hf)
    exact congrArg (f.app d) (Subtype.ext (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => (hy l).trans rfl)))
  -- the families on the cylinder over the boundary
  let P : (Δ[1] ⊗ T : SSet.{u}).Subcomplex :=
    { obj := fun d => {q | q.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ∨
        ∀ l, stdSimplex.asOrderHom q.2.1 l = 0}
      map := fun φ _ hq => hq.imp (fun h => Subfunctor.map _ φ h)
        fun h l => h (φ.unop.toOrderHom l) }
  let V : ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ T)) : SSet.{u}).Subcomplex :=
    { obj := fun d => {q | q.1 ∈ squareSpan.obj d ∨ (∀ l, stdSimplex.asOrderHom q.2.1 l = 0) ∨
        ∀ l, stdSimplex.asOrderHom q.2.2.1 l = 0}
      map := fun φ _ hq => hq.imp (fun h => squareSpan.map φ h)
        (Or.imp (fun h l => h (φ.unop.toOrderHom l)) fun h l => h (φ.unop.toOrderHom l)) }
  let W : ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (Δ[1] ⊗ T)) : SSet.{u}).Subcomplex :=
    { obj := fun d => {q | ∀ l, stdSimplex.asOrderHom q.2.1 l = 1}
      map := fun φ _ hq l => hq (φ.unop.toOrderHom l) }
  obtain ⟨f', hV, hW⟩ := exists_glue V W (squareSpan.unionProd P)
    (by
      rintro d ⟨p, t, y⟩ h
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with (h | h) | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases i
        exacts [Or.inl (Or.inr (Or.inl fun _ => rfl)), Or.inr fun _ => rfl]
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inl (Or.inl h))
    (V.ι ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ leftCylinder ≫ D)
    (W.ι ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f)
    (by
      rintro d ⟨p, t, y⟩ h h'
      obtain rfl : t = endSimplex d 1 := SSet.stdSimplex.ext _ _ h'
      refine (congrArg (D.app d) (leftCylinder_end 1 d p)).trans (Eq.symm ?_)
      rcases h with h | h | h
      · exact hfp d p y.1 _ h
      · exact absurd ((h' 0).symm.trans (h 0)) (by decide)
      · exact hfy d p y.1 _ h)
  have hP : ∀ q, q ∈ P.obj (op ⦋0⦌) := fun q => Or.inl (by simp [boundary_obj_eq_univ])
  obtain ⟨H, hH⟩ := IsInitialExtension.exists_extension P hP f' fun k b _ hb => by
    have ht := asOrderHom_zero_of_not_mem_boundary (not_or.1 hb).1
    convert (isPushoutSquare_iff_isInitialExtension _).1 hl using 1
    ext d p
    refine (hV d _ _ (Or.inr (Or.inl fun l => ht))).trans (congrArg (D.app d) ?_)
    refine Eq.trans ?_ (leftCylinder_end 0 d p)
    exact congrArg (fun t => leftCylinder.app d (p, t)) (SSet.stdSimplex.ext _ _ fun l => ht)
  have hHV : ∀ d p t (y : T.obj d), (p, (t, y)) ∈ V.obj d →
      (p, (t, y)) ∈ (squareSpan.unionProd P).obj d →
      H.app d (p, (t, y)) = D.app d (leftCylinder.app d (p, t)) := fun d p t y h h' =>
    (congrArg (fun φ : (squareSpan.unionProd P : SSet.{u}) ⟶ C => φ.app d ⟨_, h'⟩) hH).trans
      (hV d _ h' h)
  -- the families on the rectangle
  let K : Δ[1] ⊗ (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T) ⟶ C := toLeftFamilies T ≫ H
  let K₀ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T ⟶ C :=
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ K
  have hK₀ : ∀ d x (y : T.obj d), x ∈ rectangleRim.obj d ∨
      (∀ l, stdSimplex.asOrderHom y.1 l = 0) → K₀.app d (x, y) = D.app d x := fun d x y h =>
    (hHV d _ _ y (h.imp (fun h => toLeftCylinder_mem_span h _) Or.inr)
      ((Subcomplex.mem_unionProd_iff _ _ _).2
        (h.symm.imp Or.inr fun h => toLeftCylinder_mem_span h _))).trans
      (congrArg (D.app d) (toLeftCylinder_leftCylinder_zero d x))
  obtain ⟨f₀, h₀₁, h₀₂⟩ : ∃ f₀ : (rectangleRim.unionProd E : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ _ _ ≫ f₀ = K₀ ∧
        Subcomplex.unionProd.ι₂ _ _ ≫ f₀ = fst _ _ ≫ rectangleRim.ι ≫ D :=
    ⟨(Subcomplex.unionProd.isPushout _ _).desc _ _ (by
        ext d x
        exact hK₀ d _ _ (Or.inl x.1.2)),
      (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _,
      (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _⟩
  obtain ⟨F, hF⟩ := isInitialExtension_iff_unionProd.1 (isInitialExtension_rectangleRim hl hr) n f₀
    (by
      rw [h₀₁]
      ext d x
      exact hK₀ d x _ (Or.inr fun _ => rfl))
  -- the outer square of the filler, moved back
  let A : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := squareSpan.unionProd E
  have hA : ∀ b, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [E, boundary_obj_eq_univ]))
  let pr : Δ[1] ⊗ (A : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1] := snd _ _ ≫ A.ι
  let A₁ := (squareSpan.preimage (fst _ Δ[n + 1])).preimage pr
  let A₂ := (E.preimage (snd ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _)).preimage pr
  let τ : (A₂ : SSet.{u}) ⟶ Δ[1] ⊗ (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T) :=
    lift (A₂.ι ≫ fst _ _) (lift (A₂.ι ≫ pr ≫ fst _ _ ≫ j)
      (Subcomplex.lift (A₂.ι ≫ pr ≫ snd _ _) (by rintro d _ ⟨q, rfl⟩; exact q.2)))
  have hj : ∀ d p, j.app d p ∈ (omitColumn 1).obj d := fun d p l => Fin.succAbove_ne _ _
  have hjs : ∀ d p, p ∈ squareSpan.obj d → j.app d p ∈ rectangleRim.obj d := fun d p hp =>
    hp.symm.imp id fun h l => (congrArg (Fin.succAbove (1 : Fin 3)) (h l)).trans rfl
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue A₁ A₂ ⊤
    (fun d x _ => ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2.2).symm)
    (A₁.ι ≫ snd _ _ ≫ f) (τ ≫ K)
    (fun d x h₁ h₂ => by
      refine (hfp d _ _ _ h₁).trans (Eq.symm ?_)
      refine (hHV d _ _ ⟨x.2.1.2, h₂⟩ (Or.inl (toLeftCylinder_mem_span (hjs d _ h₁) _))
        ((Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inr (toLeftCylinder_mem_span (hjs d _ h₁) _)))).trans ?_
      exact congrArg (D.app d) (toLeftCylinder_leftCylinder (hj d _) _))
  have hg₂' : ∀ d (r : (Δ[1] : SSet.{u}).obj d) (b : (A : SSet.{u}).obj d) (h : b.1.2 ∈ E.obj d),
      (toLeftCylinder.app d (r, j.app d b.1.1)).2 = endSimplex d 1 →
        ((Subcomplex.topIso _).inv ≫ g).app d (r, b) = f.app d b := by
    intro d r b h ht
    refine (hg₂ d (r, b) (Set.mem_univ _) h).trans ?_
    refine (congrArg (fun φ : (squareSpan.unionProd P : SSet.{u}) ⟶ C => φ.app d
      ⟨((toLeftCylinder.app d (r, j.app d b.1.1)).1,
        ((toLeftCylinder.app d (r, j.app d b.1.1)).2, ⟨b.1.2, h⟩)),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inl (by
          rw [ht]
          exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
            (by simp [boundary_obj_eq_univ]))))⟩) hH).trans ?_
    refine (hW d _ _ (fun l => congrArg (fun t => stdSimplex.asOrderHom t l) ht)).trans ?_
    refine congrArg (f.app d) (Subtype.ext (Prod.ext ?_ rfl))
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] =>
      φ.app d b.1.1) (columnInclusion_retraction 1)
  obtain ⟨L, hL, -⟩ := exists_extension_zero_of_invertible A hA
    ((Subcomplex.topIso _).inv ≫ g) (j ▷ Δ[n + 1] ≫ F)
    (by
      ext d b
      rcases ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2) with h | h
      · refine (hg₂ d (endSimplex d 0, b) (Set.mem_univ _) h).trans (Eq.symm ?_)
        exact (congrArg (fun φ : (rectangleRim.unionProd E : SSet.{u}) ⟶ C => φ.app d
          ⟨(j.app d b.1.1, b.1.2), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)⟩) hF).trans
          (congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T ⟶ C =>
            φ.app d (j.app d b.1.1, ⟨b.1.2, h⟩)) h₀₁)
      · refine (hg₁ d (endSimplex d 0, b) (Set.mem_univ _) h).trans
          ((hfp d _ _ _ h).trans (Eq.symm ?_))
        exact (congrArg (fun φ : (rectangleRim.unionProd E : SSet.{u}) ⟶ C => φ.app d
          ⟨(j.app d b.1.1, b.1.2),
            (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hjs d _ h))⟩) hF).trans
          (congrArg (fun φ : (rectangleRim : SSet.{u}) ⊗ Δ[n + 1] ⟶ C =>
            φ.app d (⟨j.app d b.1.1, hjs d _ h⟩, b.1.2)) h₀₂))
    (fun k b _ _ => by
      let q : (A : SSet.{u}) _⦋0⦌ := ⟨_, hA ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[n + 1]).map
        (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b)⟩
      have e : lift (𝟙 Δ[1]) (const q) ≫ (Subcomplex.topIso _).inv ≫ g =
          const (f.app _ q) := by
        ext d r
        refine Eq.trans ?_ (NatTrans.naturality_apply f
          (SimplexCategory.const d.unop ⦋0⦌ 0).op q)
        let qd := (A : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op q
        by_cases hq : qd.1.1 ∈ squareSpan.obj d
        · exact hg₁ d (r, qd) (Set.mem_univ _) hq
        · refine hg₂' d r qd (E.map _ (by simp [E, boundary_obj_eq_univ]))
            (SSet.stdSimplex.ext _ _ fun l => ?_)
          have hq₁ : stdSimplex.asOrderHom q.1.1.1 0 = 1 :=
            (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ fun h => hq (Or.inl fun _ => h)
          exact (congrArg (fun a => max ((![0, 0, 1] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove a))
            (stdSimplex.asOrderHom r l)) hq₁).trans (max_eq_left (Fin.le_last _))
      rw [e]
      exact isInvertibleEdge_map_const _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L, ?_⟩
  ext d b
  refine (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ C => φ.app d (endSimplex d 1, b)) hL).trans ?_
  rcases ((Subcomplex.mem_unionProd_iff _ _ _).1 b.2) with h | h
  · exact hg₂' d _ b h (SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _))
  · exact hg₁ d (endSimplex d 1, b) (Set.mem_univ _) h

/-- **Cancellation**: if the left and the outer square are pushout squares, so is the right
square. -/
theorem isPushoutSquare_right {D : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hl : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 2 ▷ Δ[1] ≫ D)))
    (ho : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D)) := by
  refine isPushoutSquare_of_fillers _ fun n f hfc hf => ?_
  let j : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) ⊗ Δ[1] := stdSimplex.δ 0 ▷ Δ[1]
  let U : ((Δ[2] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex := rectangleRim ⊔ omitColumn 2
  have hU : IsInitialExtension U.ι D :=
    IsInitialExtension.of_comp (j := Subcomplex.homOfLE le_sup_left)
      (by
        rw [Subcomplex.homOfLE_ι]
        exact (isInitialExtension_rectangleRim_sup_outer hl).trans_subset le_sup_left
          (isInitialExtension_sup_omitColumn (Or.inl ⟨by decide, rfl⟩) ho))
      (isInitialExtension_sup_omitColumn (Or.inl ⟨by decide, rfl⟩) hl)
  let E : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let T : SSet.{u} := (E : SSet.{u})
  have hpre : ∀ d p, j.app d p ∈ U.obj d ↔ p ∈ squareSpan.obj d := fun d p => by
    rw [← preimage_columnInclusion_eq (Or.inr ⟨rfl, rfl⟩)]
    rfl
  let Y : (T : SSet.{u}).Subcomplex :=
    { obj := fun d => {y | ∀ l, stdSimplex.asOrderHom y.1 l = 0}
      map := fun φ _ hy l => hy (φ.unop.toOrderHom l) }
  let S : (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T : SSet.{u}).Subcomplex :=
    (U ⊔ omitColumn 0).unionProd Y
  obtain ⟨f₃, hf₁, hf₂⟩ := exists_glue (U.unionProd Y) ((omitColumn 0).preimage (fst _ T)) S
    (fun d x h => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h | h
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      · exact Or.inr h)
    (Subfunctor.ι _ ≫ fst _ _ ≫ D)
    (Subfunctor.ι _ ≫ columnRetraction 0 ▷ T ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f)
    (by
      rintro d ⟨x, y⟩ h hx
      have e : j.app d ((columnRetraction 0).app d x) = x := retraction_columnInclusion hx
      refine (congrArg (D.app d) e.symm).trans (Eq.symm ?_)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
      · refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
          φ.app d ((columnRetraction 0).app d x)) hf)
        exact congrArg (f.app d) (Subtype.ext (Prod.ext rfl
          (SSet.stdSimplex.ext _ _ fun l => (h l).trans rfl)))
      · refine congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ Δ[n + 1] ⟶ C =>
          φ.app d (⟨(columnRetraction 0).app d x, (hpre d _).1 ?_⟩, y.1)) hfc
        rw [e]
        exact h)
  obtain ⟨F₃, hF₃⟩ := exists_inner_extension
    (innerAnodyneExtensions_unionProd_ι' _ Y innerAnodyneExtensions_rectangleRim_sup) f₃
  have hF₃U : ∀ d x (y : T.obj d), x ∈ U.obj d ∨ y ∈ Y.obj d →
      F₃.app d (x, y) = D.app d x := fun d x y h =>
    have h' : (x, y) ∈ (U.unionProd Y).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 h.symm
    have h'' : (x, y) ∈ S.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (h.symm.imp_right Or.inl)
    (congrArg (fun φ : (S : SSet.{u}) ⟶ C => φ.app d ⟨(x, y), h''⟩) hF₃).trans (hf₁ d _ h'' h')
  obtain ⟨f₄, h₄₁, h₄₂⟩ : ∃ f₄ : (U.unionProd E : SSet.{u}) ⟶ C,
      Subcomplex.unionProd.ι₁ _ _ ≫ f₄ = F₃ ∧
        Subcomplex.unionProd.ι₂ _ _ ≫ f₄ = fst _ _ ≫ U.ι ≫ D :=
    ⟨(Subcomplex.unionProd.isPushout _ _).desc _ _ (by
        ext d x
        exact hF₃U d _ _ (Or.inl x.1.2)),
      (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _,
      (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _⟩
  obtain ⟨F, hF⟩ := isInitialExtension_iff_unionProd.1 hU n f₄ (by
    rw [h₄₁]
    ext d x
    exact hF₃U d x _ (Or.inr fun _ => rfl))
  refine ⟨j ▷ Δ[n + 1] ≫ F, ?_⟩
  ext d ⟨⟨p, y⟩, hb⟩
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hb with h | h
  · refine ((congrArg (fun φ : (U.unionProd E : SSet.{u}) ⟶ C => φ.app d
      ⟨(j.app d p, y), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)⟩) hF).trans
      (congrArg (fun φ : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T ⟶ C =>
        φ.app d (j.app d p, ⟨y, h⟩)) h₄₁)).trans ?_
    have hm : j.app d p ∈ (omitColumn 0).obj d := fun l => Fin.succAbove_ne (0 : Fin 3) _
    have hS : ((j.app d p, ⟨y, h⟩) : (((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⊗ T).obj d) ∈ S.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr hm))
    refine ((congrArg (fun φ : (S : SSet.{u}) ⟶ C => φ.app d ⟨_, hS⟩) hF₃).trans
      (hf₂ d _ hS hm)).trans ?_
    refine congrArg (f.app d) (Subtype.ext (Prod.ext ?_ rfl))
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] =>
      φ.app d p) (columnInclusion_retraction 0)
  · refine ((congrArg (fun φ : (U.unionProd E : SSet.{u}) ⟶ C => φ.app d
      ⟨(j.app d p, y), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((hpre d p).2 h))⟩) hF).trans
      (congrArg (fun φ : (U : SSet.{u}) ⊗ Δ[n + 1] ⟶ C =>
        φ.app d (⟨j.app d p, (hpre d p).2 h⟩, y)) h₄₂)).trans ?_
    exact (congrArg (fun φ : (squareSpan : SSet.{u}) ⊗ Δ[n + 1] ⟶ C =>
      φ.app d (⟨p, h⟩, y)) hfc).symm

end InfinityCat
