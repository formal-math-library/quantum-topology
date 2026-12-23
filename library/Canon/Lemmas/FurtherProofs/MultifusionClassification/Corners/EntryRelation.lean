/-
The relation between a linear Gray category and the corners of its monomial matrices.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.EntryPairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Regular
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Functor

/-!
# Entries of the corners of monomial matrices

In the corner `(i, j)` of the monomial matrices over a linear Gray category a 2-morphism is zero if
its entry in row `i` is.  The objects and morphisms of the linear Gray category are related to the
matrices of which they are the entry in row `i`.

## Main definitions

* `matrixPart S X`: the corners of the monomial matrices.
* `entryRelation S X`: the relation between the linear Gray category and the corners.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories Monomial

variable {k : Type w} [Field k] {ι : Type} [Finite ι] [DecidableEq ι]
  {S : Submonoid (Function.End ι)} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j : ι}

/-- A matrix unit acts on the left by the projection to its row. -/
theorem tensorRight_monomialFrame (i : ι) (m : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.tensorRight (monomialMatrices S X.toGrayCat) m (Cells.cell (monomialFrame S X i)) =
      Cells.cell (twoHom (σ := m.1) fun l =>
        if l = i then 𝟙 (𝟙 (m.2 l)) else (0 : 𝟙 (m.2 l) ⟶ 𝟙 (m.2 l))) := by
  refine Cells.cell_of_cell (cell_twoHom (σ := m.1) fun l => ?_)
  let R := X.toGrayCat.right (i := l) (m.2 l)
  change GrayCategories.cell ((R.map _ _).map (if l = i then 𝟙 (𝟙 (X.toGrayCat.unit l)) else 0)) = _
  split_ifs
  · rw [CategoryTheory.Functor.map_id, R.map_id, X.toGrayCat.unit_tensor]
  · rw [twoFun_map_zero, R.map_id, X.toGrayCat.unit_tensor]

/-- A matrix unit acts on the right by the projection to its column. -/
theorem tensorLeft_monomialFrame (j : ι) (m : (monomialMatrices S X.toGrayCat).hom 0 0) :
    Cells.tensorLeft (monomialMatrices S X.toGrayCat) m (Cells.cell (monomialFrame S X j)) =
      Cells.cell (twoHom (σ := m.1) fun l =>
        if m.1.1 l = j then 𝟙 (𝟙 (m.2 l)) else (0 : 𝟙 (m.2 l) ⟶ 𝟙 (m.2 l))) := by
  refine Cells.cell_of_cell (cell_twoHom (σ := m.1) fun l => ?_)
  let L := X.toGrayCat.left (l := m.1.1 l) (m.2 l)
  change GrayCategories.cell ((L.map _ _).map (if m.1.1 l = j then 𝟙 (𝟙 (X.toGrayCat.unit _)) else
    0)) = _
  split_ifs
  · rw [CategoryTheory.Functor.map_id, L.map_id, X.toGrayCat.tensor_unit]
  · rw [twoFun_map_zero, L.map_id, X.toGrayCat.tensor_unit]

/-- The action of a matrix unit on a 1-morphism. -/
theorem scaled_hom {σ : S} {a b : ∀ l, X.toGrayCat.hom l (σ.1 l)} (F : ∀ l, a l ⟶ b l) :
    scaled (j := 0) (monomialMatrices S X.toGrayCat) (monomialFrame S X i) (hom (σ := σ) F) =
      twoHom (σ := σ) fun l => if l = i then 𝟙 (F l) else (0 : F l ⟶ F l) := by
  refine Cells.cell_injective ((cell_scaled (j := 0) (monomialMatrices S X.toGrayCat)
    (monomialFrame S X i) (hom (σ := σ) F)).trans ?_)
  refine (congrArg (Cells.right (hom (σ := σ) F)) (tensorRight_monomialFrame X i ⟨σ, a⟩)).trans ?_
  refine (Cells.right_cell (hom (σ := σ) F) (twoHom (σ := σ) _)).trans ?_
  refine Cells.cell_of_cell (cell_twoHom (σ := σ) fun l => ?_)
  change GrayCategories.cell ((if l = i then 𝟙 (𝟙 (a l)) else (0 : 𝟙 (a l) ⟶ 𝟙 (a l))) ▷ F l) = _
  split_ifs
  · rw [id_whiskerRight, Strict.id_comp]
  · have h : (0 : 𝟙 (a l) ⟶ 𝟙 (a l)) ▷ F l = 0 := by
      simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : 𝟙 (a l) ⟶ 𝟙 (a l)) (F l)
    rw [h, Strict.id_comp]

/-- A 2-morphism is killed by a matrix unit if its entry is zero. -/
theorem mem_killed_iff {m m' : matrices S X.toGrayCat} {F G : m ⟶ m'} {x x' : X.toGrayCat.hom i j}
    {f g : x ⟶ x'} {Θ : F ⟶ G} {θ : f ⟶ g} (h : IsEntryTwo i Θ θ) :
    Θ ∈ (killed (monomialMatrices S X.toGrayCat) (monomialFrame S X i) 0).mem F G ↔ θ = 0 := by
  cases h with
  | @mk σ a b F G Θ =>
    have h : (fun l => (if l = i then 𝟙 (F l) else 0) ≫ Θ l) = 0 ↔ Θ i = 0 := by
      refine funext_iff.trans ⟨fun h => ?_, fun h l => ?_⟩
      · simpa using h i
      · change (if l = i then 𝟙 (F l) else 0) ≫ Θ l = 0
        split_ifs with hl
        · subst hl
          rw [h, Limits.comp_zero]
        · exact Limits.zero_comp
    exact (Eq.congr (congrArg (fun t : hom (S := S) F ⟶ hom F => t ≫ twoHom Θ) (scaled_hom X F))
      rfl).trans h

/-- Classes are equal if the difference belongs to the ideal. -/
theorem proj_eq_proj_iff {B : LinearTwoCat.{w, u} k} (I : TwoIdeal B) {x y : B} {f g : x ⟶ y}
    {θ θ' : f ⟶ g} : I.proj θ = I.proj θ' ↔ θ - θ' ∈ I.mem f g := Submodule.Quotient.eq _

/-- 2-morphisms are equal up to killed ones if their entries are equal. -/
theorem proj_eq_iff {m m' : matrices S X.toGrayCat} {F G : m ⟶ m'} {x x' : X.toGrayCat.hom i j}
    {f g : x ⟶ x'} {Θ Θ' : F ⟶ G} {θ θ' : f ⟶ g} (h : IsEntryTwo i Θ θ) (h' : IsEntryTwo i Θ' θ') :
    (killed (monomialMatrices S X.toGrayCat) (monomialFrame S X i) 0).proj Θ =
      (killed (monomialMatrices S X.toGrayCat) (monomialFrame S X i) 0).proj Θ' ↔ θ = θ' :=
  (proj_eq_proj_iff _).trans ((mem_killed_iff X (h.sub h')).trans sub_eq_zero)

variable (S) in
/-- The corners of the monomial matrices. -/
abbrev matrixPart : GrayPart (monomialMatrices S X.toGrayCat) (fun _ : ι => 0) :=
  cornerPart (monomialMatrices S X.toGrayCat) (monomialFrame S X)

variable {X} in
/-- The entry of a 2-morphism of the corners of the monomial matrices. -/
def IsEntryClass {m m' : (matrixPart S X).hom i j} {F G : m ⟶ m'} {x x' : X.toGrayCat.hom i j}
    {f g : x ⟶ x'} (κ : F ⟶ G) (θ : f ⟶ g) : Prop :=
  ∃ Θ : @Quiver.Hom (m.1 ⟶ m'.1) _ F G, ((matrixPart S X).ideal i j).proj Θ = κ ∧
    IsEntryTwo (D := X.toGrayCat) (S := S) (m := m.1) (m' := m'.1) i Θ θ

variable (S) in
/-- The entries of the corners of the monomial matrices. -/
def entryPairs : PairPredicates X.toGrayCat (matrixPart S X).toGrayCat where
  obj x m := IsEntry _ m.1 x
  one {i _ _ _ m m'} f F := IsEntryHom (D := X.toGrayCat) (S := S) (m := m.1) (m' := m'.1) i F f
  two θ κ := IsEntryClass κ θ

variable (S) in
/-- The relation between a linear Gray category and the corners of its monomial matrices. -/
def entryRelation : GrayRelation X.toGrayCat (matrixPart S X).toGrayCat where
  P := entryPairs S X
  unit i := IsEntry.mk (σ := 1) fun l => X.toGrayCat.unit l
  tensor a b := a.mem.tensor b.mem
  one_id a := a.mem.id
  one_comp f g := f.mem.comp g.mem
  one_left a _ _ f := IsEntryHom.left a.mem f.mem
  one_right a _ _ f := IsEntryHom.right a.mem f.mem
  exists_two f g θ := (f.mem.exists_two g.mem θ).elim fun Θ h => ⟨_, Θ, rfl, h⟩
  eq_of_two := by
    rintro i j a b f g θ _ _ ⟨Θ, rfl, h⟩ ⟨Θ', rfl, h'⟩
    exact (proj_eq_iff X h h').2 rfl
  two_add := by
    rintro i j a b f g θ θ' _ _ ⟨Θ, rfl, h⟩ ⟨Θ', rfl, h'⟩
    exact ⟨_, rfl, h.add h'⟩
  two_smul := by
    rintro i j a b f g c θ _ ⟨Θ, rfl, h⟩
    exact ⟨_, rfl, h.smul c⟩
  two_id f := ⟨_, rfl, f.mem.id⟩
  two_comp := by
    rintro i j a b f g h θ _ θ' _ ⟨Θ, rfl, h₁⟩ ⟨Θ', rfl, h₂⟩
    exact ⟨_, rfl, h₁.comp h₂⟩
  two_whiskerLeft := by
    rintro i j a b c f g g' θ _ ⟨Θ, rfl, h⟩
    exact ⟨_, rfl, IsEntryTwo.whiskerLeft f.mem h⟩
  two_whiskerRight := by
    rintro i j a b c f f' θ _ ⟨Θ, rfl, h⟩ g
    exact ⟨_, rfl, h.whiskerRight g.mem⟩
  two_left := by
    rintro i j l a b c f g θ _ ⟨Θ, rfl, h⟩
    exact ⟨_, rfl, IsEntryTwo.left a.mem h⟩
  two_right := by
    rintro i j l a b c f g θ _ ⟨Θ, rfl, h⟩
    exact ⟨_, rfl, IsEntryTwo.right a.mem h⟩
  two_interchange f g := ⟨_, rfl, IsEntryTwo.interchange f.mem g.mem⟩

end FurtherProofs.MultifusionClassification
