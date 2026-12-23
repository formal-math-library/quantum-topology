/-
Grids of 2-morphisms in the 3-category of the even and the odd line.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.Lemmas.FurtherNotions.CircleModels.GradedLines
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Grids of lines

In the 3-category of the even and the odd line a grid of 2-morphisms with labels is a family of
lines, one for each cell and label, and all structure maps add up lines. The levels are discrete, so
the 3-category is injectively fibrant.

* `AdditionalLemmas.lineCells`: the cells of the grids.
* `AdditionalLemmas.gridLines_gridsMap`: structure maps add up lines.
* `AdditionalLemmas.isInjectivelyFibrant_gradedLines`: the 3-category is injectively fibrant.
* `AdditionalLemmas.evenTheory`: the functor that sends everything to even lines.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  FurtherNotions.CircleModels Published3
open scoped Prod

noncomputable section

namespace AdditionalLemmas

universe u

/-! ### Discrete levels -/

/-- Maps to a discrete simplicial set extend uniquely along weak homotopy equivalences. -/
theorem bijective_comp_of_iso_discrete {K L Z : SSet.{u}} {S : Type u} (e : Z ≅ discrete.obj S)
    {w : K ⟶ L} (hw : IsWeakEquivalence w) : Function.Bijective fun g : L ⟶ Z => w ≫ g := by
  have h : Function.Bijective fun g : L ⟶ discrete.obj S => w ≫ g :=
    (Function.Bijective.of_comp_iff' discreteHomEquiv.bijective _).1
      ((funext fun g => discreteHomEquiv_comp w g :
        discreteHomEquiv ∘ (fun g => w ≫ g) = (fun c => c ∘ SSet.mapπ₀ w) ∘ discreteHomEquiv) ▸
          hw.bijective_mapπ₀.comp_right.comp discreteHomEquiv.bijective)
  refine ⟨fun g g' hg => (cancel_mono e.hom).1 (h.1 ?_), fun g => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hg).trans (Category.assoc _ _ _))
  · obtain ⟨g', hg'⟩ := h.2 (g ≫ e.hom)
    exact ⟨g' ≫ e.inv, (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 hg')⟩

/-- A diagram of discrete simplicial sets is injectively fibrant. -/
theorem isInjectivelyFibrant_of_iso_discrete {J : Type*} [Category* J] {Z : J ⥤ SSet.{u}}
    {S : J → Type u} (e : ∀ j, Z.obj j ≅ discrete.obj (S j)) : IsInjectivelyFibrant Z := by
  intro A B i _ hi f
  choose g hg using fun j => (bijective_comp_of_iso_discrete (e j) (hi j)).2 (f.app j)
  refine ⟨⟨g, fun j j' φ => (bijective_comp_of_iso_discrete (e j') (hi j)).1 ?_⟩, ?_⟩
  · have h : i.app j ≫ B.map φ ≫ g j' = A.map φ ≫ f.app j' := by
      rw [← NatTrans.naturality_assoc]
      exact congrArg _ (hg j')
    exact h.trans ((f.naturality φ).trans ((congrArg (· ≫ Z.map φ) (hg j).symm).trans
      (Category.assoc _ _ _)))
  · ext1
    exact funext hg

/-- The 3-category of the two lines is injectively fibrant. -/
theorem isInjectivelyFibrant_gradedLines :
    IsInjectivelyFibrant (Functor.uncurry.obj gradedLines) :=
  isInjectivelyFibrant_of_iso_discrete
    (S := fun j => ((Functor.uncurry.obj gradedLines).obj j).obj (op ⦋0⦌)) fun _ => Iso.refl _

/-! ### The lines of a grid -/

/-- The cells of a grid, one family for each label. -/
def lineCells : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SegalGamma :=
  Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙ SegalGamma.ofSimplex)
    (Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
      SegalGamma.ofSimplex) (CategoryTheory.Prod.fst _ _) ⋙ SegalGamma.smash) ⋙ SegalGamma.smash

/-- A change of labels adds up lines. -/
theorem map_gradedLines_app {m m' : SegalGamma} (γ : m ⟶ m') (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (gradedLines.map γ).app K =
      (lineGamma.map (lineCells.map (γ ×ₘ 𝟙 (op (K.unop 0)) ×ₘ 𝟙 (op (K.unop 1))))).app
        (op fun _ => K.unop 2) := by
  have h : lineCells.map (γ ×ₘ 𝟙 (op (K.unop 0)) ×ₘ 𝟙 (op (K.unop 1))) =
      (SegalGamma.smashRight.map ((SegalGamma.smashRight.map γ).app
        (SegalGamma.ofSimplex.obj (op (K.unop 0))))).app
          (SegalGamma.ofSimplex.obj (op (K.unop 1))) := by
    simp [lineCells, SegalGamma.smashRight]
  rw [h]
  rfl

/-- A structure map composes the lines of a grid in both directions and acts on them. -/
theorem map_gradedLines_obj (m : SegalGamma) {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') :
    (gradedLines.obj m).map f =
      (lineGamma.map (lineCells.map (𝟙 m ×ₘ (f.unop 0).op ×ₘ (f.unop 1).op))).app
        (op fun _ => K.unop 2) ≫
          (lineGamma.obj (lineCells.obj (m, op (K'.unop 0), op (K'.unop 1)))).map
            (Quiver.Hom.op (fun _ => f.unop 2)) := by
  let p := (SegalGamma.smashRight.map ((SegalGamma.smashRight.obj m).map
    (SegalGamma.ofSimplex.map (f.unop 0).op))).app (SegalGamma.ofSimplex.obj (op (K.unop 1)))
  let q := (SegalGamma.smashRight.obj ((SegalGamma.smashRight.obj m).obj
    (SegalGamma.ofSimplex.obj (op (K'.unop 0))))).map (SegalGamma.ofSimplex.map (f.unop 1).op)
  have h : p ≫ q = lineCells.map (𝟙 m ×ₘ (f.unop 0).op ×ₘ (f.unop 1).op) := by
    simp only [p, q, lineCells, SegalGamma.smashRight]
    simp [← Functor.map_comp]
  have h' : lineGamma.map p ≫ lineGamma.map q =
      lineGamma.map (lineCells.map (𝟙 m ×ₘ (f.unop 0).op ×ₘ (f.unop 1).op)) :=
    (lineGamma.map_comp p q).symm.trans (congrArg lineGamma.map h)
  exact congrArg (fun t => t.app (op fun _ => K.unop 2) ≫
    (lineGamma.obj (lineCells.obj (m, op (K'.unop 0), op (K'.unop 1)))).map
      (Quiver.Hom.op (fun _ => f.unop 2))) h'

/-- A structure map of the grids adds up lines. -/
theorem map_grids_gradedLines {i j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (φ : i ⟶ j) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((grids gradedLines).map φ).app k =
      (lineGamma.map (lineCells.map φ)).app (op fun _ => k.unop 0) := by
  obtain ⟨m, ⟨a⟩, ⟨b⟩⟩ := i
  obtain ⟨m', ⟨a'⟩, ⟨b'⟩⟩ := j
  obtain ⟨γ, α, β⟩ := φ
  have h₁ := map_gradedLines_app γ (op ((consFunctor 2).obj (a, (consFunctor 1).obj (b, k.unop))))
  have h₂ : (gradedLines.obj m').map
      ((consFunctor 2).map (α.unop ×ₘ 𝟙 ((consFunctor 1).obj (b, k.unop)))).op =
        (lineGamma.map (lineCells.map (𝟙 m' ×ₘ α ×ₘ 𝟙 (op b)))).app (op fun _ => k.unop 0) :=
    (map_gradedLines_obj m' _).trans ((congrArg ((lineGamma.map (lineCells.map
      (𝟙 m' ×ₘ α ×ₘ 𝟙 (op b)))).app (op fun _ => k.unop 0) ≫ ·)
        ((lineGamma.obj _).map_id _)).trans (Category.comp_id _))
  have h₃ : (gradedLines.obj m').map
      ((consFunctor 2).map (𝟙 a' ×ₘ ((consFunctor 1).map (β.unop ×ₘ 𝟙 k.unop)))).op =
        (lineGamma.map (lineCells.map (𝟙 m' ×ₘ 𝟙 (op a') ×ₘ β))).app (op fun _ => k.unop 0) :=
    (map_gradedLines_obj m' _).trans ((congrArg ((lineGamma.map (lineCells.map
      (𝟙 m' ×ₘ 𝟙 (op a') ×ₘ β))).app (op fun _ => k.unop 0) ≫ ·)
        ((lineGamma.obj _).map_id _)).trans (Category.comp_id _))
  have h : lineCells.map (X := (m, op a, op b)) (Y := (m', op a', op b')) (γ ×ₘ α ×ₘ β) =
      (lineCells.map (γ ×ₘ 𝟙 (op a) ×ₘ 𝟙 (op b)) ≫ lineCells.map (𝟙 m' ×ₘ α ×ₘ 𝟙 (op b))) ≫
        lineCells.map (𝟙 m' ×ₘ 𝟙 (op a') ×ₘ β) := by
    rw [← lineCells.map_comp, ← lineCells.map_comp]
    simp
  have h' := congrArg (fun t => (lineGamma.map t).app (op fun _ => k.unop 0)) h
  rw [lineGamma.map_comp, lineGamma.map_comp] at h'
  refine Eq.trans ?_ h'.symm
  exact congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) h₁ h₂) h₃

/-- The lines of a grid. -/
def gridLines {m : SegalGamma} {a b : SimplexCategory} {k l}
    (T : (((grids gradedLines).obj (m, op a, op b)).obj k).obj l) :
    Fin (lineCells.obj (m, op a, op b)) → ZMod 2 × signCocycles (k.unop 0).len :=
  T

/-- Structure maps add up the lines of a grid. -/
theorem gridLines_gridsMap {m m' : SegalGamma} {a a' b b' : SimplexCategory} (γ : m ⟶ m')
    (α : a' ⟶ a) (β : b' ⟶ b) {k l} (T : (((grids gradedLines).obj (m, op a, op b)).obj k).obj l) :
    gridLines (((gridsMap γ α β).app k).app l T) =
      gammaPush (lineCells.map (γ ×ₘ α.op ×ₘ β.op)).hom.toFun (gridLines T) :=
  congrArg (fun t => t.app l T) (map_grids_gradedLines (γ ×ₘ α.op ×ₘ β.op) k)

/-- An entry of a sum of lines over the cells in a set. -/
theorem gammaPush_eq_sum {M : Type} [AddCommMonoid M] {m k : ℕ} (g : @Quiver.Hom SegalGamma _ m k)
    (j : Fin k) (s : Finset (Fin m)) (h : ∀ i : Fin m, g.hom.toFun i.succ = j.succ ↔ i ∈ s)
    (t : Fin m → M) : gammaPush g.hom.toFun t j = ∑ i ∈ s, t i := by
  simp only [gammaPush, h, Finset.sum_ite_mem, Finset.univ_inter]

/-- An entry of a sum of lines over one cell. -/
theorem gammaPush_eq_single {M : Type} [AddCommMonoid M] {m k : ℕ}
    (g : @Quiver.Hom SegalGamma _ m k) (j : Fin k) (i₀ : Fin m)
    (h : ∀ i : Fin m, g.hom.toFun i.succ = j.succ ↔ i = i₀) (t : Fin m → M) :
    gammaPush g.hom.toFun t j = t i₀ := by
  simp [gammaPush, h]

/-- An entry of a sum of lines over two cells. -/
theorem gammaPush_eq_pair {M : Type} [AddCommMonoid M] {m k : ℕ}
    (g : @Quiver.Hom SegalGamma _ m k) (j : Fin k) {i₀ i₁ : Fin m} (h₀ : i₀ ≠ i₁)
    (h : ∀ i : Fin m, g.hom.toFun i.succ = j.succ ↔ i = i₀ ∨ i = i₁) (t : Fin m → M) :
    gammaPush g.hom.toFun t j = t i₀ + t i₁ := by
  rw [gammaPush_eq_sum g j {i₀, i₁} (by simpa using h), Finset.sum_pair h₀]

/-- The sum of even lines is even. -/
theorem gammaPush_zero {M : Type} [AddCommMonoid M] {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    gammaPush f (0 : Fin m → M) = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => ite_self 0

/-- The sign of the class of an edge between lines. -/
theorem lineSgn_homOfEdge {m : ℕ} (i : Fin m) {x y : (lineGamma.obj m).Obj}
    (e : ((lineGamma.obj m).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (lineGamma.obj m).zeroSlice e = (lineGamma.obj m).objZero x)
    (ht : edgeTarget (lineGamma.obj m).zeroSlice e = (lineGamma.obj m).objZero y) :
    lineSgn i (hoCat.homOfEdge e hs ht) =
      lineEdgeSign ((show Fin m → ZMod 2 × signCocycles 1 from e) i) := by
  refine (lineSgn_homMk (x := x) (y := y) i _).trans
    (congrArg (fun t : Fin m → ZMod 2 × signCocycles 1 => lineEdgeSign (t i)) ?_)
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-! ### Even lines -/

/-- The even lines, as a grid. -/
def evenLines (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) (l) :
    ((gradedLines.obj m).obj K).obj l :=
  (fun _ => 0 : Fin (lineCells.obj (m, op (K.unop 0), op (K.unop 1))) →
    ZMod 2 × signCocycles (K.unop 2).len)

/-- Structure maps send even lines to even lines. -/
theorem map_evenLines (m : SegalGamma) {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') (l) :
    ((gradedLines.obj m).map f).app l (evenLines m K l) = evenLines m K' l := by
  rw [map_gradedLines_obj]
  exact congrArg (((lineGamma.obj (lineCells.obj (m, op (K'.unop 0), op (K'.unop 1)))).map
    (Quiver.Hom.op (fun _ => f.unop 2))).app l) (gammaPush_zero _)

/-- Changes of labels send even lines to even lines. -/
theorem map_evenLines_gamma {m m' : SegalGamma} (γ : m ⟶ m') (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (l) : ((gradedLines.map γ).app K).app l (evenLines m K l) = evenLines m' K l := by
  rw [map_gradedLines_app]
  exact gammaPush_zero _

/-- The functor that sends everything to even lines. -/
def evenTheory (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ gradedLines where
  app m :=
    { app K := SSet.const (evenLines m K _)
      naturality K K' f := by
        rw [SSet.comp_const, SSet.const_comp, map_evenLines] }
  naturality m m' γ := by
    ext K : 2
    change (A.map γ).app K ≫ SSet.const (evenLines m' K _) =
      SSet.const (evenLines m K _) ≫ (gradedLines.map γ).app K
    rw [SSet.comp_const, SSet.const_comp, map_evenLines_gamma]

/-- The degenerate images of even lines are even. -/
theorem gridLines_eq_zero_of_mem_constCells {m : SegalGamma} {a b : SimplexCategory}
    {s : ((grids gradedLines).obj (m, op a, op b)).Obj} (hs : gridLines s = 0) {k l}
    {T : (((grids gradedLines).obj (m, op a, op b)).obj k).obj l}
    (hT : T ∈ (constCells s k).obj l) : gridLines T = 0 := by
  obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hT
  have hs' : s = evenLines m (op ((consFunctor 2).obj
    (a, (consFunctor 1).obj (b, zeroIndex 1)))) _ := hs
  rw [← hg, hs']
  exact congrArg (fun t => gridLines (m := m) (a := a) (b := b) (k := k) (l := l)
    ((((grids gradedLines).obj (m, op a, op b)).obj k).map g.op t))
      (map_evenLines m ((consFunctor 2).map (𝟙 a ×ₘ
        ((consFunctor 1).map (𝟙 b ×ₘ toZero k.unop)))).op _)

/-- The cells of the unit are even. -/
theorem gridLines_eq_zero_of_mem_unitCells {m : SegalGamma} {a b : SimplexCategory} {k l}
    {T : (((grids gradedLines).obj (m, op a, op b)).obj k).obj l}
    (hT : T ∈ (unitCells gradedLines _ k).obj l) : gridLines T = 0 := by
  obtain ⟨T, rfl⟩ := hT
  exact (gridLines_gridsMap (SegalGamma.unitHom m) (𝟙 a) (𝟙 b) T).trans
    ((congrArg _ (funext fun i : Fin 0 => i.elim0)).trans (gammaPush_zero _))

/-- There is one family of no lines. -/
theorem nonempty_unique_gradedLines (K L) :
    Nonempty (Unique (((gradedLines.obj (0 : ℕ)).obj K).obj L)) :=
  ⟨⟨⟨evenLines (0 : ℕ) K L⟩, fun _ => funext fun i : Fin 0 => i.elim0⟩⟩

/-- Maps to grids without cells are equal. -/
theorem hom_ext_gradedLines {m a b : ℕ} (h : b * (a * m) = 0) {W : NUpleSimplicialSpace.{0} 1}
    (f g : W ⟶ (grids gradedLines).obj ((m : SegalGamma), op ⦋a⦌, op ⦋b⦌)) : f = g := by
  ext k l w
  exact funext fun i : Fin (b * (a * m)) => (Fin.cast h i).elim0

end AdditionalLemmas
