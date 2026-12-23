/-
The even and the odd line as the double loops of a symmetric monoidal 3-category.
-/
import Canon.Lemmas.HigherCat.DeloopingMonoidal
import Canon.Lemmas.HigherCat.LineGammaMonoidal
import Canon.Lemmas.HigherFusion.GappedBoundary.GridBraiding
import Canon.Lemmas.FurtherNotions.CircleModels.LoopDegrees

/-!
# The 3-category of the even and the odd line

The double delooping of the symmetric monoidal category of the even and the odd line is a symmetric
monoidal 3-category with one object and one 1-morphism. Its 2-morphisms are the two lines and its
3-morphisms are their automorphisms, the signs. So the double loops at its object are the two lines
with their sum as tensor product, and the braiding of two odd lines has no sign.

* `FurtherNotions.CircleModels.gradedLines`: the 3-category.
* `FurtherNotions.CircleModels.lineEndComparisons`, `FurtherNotions.CircleModels.lineLoopComparisons`: the
  double loops as a monoidal category, for every braiding, and as a braided one.
* `FurtherNotions.CircleModels.eq_zero_of_loopComparisons`: the super lines are not the double loops.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace FurtherNotions.CircleModels

/-- The symmetric monoidal 3-category with one object, one 1-morphism, the even and the odd line as
its 2-morphisms and the signs as their automorphisms. -/
def gradedLines : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  iteratedDelooping 2 lineGamma

/-- It is a symmetric monoidal 3-category. -/
theorem isSymmetricMonoidal_gradedLines : IsSymmetricMonoidal gradedLines :=
  isSymmetricMonoidal_lineGamma.iteratedDelooping 2 fun _ _ => discrete_kanComplex _

/-- The 3-category that underlies `gradedLines`. -/
abbrev lineSpace : NUpleSimplicialSpace.{0} 3 := gradedLines.obj (1 : ℕ)

theorem isNFoldSegal_lineSpace : IsNFoldSegal lineSpace :=
  isSymmetricMonoidal_gradedLines.1 (1 : ℕ)

/-! ### The levels are families of lines -/

/-- Nothing is composed along the identity in the first direction. -/
theorem cellsFirst_id (a b : SimplexCategory) : cellsFirst (𝟙 a) b = 𝟙 _ := by
  simp only [cellsFirst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- Nothing is composed along the identity in the second direction. -/
theorem cellsSecond_id (a b : SimplexCategory) : cellsSecond a (𝟙 b) = 𝟙 _ :=
  (congrArg (SegalGamma.smashRight.obj ((a.len * 1 : ℕ) : SegalGamma)).map
    (SegalGamma.ofSimplex.map_id (op b))).trans (CategoryTheory.Functor.map_id _ _)

/-- A structure map composes the cells in the first direction, then in the second, and then acts on
the lines. -/
theorem map_lineSpace {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') :
    lineSpace.map f =
      (lineGamma.map (cellsFirst (f.unop 0) (K.unop 1))).app (op fun _ => K.unop 2) ≫
        (lineGamma.map (cellsSecond (K'.unop 0) (f.unop 1))).app (op fun _ => K.unop 2) ≫
          (lineGamma.obj (cells (K'.unop 0) (K'.unop 1))).map
            (Quiver.Hom.op (fun _ => f.unop 2)) :=
  rfl

/-- A level is the space of families of lines, one at each cell. -/
def levelIso (a b : SimplexCategory) :
    level (n := 0) lineSpace a b ≅ lineGamma.obj (cells a b) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {l l'} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (map_lineSpace _).trans ?_
    have h₁ := congrArg (fun t => t.app l) ((congrArg lineGamma.map (cellsFirst_id a b)).trans
      (lineGamma.map_id _))
    have h₂ := congrArg (fun t => t.app l) ((congrArg lineGamma.map (cellsSecond_id a b)).trans
      (lineGamma.map_id _))
    exact (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) h₂ rfl)).trans
      ((Category.id_comp _).trans (Category.id_comp _))

/-- The structure maps in the second direction compose the cells of the families of lines. -/
theorem levelSecond_comp_levelIso (a : SimplexCategory) {b b' : SimplexCategory} (ψ : b' ⟶ b) :
    levelSecond (n := 0) lineSpace a ψ ≫ (levelIso a b').hom =
      (levelIso a b).hom ≫ lineGamma.map (cellsSecond a ψ) := by
  ext1; funext l
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (map_lineSpace _).trans ?_
  have h₁ := congrArg (fun t => t.app l) ((congrArg lineGamma.map (cellsFirst_id a b)).trans
    (lineGamma.map_id _))
  exact (congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·) rfl ((lineGamma.obj _).map_id _))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The structure maps in the first direction compose the cells of the families of lines. -/
theorem levelFirst_comp_levelIso {a a' : SimplexCategory} (φ : a' ⟶ a) (b : SimplexCategory) :
    levelFirst (n := 0) lineSpace φ b ≫ (levelIso a' b).hom =
      (levelIso a b).hom ≫ lineGamma.map (cellsFirst φ b) := by
  ext1; funext l
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (map_lineSpace _).trans ?_
  have h₂ := congrArg (fun t => t.app l) ((congrArg lineGamma.map (cellsSecond_id a' b)).trans
    (lineGamma.map_id _))
  exact (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) h₂ ((lineGamma.obj _).map_id _))).trans
    ((congrArg _ (Category.id_comp _)).trans (Category.comp_id _))

/-- A level without cells is a point. -/
theorem nonempty_isTerminal_level {a b : SimplexCategory} (h : cells a b = (0 : ℕ))
    (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((level (n := 0) lineSpace a b).obj j)) := by
  have hm {m : SegalGamma} (h : m = (0 : ℕ)) : Nonempty (IsTerminal ((lineGamma.obj m).obj j)) := by
    subst h
    exact ⟨IsTerminal.ofUniqueHom (fun _ => SSet.const (fun i : Fin 0 => i.elim0))
      fun _ f => by
        ext i x
        exact funext fun i : Fin 0 => i.elim0⟩
  exact ⟨(hm h).some.ofIso ((levelIso a b).app j).symm⟩

/-- There is one object. -/
def isTerminalFirst (j : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsTerminal ((lineSpace.curry.obj (op ⦋0⦌)).obj j) :=
  (nonempty_isTerminal_level (a := ⦋0⦌) (b := j.unop 0) rfl (op fun _ => j.unop 1)).some

/-- There is one 1-morphism. -/
def isTerminalSecond (a : SimplexCategory) (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsTerminal ((level (n := 0) lineSpace a ⦋0⦌).obj j) :=
  (nonempty_isTerminal_level (Nat.zero_mul _) j).some

/-! ### The lines as labelled objects -/

/-- Lines with the same degree are equal. -/
theorem line_ext {p q : hoCat (lineGamma.obj (1 : ℕ))} (h : lineDeg p = lineDeg q) : p = q :=
  congrArg (hoCat.mk (X := lineGamma.obj (1 : ℕ)))
    (lineTuples_vertex_ext (x := p.as) (y := q.as) fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h)

variable (b : ZMod 2 →+ ZMod 2 →+ ZMod 2)

/-- A line as the object of its degree, an automorphism as its sign. -/
def readLine : hoCat (lineGamma.obj (1 : ℕ)) ⥤ Labelled b where
  obj p := ⟨lineDeg p⟩
  map f := ⟨lineSgn 0 f, congrArg lineDeg (eq_of_lineHom f)⟩
  map_id p := Labelled.hom_ext (lineSgn_id 0 p)
  map_comp f g := Labelled.hom_ext (lineSgn_comp 0 f g)

instance : (readLine b).IsEquivalence where
  faithful := ⟨fun h => lineHom_ext (congrArg Labelled.label h)⟩
  full := ⟨fun {p q} f => by
    obtain rfl : p = q := line_ext f.2
    exact ⟨lineLoop p (Labelled.label f), Labelled.hom_ext (lineSgn_lineLoop p _)⟩⟩
  essSurj := ⟨fun X => ⟨lineObj fun _ => (X.deg, 0), ⟨Labelled.isoMk 0 rfl⟩⟩⟩

section Sums

variable {b} {m : ℕ} (g₀ g₁ g₂ : @Quiver.Hom SegalGamma _ (m : ℕ) (1 : ℕ))
  (h : ∀ i : Fin m, (g₁.hom.toFun i.succ = 1 ↔
    g₀.hom.toFun i.succ = 1 ∨ g₂.hom.toFun i.succ = 1) ∧
      ¬ (g₀.hom.toFun i.succ = 1 ∧ g₂.hom.toFun i.succ = 1))

include h

/-- Sums over two disjoint sets of cells add up to the sum over their union. -/
theorem gammaPush_add_gammaPush {M : Type} [AddCommMonoid M] (t : Fin m → M) :
    gammaPush (k := 1) g₀.hom.toFun t 0 + gammaPush (k := 1) g₂.hom.toFun t 0 =
      gammaPush (k := 1) g₁.hom.toFun t 0 := by
  simp only [gammaPush]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h₁, h₂⟩ := h i
  rw [show (0 : Fin 1).succ = 1 from rfl]
  by_cases h₀ : g₀.hom.toFun i.succ = 1
  · rw [if_pos h₀, if_pos (h₁.2 (Or.inl h₀)), if_neg fun h' => h₂ ⟨h₀, h'⟩, add_zero]
  · rw [if_neg h₀, zero_add]
    exact if_congr (by rw [h₁]; simp [h₀]) rfl rfl

/-- The degrees and signs of the sums over two disjoint sets of cells add up. -/
theorem addsUp_readLine :
    AddsUp (hoCat.map (lineGamma.map g₀) ⋙ readLine b) (hoCat.map (lineGamma.map g₂) ⋙ readLine b)
      (hoCat.map (lineGamma.map g₁) ⋙ readLine b) where
  deg T := congrArg Prod.fst (gammaPush_add_gammaPush g₀ g₁ g₂ h (lineEl T))
  label u := by
    change lineSgn 0 ((hoCat.map (lineGamma.map g₀)).map u) +
      lineSgn 0 ((hoCat.map (lineGamma.map g₂)).map u) =
        lineSgn 0 ((hoCat.map (lineGamma.map g₁)).map u)
    rw [lineSgn_map, lineSgn_map, lineSgn_map]
    exact gammaPush_add_gammaPush g₀ g₁ g₂ h _

omit h in
/-- The sum over no cells is the even line. -/
theorem vanishes_readLine (g : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) :
    Vanishes (hoCat.map (lineGamma.map g) ⋙ readLine b) where
  deg _ := rfl
  label _ := by
    change lineSgn 0 ((hoCat.map (lineGamma.map g)).map _) = 0
    rw [lineSgn_map]
    rfl

end Sums

/-! ### The double loops -/

variable (x : lineSpace.Obj)

/-- The double loops at an object as labelled objects. -/
def realizeLines :
    hoCat ((lineSpace.homSpace x x).homSpace (lineSpace.idHom x) (lineSpace.idHom x)) ⥤
      Labelled b :=
  hoCat.map (cellFst (n := 0) lineSpace x ≫ (levelIso ⦋1⦌ ⦋1⦌).hom) ⋙ readLine b

/-- The labelled objects are equivalent to the double loops. -/
theorem isEquivalence_realizeLines : (realizeLines b x).IsEquivalence := by
  have := isIso_cellFst (n := 0) lineSpace x isTerminalFirst isTerminalSecond
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (isEquivalence_hoCat_map_of_isIso (cellFst (n := 0) lineSpace x ≫ (levelIso ⦋1⦌ ⦋1⦌).hom))
    (inferInstanceAs (readLine b).IsEquivalence)

/-- The value at an edge of a chain of double loops is a sum of lines. -/
theorem edgeFunctor_realizeLines {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    edgeFunctor (lineSpace.homSpace x x) (lineSpace.idHom x) (realizeLines b x) f =
      hoCat.map (columnFst (n := 0) lineSpace x a ≫ (levelIso ⦋1⦌ a).hom) ⋙
        hoCat.map (lineGamma.map (cellsSecond ⦋1⦌ f)) ⋙ readLine b := by
  have e : chainEdge (lineSpace.idHom x) f ≫
      cellFst (n := 0) lineSpace x ≫ (levelIso ⦋1⦌ ⦋1⦌).hom =
        (columnFst (n := 0) lineSpace x a ≫ (levelIso ⦋1⦌ a).hom) ≫
          lineGamma.map (cellsSecond ⦋1⦌ f) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (levelIso ⦋1⦌ ⦋1⦌).hom)
      (chainEdge_comp_cellFst (n := 0) lineSpace x f)).trans ((Category.assoc _ _ _).trans
        ((congrArg (columnFst (n := 0) lineSpace x a ≫ ·) (levelSecond_comp_levelIso ⦋1⦌ f)).trans
          (Category.assoc _ _ _).symm)))
  unfold edgeFunctor realizeLines
  rw [← Functor.assoc, ← hoCat.map_comp, e, hoCat.map_comp, Functor.assoc]

/-- The value at a cell of a grid of double loops is a sum of lines. -/
theorem cellFunctor_realizeLines {a a' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') :
    cellFunctor lineSpace x (realizeLines b x) f g =
      hoCat.map (gridFst (n := 0) lineSpace x a a' ≫ (levelIso a a').hom) ⋙
        hoCat.map (lineGamma.map (cellsFirst f a' ≫ cellsSecond ⦋1⦌ g)) ⋙ readLine b := by
  have e : gridColumn lineSpace x f (b := a') ≫
      columnFst (n := 0) lineSpace x a' ≫ (levelIso ⦋1⦌ a').hom =
        (gridFst (n := 0) lineSpace x a a' ≫ (levelIso a a').hom) ≫
          lineGamma.map (cellsFirst f a') := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (levelIso ⦋1⦌ a').hom)
      (gridColumn_comp_columnFst (n := 0) lineSpace x f)).trans ((Category.assoc _ _ _).trans
        ((congrArg (gridFst (n := 0) lineSpace x a a' ≫ ·) (levelFirst_comp_levelIso f a')).trans
          (Category.assoc _ _ _).symm)))
  have e₁ := hoCat.map_comp (gridColumn lineSpace x f (b := a'))
    (columnFst (n := 0) lineSpace x a' ≫ (levelIso ⦋1⦌ a').hom)
  have e₂ := hoCat.map_comp (gridFst (n := 0) lineSpace x a a' ≫ (levelIso a a').hom)
    (lineGamma.map (cellsFirst f a'))
  have e₃ := hoCat.map_comp (lineGamma.map (cellsFirst f a')) (lineGamma.map (cellsSecond ⦋1⦌ g))
  rw [cellFunctor, edgeFunctor_realizeLines, lineGamma.map_comp, e₃, ← Functor.assoc, ← e₁, e, e₂,
    Functor.assoc, Functor.assoc]

/-- Degrees and labels add up under the composition of double loops. -/
theorem addsUp_edgeFunctor :
    AddsUp (edgeFunctor (lineSpace.homSpace x x) (lineSpace.idHom x) (realizeLines b x)
        (SimplexCategory.δ (0 : Fin 3)))
      (edgeFunctor (lineSpace.homSpace x x) (lineSpace.idHom x) (realizeLines b x)
        (SimplexCategory.δ (2 : Fin 3)))
      (edgeFunctor (lineSpace.homSpace x x) (lineSpace.idHom x) (realizeLines b x)
        (SimplexCategory.δ (1 : Fin 3))) := by
  rw [edgeFunctor_realizeLines, edgeFunctor_realizeLines, edgeFunctor_realizeLines]
  exact (addsUp_readLine (m := 2) (cellsSecond ⦋1⦌ (SimplexCategory.δ (0 : Fin 3)))
    (cellsSecond ⦋1⦌ (SimplexCategory.δ (1 : Fin 3)))
    (cellsSecond ⦋1⦌ (SimplexCategory.δ (2 : Fin 3))) (by decide)).comp _

/-- The identity has degree and label zero. -/
theorem vanishes_edgeFunctor :
    Vanishes (edgeFunctor (lineSpace.homSpace x x) (lineSpace.idHom x) (realizeLines b x)
      (SimplexCategory.σ (0 : Fin 1))) := by
  rw [edgeFunctor_realizeLines]
  exact (vanishes_readLine (cellsSecond ⦋1⦌ (SimplexCategory.σ (0 : Fin 1)))).comp _

/-- The two lines are the double loops as a monoidal category, whatever their braiding is. -/
def lineEndComparisons :
    EndComparisons (lineSpace.homSpace x x) (lineSpace.idHom x) (Labelled b) :=
  endComparisons (isEquivalence_realizeLines b x) (addsUp_edgeFunctor b x)
    (vanishes_edgeFunctor b x)

/-- The two lines with the braiding without signs are the double loops composed in both
directions. -/
def lineGridComparisons :
    GridComparisons lineSpace x (Labelled (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)) :=
  loopComparisons rfl (isEquivalence_realizeLines 0 x) (addsUp_edgeFunctor 0 x)
    (vanishes_edgeFunctor 0 x)
    (by
      rw [cellFunctor_realizeLines, cellFunctor_realizeLines, cellFunctor_realizeLines]
      exact (addsUp_readLine (m := 2)
        (cellsFirst (SimplexCategory.δ (2 : Fin 3)) ⦋1⦌ ≫ cellsSecond ⦋1⦌ (𝟙 ⦋1⦌))
        (cellsFirst (SimplexCategory.δ (1 : Fin 3)) ⦋1⦌ ≫ cellsSecond ⦋1⦌ (𝟙 ⦋1⦌))
        (cellsFirst (SimplexCategory.δ (0 : Fin 3)) ⦋1⦌ ≫ cellsSecond ⦋1⦌ (𝟙 ⦋1⦌))
        (by decide)).comp _)
    (by
      rw [cellFunctor_realizeLines]
      exact (vanishes_readLine
        (cellsFirst (SimplexCategory.σ (0 : Fin 1)) ⦋1⦌ ≫ cellsSecond ⦋1⦌ (𝟙 ⦋1⦌))).comp _)

/-- The two lines with the braiding without signs are the double loops as a braided category. -/
def lineLoopComparisons :
    LoopComparisons lineSpace x (Labelled (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)) :=
  (lineGridComparisons x).toLoopComparisonsOfSegal isNFoldSegal_lineSpace

/-! ### Degrees -/

/-- The degrees of the lines at the cells. -/
def lineDegrees : LevelDegrees (n := 0) lineSpace where
  deg a b T i := (lineEl ((hoCat.map (levelIso a b).hom).obj T) i).1
  bijective a b := by
    refine Function.Bijective.comp (f := (hoCat.map (levelIso a b).hom).obj)
      (g := fun T i => (lineEl T i).1) ⟨fun T T' h => ?_, fun d => ⟨lineObj fun i => (d i, 0), rfl⟩⟩
      (bijective_hoCat_map_obj inferInstance)
    exact congrArg (hoCat.mk (X := lineGamma.obj (cells a b))) (lineTuples_vertex_ext (congrFun h))
  first φ b T := by
    rw [hoCat_map_obj_congr (levelFirst_comp_levelIso φ b) T]
    exact gammaPush_map (AddMonoidHom.fst (ZMod 2) (signCocycles 0)) _ _
  second a _ _ ψ T := by
    rw [hoCat_map_obj_congr (levelSecond_comp_levelIso a ψ) T]
    exact gammaPush_map (AddMonoidHom.fst (ZMod 2) (signCocycles 0)) _ _

variable {b x}

/-- The super lines, in which the braiding of two odd lines has a sign, are not the double loops as
a braided category. -/
theorem eq_zero_of_loopComparisons (C : LoopComparisons lineSpace x (Labelled b)) : b = 0 := by
  have h := lineDegrees.bicharacter_eq_zero isTerminalFirst isTerminalSecond C
  have key : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  ext i j
  obtain rfl | rfl := key i <;> obtain rfl | rfl := key j <;> simp [h]

end FurtherNotions.CircleModels
