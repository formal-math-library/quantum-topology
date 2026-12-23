import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FormalPoincare
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsTower
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Series in a crystal on the points with sheets

A crystal of modules on the points with sheets gives a module over the algebra of each point,
moves them semilinearly, and gives at a thickening of a point the free combinations of the powers
of the generator.  The crystal `z ↦ z.alg ⊗ N` of constant coefficients is one, as is a vector
bundle with connection on a chart with an étale coordinate.  For a simplicial such crystal a map
of points moves series by the crystal and the change of centre by the displacement of coordinates.
A map from a point `t` evaluates series at its displacement, naturally, and on the thickenings of
a point the evaluations are the truncations.

## Main definitions

* `LanglandsStatement.FormalLine.IsModuleCrystal`
* `LanglandsStatement.FormalLine.IsThickeningCrystal`
* `LanglandsStatement.FormalLine.seriesTransfer`
* `LanglandsStatement.FormalLine.evaluate`, `LanglandsStatement.FormalLine.truncate`

## Main results

* `LanglandsStatement.FormalLine.IsThickeningCrystal.evaluate_seriesTransfer`
* `LanglandsStatement.FormalLine.IsThickeningCrystal.existsUnique_truncate`
-/

noncomputable section

open CategoryTheory Finset

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [CommRing k]

section Shift

variable {z w w' t : LinePoint k}

/-- The displacement of the coordinate along a map of points. -/
def shift (f : z ⟶ w) : w.alg := coord k w.alg - f.toAlgHom (coord k z.alg)

/-- The displacement is nilpotent. -/
theorem isNilpotent_shift (f : z ⟶ w) : IsNilpotent (shift f) := by
  rw [shift, ← neg_sub]
  exact f.isNilpotent.neg

/-- The displacement of the identity. -/
@[simp]
theorem shift_id (z : LinePoint k) : shift (𝟙 z) = 0 := sub_self _

/-- Displacements along composites. -/
theorem shift_comp (f : z ⟶ w) (g : w ⟶ w') :
    shift (f ≫ g) = g.toAlgHom (shift f) + shift g := by
  simp only [shift, LinePoint.comp_toAlgHom, AlgHom.comp_apply, map_sub]
  abel

/-- The displacement of a map from `t`. -/
def sourceShift (p : t ⟶ w) : w.alg := p.toAlgHom (coord k t.alg) - coord k w.alg

/-- The displacement along the inclusion in a thickening is the generator. -/
theorem shift_toThickening (y : LinePoint k) (m : ℕ) :
    shift (y.toThickening m) = (Thickening.eps k y.alg m : (y.thickening m).alg) := by
  rw [shift, LinePoint.coord_thickening, Thickening.coord_eq]
  exact add_sub_cancel_left _ _

end Shift

variable {Q : ObjectProperty (LinePoint k)} {J : Q.FullSubcategory ⥤ Type u}

/-- The algebra of a point with a sheet. -/
abbrev sheetAlg (z : SheetsOf J) : Type u := ((sheetsIncl J).obj z).alg

/-- The map of algebras of a map of points with sheets. -/
abbrev sheetAlgHom {z w : SheetsOf J} (f : z ⟶ w) : sheetAlg z →ₐ[k] sheetAlg w :=
  ((sheetsIncl J).map f).toAlgHom

variable (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))

/-- The generator of the thickening of a point with a sheet. -/
abbrev thickGen (z : SheetsOf J) (m : ℕ) : sheetAlg (thickPoint hQ z m) :=
  Thickening.eps k ((sheetsIncl J).obj z).alg m

/-- A crystal of modules on the points with sheets: the maps are semilinear, and at a thickening
it is the module of combinations of the powers of the generator. -/
structure IsModuleCrystal (M : SheetsOf J → Type v) [∀ z, AddCommGroup (M z)]
    [∀ z, Module (sheetAlg z) (M z)] (T : ∀ ⦃z w : SheetsOf J⦄, (z ⟶ w) → (M z →+ M w)) :
    Prop where
  /-- Maps are semilinear. -/
  map_smul : ∀ {z w : SheetsOf J} (f : z ⟶ w) (a : sheetAlg z) (x : M z),
    T f (a • x) = sheetAlgHom f a • T f x
  /-- At a thickening it consists of the combinations of the powers of the generator. -/
  bijective : ∀ (z : SheetsOf J) (m : ℕ), Function.Bijective fun s : Fin m → M z =>
    ∑ j : Fin m, thickGen hQ z m ^ (j : ℕ) • T (toThickPoint hQ z m) (s j)

variable (V : SheetsOf J ⥤ SimplicialObject AddCommGrpCat.{v})
  [∀ (z : SheetsOf J) (n : SimplexCategoryᵒᵖ), Module (sheetAlg z) ((V.obj z).obj n)]

/-- A simplicial crystal of modules on the points with sheets. -/
structure IsThickeningCrystal : Prop where
  /-- The simplicial maps are linear. -/
  smul_map : ∀ (z : SheetsOf J) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (a : sheetAlg z)
    (x : (V.obj z).obj n), ((V.obj z).map θ).hom (a • x) = a • ((V.obj z).map θ).hom x
  /-- Each level is a crystal of modules. -/
  level : ∀ n : SimplexCategoryᵒᵖ,
    IsModuleCrystal hQ (fun z => (V.obj z).obj n) fun _ _ f => ((V.map f).app n).hom

/-- The truncation of a series in a thickening. -/
def truncate (z : SheetsOf J) (m : ℕ) (n : SimplexCategoryᵒᵖ) (s : ℕ → (V.obj z).obj n) :
    (V.obj (thickPoint hQ z m)).obj n :=
  ∑ j ∈ range m, thickGen hQ z m ^ j • ((V.map (toThickPoint hQ z m)).app n).hom (s j)

variable [Algebra ℚ k]

/-- The rational structure of the values of a crystal. -/
@[instance_reducible]
def ratModule (z : SheetsOf J) (n : SimplexCategoryᵒᵖ) : Module ℚ ((V.obj z).obj n) :=
  Module.compHom _ (algebraMap ℚ (sheetAlg z))

attribute [local instance] ratModule

variable {n : SimplexCategoryᵒᵖ} {z w w' t : SheetsOf J}

/-- Series moved along a map of points: the coefficients move and the centre changes. -/
def seriesTransfer (f : z ⟶ w) (n : SimplexCategoryᵒᵖ) :
    (ℕ → (V.obj z).obj n) →+ (ℕ → (V.obj w).obj n) :=
  (recentre (sheetAlg w) ((V.obj w).obj n) (shift ((sheetsIncl J).map f))).toAddMonoidHom.comp
    (((V.map f).app n).hom.compLeft ℕ)

/-- Evaluation of a series at the displacement of a map from `t`. -/
def evaluate (p : t ⟶ w) (n : SimplexCategoryᵒᵖ) :
    (ℕ → (V.obj w).obj n) →+ (V.obj w).obj n where
  toFun s := recentre (sheetAlg w) ((V.obj w).obj n) (sourceShift ((sheetsIncl J).map p)) s 0
  map_zero' := by rw [map_zero]; rfl
  map_add' s s' := by rw [map_add]; rfl

variable {hQ V}

theorem seriesTransfer_apply (f : z ⟶ w) (s : ℕ → (V.obj z).obj n) :
    seriesTransfer V f n s = recentre (sheetAlg w) ((V.obj w).obj n)
      (shift ((sheetsIncl J).map f)) (fun j => ((V.map f).app n).hom (s j)) :=
  rfl

/-- Series do not move along the identity. -/
theorem seriesTransfer_id (z : SheetsOf J) (n : SimplexCategoryᵒᵖ) :
    seriesTransfer V (𝟙 z) n = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun s => ?_
  rw [seriesTransfer_apply, (sheetsIncl J).map_id, shift_id, recentre_zero, V.map_id]
  rfl

namespace IsThickeningCrystal

variable (hV : IsThickeningCrystal hQ V)

include hV

omit [Algebra ℚ k] in
/-- Maps are semilinear. -/
theorem map_smul (f : z ⟶ w) (a : sheetAlg z) (x : (V.obj z).obj n) :
    ((V.map f).app n).hom (a • x) = sheetAlgHom f a • ((V.map f).app n).hom x :=
  (hV.level n).map_smul f a x

/-- Changes of centre commute with the maps of the crystal. -/
theorem transfer_recentre (f : z ⟶ w) {δ : sheetAlg z} (hδ : IsNilpotent δ)
    (s : ℕ → (V.obj z).obj n) (i : ℕ) :
    ((V.map f).app n).hom (recentre (sheetAlg z) ((V.obj z).obj n) δ s i) =
      recentre (sheetAlg w) ((V.obj w).obj n) (sheetAlgHom f δ)
        (fun j => ((V.map f).app n).hom (s j)) i :=
  map_recentre (sheetAlgHom f).toRingHom ((V.map f).app n).hom (fun a x => hV.map_smul f a x) hδ s i

/-- The simplicial maps commute with changes of centre. -/
theorem map_recentre_apply {n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') {δ : sheetAlg z}
    (hδ : IsNilpotent δ) (s : ℕ → (V.obj z).obj n) (i : ℕ) :
    ((V.obj z).map θ).hom (recentre (sheetAlg z) ((V.obj z).obj n) δ s i) =
      recentre (sheetAlg z) ((V.obj z).obj n') δ (fun j => ((V.obj z).map θ).hom (s j)) i :=
  map_recentre (RingHom.id (sheetAlg z)) ((V.obj z).map θ).hom (fun a x => hV.smul_map z θ a x)
    hδ s i

/-- Series move along composites. -/
theorem seriesTransfer_comp (f : z ⟶ w) (g : w ⟶ w') (n : SimplexCategoryᵒᵖ) :
    seriesTransfer V (f ≫ g) n = (seriesTransfer V g n).comp (seriesTransfer V f n) := by
  refine AddMonoidHom.ext fun s => ?_
  simp only [AddMonoidHom.comp_apply, seriesTransfer_apply,
    hV.transfer_recentre g (isNilpotent_shift ((sheetsIncl J).map f))]
  rw [(sheetsIncl J).map_comp, shift_comp, add_comm,
    recentre_add (isNilpotent_shift ((sheetsIncl J).map g))
      ((isNilpotent_shift ((sheetsIncl J).map f)).map (sheetAlgHom g)), V.map_comp]
  rfl

/-- The simplicial maps commute with maps of series. -/
theorem map_seriesTransfer {n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (f : z ⟶ w)
    (s : ℕ → (V.obj z).obj n) (i : ℕ) :
    ((V.obj w).map θ).hom (seriesTransfer V f n s i) =
      seriesTransfer V f n' (fun j => ((V.obj z).map θ).hom (s j)) i := by
  rw [seriesTransfer_apply, seriesTransfer_apply,
    hV.map_recentre_apply θ (isNilpotent_shift _)]
  refine congrArg (fun r => recentre (sheetAlg w) ((V.obj w).obj n') _ r i) (funext fun j => ?_)
  exact (ConcreteCategory.congr_hom ((V.map f).naturality θ) (s j)).symm

omit hV in
/-- The derivative commutes with maps of points. -/
theorem deriv_seriesTransfer (f : z ⟶ w) (s : ℕ → (V.obj z).obj n) :
    deriv (sheetAlg w) ((V.obj w).obj n) (seriesTransfer V f n s) =
      seriesTransfer V f n (deriv (sheetAlg z) ((V.obj z).obj n) s) := by
  rw [seriesTransfer_apply, seriesTransfer_apply, deriv_recentre (isNilpotent_shift _)]
  refine congrArg _ (funext fun i => ?_)
  rw [deriv_apply, deriv_apply, map_nsmul]

omit hV in
/-- Constants commute with maps of points. -/
theorem seriesTransfer_const (f : z ⟶ w) (x : (V.obj z).obj n) :
    seriesTransfer V f n (const (sheetAlg z) ((V.obj z).obj n) x) =
      const (sheetAlg w) ((V.obj w).obj n) (((V.map f).app n).hom x) := by
  rw [seriesTransfer_apply, ← recentre_const (isNilpotent_shift _) (((V.map f).app n).hom x)]
  refine congrArg _ (funext fun i => ?_)
  change ((V.map f).app n).hom (if i = 0 then x else 0) =
    if i = 0 then ((V.map f).app n).hom x else 0
  split_ifs
  · rfl
  · exact map_zero _

/-- The simplicial maps commute with evaluation. -/
theorem map_evaluate {n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (p : t ⟶ w)
    (s : ℕ → (V.obj w).obj n) :
    ((V.obj w).map θ).hom (evaluate V p n s) =
      evaluate V p n' (fun j => ((V.obj w).map θ).hom (s j)) :=
  hV.map_recentre_apply θ ((sheetsIncl J).map p).isNilpotent s 0

/-- **Evaluation is natural.** -/
theorem evaluate_seriesTransfer (p : t ⟶ w) (g : w ⟶ w') (s : ℕ → (V.obj w).obj n) :
    evaluate V (p ≫ g) n (seriesTransfer V g n s) =
      ((V.map g).app n).hom (evaluate V p n s) := by
  let p' := (sheetsIncl J).map p
  let g' := (sheetsIncl J).map g
  have h : sourceShift (p' ≫ g') + shift g' = g'.toAlgHom (sourceShift p') := by
    simp only [sourceShift, shift, LinePoint.comp_toAlgHom, AlgHom.comp_apply, map_sub]
    abel
  change recentre (sheetAlg w') _ (sourceShift ((sheetsIncl J).map (p ≫ g)))
    (seriesTransfer V g n s) 0 = ((V.map g).app n).hom _
  rw [show evaluate V p n s = recentre (sheetAlg w) _ (sourceShift p') s 0 from rfl,
    hV.transfer_recentre g (show IsNilpotent (sourceShift p') from p'.isNilpotent), ← h,
    (sheetsIncl J).map_comp,
    recentre_add (show IsNilpotent (sourceShift (p' ≫ g')) from (p' ≫ g').isNilpotent)
      (isNilpotent_shift g')]
  rfl

omit hV in
/-- Evaluations at the coordinate of a thickening are truncations. -/
theorem evaluate_toThickPoint (z : SheetsOf J) (m : ℕ) (p : t ⟶ thickPoint hQ z m)
    (hp : sheetAlgHom p (coord k (sheetAlg t)) =
      coord k (((sheetsIncl J).obj z).thickening m).alg)
    (s : ℕ → (V.obj z).obj n) :
    evaluate V p n (seriesTransfer V (toThickPoint hQ z m) n s) = truncate hQ V z m n s := by
  change recentre _ _ (sourceShift ((sheetsIncl J).map p))
    (seriesTransfer V (toThickPoint hQ z m) n s) 0 = _
  have h : shift ((sheetsIncl J).map (toThickPoint hQ z m)) = thickGen hQ z m :=
    shift_toThickening _ m
  rw [show sourceShift ((sheetsIncl J).map p) = 0 from sub_eq_zero.2 hp, recentre_zero,
    Module.End.one_apply, seriesTransfer_apply, h,
    recentre_apply (show thickGen hQ z m ^ m = 0 from Thickening.eps_pow)]
  exact sum_congr rfl fun j _ => by rw [zero_add, Nat.choose_self, one_nsmul]

omit [Algebra ℚ k]

omit hV in
/-- The truncation as a sum over the powers below the order. -/
theorem truncate_eq_sum_fin (z : SheetsOf J) (m : ℕ) (s : ℕ → (V.obj z).obj n) :
    truncate hQ V z m n s =
      ∑ j : Fin m, thickGen hQ z m ^ (j : ℕ) • ((V.map (toThickPoint hQ z m)).app n).hom (s j) :=
  (Fin.sum_univ_eq_sum_range
    (fun j => thickGen hQ z m ^ j • ((V.map (toThickPoint hQ z m)).app n).hom (s j)) m).symm

/-- A truncation determines the low coefficients. -/
theorem eq_of_truncate_eq {z : SheetsOf J} {m : ℕ} {s s' : ℕ → (V.obj z).obj n}
    (h : truncate hQ V z m n s = truncate hQ V z m n s') {i : ℕ} (hi : i < m) : s i = s' i :=
  congrFun (((hV.level n).bijective z m).1
    (a₁ := fun j => s j) (a₂ := fun j => s' j)
    ((truncate_eq_sum_fin z m s).symm.trans (h.trans (truncate_eq_sum_fin z m s')))) ⟨i, hi⟩

/-- Every element at a thickening is a truncation. -/
theorem exists_truncate_eq {z : SheetsOf J} {m : ℕ} (x : (V.obj (thickPoint hQ z m)).obj n) :
    ∃ s, truncate hQ V z m n s = x ∧ ∀ i, m ≤ i → s i = 0 := by
  obtain ⟨c, hc⟩ := ((hV.level n).bijective z m).2 x
  refine ⟨fun i => if h : i < m then c ⟨i, h⟩ else 0, ?_, fun i hi => dif_neg (not_lt.2 hi)⟩
  rw [truncate_eq_sum_fin]
  exact (sum_congr rfl fun j _ => by rw [dif_pos j.isLt]).trans hc

/-- The simplicial maps commute with truncations. -/
theorem map_truncate {n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (z : SheetsOf J) (m : ℕ)
    (s : ℕ → (V.obj z).obj n) :
    ((V.obj (thickPoint hQ z m)).map θ).hom (truncate hQ V z m n s) =
      truncate hQ V z m n' (fun j => ((V.obj z).map θ).hom (s j)) := by
  rw [truncate, truncate, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hV.smul_map]
  exact congrArg _ (ConcreteCategory.congr_hom ((V.map (toThickPoint hQ z m)).naturality θ)
    (s j)).symm

/-- The projections of thickenings truncate. -/
theorem transfer_truncate (z : SheetsOf J) {m l : ℕ} (h : l ≤ m) (s : ℕ → (V.obj z).obj n) :
    ((V.map (thickPointMap hQ z h)).app n).hom (truncate hQ V z m n s) =
      truncate hQ V z l n s := by
  have hg : sheetAlgHom (thickPointMap hQ z h) (thickGen hQ z m) = thickGen hQ z l :=
    Thickening.proj_eps h
  have hc : toThickPoint hQ z m ≫ thickPointMap hQ z h = toThickPoint hQ z l :=
    sheets_hom_ext (LinePoint.toThickening_comp _ h)
  have hterm : ∀ j, ((V.map (thickPointMap hQ z h)).app n).hom
      (thickGen hQ z m ^ j • ((V.map (toThickPoint hQ z m)).app n).hom (s j)) =
        thickGen hQ z l ^ j • ((V.map (toThickPoint hQ z l)).app n).hom (s j) := fun j => by
    rw [hV.map_smul, map_pow, hg, ← hc, V.map_comp]
    rfl
  rw [truncate, truncate, map_sum, sum_congr rfl fun j _ => hterm j]
  refine (sum_subset (range_mono h) fun j _ hj => ?_).symm
  rw [pow_eq_zero_of_le (not_lt.1 fun hlt => hj (mem_range.2 hlt))
    (show thickGen hQ z l ^ l = 0 from Thickening.eps_pow), zero_smul]

/-- **A series is a compatible family of truncations.** -/
theorem existsUnique_truncate (z : SheetsOf J) (x : ∀ m, (V.obj (thickPoint hQ z m)).obj n)
    (hx : ∀ {m l : ℕ} (h : l ≤ m), ((V.map (thickPointMap hQ z h)).app n).hom (x m) = x l) :
    ∃! s, ∀ m, truncate hQ V z m n s = x m := by
  choose c hc _ using fun m => hV.exists_truncate_eq (x m)
  refine ⟨fun i => c (i + 1) i, fun m => (sum_congr rfl fun i hi => ?_).trans (hc m),
    fun s hs => funext fun i => hV.eq_of_truncate_eq ((hs _).trans (hc _).symm) i.lt_succ_self⟩
  refine congrArg (fun a => thickGen hQ z m ^ i • ((V.map (toThickPoint hQ z m)).app n).hom a) ?_
  refine hV.eq_of_truncate_eq ((hc (i + 1)).trans ?_) i.lt_succ_self
  rw [← hx (Nat.succ_le_of_lt (mem_range.1 hi)), ← hc m, hV.transfer_truncate]

end IsThickeningCrystal

end LanglandsStatement.FormalLine

end
