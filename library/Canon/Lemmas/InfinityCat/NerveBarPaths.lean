import Canon.Lemmas.InfinityCat.NerveBarSectionsMap

/-!
# Sections with values in paths that start at zero

Moving the vertices that a section sends to the first vertex of a simplex onto the start of the
paths contracts the sections with values in paths that start at zero.

## Main results

* `InfinityCat.RelativeNerve.exists_path_filler`
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity
  CategoryTheory.SimplicialObject DerivedGeometry

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}

/-- A section with a vanishing face vanishes at the operators that avoid it. -/
theorem value_eq_zero_of_avoid {m : ℕ} (z : (sectionsGroup G).obj (op ⦋m + 1⦌)) (l : Fin (m + 2))
    (hl : (sectionsGroup G).δ l z = 0) {n : SimplexCategory} {i : I}
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ ⦋m + 1⦌) (hs : ∀ t, s.toOrderHom t ≠ l) :
    value z x s = 0 := by
  obtain ⟨s', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' s l hs
  refine (value_map (SimplexCategory.δ l) z x s').symm.trans ?_
  exact (congrArg (fun w => value w x s') hl).trans rfl

/-- The vertices over `0` moved to a new first vertex. -/
def collapse {n j : SimplexCategory} (s : n ⟶ j) : ⦋n.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 fun t => if s.toOrderHom t = 0 then 0 else t.succ, fun a b h => by
      induction a using Fin.cases with
      | zero => simp
      | succ a =>
        induction b using Fin.cases with
        | zero => simp at h
        | succ b =>
          have hab : a ≤ b := by simpa using h
          simp only [Fin.cases_succ]
          by_cases ha : s.toOrderHom a = 0
          · rw [if_pos ha]
            exact Fin.zero_le _
          · have hb : s.toOrderHom b ≠ 0 := fun hb =>
              ha (le_antisymm ((s.toOrderHom.monotone hab).trans hb.le) (Fin.zero_le _))
            rw [if_neg ha, if_neg hb]
            exact Fin.succ_le_succ_iff.2 hab⟩

/-- Moving vertices commutes with operators. -/
theorem consVertex_comp_collapse {n n' j : SimplexCategory} (θ : n' ⟶ n) (s : n ⟶ j) :
    SimplexCategory.consVertexMap θ ≫ collapse s =
      collapse (θ ≫ s) ≫ SimplexCategory.consVertexMap θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun t => ?_)))
  change (if s.toOrderHom (θ.toOrderHom t) = 0 then (0 : Fin (n.len + 2)) else
      (θ.toOrderHom t).succ) = (SimplexCategory.consVertexMap θ).toOrderHom
      (if s.toOrderHom (θ.toOrderHom t) = 0 then (0 : Fin (n'.len + 2)) else t.succ)
  by_cases h : s.toOrderHom (θ.toOrderHom t) = 0
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

/-- Moving vertices keeps the first vertex. -/
theorem const_comp_collapse {n j : SimplexCategory} (s : n ⟶ j) :
    SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 ≫ collapse s =
      SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

variable (G) in
/-- A path as a simplex of one dimension more. -/
def pathValue (n : SimplexCategory) :
    (pathObject G).obj (op n) ⟶ G.obj (op ⦋n.len + 1⦌) :=
  (pathIncl G).app (op n)

variable (G) in
/-- The paths with the vertices over `0` moved to the start. -/
def collapsePath {n j : SimplexCategory} (s : n ⟶ j) :
    (pathObject G).obj (op n) ⟶ (pathObject G).obj (op n) :=
  liftPath G (n := n.len) (pathValue G n ≫ G.map (collapse s).op) (by
    rw [Category.assoc, ← G.map_comp, ← op_comp, const_comp_collapse]
    exact pathIncl_vertex G (op n))

/-- The paths with vertices moved, as simplices of one dimension more. -/
theorem collapsePath_apply {n j : SimplexCategory} (s : n ⟶ j) {i : I}
    (a : ((pathObject G).obj (op n)).obj i) :
    (pathValue G n).app i ((collapsePath G s).app i a) =
      (G.map (collapse s).op).app i ((pathValue G n).app i a) :=
  congr(($(liftPath_simplex G (n := n.len) (pathValue G n ≫ G.map (collapse s).op)
    _)).app i a)

/-- A path is determined by its simplex of one dimension more. -/
theorem pathIncl_injective (n : SimplexCategory) (i : I) :
    Function.Injective ((pathValue G n).app i) :=
  (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono (((pathIncl G).app (op n)).app i)))

/-- The simplex of one dimension more of a restricted path. -/
theorem pathIncl_map {n n' : SimplexCategory} (θ : n' ⟶ n) {i : I}
    (a : ((pathObject G).obj (op n)).obj i) :
    (pathValue G n').app i (((pathObject G).map θ.op).app i a) =
      (G.map (SimplexCategory.consVertexMap θ).op).app i ((pathValue G n).app i a) :=
  congr(($((pathIncl G).naturality θ.op)).app i a)

/-- Moving no vertex changes nothing. -/
theorem collapsePath_of_ne_zero {n j : SimplexCategory} (s : n ⟶ j)
    (h : ∀ t, s.toOrderHom t ≠ 0) {i : I} (a : ((pathObject G).obj (op n)).obj i) :
    (collapsePath G s).app i a = a := by
  apply pathIncl_injective (G := G)
  rw [collapsePath_apply]
  have : collapse s = 𝟙 _ := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext (Fin.cases rfl fun t => if_neg (h t))))
  rw [this, op_id, G.map_id]
  rfl

/-- Moving all vertices gives the zero path. -/
theorem collapsePath_of_eq_zero {n j : SimplexCategory} (s : n ⟶ j)
    (h : ∀ t, s.toOrderHom t = 0) {i : I} (a : ((pathObject G).obj (op n)).obj i) :
    (collapsePath G s).app i a = 0 := by
  apply pathIncl_injective (G := G)
  rw [collapsePath_apply, map_zero]
  have : collapse s = SimplexCategory.const ⦋n.len + 1⦌ ⦋0⦌ 0 ≫
      SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext (Fin.cases rfl fun t => if_pos (h t))))
  rw [this, op_comp, G.map_comp]
  have hv : ((G.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op).app i)
      ((pathValue G n).app i a) = 0 :=
    congr(($(pathIncl_vertex G (op n))).app i a)
  exact (congrArg ((G.map _).app i) hv).trans (map_zero _)

/-- Moving vertices sees a path only through the others. -/
theorem collapsePath_map {n j : SimplexCategory} (s : n ⟶ j) (ρ : n ⟶ n)
    (h : ∀ t, s.toOrderHom t ≠ 0 → ρ.toOrderHom t = t) {i : I}
    (a : ((pathObject G).obj (op n)).obj i) :
    (collapsePath G s).app i (((pathObject G).map ρ.op).app i a) = (collapsePath G s).app i a := by
  apply pathIncl_injective (G := G)
  rw [collapsePath_apply, collapsePath_apply, pathIncl_map]
  have : collapse s ≫ SimplexCategory.consVertexMap ρ = collapse s := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (Fin.cases rfl fun t => ?_)))
    change (SimplexCategory.consVertexMap ρ).toOrderHom
        (if s.toOrderHom t = 0 then (0 : Fin (n.len + 2)) else t.succ) =
      if s.toOrderHom t = 0 then (0 : Fin (n.len + 2)) else t.succ
    by_cases ht : s.toOrderHom t = 0
    · rw [if_pos ht]
      rfl
    · rw [if_neg ht]
      exact congrArg Fin.succ (h t ht)
  conv_rhs => rw [← this, op_comp, G.map_comp]
  rfl

/-- Forgetting the distinction of the first two vertices, on values. -/
theorem val_predAbove_zero {p : ℕ} (y : Fin (p + 3)) :
    ((0 : Fin (p + 2)).predAbove y).val = y.val - 1 := by
  induction y using Fin.cases with
  | zero => rfl
  | succ y => simp

/-- A section without faces with values in paths that start at zero bounds. -/
theorem exists_path_filler {m : ℕ} (z : (sectionsGroup (pathObject G)).obj (op ⦋m⦌))
    (hz : HasNoFaces (A := sectionsGroup (pathObject G)) z) :
    ∃ w : (sectionsGroup (pathObject G)).obj (op ⦋m + 1⦌),
      (sectionsGroup (pathObject G)).δ 0 w = z ∧
        ∀ l : Fin (m + 1), (sectionsGroup (pathObject G)).δ l.succ w = 0 := by
  let f : ∀ n i, OverSimplex (𝟙 (nerve I)) i n → (n ⟶ ⦋m + 1⦌) →
      ((pathObject G).obj (op n)).obj i := fun n i x s =>
    (collapsePath G s).app i (value z x (s ≫ SimplexCategory.σ 0))
  have hI : ∀ n ⦃i i' : I⦄ (g : i ⟶ i') x s,
      ((pathObject G).obj (op n)).map g (f n i x s) = f n i' ⟨x.simplex, x.hom ≫ g⟩ s := by
    intro n i i' g x s
    refine Eq.trans ?_ (congrArg ((collapsePath G s).app i') (obj_map_value z g x _))
    exact congr($((collapsePath G s).naturality g) (value z x (s ≫ SimplexCategory.σ 0))).symm
  have hΔ : ∀ ⦃n n'⦄ (θ : n' ⟶ n) i (x : OverSimplex (𝟙 (nerve I)) i n) s,
      ((pathObject G).map θ.op).app i (f n i x s) = f n' i (x.restrict θ) (θ ≫ s) := by
    intro n n' θ i x s
    apply pathIncl_injective (G := G)
    rw [pathIncl_map, collapsePath_apply, collapsePath_apply, Category.assoc,
      ← map_value z θ x (s ≫ SimplexCategory.σ 0), pathIncl_map]
    have h := congrArg (fun φ => G.map φ.op) (consVertex_comp_collapse θ s)
    simp only [op_comp, G.map_comp] at h
    exact congr(($h).app i _)
  let w : (sectionsGroup (pathObject G)).obj (op ⦋m + 1⦌) := descBarTimes f hI hΔ
  have hw : ∀ n i (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ ⦋m + 1⦌),
      value w x s = f n i x s := fun n i x s => descBarTimes_gen f hI hΔ x s
  refine ⟨w, section_ext fun n i x s => ?_, fun l => section_ext fun n i x s => ?_⟩
  · refine (value_map _ w x s).trans ((hw n i x _).trans ?_)
    refine (collapsePath_of_ne_zero _ (fun t => ?_) _).trans ?_
    · exact Fin.succ_ne_zero (s.toOrderHom t)
    · refine congrArg (value z x) ?_
      rw [Category.assoc]
      exact (congrArg (s ≫ ·) (SimplexCategory.δ_comp_σ_self (i := 0))).trans (Category.comp_id _)
  · refine (value_map _ w x s).trans ((hw n i x _).trans ?_)
    change _ = (0 : ((pathObject G).obj (op n)).obj i)
    cases m with
    | zero =>
      refine collapsePath_of_eq_zero _ (fun t => ?_) _
      change (Fin.succAbove l.succ (s.toOrderHom t)) = 0
      obtain rfl := Fin.eq_zero l
      rw [Fin.eq_zero (s.toOrderHom t)]
      rfl
    | succ p =>
      generalize hs' : s ≫ SimplexCategory.δ l.succ = s'
      have hs₁ : ∀ t, s'.toOrderHom t ≠ l.succ := fun t => by
        subst hs'
        exact Fin.succAbove_ne _ _
      change (collapsePath G s').app i (value z x (s' ≫ SimplexCategory.σ 0)) = 0
      induction l using Fin.cases with
      | succ q =>
        rw [value_eq_zero_of_avoid z q.succ (hz q.succ) x _ fun t => ?_, map_zero]
        change Fin.predAbove (0 : Fin (p + 2)) (s'.toOrderHom t) ≠ q.succ
        intro e
        refine hs₁ t (Fin.ext ?_)
        have e' := congrArg Fin.val e
        rw [val_predAbove_zero, Fin.val_succ] at e'
        simp only [Fin.val_succ]
        omega
      | zero =>
        by_cases hall : ∀ t, s'.toOrderHom t = 0
        · exact collapsePath_of_eq_zero _ hall _
        push Not at hall
        let T := Finset.univ.filter fun t => s'.toOrderHom t ≠ 0
        have hT : T.Nonempty := hall.imp fun t ht => by simpa [T] using ht
        let u := T.min' hT
        have hu : s'.toOrderHom u ≠ 0 := by simpa [T] using T.min'_mem hT
        let ρ : n ⟶ n := SimplexCategory.Hom.mk
          ⟨fun t => max t u, fun a b h => max_le_max h le_rfl⟩
        rw [← collapsePath_map s' ρ (fun t ht => max_eq_left (T.min'_le t (by simpa [T] using ht))),
          map_value z ρ x, value_eq_zero_of_avoid z 0 (hz 0) _ _ fun t => ?_, map_zero]
        change Fin.predAbove (0 : Fin (p + 2)) (s'.toOrderHom (max t u)) ≠ 0
        have hne : s'.toOrderHom (max t u) ≠ 0 := fun e => hu (le_antisymm
          ((s'.toOrderHom.monotone (le_max_right t u)).trans e.le) (Fin.zero_le _))
        intro e
        refine hs₁ (max t u) (Fin.ext ?_)
        have e' := congrArg Fin.val e
        have hne' : (s'.toOrderHom (max t u)).val ≠ 0 := fun h => hne (Fin.ext h)
        rw [val_predAbove_zero, Fin.val_zero] at e'
        simp only [Fin.val_succ, Fin.val_zero]
        omega

end InfinityCat.RelativeNerve
