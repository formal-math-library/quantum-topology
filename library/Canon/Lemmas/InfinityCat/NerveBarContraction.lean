import Canon.Lemmas.InfinityCat.NerveBarPaths

/-!
# Contracting the simplices of chains times simplices

Chains over objects times a simplex retract, by a simplicial homotopy, onto the first vertex of
the simplex; so a section that vanishes there has null homotopic normalised chain map.

## Main results

* `InfinityCat.RelativeNerve.nullHomotopic_of_vertex`
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity
  DerivedGeometry CategoryTheory.SimplicialObject

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} {j : SimplexCategory}

/-- The operator moved to the first vertex up to the place `i`. -/
def cut {n : ℕ} (i : Fin (n + 1)) (s : ⦋n⦌ ⟶ j) : ⦋n + 1⦌ ⟶ j :=
  SimplexCategory.Hom.mk
    ⟨fun t : Fin (n + 2) => if t.val ≤ i.val then 0 else s.toOrderHom (i.predAbove t),
      fun a b h => by
        by_cases ha : a.val ≤ i.val
        · simp only [if_pos ha]
          exact Fin.zero_le _
        · have hb : ¬ b.val ≤ i.val := fun hb => ha (le_trans h hb)
          simp only [if_neg ha, if_neg hb]
          exact s.toOrderHom.monotone (Fin.predAbove_right_monotone i h)⟩

/-- Maps of functors out of a degree of chains times a simplex agree if they do on generators. -/
theorem barTimes_app_hom_ext {n : SimplexCategory} {M : I ⥤ ModuleCat.{max u v} k}
    {f g : ((barTimes k I).obj j).obj (op n) ⟶ M}
    (h : ∀ i (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j),
      f.app i (gen x s) = g.app i (gen x s)) : f = g := by
  refine NatTrans.ext (funext fun i => freeModule_hom_ext k fun p => ?_)
  exact h i p.1 (stdSimplex.objEquiv p.2)

/-- The value of a face operator. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (t : Fin n) :
    (p.succAbove t).val = if t.val < p.val then t.val else t.val + 1 := by
  rcases lt_or_ge t.castSucc p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (show t.val < p.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, if_neg (show ¬t.val < p.val from not_lt.2 h)]
    rfl

/-- The value of a degeneracy operator. -/
theorem val_predAbove {n : ℕ} (p : Fin n) (t : Fin (n + 1)) :
    (p.predAbove t).val = if p.val < t.val then t.val - 1 else t.val := by
  rcases lt_or_ge p.castSucc t with h | h
  · rw [Fin.predAbove_of_castSucc_lt _ _ h, if_pos (show p.val < t.val from h)]
    rfl
  · rw [Fin.predAbove_of_le_castSucc _ _ h, if_neg (show ¬p.val < t.val from not_lt.2 h)]
    rfl

/-- The component of the contraction. -/
def cutMap {n : ℕ} (i : Fin (n + 1)) :
    ((barTimes k I).obj j).obj (op ⦋n⦌) ⟶ ((barTimes k I).obj j).obj (op ⦋n + 1⦌) where
  app a := (freeModule k).map
    (↾fun p : OverSimplex (𝟙 (nerve I)) a ⦋n⦌ × (stdSimplex.{u}.obj j).obj (op ⦋n⦌) =>
      (p.1.restrict (SimplexCategory.σ i),
        stdSimplex.objEquiv.symm (cut i (stdSimplex.objEquiv p.2))))
  naturality a b g := freeModule_hom_ext k fun p => by
    obtain ⟨x, s⟩ := p
    obtain ⟨s, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    refine (congrArg ((freeModule k).map _) (barTimes_obj_obj_map_gen g x s)).trans
      ((Finsupp.mapDomain_single).trans (Eq.trans ?_ (congrArg
        ((((barTimes k I).obj j).obj (op ⦋n + 1⦌)).map g) (Finsupp.mapDomain_single.symm))))
    refine Eq.trans ?_ (barTimes_obj_obj_map_gen g (x.restrict (SimplexCategory.σ i)) (cut i s)).symm
    exact congrArg (fun y => gen (k := k) y (cut i s)) (OverSimplex.ext rfl
      ((Category.assoc _ _ _).symm.trans (Category.id_comp _).symm))

/-- The contraction on generators. -/
@[simp]
theorem cutMap_gen {n : ℕ} (i : Fin (n + 1)) {a : I} (x : OverSimplex (𝟙 (nerve I)) a ⦋n⦌)
    (s : ⦋n⦌ ⟶ j) :
    (cutMap (k := k) i).app a (gen x s) = gen (x.restrict (SimplexCategory.σ i)) (cut i s) :=
  Finsupp.mapDomain_single

/-- Two composites out of a degree agree if restrictions and operators agree. -/
theorem gen_congr {n : SimplexCategory} {a : I} {x y : OverSimplex (𝟙 (nerve I)) a n}
    {s t : n ⟶ j} (h : x = y) (h' : ∀ l, s.toOrderHom l = t.toOrderHom l) :
    gen (k := k) x s = gen y t := by
  rw [h, SimplexCategory.Hom.ext s t (OrderHom.ext _ _ (funext h'))]

variable (k I j) in
/-- The retraction of chains times a simplex onto its first vertex. -/
def toVertex : (barTimes k I).obj j ⟶ (barTimes k I).obj j :=
  (barTimes k I).map (SimplexCategory.const j j 0)

/-- The retraction on generators. -/
theorem toVertex_gen {n : SimplexCategory} {a : I} (x : OverSimplex (𝟙 (nerve I)) a n)
    (s : n ⟶ j) :
    ((toVertex k I j).app (op n)).app a (gen x s) = gen x (s ≫ SimplexCategory.const j j 0) :=
  barTimes_map_gen _ x s

variable (k I j) in
/-- The homotopy from the retraction to the identity. -/
def contraction : CategoryTheory.SimplicialObject.Homotopy (toVertex k I j) (𝟙 _) where
  h i := cutMap i
  h_zero_comp_δ_zero n := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen 0 x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (gen_congr ?_ fun t => ?_))
    · rw [OverSimplex.restrict_restrict, SimplexCategory.δ_comp_σ_self' (by rfl)]
      exact congrArg (fun f => f x) (congrArg (ConcreteCategory.hom ·) ((overObj _ a).map_id _))
    · change (if (Fin.succAbove (0 : Fin (n + 2)) t).val ≤ 0 then 0 else _) = s.toOrderHom t
      rw [if_neg (by simp)]
      exact congrArg s.toOrderHom (Fin.ext (by simp [SimplexCategory.δ]))
  h_last_comp_δ_last n := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_) (toVertex_gen x s).symm))
    · rw [OverSimplex.restrict_restrict, SimplexCategory.δ_comp_σ_succ' (by simp)]
      exact congrArg (fun f => f x) (congrArg (ConcreteCategory.hom ·) ((overObj _ a).map_id _))
    · change (if (Fin.succAbove (Fin.last (n + 1)) t).val ≤ n then (0 : Fin (j.len + 1)) else _) = 0
      rw [if_pos (by simp; omega)]
  h_succ_comp_δ_castSucc_of_lt {n} i l hil := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_)
        ((congrArg _ (barTimes_obj_map_gen _ x s)).trans (cutMap_gen _ _ _)).symm))
    · rw [OverSimplex.restrict_restrict, OverSimplex.restrict_restrict,
        SimplexCategory.δ_comp_σ_of_le hil]
    · change (if _ then (0 : Fin (j.len + 1)) else _) = (if _ then (0 : Fin (j.len + 1)) else _)
      refine if_congr ?_ rfl (congrArg s.toOrderHom (Fin.ext ?_))
      all_goals
        simp [SimplexCategory.δ, val_succAbove, val_predAbove] at *
        simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at *
        split_ifs <;> omega
  h_succ_comp_δ_castSucc_succ {n} l := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_)
        ((congrArg _ (cutMap_gen _ x s)).trans (barTimes_obj_map_gen _ _ _)).symm))
    · rw [OverSimplex.restrict_restrict, OverSimplex.restrict_restrict,
        SimplexCategory.δ_comp_σ_self' (by simp [Fin.castSucc_succ]),
        SimplexCategory.δ_comp_σ_succ' (by simp)]
    · change (if _ then (0 : Fin (j.len + 1)) else _) = (if _ then (0 : Fin (j.len + 1)) else _)
      refine if_congr ?_ rfl (congrArg s.toOrderHom (Fin.ext ?_))
      all_goals
        simp [SimplexCategory.δ, val_succAbove, val_predAbove] at *
        split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt {n} i l hli := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_)
        ((congrArg _ (barTimes_obj_map_gen _ x s)).trans (cutMap_gen _ _ _)).symm))
    · rw [OverSimplex.restrict_restrict, OverSimplex.restrict_restrict,
        SimplexCategory.δ_comp_σ_of_gt hli]
    · change (if _ then (0 : Fin (j.len + 1)) else _) = (if _ then (0 : Fin (j.len + 1)) else _)
      refine if_congr ?_ rfl (congrArg s.toOrderHom (Fin.ext ?_))
      all_goals
        simp [SimplexCategory.δ, val_succAbove, val_predAbove] at *
        simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc] at *
        split_ifs <;> omega
  h_comp_σ_castSucc_of_le {n} i l hil := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_)
        ((congrArg _ (barTimes_obj_map_gen _ x s)).trans (cutMap_gen _ _ _)).symm))
    · rw [OverSimplex.restrict_restrict, OverSimplex.restrict_restrict,
        SimplexCategory.σ_comp_σ hil]
    · change (if _ then (0 : Fin (j.len + 1)) else _) = (if _ then (0 : Fin (j.len + 1)) else _)
      refine if_congr ?_ rfl (congrArg s.toOrderHom (Fin.ext ?_))
      all_goals
        simp [SimplexCategory.σ, val_predAbove] at *
        simp only [Fin.le_def] at *
        split_ifs <;> omega
  h_comp_σ_succ_of_lt {n} i l hli := barTimes_app_hom_ext fun a x s => by
    refine (congrArg _ (cutMap_gen _ x s)).trans ((barTimes_obj_map_gen _ _ _).trans
      (Eq.trans (gen_congr ?_ fun t => ?_)
        ((congrArg _ (barTimes_obj_map_gen _ x s)).trans (cutMap_gen _ _ _)).symm))
    · rw [OverSimplex.restrict_restrict, OverSimplex.restrict_restrict,
        ← SimplexCategory.σ_comp_σ hli]
    · change (if _ then (0 : Fin (j.len + 1)) else _) = (if _ then (0 : Fin (j.len + 1)) else _)
      refine if_congr ?_ rfl (congrArg s.toOrderHom (Fin.ext ?_))
      all_goals
        simp [SimplexCategory.σ, val_predAbove] at *
        simp only [Fin.le_def] at *
        split_ifs <;> omega

/-- The normalised chain map through the alternating one. -/
theorem normalized_map_eq {P : SimplicialObject (I ⥤ ModuleCat.{max u v} k)} (f : P ⟶ G) :
    (normalizedMooreComplex _).map f =
      (inclusionOfMooreComplexMap P ≫ (alternatingFaceMapComplex _).map f) ≫
        DoldKan.PInftyToNormalizedMooreComplex G := by
  rw [Category.assoc]
  refine Eq.trans ?_ (congrArg (inclusionOfMooreComplexMap P ≫ ·)
    (DoldKan.PInftyToNormalizedMooreComplex_naturality f).symm)
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _)
    (DoldKan.splitMonoInclusionOfMooreComplexMap P).id.symm)).trans (Category.assoc _ _ _)

/-- A section that vanishes at the first vertex has null homotopic normalised chain map. -/
theorem nullHomotopic_of_vertex (z : (sectionsGroup G).obj (op j))
    (hz : (sectionsGroup G).map (SimplexCategory.const j j 0).op z = 0) :
    Nonempty (_root_.Homotopy
      ((normalizedMooreComplex _).map (show (barTimes k I).obj j ⟶ G from z)) 0) := by
  let f : (barTimes k I).obj j ⟶ G := z
  have hf : toVertex k I j ≫ f = 0 := hz
  have H : _root_.Homotopy ((alternatingFaceMapComplex _).map f) 0 :=
    ((Homotopy.ofEq (by rw [Category.id_comp, Category.id_comp])).trans
      ((((contraction k I j).precomp (𝟙 _)).postcomp f).toChainHomotopy.symm)).trans
      (Homotopy.ofEq (by rw [Category.id_comp, hf, Functor.map_zero]))
  exact ⟨((Homotopy.ofEq (normalized_map_eq f)).trans
    ((H.compLeft (inclusionOfMooreComplexMap _)).compRight
      (DoldKan.PInftyToNormalizedMooreComplex G))).trans
    (Homotopy.ofEq (by simp only [comp_zero, zero_comp]; rfl))⟩

end InfinityCat.RelativeNerve
