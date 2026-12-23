import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherCat.BarInitGamma
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.GammaMonoidZero

/-!
# Natural numbers as cells of one dimension

For `j = 1`, `2`, `3` the bar construction of the natural numbers along the first `j` of three
indices is a symmetric monoidal 3-category with one cell in each dimension below `j`, the natural
numbers as cells of dimension `j` and only identities above. Its objects have duals and its cells
of dimension below `j` have adjoints. An adjunction between cells of dimension `j` has zero cells,
so there are no adjoints for `j`-morphisms, and a functor from a 3-category with adjoints for
`j`-morphisms sends every cell to zero.

## Main results

* `FurtherTheory.FdPartExamples.isSymmetricMonoidalComplete_cells`
* `FurtherTheory.FdPartExamples.eq_zeroTrans_of_admitsAdjoints`
* `FurtherTheory.FdPartExamples.admitsAdjoints_one_cells`
* `FurtherTheory.FdPartExamples.not_admitsAdjoints_cells`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.FdPartExamples

/-- The symmetric monoidal 3-category with one cell in each dimension below `j`, the natural
numbers as cells of dimension `j`, and only identities above. -/
abbrev cells (j : ℕ) (h : j ≤ 3) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (barInitGamma j 3 h).obj (AddCommMonCat.of ℕ)

/-- The value of a box function on the whole grid. -/
abbrev corner {k : ℕ} {m : Fin k → SimplexCategory} (c : boxSubmonoid ℕ m) : ℕ :=
  c.1 (fun _ => 0) (fun _ => Fin.last _)

/-- A box function of natural numbers is monotone in the box. -/
theorem le_of_subbox {k : ℕ} {m : Fin k → SimplexCategory} {F : GridVertex m → GridVertex m → ℕ}
    (hF : IsBoxFunction ℕ F) {p q p' q' : GridVertex m} (hp : ∀ i, p i ≤ p' i)
    (hq : ∀ i, q' i ≤ q i) : F p' q' ≤ F p q := by
  rw [hF.eq_boxSum]
  refine Finset.sum_le_sum_of_subset fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, fun i => ⟨(hp i).trans (hc.2 i).1, (hc.2 i).2.trans (hq i)⟩⟩

/-- The arrows of the homotopy category in the direction of the cells above dimension `j` are
constant. -/
theorem src_eq_tgt {j : ℕ} (hj : 0 < j) (h : j ≤ 3) (a : SimplexCategory)
    (u : HoArrow ((((cells j h).obj (1 : ℕ)).cells j).obj (op a))) : u.src = u.tgt := by
  obtain ⟨e, rfl⟩ := HoArrow.exists_eq_ofEdge (hasConstantPaths_discrete _) u
  refine funext fun x => Subtype.ext (funext fun p => funext fun q => ?_)
  interval_cases j <;>
    exact congrArg₂ ((e x).1) (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)

/-- A cell of dimension `j` with a right adjoint is zero. -/
theorem eq_zero_of_isAdjointPair {j : ℕ} (hj : 0 < j) (h : j ≤ 3)
    {f r : (((((cells j h).obj (1 : ℕ)).cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hf : AdmitsAdjoints.IsAdjointPair _ f r) : f = fun _ => 0 := by
  obtain ⟨ω, ⟨T, T', η, -, -, -, -, -, -, -, -, -, -, -, hs, ht, -⟩, ⟨e, -, hes, het⟩, -⟩ := hf
  have h13 := hs.symm.trans ((src_eq_tgt hj h ⦋1⦌ η).trans ht)
  have h12 := hes.symm.trans ((src_eq_tgt hj h ⦋1⦌ e).trans het)
  refine funext fun x => (boxSubmonoid.eval_corner_bijective ?_).1 (?_ : corner (f x) = 0)
  · interval_cases j <;> exact funext fun i => by fin_cases i <;> rfl
  have hle : corner (edgeOf (((cells j h).obj (1 : ℕ)).cells j) ω 1 2 x) ≤
      corner (edgeOf (((cells j h).obj (1 : ℕ)).cells j) ω 1 3 x) := by
    refine le_of_subbox (ω x).2 (fun i => ?_) (fun i => ?_) <;>
      interval_cases j <;> fin_cases i <;> exact Nat.le_of_ble_eq_true rfl
  have hzero : corner (edgeOf (((cells j h).obj (1 : ℕ)).cells j) ω 1 1 x) = 0 := by
    refine (ω x).2.1 _ _ ?_
    interval_cases j
    exacts [⟨0, le_rfl⟩, ⟨1, le_rfl⟩, ⟨2, le_rfl⟩]
  refine (congrArg corner (congrFun h12 x)).trans (Nat.le_zero.1 ?_)
  exact hle.trans ((congrArg corner (congrFun h13 x)).symm.trans hzero).le

/-- The first `j` entries of the index of the cells of dimension `j` are `⦋1⦌`. -/
theorem last_cellIndex_ne_zero {j : ℕ} (hj : 0 < j) (h : j ≤ 3) (i : Fin j) :
    Fin.last (((cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌)) (Fin.castLE h i)).len ≠ 0 := by
  interval_cases j <;> fin_cases i <;> exact Fin.ne_of_val_ne Nat.one_ne_zero

/-- A functor to `cells j` from a 3-category with adjoints for `j`-morphisms sends every
simplex to zero. -/
theorem eq_zeroTrans_of_admitsAdjoints {j : ℕ} (hj : 0 < j) (h : j ≤ 3)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : AdmitsAdjoints j (D.obj (1 : ℕ)))
    (T : D ⟶ cells j h) : T = gammaMonoid.zeroTrans D _ := by
  ext m K Δ s
  refine funext fun β => Subtype.ext ?_
  refine IsBoxFunction.ext_of_cells ((show Fin m → boxSubmonoid ℕ _ from
    ((T.app m).app K).app Δ s) β).2 (0 : boxSubmonoid ℕ _).2 fun c => ?_
  let L : Fin 3 → SimplexCategory := (cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌)
  let lo : ∀ i : Fin 3, Fin ((K.unop i).len + 1) := fun i =>
    if hi : (i : ℕ) < j then (c ⟨i, hi⟩).castSucc else 0
  let up : ∀ i : Fin 3, Fin ((K.unop i).len + 1) := fun i =>
    if hi : (i : ℕ) < j then (c ⟨i, hi⟩).succ else 0
  let θ : L ⟶ K.unop := fun i => SimplexCategory.Hom.mk
    ⟨fun t => if t = 0 then lo i else up i, fun t t' htt => by
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · by_cases hi : (i : ℕ) < j
        · exact (show lo i = (c ⟨i, hi⟩).castSucc from dif_pos hi).le.trans
            ((Fin.castSucc_le_succ _).trans (show up i = (c ⟨i, hi⟩).succ from dif_pos hi).ge)
        · exact (show lo i = 0 from dif_neg hi).le.trans (show up i = 0 from dif_neg hi).ge
      · exact absurd (le_antisymm (h₂ ▸ htt) (Fin.zero_le t)) h₁
      · exact le_rfl⟩
  let v := (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
  let s₁ := ((D.map (SegalGamma.segalMorphism m β)).app K).app Δ s
  let f := ((D.obj (1 : ℕ)).obj (op L)).map v (((D.obj (1 : ℕ)).map θ.op).app Δ s₁)
  obtain ⟨r, hr⟩ := (hD f).2
  have key := eq_zero_of_isAdjointPair hj h (exists_simplex_edges_map
    (Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
      (Functor.whiskerLeft (cellIndexFunctor j 3).op (T.app (1 : ℕ)))))
    (fun _ hω => UnitCounitCell.map _ hω) 1 2 2 3 f r hr)
  have n1 := congrArg (fun t => (t.app K).app Δ s) (T.naturality (SegalGamma.segalMorphism m β))
  have n2 := congrArg (fun t => t.app Δ s₁) ((T.app (1 : ℕ)).naturality θ.op)
  have n3 := congrArg (fun t => t (((D.obj (1 : ℕ)).map θ.op).app Δ s₁))
    (((T.app (1 : ℕ)).app (op L)).naturality v)
  have e := n3.symm.trans key
  have e' := congrArg corner (congrFun
    (((congrArg (((((cells j h).obj (1 : ℕ)).map θ.op)).app Δ) n1).symm.trans n2.symm).trans e)
      (0 : Fin 1))
  have hlo : ∀ i : Fin j, lo (Fin.castLE h i) = (c i).castSucc := fun i => dif_pos i.2
  have hup : ∀ i : Fin j, up (Fin.castLE h i) = (c i).succ := fun i => dif_pos i.2
  refine Eq.trans ?_ e'
  refine Eq.trans (congrArg₂ _ (funext fun i => ?_) (funext fun i => ?_))
    (congrArg (fun x => corner (boxSubmonoid.comap _ x))
      (gammaPush_segalMorphism m β _ (0 : Fin 1))).symm
  · exact (hlo i).symm.trans (show (if (0 : Fin ((L (Fin.castLE h i)).len + 1)) = 0
      then lo (Fin.castLE h i) else up (Fin.castLE h i)) = lo _ from if_pos rfl).symm
  · exact (hup i).symm.trans (show (if Fin.last (L (Fin.castLE h i)).len = 0
      then lo (Fin.castLE h i) else up (Fin.castLE h i)) = up _ from
        if_neg (last_cellIndex_ne_zero hj h i)).symm

/-- The examples are symmetric monoidal complete 3-fold Segal spaces. -/
theorem isSymmetricMonoidalComplete_cells {j : ℕ} (hj : 0 < j) (h : j ≤ 3) :
    IsSymmetricMonoidalComplete (cells j h) := by
  have hA : ∀ x y : ℕ, x + y = 0 → x = 0 := fun x y hxy => Nat.eq_zero_of_add_eq_zero_right hxy
  interval_cases j
  · have h₁ := fun m : SegalGamma => CobordismLurie.isCompleteNFoldSegal_extension
      (CobordismLurie.isCompleteNFoldSegal_barGamma_extension ℕ hA 1 m)
    exact ⟨⟨fun m => (h₁ m).1, fun m l => (isSymmetricMonoidal_barGamma (k := 1) ℕ).2 m
      ((initFunctor 1).op.obj ((initFunctor 2).op.obj l))⟩, h₁⟩
  · exact CobordismLurie.isSymmetricMonoidalComplete_barGamma_two_extension ℕ hA
  · exact ⟨isSymmetricMonoidal_barGamma (k := 3) ℕ, fun m =>
      (bar_isCompleteNFoldSegal fun _ _ e => funext fun i => hA _ _ (congrFun e i)).of_iso
        (barGammaObjIso ℕ m).symm⟩

/-- A point of a bisimplicial space of cells is degenerate when there is only one cell, and then
it has both adjoints. -/
theorem admitsAdjoints_of_degenerate {N : ℕ} {X : NUpleSimplicialSpace.{0} N} {j : ℕ}
    (hX : ∀ f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌, ∃ x, f = degenerateSimplex (X.cells j) 1 x) :
    AdmitsAdjoints j X := fun f => by
  obtain ⟨x, rfl⟩ := hX f
  exact ⟨⟨_, exists_simplex_edges_degenerateSimplex (X.cells j) x
    (unitCounitCell_degenerateSimplex x) 1 2 2 3⟩,
    ⟨_, exists_simplex_edges_degenerateSimplex (X.cells j) x
    (unitCounitCell_degenerateSimplex x) 1 2 2 3⟩⟩

/-- A level of `cells j` at `⟨m⟩` with a zero among the first `j` entries is a point. -/
theorem subsingleton_cells {j : ℕ} (h : j ≤ 3) (m : SegalGamma)
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (i : Fin j) (hK : (K.unop (Fin.castLE h i)).len = 0)
    (Δ : SimplexCategoryᵒᵖ) : Subsingleton ((((cells j h).obj m).obj K).obj Δ) :=
  ⟨fun c c' => funext fun a =>
    (boxSubmonoid.eq_zero_of_len_eq_zero (A := ℕ)
      (m := fun i : Fin j => K.unop (Fin.castLE h i)) (i := i) hK (c a)).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero (A := ℕ)
      (m := fun i : Fin j => K.unop (Fin.castLE h i)) (i := i) hK (c' a)).symm⟩

/-- Objects of every example have duals: there is one object. -/
theorem admitsAdjoints_delooping_cells {j : ℕ} (hj : 0 < j) (h : j ≤ 3) :
    AdmitsAdjoints 1 ((delooping (cells j h)).obj (1 : ℕ)) := by
  interval_cases j <;> exact admitsAdjoints_of_degenerate fun f => ⟨fun _ => 0,
    (subsingleton_cells h _ ⟨0, hj⟩ (by rfl) _).elim _ _⟩

/-- The examples with a nontrivial cell above dimension 1 have adjoints for 1-morphisms. -/
theorem admitsAdjoints_one_cells {j : ℕ} (hj : 1 < j) (h : j ≤ 3) :
    AdmitsAdjoints 1 ((cells j h).obj (1 : ℕ)) := by
  interval_cases j <;> exact admitsAdjoints_of_degenerate fun f => ⟨fun _ => 0,
    (subsingleton_cells h (1 : ℕ) ⟨1, hj⟩ (by rfl) _).elim _ _⟩

/-- In the example with natural numbers as 1-morphisms every 2-morphism is an identity, so it has
adjoints. -/
theorem admitsAdjoints_two_cells_one (h : 1 ≤ 3) :
    AdmitsAdjoints 2 ((cells 1 h).obj (1 : ℕ)) :=
  admitsAdjoints_of_degenerate fun f =>
    ⟨((((((cells 1 h).obj (1 : ℕ)).cells 2).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) f,
      funext fun x => Subtype.ext (funext fun p =>
    funext fun q => congrArg₂ ((f x).1) (funext fun i => by fin_cases i; rfl)
      (funext fun i => by fin_cases i; rfl))⟩

/-- The zero simplex of a level. -/
abbrev zeroCell {j : ℕ} {h : j ≤ 3} (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (Δ : SimplexCategoryᵒᵖ) : (((cells j h).obj m).obj K).obj Δ :=
  fun _ => 0

/-- There is a cell of dimension `j` other than zero. -/
theorem exists_ne_zeroCell {j : ℕ} (hj : 0 < j) (h : j ≤ 3) :
    ∃ c, c ≠ zeroCell (h := h) (1 : ℕ) (op ((cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌))) (op ⦋0⦌) := by
  obtain ⟨c, c₀, hne⟩ := barInitGamma.exists_vertex_ne h
    (K := (cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌)) fun i => by
      interval_cases j <;> fin_cases i <;> rfl
  by_cases hc : c = zeroCell (h := h) _ _ _
  exacts [⟨c₀, fun h0 => hne (hc.trans h0.symm)⟩, ⟨c, hc⟩]

/-- The natural numbers as cells of dimension `j` have no adjoints: only zero has one. -/
theorem not_admitsAdjoints_cells {j : ℕ} (hj : 0 < j) (h : j ≤ 3) :
    ¬ AdmitsAdjoints j ((cells j h).obj (1 : ℕ)) := fun hD => by
  obtain ⟨c, hc⟩ := exists_ne_zeroCell hj h
  exact hc (congrArg (fun T => ((T.app (1 : ℕ)).app _).app _ c)
    (eq_zeroTrans_of_admitsAdjoints hj h hD (𝟙 _)))

end FurtherTheory.FdPartExamples
