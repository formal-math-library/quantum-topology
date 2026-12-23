import Canon.ChainFactorization.DeligneCentre
import Canon.FurtherTheory.CubesProduct
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.FurtherTheory.IntervalModules

/-!
# Intervals of grids among unions of intervals

On the families of intervals of grids the product of families of unions of cubes is the product
of grids with such families, and the colours of the intervals are the intervals of the grid.

## Main results

* `FurtherTheory.toCubeFamilies_cubesProduct`: the products agree.
* `FurtherTheory.toCubeFamilies_intervalModules`: the colours agree.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat ChainFactorization Opposite MonoidalCategory

noncomputable section

namespace FurtherTheory

open CubePairs LittleIntervals

variable {d n : ℕ}

/-- Rectilinear embeddings between renamed unions of cubes are the same where they move each
cube alike. -/
theorem heq_of_map_eq {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    {e : Emb1 (Sum.inl a : Piece n) (Sum.inl b)} {e' : Emb1 (Sum.inl a' : Piece n) (Sum.inl b')}
    (he : e.IsRect) (he' : e'.IsRect)
    (hm : ∀ c y, ((e.map (c, y)).1 : ℕ) = (e'.map (c.cast ha, y)).1 ∧
      (e.map (c, y)).2 = (e'.map (c.cast ha, y)).2) : HEq e e' := by
  subst ha hb
  exact heq_of_eq (Emb1.eq_of_isRect_of_map_eq he he' (ContinuousMap.ext fun p =>
    Prod.ext (Fin.ext (hm p.1 p.2).1) (hm p.1 p.2).2))

/-- Morphisms between families with renamed members are the same where their slots are. -/
theorem hom_heq {N M : ℕ} {P P' : Fin N → Piece n} {Q Q' : Fin M → Piece n} (hP : P = P')
    (hQ : Q = Q') (f : (FrFam.of P : FrFam.{w} n) ⟶ FrFam.of Q)
    (f' : (FrFam.of P' : FrFam.{w} n) ⟶ FrFam.of Q')
    (hi : ∀ z, (f.1 z).index = (f'.1 z).index)
    (he : ∀ z j e e', f.1 z = Sum.inr ⟨j, e⟩ → f'.1 z = Sum.inr ⟨j, e'⟩ → HEq e e') :
    HEq f f' := by
  subst hP hQ
  refine heq_of_eq (Subtype.ext (funext fun z => ?_))
  have h := hi z
  rcases hf : f.1 z with u | ⟨j, e⟩ <;> rcases hf' : f'.1 z with u' | ⟨j', e'⟩ <;>
    rw [hf, hf'] at h
  · exact (Option.some_ne_none _ (Eq.symm h)).elim
  · exact (Option.some_ne_none _ h).elim
  · obtain rfl : j = j' := Option.some.inj h
    rw [eq_of_heq (he z j e e' hf hf')]

variable {g g' : CubeGrid.{w} 1}

/-- The interval of a grid in another, as the embedding of one cube in one. -/
theorem exists_cubesMap_eq (γ : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {j : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map γ i = some j) :
    (CubeGrid.cubesMap γ).1 i = Sum.inr ⟨j, Emb1.ofRect (gridRel g g' i j)⟩ := by
  change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map γ i) _ = _
  rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl

/-- The index of the morphism of cubes of a morphism of grids. -/
theorem index_cubesMap (γ : g ⟶ g') (i : Fin (DeltaN.numCells g.shape)) :
    ((CubeGrid.cubesMap γ).1 i).index = Grid.cells.map γ i :=
  FrFam.Slot.index_ofOption (Y := CubeGrid.cubes g') _ _ fun _ _ => Option.some_ne_none _

/-- The product with a single interval, cube by cube, is the product with the interval map. -/
theorem heq_pairPieceEmb (h : 1 + d = d + 1) (σ : RectMap 1) {P Q : Piece d} (e : Emb1 P Q)
    (he : e.IsRect) {ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1)} (hε : ε = Emb1.ofRect σ)
    (hε' : ε.IsRect) : HEq (pairPieceEmb h ε hε' e he) (prodPiece σ e he) := by
  subst hε
  match P, Q, e, he with
  | Sum.inr _, _, _, he => exact he.elim
  | Sum.inl _, Sum.inr _, _, he => exact he.elim
  | Sum.inl a, Sum.inl b, e, he =>
    refine heq_of_map_eq (one_mul a) (one_mul b) (isRect_pairPieceEmb h _ hε' e he)
      (isRect_consEmb σ e he) fun c y => ?_
    have hs : (finProdFinEquiv.symm c).2 = c.cast (one_mul a) := Fin.ext (by
      have := c.2
      simp only [finProdFinEquiv_symm_apply, Fin.modNat]
      exact Nat.mod_eq_of_lt (by simpa using this))
    have hp : rectPart (Emb1.ofRect σ) hε' (finProdFinEquiv.symm c).1 = σ :=
      Subtype.ext (rectCoeffs_eq _ hε' (ρ := σ)
        (c' := rectTarget (Emb1.ofRect σ) (finProdFinEquiv.symm c).1)
        fun z => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl).2
    change ((finProdFinEquiv (rectTarget (Emb1.ofRect σ) (finProdFinEquiv.symm c).1,
        rectTarget e (finProdFinEquiv.symm c).2) : ℕ) = rectTarget e (c.cast (one_mul a))) ∧
      (joinRect h (rectPart (Emb1.ofRect σ) hε' (finProdFinEquiv.symm c).1)
        (rectPart e he (finProdFinEquiv.symm c).2)).apply y =
          (consRect σ (rectPart e he (c.cast (one_mul a)))).apply y
    rw [hp, hs]
    refine ⟨?_, congrArg (RectMap.apply · y) ?_⟩
    · simp [finProdFinEquiv]
    · refine RectMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        induction i using Fin.cases with
        | zero =>
          have : Fin.cast h.symm 0 = Fin.castAdd d (0 : Fin 1) := Fin.ext (by simp)
          simp [joinRect, consRect, RectMap.scale, RectMap.shift, this]
        | succ i =>
          have : Fin.cast h.symm i.succ = Fin.natAdd 1 i :=
            Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega)
          simp [joinRect, consRect, RectMap.scale, RectMap.shift, this]

/-- The members of the product with a grid. -/
theorem pieces_pairFam (g : CubeGrid.{w} 1) (X : FrFam.{w} d) :
    (fun z : Fin (DeltaN.numCells g.shape * X.card) => pairPiece (d + 1)
      ((CubeGrid.cubes g).piece (finProdFinEquiv.symm z).1)
      (X.piece (finProdFinEquiv.symm z).2)) =
      fun z => Sum.inl (cubeCount (X.piece (finProdFinEquiv.symm z).2)) :=
  funext fun _ => congrArg Sum.inl (one_mul _)

/-- The product of the cubes of a morphism of grids with a morphism is their product. -/
theorem heq_pairHom_cubesMap (h : 1 + d = d + 1) (γ : g ⟶ g')
    (hγ : FrFam.Hom.IsRectilinear (CubeGrid.cubesMap γ)) {X Y : FrFam.{w} d} (f : X ⟶ Y)
    (hf : FrFam.Hom.IsRectilinear f) :
    HEq (pairHom h (CubeGrid.cubesMap γ) hγ f hf) (prodHom γ f hf) := by
  have hp : pairIndex (CubeGrid.cubesMap γ) f = prodIndex γ f :=
    congrArg (fun α : Fin (DeltaN.numCells g.shape) → Option (Fin (DeltaN.numCells g'.shape)) =>
      (FinPtd.smash.{w}.map ((α, (FrFam.indexFunctor d).map f) :
        (Grid.cells.obj g, (FrFam.indexFunctor d).obj X) ⟶
          (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y)) :
        Fin (DeltaN.numCells g.shape * X.card) → Option (Fin (DeltaN.numCells g'.shape * Y.card))))
      (funext (index_cubesMap γ))
  have hne : ∀ {z z'}, prodIndex γ f z = some z' → prodData g g' f hf z z' ≠ none := fun hz hn =>
    Option.some_ne_none _ ((prodData_eq g g' hf (prodIndex_eq_some hz).2).symm.trans hn)
  refine hom_heq (pieces_pairFam g X) (pieces_pairFam g' Y) _ _ (fun z => ?_)
    fun z j e e' he he' => ?_
  · exact (FrFam.Slot.index_ofOption (Y := pairFam (d + 1) (CubeGrid.cubes g') Y) _ _
      fun _ hz => pairData_ne_none h hγ hf hz).trans ((congrFun hp z).trans
        (FrFam.Slot.index_ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y) _ _
          fun _ hz => hne hz).symm)
  · have hz : prodIndex γ f z = some j := ((FrFam.Slot.index_ofOption
      (Y := prodFam (DeltaN.numCells g'.shape) Y) _ _ fun _ hz => hne hz).symm.trans
        (congrArg FrFam.Slot.index he'))
    obtain ⟨hx, hy⟩ := pairIndex_eq_some ((congrFun hp z).trans hz)
    have e₁ : (Sum.inr ⟨j, e⟩ : FrFam.Slot _ (pairFam (d + 1) (CubeGrid.cubes g') Y)) = _ :=
      he.symm.trans ((congrArg (fun o => FrFam.Slot.ofOption
      (Y := pairFam (d + 1) (CubeGrid.cubes g') Y) o _) ((congrFun hp z).trans hz)).trans
        (FrFam.Slot.ofOption_some_of_eq_some (Y := pairFam (d + 1) (CubeGrid.cubes g') Y)
          (pairData_eq h hγ hf hx hy)))
    have e₂ : (Sum.inr ⟨j, e'⟩ : FrFam.Slot _ (prodFam (DeltaN.numCells g'.shape) Y)) = _ :=
      he'.symm.trans ((congrArg (fun o => FrFam.Slot.ofOption
      (Y := prodFam (DeltaN.numCells g'.shape) Y) o _) hz).trans
        (FrFam.Slot.ofOption_some_of_eq_some (Y := prodFam (DeltaN.numCells g'.shape) Y)
          (prodData_eq g g' hf (prodIndex_eq_some hz).2)))
    rw [eq_of_heq (Sigma.mk.inj (Sum.inr.inj e₁)).2, eq_of_heq (Sigma.mk.inj (Sum.inr.inj e₂)).2]
    exact heq_pairPieceEmb h _ _ _
      (slotEmb_eq hx (exists_cubesMap_eq γ (prodIndex_eq_some hz).1)) _

open SSet Simplicial in
/-- A simplex of morphisms between renamed families, point by point. -/
theorem simplexMap_eqToHom {a a' b b' : FrFam.{w} n} (ha : a = a') (hb : b = b')
    (h : SimplicialCategory.sHom a b = SimplicialCategory.sHom a' b') {k : SimplexCategoryᵒᵖ}
    (s : (SimplicialCategory.sHom a b).obj k) (t : stdSimplex ℝ (Fin (k.unop.len + 1))) :
    HEq (FrFam.simplexMap ((eqToHom h).app k s) t) (FrFam.simplexMap s t) := by
  subst ha hb
  exact HEq.rfl

open SSet Simplicial in
/-- On the intervals of grids the product of families of unions of cubes is the product of grids
with such families. -/
theorem toCubeFamilies_cubesProduct (d : ℕ) (h : 1 + d = d + 1) :
    (CubeGrid.toCubeFamilies.{w} 1 ▷ (cubeFamilies.{w} d : SSet.{w})) ≫ cubesProduct h =
      gridProduct d := by
  ext Δ ⟨x, S⟩
  let x' : (cubeFamilies.{w} 1 : SSet.{w}).obj Δ := (CubeGrid.toCubeFamilies 1).app Δ x
  have ho : ∀ i : SimplicialThickening (ULift (Fin (Δ.unop.len + 1))),
      pairFam (d + 1) (x'.1.obj i) (S.1.obj i) =
        prodFam (DeltaN.numCells (gridAt x i).shape) (S.1.obj i) := fun i =>
    congrArg (fun P => FrFam.of P) (pieces_pairFam (gridAt x i) (S.1.obj i))
  refine Subtype.ext (EnrichedFunctor.ext _ ho fun i j => ?_)
  ext k e
  refine simplexMap_inj (X := prodFam (DeltaN.numCells (gridAt x i).shape) (S.1.obj i))
    (Y := prodFam (DeltaN.numCells (gridAt x j).shape) (S.1.obj j)) fun t => eq_of_heq ?_
  refine (simplexMap_eqToHom (ho i) (ho j) _ _ t).trans ?_
  have hx : FrFam.simplexMap ((x'.1.map i j).app k e) t =
      CubeGrid.cubesMap (gridStep x (le_of_path e)) := by
    change FrFam.simplexMap ((CoherentNerve.constMap _ i j).app k e) t = _
    rw [CoherentNerve.constMap_app _ i j (SimplicialThickening.Path.le (i := i.as) (j := j.as)
      ((e : ComposableArrows (i ⟶ j) k.unop.len).obj 0))]
    exact FrFam.simplexMap_constSimplex _ _ _
  refine ((heq_of_eq ((simplexMap_pairMap h x' S e t).trans
    (pairPath_eq h x' S e t hx rfl (CubeGrid.isRectilinear_cubesMap _) (S.2 i j k e t)))).trans
    (heq_pairHom_cubesMap h _ _ _ (S.2 i j k e t))).trans (heq_of_eq ?_)
  exact ((simplexMap_productMap x S e t).trans (productPath_eq x S e t rfl rfl _)).symm

/-- Grids of intervals as families of unions of intervals. -/
def gridRect : CubeGrid.{w} 1 ⥤ RectFam.{w} 1 where
  obj g := ⟨CubeGrid.cubes g, CubeGrid.cubesMap_id g ▸ CubeGrid.isRectilinear_cubesMap (𝟙 g)⟩
  map γ := ⟨CubeGrid.cubesMap γ, CubeGrid.isRectilinear_cubesMap γ⟩
  map_id g := Subtype.ext (CubeGrid.cubesMap_id g)
  map_comp γ γ' := Subtype.ext (CubeGrid.cubesMap_comp γ γ')

open SSet Simplicial in
/-- The cubes of grids come from the topological category. -/
theorem gridRect_nerveIso :
    nerveMap gridRect.{w} ≫ CoherentNerve.ofNerve (RectFam.{w} 1) ≫ RectFam.nerveIso.hom =
      CubeGrid.toCubeFamilies.{w} 1 := by
  ext Δ x
  refine Subtype.ext (EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_)
  ext k e
  have hij : i.as ≤ j.as := SimplicialThickening.Path.le (i := i.as) (j := j.as)
    ((e : ComposableArrows (i ⟶ j) k.unop.len).obj 0)
  refine simplexMap_inj (X := CubeGrid.cubes ((x : ComposableArrows _ _).obj i.as.down))
    (Y := CubeGrid.cubes ((x : ComposableArrows _ _).obj j.as.down)) fun t => ?_
  refine Eq.trans ?_ (FrFam.simplexMap_constSimplex
    (CubeGrid.cubesMap ((x : ComposableArrows _ _).map (homOfLE hij))) k t).symm
  change ((TopCat.toSSetObjEquiv (TopCat.of (gridRect.obj _ ⟶ gridRect.obj _)) k
    (CoherentNerve.constSimplex (gridRect.map ((x : ComposableArrows _ _).map (homOfLE hij))) k))
      t).1 = _
  rw [CoherentNerve.constSimplex, RectFam.homEquiv'_eq]
  rfl

/-- Two families of colours without modules with one point in each member. -/
theorem moduleFamily_eq {N N' : ℕ} (hN : N' = N) {ix : Fin N' → Fin N}
    (hix : ∀ a, ix a = a.cast hN) :
    (⟨N, leftModuleOperad.Pair.mk N' ∅, ix⟩ : ModuleFamily.{w}) =
      ⟨N, leftModuleOperad.Pair.mk N ∅, id⟩ := by
  subst hN
  rw [show ix = id from funext hix]

/-- Morphisms between such families are determined by their maps and fibres. -/
theorem moduleHom_heq {N N' M M' : ℕ} (hN : N' = N) (hM : M' = M) {ix : Fin N' → Fin N}
    {iy : Fin M' → Fin M} (hix : ∀ a, ix a = a.cast hN) (hiy : ∀ a, iy a = a.cast hM)
    (f : (⟨N, leftModuleOperad.Pair.mk N' ∅, ix⟩ : ModuleFamily.{w}) ⟶
      ⟨M, leftModuleOperad.Pair.mk M' ∅, iy⟩)
    (f' : (⟨N, leftModuleOperad.Pair.mk N ∅, id⟩ : ModuleFamily.{w}) ⟶
      ⟨M, leftModuleOperad.Pair.mk M ∅, id⟩)
    (hi : f.1.2 = f'.1.2) (hm : ∀ a, (f.1.1.map a).map iy = f'.1.1.map (ix a))
    (hf : ∀ b, (f.1.1.fibre b).map ix = f'.1.1.fibre (iy b)) : HEq f f' := by
  subst hN hM
  obtain rfl : ix = id := funext hix
  obtain rfl : iy = id := funext hiy
  refine heq_of_eq (Subtype.ext (Prod.ext (leftModuleOperad.Pair.Hom.ext (funext fun a => ?_)
    (funext fun b => ?_)) hi))
  · exact (congrFun Option.map_id (f.1.1.map a)).symm.trans (hm a)
  · exact (List.map_id _).symm.trans (hf b)

/-- The intervals of a grid are one in each member. -/
theorem sum_cubeCount_cubes (g : CubeGrid.{w} 1) :
    ∑ i, cubeCount ((CubeGrid.cubes g).piece i) = DeltaN.numCells g.shape := by
  exact (Finset.sum_const_nat (m := 1) fun _ _ => rfl).trans (by simp)

/-- The number of an interval of a grid is that of its member. -/
theorem index_modulesOf_gridRect (g : CubeGrid.{w} 1)
    (a : Fin (∑ i, cubeCount ((CubeGrid.cubes g).piece i))) :
    (modulesOf (gridRect.obj g)).index a = a.cast (sum_cubeCount_cubes g) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i : Fin (DeltaN.numCells g.shape) =>
    cubeCount ((CubeGrid.cubes g).piece i))).surjective a
  refine (congrArg Sigma.fst (Equiv.symm_apply_apply _ _)).trans (Fin.ext ?_)
  have hc : (c : ℕ) = 0 := Nat.lt_one_iff.1 c.2
  rw [Fin.val_cast, finSigmaFinEquiv_apply, hc, add_zero]
  exact ((Finset.sum_const_nat (m := 1) fun _ _ => rfl).trans (by simp)).symm

/-- A morphism of grids puts the intervals of a fibre in increasing order of position. -/
theorem position_gridRect_lt (γ : g ⟶ g') {a a' : Fin (modulesOf (gridRect.obj g)).points.1}
    {b : Fin (modulesOf (gridRect.obj g')).points.1} (h : target (gridRect.map γ) a = some b)
    (h' : target (gridRect.map γ) a' = some b)
    (hlt : (modulesOf (gridRect.obj g)).index a < (modulesOf (gridRect.obj g)).index a') :
    position (gridRect.map γ) a < position (gridRect.map γ) a' := by
  have key : ∀ {c : Fin (modulesOf (gridRect.obj g)).points.1},
      target (gridRect.map γ) c = some b →
      ∃ j, Grid.cells.map γ ((modulesOf (gridRect.obj g)).index c) = some j ∧
        j = (modulesOf (gridRect.obj g')).index b ∧
        position (gridRect.map γ) c =
          (gridRel g g' ((modulesOf (gridRect.obj g)).index c) j).shift 0 := by
    intro c hc
    have hi := index_target (gridRect.map γ) c
    rw [hc] at hi
    have hj : Grid.cells.map γ ((modulesOf (gridRect.obj g)).index c) =
        some ((modulesOf (gridRect.obj g')).index b) := (index_cubesMap γ _).symm.trans hi
    refine ⟨_, hj, rfl, ?_⟩
    exact (congrArg (fun s => Option.elim (slotImage s
      ((finSigmaFinEquiv.symm c).2, middle)) (0 : ℝ) fun u => u.2.1 0)
      (exists_cubesMap_eq γ hj)).trans (apply_middle _)
  obtain ⟨j, hj, ej, hp⟩ := key h
  obtain ⟨j', hj', ej', hp'⟩ := key h'
  obtain rfl : j' = j := ej'.trans ej.symm
  rw [hp, hp']
  have h₁ := cellHi_lt_cellLo g hlt
  have e₁ := fun c => Grid.le_of_cells γ hj c
  have e₂ := fun c => Grid.le_of_cells γ hj' c
  refine lt_of_eq_of_lt (RectMap.rel_shift
    (fun c => ⟨(e₁ c).1, g.cellLo_lt_cellHi _ c, (e₁ c).2⟩) 0) (lt_of_lt_of_eq ?_ (RectMap.rel_shift
      (fun c => ⟨(e₂ c).1, g.cellLo_lt_cellHi _ c, (e₂ c).2⟩) 0).symm)
  have := g'.cellLo_lt_cellHi j' 0
  refine div_lt_div_of_pos_right ?_ (by linarith)
  linarith [g.cellLo_lt_cellHi ((modulesOf (gridRect.obj g)).index a) 0,
    g.cellLo_lt_cellHi ((modulesOf (gridRect.obj g)).index a') 0]

/-- The operations of grids are those of their intervals. -/
theorem gridRect_intervalModulesFunctor :
    gridRect.{w} ⋙ intervalModulesFunctor.1 = gridModulesFunctor := by
  refine CategoryTheory.Functor.hext
    (fun g => moduleFamily_eq (sum_cubeCount_cubes g) (index_modulesOf_gridRect g))
    fun g g' γ => ?_
  have hinj : ∀ (g : CubeGrid.{w} 1), Function.Bijective (modulesOf (gridRect.obj g)).index :=
    fun g => by
      rw [show (modulesOf (gridRect.obj g)).index = Fin.cast (sum_cubeCount_cubes g) from
        funext (index_modulesOf_gridRect g)]
      exact (finCongr (sum_cubeCount_cubes g)).bijective
  refine moduleHom_heq (sum_cubeCount_cubes g) (sum_cubeCount_cubes g')
    (index_modulesOf_gridRect g) (index_modulesOf_gridRect g') _ _
    (funext (index_cubesMap γ)) (fun a => ?_) fun b => ?_
  · exact (index_target (gridRect.map γ) a).symm.trans (index_cubesMap γ _)
  · change (fibre (gridRect.map γ) b).map _ = cellsFibre γ _
    refine List.Pairwise.eq_of_mem_iff ?_ (pairwise_cellsFibre _ _) fun i => ?_
    · refine List.pairwise_map.2 ((pairwise_fibre (gridRect.map γ) b).imp_of_mem
        fun {a a'} ha ha' h => ?_)
      rcases lt_trichotomy ((modulesOf (gridRect.obj g)).index a)
        ((modulesOf (gridRect.obj g)).index a') with hl | he | hg
      · exact hl
      · exact absurd (congrArg (position _) ((hinj g).1 he)) h.ne
      · exact absurd (position_gridRect_lt γ ((mem_fibre (gridRect.map γ) _ _).1 ha')
          ((mem_fibre (gridRect.map γ) _ _).1 ha) hg) (lt_asymm h)
    · obtain ⟨a, rfl⟩ := (hinj g).2 i
      have hi := (index_cubesMap γ ((modulesOf (gridRect.obj g)).index a)).symm.trans
        (index_target (gridRect.map γ) a)
      refine Iff.trans (List.mem_map_of_injective (hinj g).1)
        ((mem_fibre (gridRect.map γ) a b).trans (Iff.trans ?_ (mem_cellsFibre γ _ _).symm))
      refine Iff.trans ⟨fun h => congrArg (Option.map (modulesOf (gridRect.obj g')).index) h,
        fun h => ?_⟩ ⟨fun h => hi.trans h, fun h => hi.symm.trans h⟩
      obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.1 h
      exact hb'.trans (congrArg some ((hinj g').1 e))

open SSet Simplicial in
/-- On the intervals of grids the colours of unions of intervals are those of the grid. -/
theorem toCubeFamilies_intervalModules :
    CubeGrid.toCubeFamilies.{w} 1 ≫ intervalModules = gridModules := by
  rw [intervalModules, ← gridRect_nerveIso, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]
  unfold gridModules
  rw [← gridRect_intervalModulesFunctor]
  ext Δ x
  exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _

end FurtherTheory
