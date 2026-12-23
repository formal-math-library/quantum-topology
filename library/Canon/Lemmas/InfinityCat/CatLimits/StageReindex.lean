import Canon.Lemmas.InfinityCat.CatLimits.TopExtension
import Canon.Lemmas.InfinityCat.CatLimits.UniversalCone

/-!
# Reindexing cones on a simplex along maps of stages

A cone over a diagram on `Δ[n]` is given by its values at the top simplex.  Monotone maps of the
stages at the vertices that commute with the extension by paths therefore act on such cones, two
comparable ones give a cone on a cylinder, and an object of the infinity-category at the first
vertex gives a cone by transport along the paths that start at that vertex.

## Main definitions and results

* `InfinityCat.StageMap n`: the maps of stages, with `InfinityCat.StageMap.chain` and
  `InfinityCat.StageMap.mix`, and the maps `fromStart`, `viaBot`, `withStart`.
* `InfinityCat.TopLegs.ofCone`, `InfinityCat.TopLegs.reindex`, `InfinityCat.TopLegs.cylinder`.
* `InfinityCat.startPath`, `InfinityCat.TopLegs.ofStart`: transport from the first vertex.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

namespace CatObj

variable {X Y : CatObj.{u}} {d : SimplexCategoryᵒᵖ}

/-- The value of a simplex of a mapping space at a vertex has invertible edges. -/
theorem act_mem_core (w : (sHom X Y).obj d) (x : X.carrier _⦋0⦌) :
    act w (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) ∈
      (core Y.carrier).obj d := fun e => by
  refine (isInvertibleEdge_iff_edge _).2 ?_
  refine cast (congrArg Y.carrier.IsInvertibleEdge ?_)
    ((isInvertibleEdge_iff_edge _).1 ((w.2 e).map (evalAt Y.carrier x)))
  have hc : X.carrier.map e.op (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) =
      X.carrier.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (w.1.naturality e.op (𝟙 d))
    (X.carrier.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x))
  change _ = w.1.app _ _ (X.carrier.map e.op _)
  rw [hc]
  rfl

end CatObj

variable {n : ℕ}

/-- The stages at a vertex of `Δ[n]`. -/
abbrev TopStage (j : Idx.{u} (op ⦋n⦌)) : Type u :=
  Stage (SimplicialThickening.mk (↑j : WithBot (Idx.{u} (op ⦋n⦌))))

/-- A monotone map of the stages at the vertices of `Δ[n]` that commutes with extension by
paths. -/
structure StageMap (n : ℕ) where
  /-- The map at a vertex. -/
  fn (j : Idx.{u} (op ⦋n⦌)) : TopStage j →o TopStage j
  fn_comp {i j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) i).obj d)
    (w : (Chains i j).obj d) :
    (nerveMap (fn j).monotone.functor).app d (BotStages.comp v w) =
      BotStages.comp ((nerveMap (fn i).monotone.functor).app d v) w

namespace StageMap

variable (f g : StageMap.{u} n) {i j : Idx.{u} (op ⦋n⦌)} {d d' : SimplexCategoryᵒᵖ}

/-- The image of a chain of stages under a map of stages. -/
def chain (v : (BotStages (op ⦋n⦌) j).obj d) : (BotStages (op ⦋n⦌) j).obj d :=
  (nerveMap (f.fn j).monotone.functor).app d v

/-- The images of chains commute with the simplicial operators. -/
theorem chain_map (θ : d ⟶ d') (v : (BotStages (op ⦋n⦌) j).obj d) :
    f.chain ((BotStages (op ⦋n⦌) j).map θ v) = (BotStages (op ⦋n⦌) j).map θ (f.chain v) :=
  rfl

variable {f g}

/-- Of two comparable maps of stages, the first before and the second after a cut. -/
def mix (hle : ∀ j a, f.fn j a ≤ g.fn j a) (r : (Δ[1] : SSet.{u}).obj d)
    (v : (BotStages (op ⦋n⦌) j).obj d) : (BotStages (op ⦋n⦌) j).obj d :=
  Monotone.functor (f := fun k => if stdSimplex.asOrderHom r k = 0 then f.fn j (v.obj k)
    else g.fn j (v.obj k)) fun a b hab => by
    have hv : v.obj a ≤ v.obj b := leOfHom (v.map (homOfLE hab))
    have hr : stdSimplex.asOrderHom r a ≤ stdSimplex.asOrderHom r b :=
      (stdSimplex.asOrderHom r).monotone hab
    dsimp only
    split_ifs with ha hb hb
    · exact (f.fn j).monotone hv
    · exact le_trans ((f.fn j).monotone hv) (hle j _)
    · exact absurd (le_antisymm (hr.trans_eq hb) (Fin.zero_le _)) ha
    · exact (g.fn j).monotone hv

/-- The mixed chains commute with the simplicial operators. -/
theorem mix_map (hle : ∀ j a, f.fn j a ≤ g.fn j a) (θ : d ⟶ d')
    (r : (Δ[1] : SSet.{u}).obj d) (v : (BotStages (op ⦋n⦌) j).obj d) :
    mix hle ((Δ[1] : SSet.{u}).map θ r) ((BotStages (op ⦋n⦌) j).map θ v) =
      (BotStages (op ⦋n⦌) j).map θ (mix hle r v) :=
  BotStages.ext (fun _ => rfl) fun _ => rfl

/-- The mixed chains commute with extension by chains of paths. -/
theorem mix_comp (hle : ∀ j a, f.fn j a ≤ g.fn j a) (r : (Δ[1] : SSet.{u}).obj d)
    (v : (BotStages (op ⦋n⦌) i).obj d) (w : (Chains i j).obj d) :
    mix hle r (BotStages.comp v w) = BotStages.comp (mix hle r v) w := by
  have key : ∀ k, (mix hle r (BotStages.comp v w)).obj k =
      (BotStages.comp (mix hle r v) w).obj k := by
    intro k
    have hf := congrArg (fun c : (BotStages (op ⦋n⦌) j).obj d => c.obj k) (f.fn_comp v w)
    have hg := congrArg (fun c : (BotStages (op ⦋n⦌) j).obj d => c.obj k) (g.fn_comp v w)
    by_cases h : stdSimplex.asOrderHom r k = 0
    · refine (if_pos h).trans (hf.trans ?_)
      exact congrArg (fun a => (Stage.extend _ _).obj (a, _)) (if_pos h).symm
    · refine (if_neg h).trans (hg.trans ?_)
      exact congrArg (fun a => (Stage.extend _ _).obj (a, _)) (if_neg h).symm
  exact BotStages.ext (fun k => congrArg (fun a : TopStage j => a.start.as) (key k))
    fun k => congrArg (fun a : TopStage j => a.path.I) (key k)

/-- A mixed chain over a simplex that takes the value zero is the image under the first map. -/
theorem mix_of_eq_zero (hle : ∀ j a, f.fn j a ≤ g.fn j a) (r : (Δ[1] : SSet.{u}).obj d)
    (hr : ∀ k, stdSimplex.asOrderHom r k = 0) (v : (BotStages (op ⦋n⦌) j).obj d) :
    mix hle r v = f.chain v :=
  BotStages.ext (fun k => congrArg (fun a : TopStage j => a.start.as) (if_pos (hr k)))
    fun k => congrArg (fun a : TopStage j => a.path.I) (if_pos (hr k))

/-- A mixed chain over a simplex that takes the value one is the image under the second map. -/
theorem mix_of_eq_one (hle : ∀ j a, f.fn j a ≤ g.fn j a) (r : (Δ[1] : SSet.{u}).obj d)
    (hr : ∀ k, stdSimplex.asOrderHom r k = 1) (v : (BotStages (op ⦋n⦌) j).obj d) :
    mix hle r v = g.chain v :=
  have h : ∀ k, stdSimplex.asOrderHom r k ≠ 0 := fun k => by rw [hr k]; exact one_ne_zero
  BotStages.ext (fun k => congrArg (fun a : TopStage j => a.start.as) (if_neg (h k)))
    fun k => congrArg (fun a : TopStage j => a.path.I) (if_neg (h k))

variable (n) in
/-- The identical map of stages. -/
def id : StageMap.{u} n where
  fn _ := OrderHom.id
  fn_comp _ _ := BotStages.ext (fun _ => rfl) fun _ => rfl

end StageMap

section StageMaps

variable {j : Idx.{u} (op ⦋n⦌)}

/-- The first vertex of a simplex. -/
abbrev firstIdx (n : ℕ) : Idx.{u} (op ⦋n⦌) :=
  ⟨0⟩

theorem firstIdx_le (x : Idx.{u} (op ⦋n⦌)) : firstIdx n ≤ x :=
  ULift.up_le.2 (Fin.zero_le _)

/-- The vertices of the path from the first vertex to `j` that a stage gives. -/
def startSet (a : TopStage j) : Set (Idx.{u} (op ⦋n⦌)) :=
  {x | x = firstIdx n ∨ ↑x ≤ a.start.as ∨ ↑x ∈ a.path.I}

theorem le_of_mem_startSet {a : TopStage j} {x : Idx.{u} (op ⦋n⦌)} (h : x ∈ startSet a) :
    x ≤ j := by
  rcases h with rfl | h | h
  · exact firstIdx_le j
  · exact WithBot.coe_le_coe.1 (h.trans (a.path.left_le _ a.path.right))
  · exact WithBot.coe_le_coe.1 (a.path.le_right _ h)

theorem startSet_mono {a b : TopStage j} (h : a ≤ b) : startSet a ⊆ startSet b := by
  rintro x (hx | hx | hx)
  · exact Or.inl hx
  · exact Or.inr (Or.inl (hx.trans h.1))
  · rcases le_total b.start.as ↑x with hb | hb
    · exact Or.inr (Or.inr (h.2 _ hx hb))
    · exact Or.inr (Or.inl hb)

variable (j) in
/-- The path from the first vertex to `j` that a stage gives. -/
def startPathFunctor : TopStage j ⥤
    (SimplicialThickening.mk (firstIdx.{u} n) ⟶ SimplicialThickening.mk j) where
  obj a :=
    { I := startSet a
      left := Or.inl rfl
      right := Or.inr (Or.inr a.path.right)
      left_le := fun x _ => firstIdx_le x
      le_right := fun _ hx => le_of_mem_startSet hx }
  map h := ⟨⟨⟨startSet_mono (leOfHom h)⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The chain of paths from the first vertex that a chain of stages gives. -/
def startPath {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) j).obj d) :
    (Chains (firstIdx n) j).obj d :=
  v ⋙ startPathFunctor j

/-- The vertices of an extension by a path. -/
theorem startSet_comp {i : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
    (v : (BotStages (op ⦋n⦌) i).obj d) (w : (Chains i j).obj d) (k : Fin (d.unop.len + 1)) :
    startSet ((BotStages.comp v w).obj k) = startSet (v.obj k) ∪ (w.obj k).I := by
  ext x
  constructor
  · rintro (h | h | h | ⟨y, hy, hyx⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (WithBot.coe_injective hyx ▸ hy)
  · rintro ((h | h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨x, h, rfl⟩))

/-- The chains of paths from the first vertex respect extension. -/
theorem startPath_comp {i : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
    (v : (BotStages (op ⦋n⦌) i).obj d) (w : (Chains i j).obj d) :
    startPath (BotStages.comp v w) = Chains.comp (startPath v) w :=
  Chains.ext fun k => startSet_comp v w k

/-- The stage at the first vertex along the path from it that a stage gives. -/
def fromStartFn (j : Idx.{u} (op ⦋n⦌)) : TopStage j →o TopStage j where
  toFun a := ⟨SimplicialThickening.mk ↑(firstIdx n),
    { I := WithBot.some '' startSet a
      left := ⟨_, Or.inl rfl, rfl⟩
      right := ⟨j, Or.inr (Or.inr a.path.right), rfl⟩
      left_le := by
        rintro _ ⟨x, -, rfl⟩
        exact WithBot.coe_le_coe.2 (firstIdx_le x)
      le_right := by
        rintro _ ⟨x, hx, rfl⟩
        exact WithBot.coe_le_coe.2 (le_of_mem_startSet hx) }⟩
  monotone' _ _ h := ⟨le_rfl, fun _ ht _ => Set.image_mono (startSet_mono h) ht⟩

/-- The stage at the new least element along the path through the first vertex that a stage
gives. -/
def viaBotFn (j : Idx.{u} (op ⦋n⦌)) : TopStage j →o TopStage j where
  toFun a := ⟨SimplicialThickening.mk ⊥,
    { I := insert ⊥ (WithBot.some '' startSet a)
      left := Set.mem_insert _ _
      right := Or.inr ⟨j, Or.inr (Or.inr a.path.right), rfl⟩
      left_le := fun _ _ => bot_le
      le_right := by
        rintro _ (rfl | ⟨x, hx, rfl⟩)
        · exact bot_le
        · exact WithBot.coe_le_coe.2 (le_of_mem_startSet hx) }⟩
  monotone' _ _ h := ⟨le_rfl, fun _ ht _ =>
    Set.insert_subset_insert (Set.image_mono (startSet_mono h)) ht⟩

/-- The stage with the first vertex added to its path where that is possible. -/
def withStartFn (j : Idx.{u} (op ⦋n⦌)) : TopStage j →o TopStage j where
  toFun a := ⟨a.start,
    { I := a.path.I ∪ {x | x = ↑(firstIdx.{u} n) ∧ a.start.as ≤ x}
      left := Or.inl a.path.left
      right := Or.inl a.path.right
      left_le := by
        rintro x (hx | hx)
        · exact a.path.left_le _ hx
        · exact hx.2
      le_right := by
        rintro x (hx | hx)
        · exact a.path.le_right _ hx
        · exact hx.1 ▸ WithBot.coe_le_coe.2 (firstIdx_le j) }⟩
  monotone' _ _ h := ⟨h.1, fun t ht htb => ht.elim (fun ht => Or.inl (h.2 t ht htb))
    fun ht => Or.inr ⟨ht.1, htb⟩⟩

variable (n) in
/-- The map to the stages at the first vertex. -/
def StageMap.fromStart : StageMap.{u} n where
  fn := fromStartFn
  fn_comp v w := BotStages.ext (fun _ => rfl) fun k =>
    (congrArg (WithBot.some '' ·) (startSet_comp v w k)).trans (Set.image_union _ _ _)

variable (n) in
/-- The map to the stages at the new least element through the first vertex. -/
def StageMap.viaBot : StageMap.{u} n where
  fn := viaBotFn
  fn_comp v w := BotStages.ext (fun _ => rfl) fun k =>
    (congrArg (insert (⊥ : WithBot (Idx.{u} (op ⦋n⦌))))
      ((congrArg (WithBot.some '' ·) (startSet_comp v w k)).trans (Set.image_union _ _ _))).trans
        Set.insert_union.symm

variable (n) in
/-- The map that adds the first vertex. -/
def StageMap.withStart : StageMap.{u} n where
  fn := withStartFn
  fn_comp _ _ := BotStages.ext (fun _ => rfl) fun _ => Set.union_right_comm _ _ _

/-- A stage precedes the one with the first vertex added. -/
theorem id_le_withStart (j : Idx.{u} (op ⦋n⦌)) (a : TopStage j) :
    (StageMap.id n).fn j a ≤ (StageMap.withStart n).fn j a :=
  ⟨le_rfl, fun _ ht _ => Or.inl ht⟩

/-- The stage through the new least element precedes the one with the first vertex added. -/
theorem viaBot_le_withStart (j : Idx.{u} (op ⦋n⦌)) (a : TopStage j) :
    (StageMap.viaBot n).fn j a ≤ (StageMap.withStart n).fn j a := by
  refine ⟨bot_le, fun t ht hle => ?_⟩
  rcases ht with rfl | ⟨x, hx, rfl⟩
  · exact Or.inl ((le_antisymm hle bot_le : a.start.as = ⊥) ▸ a.path.left)
  · rcases hx with rfl | hx | hx
    · exact Or.inr ⟨rfl, hle⟩
    · exact Or.inl (le_antisymm hle hx ▸ a.path.left)
    · exact Or.inl hx

/-- The stage through the new least element precedes the one at the first vertex. -/
theorem viaBot_le_fromStart (j : Idx.{u} (op ⦋n⦌)) (a : TopStage j) :
    (StageMap.viaBot n).fn j a ≤ (StageMap.fromStart n).fn j a := by
  refine ⟨bot_le, fun t ht hle => ?_⟩
  rcases ht with rfl | ht
  · exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
  · exact ht

/-- The stage at the first vertex is the extension of the stage of that vertex by the path from
it. -/
theorem comp_vertexStage_startPath {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) j).obj d) :
    BotStages.comp (BotStages.vertexStage (firstIdx n) d) (startPath v) =
      (StageMap.fromStart n).chain v := by
  refine BotStages.ext (fun _ => rfl) fun k => ?_
  refine Set.union_eq_self_of_subset_left ?_
  intro t ht
  refine ⟨firstIdx n, Or.inl rfl, le_antisymm ?_ ?_⟩
  · exact ((BotStages.vertexStage (firstIdx n) d).obj k).path.left_le _ ht
  · exact ((BotStages.vertexStage (firstIdx n) d).obj k).path.le_right _ ht

end StageMaps

namespace TopLegs

variable {p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}} {B : SSet.{u}}

/-- The values of a cone at the top simplex. -/
def ofCone (L : ConeData p B) : TopLegs p B where
  leg j {_} v t := L.leg (topSimplex (op ⦋n⦌)) j v t
  leg_map j {_ _} θ v t := L.leg_map (topSimplex (op ⦋n⦌)) j θ v t
  leg_comp i j {_} v w t := L.leg_comp (topSimplex (op ⦋n⦌)) i j v w t
  leg_mem_core j {_} v t := L.leg_mem_core (topSimplex (op ⦋n⦌)) j v t

/-- A cone is given by its values at the top simplex. -/
theorem toCone_ofCone (L : ConeData p B) : (ofCone L).toCone = L := by
  refine ConeData.ext ?_
  funext e s i d v t
  exact CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans
    ((L.leg_push (simplexOperator s) (topSimplex (op ⦋n⦌)) i v t).symm.trans
      (L.leg_congr (map_topSimplex s) rfl t)))

/-- Reindexing along a map of stages. -/
def reindex (L : TopLegs p B) (f : StageMap.{u} n) : TopLegs p B where
  leg j {_} v t := L.leg j (f.chain v) t
  leg_map j {_ _} θ v t := L.leg_map j θ (f.chain v) t
  leg_comp i j {_} v w t :=
    (congrArg (fun a => L.leg j a t) (f.fn_comp v w)).trans (L.leg_comp i j (f.chain v) w t)
  leg_mem_core j {_} v t := L.leg_mem_core j (f.chain v) t

/-- Reindexing along the identical map changes nothing. -/
theorem reindex_id (L : TopLegs p B) : L.reindex (StageMap.id n) = L := by
  obtain ⟨leg, h₁, h₂, h₃⟩ := L
  unfold reindex
  congr 1

/-- The cone on a cylinder from two comparable maps of stages. -/
def cylinder (L : TopLegs p B) {f g : StageMap.{u} n} (hle : ∀ j a, f.fn j a ≤ g.fn j a) :
    TopLegs p (B ⊗ Δ[1]) where
  leg j {_} v x := L.leg j (StageMap.mix hle x.2 v) x.1
  leg_map j {_ _} θ v x := by
    refine Eq.trans ?_ (L.leg_map j θ (StageMap.mix hle x.2 v) x.1)
    exact congrArg (fun a => L.leg j a _) (StageMap.mix_map hle θ x.2 v)
  leg_comp i j {_} v w x :=
    (congrArg (fun a => L.leg j a x.1) (StageMap.mix_comp hle x.2 v w)).trans
      (L.leg_comp i j (StageMap.mix hle x.2 v) w x.1)
  leg_mem_core j {_} v x := L.leg_mem_core j _ x.1

variable (p) in
/-- The values that an object at the first vertex gets by transport along the paths from it. -/
noncomputable def ofStart :
    TopLegs p ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨firstIdx n⟩).carrier where
  leg j {d} v x := CatObj.act
    (((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨firstIdx n⟩ ⟨j⟩).app d (startPath v)) x
  leg_map j {d d'} θ v x := by
    refine Eq.trans ?_ (CatObj.act_map θ _ x)
    refine congrArg (CatObj.act · _) ?_
    exact NatTrans.naturality_apply
      ((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨firstIdx n⟩ ⟨j⟩) θ (startPath v)
  leg_comp i j {d} v w x := by
    rw [startPath_comp, map_app_chainsComp, CatObj.act_sComp]
  leg_mem_core j {d} v x := CatObj.act_mem_core _ x

end TopLegs

end InfinityCat
