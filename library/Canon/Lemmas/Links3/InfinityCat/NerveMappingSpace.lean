import Canon.Lemmas.Links3.InfinityCat.ConstantBase
import Canon.Lemmas.Links3.InfinityCat.RightCone
import Canon.Published3.InfinityCategory.TwistedSimplex

/-!
# The simplices of the right mapping spaces of a coherent nerve

An `n`-simplex of the right mapping space of a coherent nerve is the same as a map from the twisted
simplex to the mapping space of the simplicial category: its values on the chains of paths to the
last vertex.

## Main results

* `bijective_of_value`: the correspondence is bijective.
-/

universe v u

open CategoryTheory SimplicialCategory Opposite CoherentNerve PartialOrder EnrichedCategory
open InfinityFoundations Published3.twistedSimplex

namespace Published3.Links.ConstantBase

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : SimplexCategory}
  {d : SimplexCategoryᵒᵖ}

/-! ### The chain of subsets of a chain of paths -/

/-- The elements below the last vertex of a path, together with `0`. -/
noncomputable def belowLast (a b : ULift.{v} (Fin (n.len + 2))) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      NonemptyFiniteChains (ULift.{v} (Fin (n.len + 1))) where
  obj p :=
    { finset := (Set.toFinite {i | i = ⟨0⟩ ∨ ULift.map Fin.castSucc i ∈ p.I}).toFinset
      nonempty := ⟨⟨0⟩, (Set.Finite.mem_toFinset _).2 (.inl rfl)⟩
      comparable := fun _ _ => le_total _ _ }
  map h := homOfLE (Set.Finite.toFinset_mono fun _ => Or.imp_right fun hi => h.1.1.1 hi)

/-- The chain of subsets of `{0, …, n}` given by a chain of paths in `{0, …, n + 1}`. -/
noncomputable def subsets {a b : ULift.{v} (Fin (n.len + 2))} (p : (Chains a b).obj d) :
    (SimplexCategory.sd.{v}.obj n).obj d :=
  p ⋙ belowLast a b

theorem mem_subsets {a b : ULift.{v} (Fin (n.len + 2))} (p : (Chains a b).obj d)
    (l : Fin (d.unop.len + 1)) (i : ULift.{v} (Fin (n.len + 1))) :
    i ∈ ((subsets p).obj l).finset ↔ i = ⟨0⟩ ∨ ULift.map Fin.castSucc i ∈ (p.obj l).I :=
  Set.Finite.mem_toFinset _

/-! ### The simplex of a map from the twisted simplex -/

/-- Whether an element of `{0, …, n + 1}` is the last one. -/
def isLast (a : ULift.{v} (Fin (n.len + 2))) : Fin 2 :=
  if a.down = Fin.last _ then 1 else 0

theorem isLast_mono {a b : ULift.{v} (Fin (n.len + 2))} (h : a ≤ b) : isLast a ≤ isLast b := by
  unfold isLast
  split_ifs with ha hb
  · exact le_rfl
  · exact absurd (Fin.last_le_iff.1 (ha ▸ h)) hb
  · exact Fin.zero_le _
  · exact le_rfl

/-- The simplices between two objects given by a simplex from the first to the second. -/
noncomputable def between {X Y : C} (f : (sHom X Y).obj d) :
    ∀ i j : Fin 2, i ≤ j → (sHom (![X, Y] i) (![X, Y] j)).obj d
  | 0, 0, _ => sId X d
  | 0, 1, _ => f
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => sId Y d

theorem map_between {X Y : C} {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (f : (sHom X Y).obj d) :
    ∀ (i j : Fin 2) (h : i ≤ j), (sHom (![X, Y] i) (![X, Y] j)).map θ (between f i j h) =
      between ((sHom X Y).map θ f) i j h
  | 0, 0, _ => (NatTrans.naturality_apply (eId SSet.{v} X) θ PUnit.unit).symm
  | 0, 1, _ => rfl
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => (NatTrans.naturality_apply (eId SSet.{v} Y) θ PUnit.unit).symm

theorem between_self {X Y : C} (f : (sHom X Y).obj d) :
    ∀ i : Fin 2, between f i i le_rfl = sId (![X, Y] i) d
  | 0 => rfl
  | 1 => rfl

theorem between_comp {X Y : C} {f g h : (sHom X Y).obj d} : ∀ (i j k : Fin 2) (hij : i ≤ j)
    (hjk : j ≤ k), (j = 0 → k = 1 → h = g) → (i = 0 → j = 1 → h = f) →
      between h i k (hij.trans hjk) = sComp (between f i j hij) (between g j k hjk)
  | 0, 0, 0, _, _, _, _ => (sId_comp _).symm
  | 0, 0, 1, _, _, hg, _ => (hg rfl rfl).trans (sId_comp _).symm
  | 0, 1, 1, _, _, _, hf => (hf rfl rfl).trans (sComp_id _).symm
  | 1, 1, 1, _, _, _, _ => (sId_comp _).symm
  | 1, 0, 0, h, _, _, _ => absurd h (by decide)
  | 1, 0, 1, h, _, _, _ => absurd h (by decide)
  | 0, 1, 0, _, h, _, _ => absurd h (by decide)
  | 1, 1, 0, _, h, _, _ => absurd h (by decide)

theorem between_zero_one {X Y : C} (f : (sHom X Y).obj d) {i j : Fin 2} (hi : i = 0) (hj : j = 1)
    (h : i ≤ j) : (⟨![X, Y] i, ![X, Y] j, between f i j h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨X, Y, f⟩ := by
  subst hi hj
  rfl

theorem between_zero {X Y : C} (f : (sHom X Y).obj d) {i j : Fin 2} (hj : j = 0)
    (h : i ≤ j) : (⟨![X, Y] i, ![X, Y] j, between f i j h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨X, X, sId X d⟩ := by
  subst hj
  obtain rfl := Fin.le_zero_iff.1 h
  rfl

open Simplicial

theorem lt_last {a : ULift.{v} (Fin (n.len + 2))} (h : a ≠ ⟨Fin.last _⟩) : a < ⟨Fin.last _⟩ :=
  lt_of_le_of_ne (Fin.le_last a.down) h

theorem isLast_eq_zero {a : ULift.{v} (Fin (n.len + 2))} (h : a < ⟨Fin.last _⟩) :
    isLast a = 0 :=
  if_neg (ne_of_lt h : a.down ≠ Fin.last _)

theorem isLast_eq_one {a : ULift.{v} (Fin (n.len + 2))} : isLast a = 1 ↔ a = ⟨Fin.last _⟩ := by
  refine ⟨fun h => ULift.ext _ _ (of_not_not fun h' => ?_), fun h => if_pos (congrArg ULift.down h)⟩
  exact absurd ((if_neg h').symm.trans h) (by decide)

theorem exists_castSucc_eq {a : ULift.{v} (Fin (n.len + 2))} (h : isLast a = 0) :
    ∃ i : ULift.{v} (Fin (n.len + 1)), ULift.map Fin.castSucc i = a := by
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2
    fun h' : a.down = Fin.last _ => absurd ((if_pos h').symm.trans h) (by decide)
  exact ⟨⟨i⟩, ULift.ext _ _ hi⟩

/-- Chains of paths that agree above a common element give the same simplex. -/
theorem quotientMap_subsets {a b a' b' : ULift.{v} (Fin (n.len + 2))} {p : (Chains a b).obj d}
    {p' : (Chains a' b').obj d} (i : ULift.{v} (Fin (n.len + 1)))
    (hp : ∀ l, ULift.map Fin.castSucc i ∈ (p.obj l).I)
    (hp' : ∀ l, ULift.map Fin.castSucc i ∈ (p'.obj l).I)
    (h : ∀ l, ∀ j > i, ULift.map Fin.castSucc j ∈ (p.obj l).I ↔
      ULift.map Fin.castSucc j ∈ (p'.obj l).I) :
    (quotientMap.app n).app d (subsets p) = (quotientMap.app n).app d (subsets p') :=
  Quot.sound ⟨i, fun l => ⟨(mem_subsets p l i).2 (.inr (hp l)),
    (mem_subsets p' l i).2 (.inr (hp' l)), fun j hj => (mem_subsets p l j).trans
      ((or_congr_right (h l j hj)).trans (mem_subsets p' l j).symm)⟩⟩

/-- The coherent diagram of a map from the twisted simplex. -/
noncomputable def ofTwisted {X Y : C} (φ : twistedSimplex.{v}.obj n ⟶ sHom X Y) :
    Diagram fun a : ULift.{v} (Fin (n.len + 2)) => ![X, Y] (isLast a) where
  app a b d p := between (φ.app d ((quotientMap.app n).app d (subsets p))) _ _
    (isLast_mono (SimplicialThickening.Path.le (p.obj 0)))
  app_map a b d d' θ p := by
    refine Eq.trans ?_ (map_between θ _ _ _ _).symm
    refine congrArg (fun f => between f _ _ _) ?_
    exact NatTrans.naturality_apply φ θ ((quotientMap.app n).app d (subsets p))
  app_id a d := between_self _ _
  app_comp a c b d p q := by
    refine between_comp _ _ _ (isLast_mono (SimplicialThickening.Path.le (p.obj 0)))
      (isLast_mono (SimplicialThickening.Path.le (q.obj 0))) (fun hc hb => ?_) fun ha hc => ?_
    · obtain ⟨i, rfl⟩ := exists_castSucc_eq hc
      refine congrArg (φ.app d) (quotientMap_subsets i (fun l => .inl (p.obj l).right)
        (fun l => (q.obj l).left) fun l j hj => ⟨fun h => h.resolve_left fun h => ?_, .inr⟩)
      exact hj.not_ge ((p.obj l).le_right _ h)
    · obtain ⟨i, rfl⟩ := exists_castSucc_eq ha
      obtain rfl := isLast_eq_one.1 hc
      refine congrArg (φ.app d) (quotientMap_subsets i (fun l => .inl (p.obj l).left)
        (fun l => (p.obj l).left) fun l j hj => ⟨fun h => h.resolve_right fun h => ?_, .inl⟩)
      exact (Fin.castSucc_lt_last j.down).not_ge ((q.obj l).left_le _ h)

open AugmentedSimplexCategory (inl' inr' tensorObjOf tensorHomOf inl_comp_tensorHom
  inr_comp_tensorHom)

variable {x y : (SimplicialNerve C) _⦋0⦌}

/-- The simplex of the coherent nerve given by a map from the twisted simplex. -/
noncomputable def simplexOfTwisted
    (φ : twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)) :
    (SimplicialNerve C).obj (op (tensorObjOf n ⦋0⦌)) :=
  (ofTwisted φ).toFunctor

theorem simplexOfTwisted_last
    (φ : twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)) :
    (SimplicialNerve C).map (inr' n ⦋0⦌).op (simplexOfTwisted φ) = y := by
  refine (eq_vertexOf_obj _).trans ((congrArg vertexOf ?_).trans (eq_vertexOf_obj y).symm)
  refine (obj_last rfl).symm.trans ?_
  change ![x.obj ⟨⟨0⟩⟩, y.obj ⟨⟨0⟩⟩] (isLast ⟨Fin.last _⟩) = _
  rw [isLast_eq_one.2 rfl]
  rfl

theorem simplexOfTwisted_face
    (φ : twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)) :
    (SimplicialNerve C).map (inl' n ⦋0⦌).op (simplexOfTwisted φ) =
      (SimplicialNerve C).map (SimplexCategory.const n ⦋0⦌ 0).op x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d p => ?_
  refine Eq.trans ?_ (value_point x (Chains.push
    (SimplexCategory.const n ⦋0⦌ 0).toOrderHom.uliftMap p)).symm
  refine between_zero _ (isLast_eq_zero ?_) _
  change (inl' n ⦋0⦌).toOrderHom b.down < Fin.last _
  rw [AugmentedSimplexCategory.inl'_eval]
  exact Fin.castSucc_lt_last b.down

theorem value_simplexOfTwisted
    (φ : twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩))
    {a : ULift.{v} (Fin (n.len + 2))} (ha : isLast a = 0) (p : (Chains a ⟨Fin.last _⟩).obj d) :
    value (simplexOfTwisted φ) p = ⟨_, _, φ.app d ((quotientMap.app n).app d (subsets p))⟩ :=
  between_zero_one _ ha (isLast_eq_one.2 rfl) _

/-- The value of a simplex with last vertex `y` on the paths from its last vertex. -/
theorem value_of_last {F : (SimplicialNerve C).obj (op (tensorObjOf n ⦋0⦌))}
    (hF : (SimplicialNerve C).map (inr' n ⦋0⦌).op F = y) {b : ULift.{v} (Fin (n.len + 2))}
    (p : (Chains ⟨Fin.last _⟩ b).obj d) :
    value F p = ⟨y.obj ⟨⟨0⟩⟩, y.obj ⟨⟨0⟩⟩, sId (y.obj ⟨⟨0⟩⟩) d⟩ := by
  refine (value_congr (t := Chains.id (⟨Fin.last _⟩ : ULift.{v} (Fin (n.len + 2))) d)
    fun l => ?_).trans ?_
  · exact Set.eq_singleton_iff_unique_mem.2 ⟨(p.obj l).left, fun j hj =>
      le_antisymm (Fin.le_last j.down) ((p.obj l).left_le j hj)⟩
  · refine (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C, (sHom A B).obj d))
      (map_app_id F _ d)).trans ?_
    exact congrArg (fun X : C => (⟨X, X, sId X d⟩ : Σ A B : C, (sHom A B).obj d)) (obj_last hF)

/-- The chain of paths `p` runs from `0` to `n + 1` through the subsets of the chain `σ`. -/
def IsThrough (σ : (SimplexCategory.sd.{v}.obj n).obj d)
    (p : (Chains (⟨0⟩ : ULift.{v} (Fin (n.len + 2))) ⟨Fin.last _⟩).obj d) : Prop :=
  ∀ l j, j ∈ (p.obj l).I ↔
    (j = ⟨0⟩ ∨ j = ⟨Fin.last _⟩) ∨ ∃ i ∈ (σ.obj l).finset, ULift.map Fin.castSucc i = j

/-- The value on a chain of paths through subsets depends only on the class of the subsets. -/
theorem value_eq_of_agreeAbove (s : (rightMappingSpace x y).obj (op n))
    {σ τ : (SimplexCategory.sd.{v}.obj n).obj d} (h : AgreeAbove σ τ)
    {p q : (Chains (⟨0⟩ : ULift.{v} (Fin (n.len + 2))) ⟨Fin.last _⟩).obj d} (hp : IsThrough σ p)
    (hq : IsThrough τ q) : value (rightCone s) p = value (rightCone s) q := by
  obtain ⟨i, h⟩ := h
  refine value_eq_of_agree (isConstantBelow_last (rightCone_face s))
    (i := ULift.map Fin.castSucc i) (Fin.castSucc_lt_last _)
    (fun l => (hp l _).2 (.inr ⟨i, (h l).1, rfl⟩)) (fun l => (hq l _).2 (.inr ⟨i, (h l).2.1, rfl⟩))
    fun l j hj => (hp l j).trans (Iff.trans (or_congr_right (exists_congr fun t => ?_))
      (hq l j).symm)
  exact and_congr_left fun ht => (h l).2.2 t (show i.down < t.down from by subst ht; exact hj)

theorem tensorHomOf_castSucc {m : SimplexCategory} (θ : m ⟶ n) (i : Fin (m.len + 1)) :
    (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom i.castSucc = (θ.toOrderHom i).castSucc := by
  have hm : (inl' m ⦋0⦌).toOrderHom i = i.castSucc := AugmentedSimplexCategory.inl'_eval m ⦋0⦌ i
  have hn : (inl' n ⦋0⦌).toOrderHom (θ.toOrderHom i) = (θ.toOrderHom i).castSucc :=
    AugmentedSimplexCategory.inl'_eval n ⦋0⦌ _
  rw [← hm, ← hn]
  exact congrArg (fun g : m ⟶ tensorObjOf n ⦋0⦌ => g.toOrderHom i) (inl_comp_tensorHom
    (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ (𝟙 (WithInitial.of ⦋0⦌)))

theorem tensorHomOf_last {m : SimplexCategory} (θ : m ⟶ n) :
    (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m.len + 1)) = Fin.last (n.len + 1) := by
  have hm : (inr' m ⦋0⦌).toOrderHom 0 = Fin.last (m.len + 1) :=
    AugmentedSimplexCategory.inr'_eval m ⦋0⦌ 0
  have hn : (inr' n ⦋0⦌).toOrderHom 0 = Fin.last (n.len + 1) :=
    AugmentedSimplexCategory.inr'_eval n ⦋0⦌ 0
  rw [← hm, ← hn]
  exact congrArg (fun g : ⦋0⦌ ⟶ tensorObjOf n ⦋0⦌ => g.toOrderHom 0) (inr_comp_tensorHom
    (x₁ := WithInitial.of m) (y₁ := WithInitial.of n) θ (𝟙 (WithInitial.of ⦋0⦌)))

/-- The value of a face on the paths through subsets is the value on the paths through the
images of the subsets. -/
theorem value_map {m : SimplexCategory} (θ : m ⟶ n) (s : (rightMappingSpace x y).obj (op n))
    {σ : (SimplexCategory.sd.{v}.obj m).obj d}
    {p : (Chains (⟨0⟩ : ULift.{v} (Fin (m.len + 2))) ⟨Fin.last _⟩).obj d}
    {q : (Chains (⟨0⟩ : ULift.{v} (Fin (n.len + 2))) ⟨Fin.last _⟩).obj d} (hp : IsThrough σ p)
    (hq : IsThrough ((SimplexCategory.sd.map θ).app d σ) q) :
    value (rightCone ((rightMappingSpace x y).map θ.op s)) p = value (rightCone s) q := by
  rw [rightCone_map]
  let f := (tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom.uliftMap
  change value (rightCone s) (Chains.push f p) = _
  have hf (i : ULift.{v} (Fin (m.len + 1))) :
      f (ULift.map Fin.castSucc i) = ⟨(θ.toOrderHom i.down).castSucc⟩ :=
    ULift.ext _ _ (tensorHomOf_castSucc θ i.down)
  have hmem (l) (j : ULift.{v} (Fin (n.len + 1))) :
      j ∈ (((SimplexCategory.sd.map θ).app d σ).obj l).finset ↔
        ∃ i ∈ (σ.obj l).finset, ⟨θ.toOrderHom i.down⟩ = j :=
    NonemptyFiniteChains.mem_map_iff (σ.obj l) _ j
  obtain ⟨t, ht⟩ := (σ.obj 0).nonempty
  have ht l : t ∈ (σ.obj l).finset := leOfHom (σ.map (homOfLE (Fin.zero_le l))) ht
  refine value_eq_of_agree (isConstantBelow_last (rightCone_face s))
    (i := ⟨(θ.toOrderHom t.down).castSucc⟩) (Fin.castSucc_lt_last _)
    (fun l => ⟨_, (hp l _).2 (.inr ⟨t, ht l, rfl⟩), hf t⟩)
    (fun l => (hq l _).2 (.inr ⟨⟨θ.toOrderHom t.down⟩, (hmem l _).2 ⟨t, ht l, rfl⟩, rfl⟩))
    fun l j hj => Iff.trans ⟨?_, ?_⟩ (hq l j).symm
  · rintro ⟨j', hj', rfl⟩
    rcases (hp l j').1 hj' with (rfl | rfl) | ⟨i, hi, rfl⟩
    · have h : f ⟨0⟩ ≤ f (ULift.map Fin.castSucc t) := f.monotone (Fin.zero_le t.down.castSucc)
      exact absurd (hj.trans_le (h.trans_eq (hf t))) (lt_irrefl _)
    · exact .inl (.inr (ULift.ext _ _ (tensorHomOf_last θ)))
    · exact .inr ⟨⟨θ.toOrderHom i.down⟩, (hmem l _).2 ⟨i, hi, rfl⟩, (hf i).symm⟩
  · rintro ((rfl | rfl) | ⟨j', hj', rfl⟩)
    · exact absurd hj (Fin.zero_le (θ.toOrderHom t.down).castSucc).not_gt
    · exact ⟨_, (p.obj l).right, ULift.ext _ _ (tensorHomOf_last θ)⟩
    · obtain ⟨i, hi, rfl⟩ := (hmem l j').1 hj'
      exact ⟨_, (hp l _).2 (.inr ⟨i, hi, rfl⟩), hf i⟩

/-- The simplices of the right mapping space correspond to the maps from the twisted simplex to the
mapping space by their values on the chains of paths through chains of subsets. -/
theorem bijective_of_value
    {P : ∀ {d}, (SimplexCategory.sd.{v}.obj n).obj d →
      (Chains (⟨0⟩ : ULift.{v} (Fin (n.len + 2))) ⟨Fin.last _⟩).obj d}
    (hP : ∀ {d} (σ : (SimplexCategory.sd.{v}.obj n).obj d), IsThrough σ (P σ))
    {Φ : (rightMappingSpace x y).obj (op n) →
      (twistedSimplex.{v}.obj n ⟶ sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩))}
    (h : ∀ s d (σ : (SimplexCategory.sd.{v}.obj n).obj d),
      (⟨_, _, (Φ s).app d ((quotientMap.app n).app d σ)⟩ : Σ X Y : C, (sHom X Y).obj d) =
        value (rightCone s) (P σ)) : Function.Bijective Φ := by
  have hval (s : (rightMappingSpace x y).obj (op n)) {d} {a : ULift.{v} (Fin (n.len + 2))}
      (ha : isLast a = 0) (p : (Chains a ⟨Fin.last _⟩).obj d) : value (rightCone s) p =
        ⟨_, _, (Φ s).app d ((quotientMap.app n).app d (subsets p))⟩ := by
    obtain ⟨i, rfl⟩ := exists_castSucc_eq ha
    refine Eq.trans ?_ (h s d (subsets p)).symm
    refine value_eq_of_agree (isConstantBelow_last (rightCone_face s)) (Fin.castSucc_lt_last i.down)
      (fun l => (p.obj l).left) (fun l => (hP _ l _).2 (.inr ⟨i, ?_, rfl⟩)) fun l j hj => ?_
    · exact (mem_subsets p l i).2 (.inr (p.obj l).left)
    · have h₀ : j ≠ ⟨0⟩ := by
        rintro rfl
        exact (Fin.zero_le i.down.castSucc).not_gt hj
      refine Iff.trans ⟨fun hjp => ?_, ?_⟩ (hP _ l j).symm
      · by_cases hl : j = ⟨Fin.last _⟩
        · exact .inl (.inr hl)
        · obtain ⟨t, rfl⟩ := exists_castSucc_eq (isLast_eq_zero (lt_last hl))
          exact .inr ⟨t, (mem_subsets p l t).2 (.inr hjp), rfl⟩
      · rintro ((h | rfl) | ⟨t, ht, rfl⟩)
        · exact absurd h h₀
        · exact (p.obj l).right
        · exact ((mem_subsets p l t).1 ht).resolve_left fun h => h₀ (h ▸ rfl)
  refine ⟨fun s t hst => rightCone_injective (enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d p => ?_),
    fun φ => ?_⟩
  · change value (rightCone s) p = value (rightCone t) p
    by_cases hb : b = ⟨Fin.last _⟩
    · subst hb
      by_cases ha : a = ⟨Fin.last _⟩
      · subst ha
        exact (value_of_last (rightCone_last s) p).trans (value_of_last (rightCone_last t) p).symm
      · have ha := isLast_eq_zero (lt_last ha)
        rw [hval s ha p, hval t ha p, hst]
    · have hb := lt_last hb
      exact (isConstantBelow_last (rightCone_face s) p hb).trans
        (isConstantBelow_last (rightCone_face t) p hb).symm
  · obtain ⟨s, hs⟩ := exists_rightCone_eq _ (simplexOfTwisted_last φ) (simplexOfTwisted_face φ)
    refine ⟨s, ?_⟩
    ext d ⟨σ⟩
    refine eq_of_mk_eq ((h s d σ).trans ?_)
    rw [hs]
    refine (value_simplexOfTwisted φ (isLast_eq_zero Fin.last_pos) _).trans ?_
    refine congrArg (fun q => (⟨_, _, φ.app d q⟩ : Σ X Y : C, (sHom X Y).obj d)) (Quot.sound ?_)
    obtain ⟨i, hi⟩ := (σ.obj 0).nonempty
    have hi l : i ∈ (σ.obj l).finset := leOfHom (σ.map (homOfLE (Fin.zero_le l))) hi
    refine ⟨i, fun l => ⟨(mem_subsets _ l i).2 (.inr ((hP σ l _).2 (.inr ⟨i, hi l, rfl⟩))), hi l,
      fun j hj => (mem_subsets _ l j).trans ⟨?_, fun h => .inr ((hP σ l _).2 (.inr ⟨j, h, rfl⟩))⟩⟩⟩
    have h₀ : j ≠ (⟨0⟩ : ULift.{v} (Fin (n.len + 1))) := by
      rintro rfl
      exact (Fin.zero_le i.down).not_gt hj
    rintro (h | h)
    · exact absurd h h₀
    · rcases (hP σ l _).1 h with (h | h) | ⟨t, ht, h⟩
      · exact absurd (ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down h))) h₀
      · exact absurd (congrArg ULift.down h) (Fin.castSucc_lt_last j.down).ne
      · obtain rfl : t = j := ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down h))
        exact ht

end Published3.Links.ConstantBase
