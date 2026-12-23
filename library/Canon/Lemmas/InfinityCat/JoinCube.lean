import Canon.Lemmas.InfinityCat.AbelianCones.Basic
import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.InfinityCat.FamilyValues
import Canon.Lemmas.InfinityCat.JoinChains

/-!
# The chains of paths of a join

A chain of paths from a level to a vertex of the chain of `P` in the join of all levels with a
chain of `P` is the same as a chain of paths in the cube of the levels with a top vertex and a
chain of paths in the cone on the chain of `P`.

## Main definitions and results

* `InfinityCat.ConeCylinder.glue`, with `levelPart_glue`, `basePart_glue` and `glue_parts`;
* `InfinityCat.ConeCylinder.cubeCorner`, with `exists_lift_of_cubeCorner`.
-/

universe v

open CategoryTheory Simplicial Opposite CoherentNerve

namespace InfinityCat.ConeCylinder

variable {n m l : ℕ}

/-- A level, as a vertex of the join. -/
abbrev levelVertex (n m : ℕ) : Level.{v} (n + 1) →o Level.{v} (n + 1 + (m + 1)) :=
  vertexMap (levelsIncl n m)

/-- A vertex of the chain of `P`, as a vertex of the join. -/
abbrev baseVertex (n m : ℕ) : Level.{v} m →o Level.{v} (n + 1 + (m + 1)) :=
  vertexMap (baseIncl n m)

/-- The vertices of the join, sent to the levels with one further vertex at the top. -/
def toLevelTop (n m : ℕ) : Level.{v} (n + 1 + (m + 1)) →o Level.{v} (n + 2) :=
  OrderHom.uliftMap ⟨fun k => ⟨min k.val (n + 2), by omega⟩,
    fun a b h => min_le_min (show a.val ≤ b.val from h) le_rfl⟩

/-- The vertices of the join, sent to the cone on the chain of `P`. -/
abbrev toBaseVertex (n m : ℕ) : Level.{v} (n + 1 + (m + 1)) →o Level.{v} (m + 1) :=
  (toBase n m).uliftMap

/-- A level, as a vertex of the levels with a top vertex. -/
def cubeVertex (n : ℕ) : Level.{v} (n + 1) →o Level.{v} (n + 2) :=
  OrderHom.uliftMap ⟨fun k => k.castSucc, fun _ _ h => h⟩

/-- The top vertex. -/
abbrev topVertex (n : ℕ) : Level.{v} (n + 2) :=
  ⟨Fin.last (n + 2)⟩

/-- The last level followed by the chain of `P`, in the join. -/
def coneIncl (n m : ℕ) : ⦋m + 1⦌ ⟶ ⦋n + 1 + (m + 1)⦌ :=
  SimplexCategory.mkHom ⟨fun k => ⟨n + 1 + k.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h _⟩

/-- A vertex of the join is a level or a vertex of the chain of `P`. -/
theorem eq_levelVertex_or_baseVertex (k : Level.{v} (n + 1 + (m + 1))) :
    (∃ a, k = levelVertex n m a) ∨ ∃ i, k = baseVertex n m i := by
  obtain ⟨⟨k, hk⟩⟩ := k
  rcases Nat.lt_or_ge k (n + 2) with h | h
  · exact Or.inl ⟨⟨⟨k, h⟩⟩, rfl⟩
  · exact Or.inr ⟨⟨⟨k - (n + 2), by omega⟩⟩, ULift.ext _ _ (Fin.ext
      (show k = n + 2 + (k - (n + 2)) by omega))⟩

/-- A level is not a vertex of the chain of `P`. -/
theorem levelVertex_ne_baseVertex (a : Level.{v} (n + 1)) (i : Level.{v} m) :
    levelVertex n m a ≠ baseVertex n m i := fun h => by
  have h' : a.down.val = n + 2 + i.down.val := congrArg (fun k => k.down.val) h
  omega

/-- A level is sent to itself. -/
theorem toLevelTop_levelVertex (a : Level.{v} (n + 1)) :
    toLevelTop n m (levelVertex n m a) = cubeVertex n a :=
  ULift.ext _ _ (Fin.ext (min_eq_left (show a.down.val ≤ n + 2 by omega)))

/-- A vertex of the chain of `P` is sent to the top. -/
theorem toLevelTop_baseVertex (i : Level.{v} m) :
    toLevelTop n m (baseVertex n m i) = topVertex n :=
  ULift.ext _ _ (Fin.ext (min_eq_right (show n + 2 ≤ n + 2 + i.down.val by omega)))

/-- A level is sent to the apex. -/
theorem toBaseVertex_levelVertex (a : Level.{v} (n + 1)) :
    toBaseVertex n m (levelVertex n m a) = apex m :=
  ULift.ext _ _ (Fin.ext (show a.down.val - (n + 1) = 0 by omega))

/-- A vertex of the chain of `P` is sent to itself. -/
theorem toBaseVertex_baseVertex (i : Level.{v} m) :
    toBaseVertex n m (baseVertex n m i) = aboveApex m i := by
  refine ULift.ext _ _ (Fin.ext ?_)
  change n + 2 + i.down.val - (n + 1) = (Fin.succAbove 0 i.down).val
  rw [Fin.succAbove_zero, Fin.val_succ]
  omega

/-- A level after a vertex of the levels is one after it in the join. -/
theorem le_of_cubeVertex_le_toLevelTop {a : Level.{v} (n + 1)} {x : Level.{v} (n + 1 + (m + 1))}
    (h : cubeVertex n a ≤ toLevelTop n m x) : levelVertex n m a ≤ x :=
  show a.down.val ≤ x.down.val from
    le_trans (show a.down.val ≤ min x.down.val (n + 2) from h) (min_le_left _ _)

/-- A vertex of the join lies before a vertex of the chain of `P` if it does in the cone. -/
theorem le_baseVertex_of_toBaseVertex_le {i : Level.{v} m} {x : Level.{v} (n + 1 + (m + 1))}
    (h : toBaseVertex n m x ≤ aboveApex m i) : x ≤ baseVertex n m i := by
  rw [← toBaseVertex_baseVertex (n := n)] at h
  have h' : x.down.val - (n + 1) ≤ n + 2 + i.down.val - (n + 1) := h
  exact show x.down.val ≤ n + 2 + i.down.val by omega

variable {a e : Level.{v} (n + 1)} {i j : Level.{v} m} {d : SimplexCategoryᵒᵖ}

/-- The chain of paths in the join with given parts. -/
def glue (b : (Chains (cubeVertex n a) (topVertex n)).obj d)
    (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (Chains (levelVertex n m a) (baseVertex n m j)).obj d where
  obj l :=
    { I := {x | toLevelTop n m x ∈ (b.obj l).I ∧ toBaseVertex n m x ∈ (t.obj l).I}
      left := ⟨by rw [toLevelTop_levelVertex]; exact (b.obj l).left,
        by rw [toBaseVertex_levelVertex]; exact (t.obj l).left⟩
      right := ⟨by rw [toLevelTop_baseVertex]; exact (b.obj l).right,
        by rw [toBaseVertex_baseVertex]; exact (t.obj l).right⟩
      left_le := fun _ hx => le_of_cubeVertex_le_toLevelTop ((b.obj l).left_le _ hx.1)
      le_right := fun _ hx => le_baseVertex_of_toBaseVertex_le ((t.obj l).le_right _ hx.2) }
  map f := ⟨⟨⟨fun _ hx => ⟨path_subset (b.map f) hx.1, path_subset (t.map f) hx.2⟩⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The part of a chain of paths of the join in the levels. -/
def levelPart (s : (Chains (levelVertex n m a) (baseVertex n m j)).obj d) :
    (Chains (cubeVertex n a) (topVertex n)).obj d where
  obj l :=
    { I := toLevelTop n m '' (s.obj l).I
      left := ⟨_, (s.obj l).left, toLevelTop_levelVertex a⟩
      right := ⟨_, (s.obj l).right, toLevelTop_baseVertex j⟩
      left_le := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← toLevelTop_levelVertex (m := m)]
        exact (toLevelTop n m).monotone ((s.obj l).left_le x hx)
      le_right := by
        rintro _ ⟨x, hx, rfl⟩
        exact Fin.le_last _ }
  map f := ⟨⟨⟨Set.image_mono (path_subset (s.map f))⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The part of a chain of paths of the join in the cone on the chain of `P`. -/
def basePart (s : (Chains (levelVertex n m a) (baseVertex n m j)).obj d) :
    (Chains (apex m) (aboveApex m j)).obj d where
  obj l :=
    { I := toBaseVertex n m '' (s.obj l).I
      left := ⟨_, (s.obj l).left, toBaseVertex_levelVertex a⟩
      right := ⟨_, (s.obj l).right, toBaseVertex_baseVertex j⟩
      left_le := fun _ _ => Fin.zero_le _
      le_right := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← toBaseVertex_baseVertex (n := n)]
        exact (toBaseVertex n m).monotone ((s.obj l).le_right x hx) }
  map f := ⟨⟨⟨Set.image_mono (path_subset (s.map f))⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

variable (b : (Chains (cubeVertex n a) (topVertex n)).obj d)
  (t : (Chains (apex m) (aboveApex m j)).obj d)

/-- The part in the levels of a glued chain. -/
theorem levelPart_glue : levelPart (glue b t) = b := by
  refine Chains.ext fun l => Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · obtain ⟨⟨k, hk⟩⟩ := y
    rcases Nat.lt_or_ge k (n + 2) with h | h
    · have e : cubeVertex.{v} n ⟨⟨k, h⟩⟩ = ⟨⟨k, hk⟩⟩ := rfl
      refine ⟨levelVertex n m ⟨⟨k, h⟩⟩, ⟨?_, ?_⟩, (toLevelTop_levelVertex _).trans e⟩
      · rw [toLevelTop_levelVertex, e]; exact hy
      · rw [toBaseVertex_levelVertex]; exact (t.obj l).left
    · have e : topVertex.{v} n = ⟨⟨k, hk⟩⟩ := ULift.ext _ _ (Fin.ext (show n + 2 = k by omega))
      exact ⟨baseVertex n m j, ⟨by rw [toLevelTop_baseVertex]; exact (b.obj l).right,
        by rw [toBaseVertex_baseVertex]; exact (t.obj l).right⟩,
        (toLevelTop_baseVertex j).trans e⟩

/-- The part in the cone of a glued chain. -/
theorem basePart_glue : basePart (glue b t) = t := by
  refine Chains.ext fun l => Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · obtain ⟨y⟩ := y
    induction y using Fin.cases with
    | zero =>
      exact ⟨levelVertex n m a, ⟨by rw [toLevelTop_levelVertex]; exact (b.obj l).left,
        by rw [toBaseVertex_levelVertex]; exact (t.obj l).left⟩, toBaseVertex_levelVertex a⟩
    | succ i =>
      have e : aboveApex.{v} m ⟨i⟩ = ⟨i.succ⟩ := ULift.ext _ _ (Fin.succAbove_zero_apply i)
      exact ⟨baseVertex n m ⟨i⟩, ⟨by rw [toLevelTop_baseVertex]; exact (b.obj l).right,
        by rw [toBaseVertex_baseVertex, e]; exact hy⟩, (toBaseVertex_baseVertex _).trans e⟩

/-- A chain of paths is glued from its parts. -/
theorem glue_parts (s : (Chains (levelVertex n m a) (baseVertex n m j)).obj d) :
    glue (levelPart s) (basePart s) = s := by
  refine Chains.ext fun l => Set.ext fun x => ⟨?_, fun hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩
  rintro ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩
  have h₁ : min y.down.val (n + 2) = min x.down.val (n + 2) :=
    congrArg (fun k => k.down.val) hy'
  have h₂ : z.down.val - (n + 1) = x.down.val - (n + 1) := congrArg (fun k => k.down.val) hz'
  by_cases h : x.down.val < n + 2
  · obtain rfl : y = x := ULift.ext _ _ (Fin.ext (by omega))
    exact hy
  · obtain rfl : z = x := ULift.ext _ _ (Fin.ext (by omega))
    exact hz

/-- Gluing commutes with the simplicial operators. -/
theorem glue_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    glue ((Chains _ _).map θ b) ((Chains _ _).map θ t) = (Chains _ _).map θ (glue b t) :=
  Chains.ext fun _ => rfl

/-- The part in the levels commutes with the simplicial operators. -/
theorem levelPart_map (s : (Chains (levelVertex n m a) (baseVertex n m j)).obj d)
    {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    levelPart ((Chains _ _).map θ s) = (Chains _ _).map θ (levelPart s) :=
  Chains.ext fun _ => rfl

/-- The part in the cone commutes with the simplicial operators. -/
theorem basePart_map (s : (Chains (levelVertex n m a) (baseVertex n m j)).obj d)
    {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    basePart ((Chains _ _).map θ s) = (Chains _ _).map θ (basePart s) :=
  Chains.ext fun _ => rfl

/-- Continuing in the cone is continuing in the join. -/
theorem glue_comp_base (t : (Chains (apex m) (aboveApex m i)).obj d) (u : (Chains i j).obj d) :
    glue b (Chains.comp t (Chains.push (aboveApex m) u)) =
      Chains.comp (glue b t) (Chains.push (baseVertex n m) u) := by
  refine Chains.ext fun l => Set.ext fun x => ?_
  constructor
  · rintro ⟨hb, ht | ⟨y, hy, hy'⟩⟩
    · exact Or.inl ⟨hb, ht⟩
    · refine Or.inr ⟨y, hy, ?_⟩
      rcases eq_levelVertex_or_baseVertex x with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · rw [toBaseVertex_levelVertex] at hy'
        exact absurd (congrArg ULift.down hy') (Fin.succAbove_ne 0 y.down)
      · rw [toBaseVertex_baseVertex] at hy'
        exact congrArg _ (ULift.ext _ _
          (Fin.succAbove_right_injective (p := 0) (congrArg ULift.down hy')))
  · rintro (⟨hb, ht⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨hb, Or.inl ht⟩
    · exact ⟨by rw [toLevelTop_baseVertex]; exact (b.obj l).right,
        Or.inr ⟨y, hy, (toBaseVertex_baseVertex y).symm⟩⟩

/-- Continuing in the levels is continuing in the join. -/
theorem glue_comp_level (q : (Chains a e).obj d)
    (b : (Chains (cubeVertex n e) (topVertex n)).obj d) :
    glue (Chains.comp (Chains.push (cubeVertex n) q) b) t =
      Chains.comp (Chains.push (levelVertex n m) q) (glue b t) := by
  refine Chains.ext fun l => Set.ext fun x => ?_
  constructor
  · rintro ⟨⟨y, hy, hy'⟩ | hb, ht⟩
    · refine Or.inl ⟨y, hy, ?_⟩
      rcases eq_levelVertex_or_baseVertex x with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · rw [toLevelTop_levelVertex] at hy'
        exact congrArg _ (ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down hy')))
      · rw [toLevelTop_baseVertex] at hy'
        exact absurd (congrArg ULift.down hy') (Fin.castSucc_lt_last y.down).ne
    · exact Or.inr ⟨hb, ht⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨hb, ht⟩)
    · exact ⟨Or.inl ⟨y, hy, (toLevelTop_levelVertex y).symm⟩,
        by rw [toBaseVertex_levelVertex]; exact (t.obj l).left⟩
    · exact ⟨Or.inr hb, ht⟩

/-- A glued chain avoids the levels that its part in the levels avoids. -/
theorem levelVertex_notMem_support_glue {c : Level.{v} (n + 1)}
    (hb : cubeVertex n c ∉ Chains.support b) :
    levelVertex n m c ∉ Chains.support (glue b t) :=
  fun ⟨l, hl⟩ => hb ⟨l, toLevelTop_levelVertex (m := m) c ▸ hl.1⟩

/-- From the last level a glued chain is the chain in the cone. -/
theorem sigma_glue_last (b : (Chains (cubeVertex n ⟨Fin.last (n + 1)⟩) (topVertex n)).obj d) :
    (⟨_, _, Chains.push (vertexMap (coneIncl n m)) t⟩ :
        Σ x y : Level.{v} (n + 1 + (m + 1)), (Chains x y).obj d) = ⟨_, _, glue b t⟩ := by
  refine Chains.sigma_mk_eq _ _ rfl (ULift.ext _ _ (Fin.ext ?_)) fun l => Set.ext fun x => ?_
  · change n + 1 + (Fin.succAbove 0 j.down).val = n + 2 + j.down.val
    rw [Fin.succAbove_zero, Fin.val_succ]
    omega
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hY : toBaseVertex n m (vertexMap (coneIncl n m) y) = y :=
      ULift.ext _ _ (Fin.ext (show n + 1 + y.down.val - (n + 1) = y.down.val by omega))
    refine ⟨?_, by rw [hY]; exact hy⟩
    by_cases h : y.down.val = 0
    · rw [show toLevelTop n m (vertexMap (coneIncl n m) y) = cubeVertex n ⟨Fin.last (n + 1)⟩ from
        ULift.ext _ _ (Fin.ext (show min (n + 1 + y.down.val) (n + 2) = n + 1 by omega))]
      exact (b.obj l).left
    · rw [show toLevelTop n m (vertexMap (coneIncl n m) y) = topVertex n from
        ULift.ext _ _ (Fin.ext (show min (n + 1 + y.down.val) (n + 2) = n + 2 by omega))]
      exact (b.obj l).right
  · rintro ⟨hb, ht⟩
    have h : n + 1 ≤ min x.down.val (n + 2) := (b.obj l).left_le _ hb
    exact ⟨_, ht, ULift.ext _ _ (Fin.ext
      (show n + 1 + (x.down.val - (n + 1)) = x.down.val by omega))⟩

/-- The image of a glued chain under an extended map is glued from the image in the cone. -/
theorem sigma_push_joinMap_glue (g : ⦋m⦌ ⟶ ⦋l⦌) :
    (⟨_, _, Chains.push (vertexMap (joinMap n g)) (glue b t)⟩ :
        Σ x y : Level.{v} (n + 1 + (l + 1)), (Chains x y).obj d) =
      ⟨_, _, glue (j := levelMap g j) b (Chains.push (coneMap g) t)⟩ := by
  have hlev : ∀ c, vertexMap (joinMap n g) (levelVertex.{v} n m c) = levelVertex n l c := fun c =>
    ULift.ext _ _ (Fin.ext (congrArg Fin.val (dif_pos (Nat.lt_succ_iff.1 c.down.isLt))))
  have hbase : ∀ k, vertexMap (joinMap n g) (baseVertex.{v} n m k) =
      baseVertex n l (levelMap g k) := fun k => by
    refine ULift.ext _ _ (Fin.ext ((congrArg Fin.val
      (dif_neg (show ¬ n + 2 + k.down.val ≤ n + 1 by omega))).trans ?_))
    exact congrArg (fun i : Fin (m + 1) => n + 2 + (g.toOrderHom i).val)
      (Fin.ext (show n + 2 + k.down.val - (n + 2) = k.down.val by omega))
  refine Chains.sigma_mk_eq _ _ (hlev a) (hbase j) fun p => Set.ext fun x => ?_
  constructor
  · rintro ⟨y, ⟨hb, ht⟩, rfl⟩
    rcases eq_levelVertex_or_baseVertex y with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · rw [hlev]
      exact ⟨by rwa [toLevelTop_levelVertex] at hb ⊢,
        ⟨apex m, (t.obj p).left, (toBaseVertex_levelVertex c).symm⟩⟩
    · rw [hbase]
      rw [toBaseVertex_baseVertex] at ht
      exact ⟨by rw [toLevelTop_baseVertex]; exact (b.obj p).right,
        ⟨_, ht, (coneMap_aboveApex g k).trans (toBaseVertex_baseVertex _).symm⟩⟩
  · rintro ⟨hb, ⟨y, hy, hy'⟩⟩
    rcases eq_levelVertex_or_baseVertex x with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨levelVertex n m c, ⟨by rwa [toLevelTop_levelVertex] at hb ⊢,
        by rw [toBaseVertex_levelVertex]; exact (t.obj p).left⟩, hlev c⟩
    · rw [toBaseVertex_baseVertex] at hy'
      obtain ⟨y⟩ := y
      induction y using Fin.cases with
      | zero => exact absurd (congrArg ULift.down hy').symm (Fin.succAbove_ne 0 k.down)
      | succ i =>
        refine ⟨baseVertex n m ⟨i⟩, ⟨by rw [toLevelTop_baseVertex]; exact (b.obj p).right, ?_⟩, ?_⟩
        · rw [toBaseVertex_baseVertex]
          exact (show aboveApex.{v} m ⟨i⟩ = ⟨i.succ⟩ from
            ULift.ext _ _ (Fin.succAbove_zero_apply i)) ▸ hy
        · rw [hbase]
          refine congrArg _ (ULift.ext _ _ (Fin.succAbove_right_injective (p := 0) ?_))
          refine Eq.trans ?_ (congrArg ULift.down hy')
          rw [Fin.succAbove_zero_apply]
          rfl

section Corner

variable {J : Type v} [LinearOrder J]

/-- The faces of a cube of chains other than the face through `o`. -/
def cubeCorner (z o t : J) : (Chains z t).Subcomplex where
  obj d := {s | (∃ c, z < c ∧ c < t ∧ s ∈ (Chains.avoid c z t).obj d) ∨
    ∃ c, z < c ∧ c < t ∧ c ≠ o ∧ s ∈ (Chains.through c z t).obj d}
  map θ := by
    rintro s (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, h₃, hs⟩)
    · exact Or.inl ⟨c, h₁, h₂, (Chains.avoid c z t).map θ hs⟩
    · exact Or.inr ⟨c, h₁, h₂, h₃, (Chains.through c z t).map θ hs⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory in
/-- The inclusion of all faces but one through a vertex lifts against Kan fibrations. -/
theorem exists_lift_of_cubeCorner {z o t : J} (hzo : z < o) (hot : o < t) {K M : SSet.{v}}
    (p : K ⟶ M) [Fibration p] (g : (cubeCorner z o t : SSet.{v}) ⟶ K) (τ : Chains z t ⟶ M)
    (w : g ≫ p = (cubeCorner z o t).ι ≫ τ) :
    ∃ φ : Chains z t ⟶ K, (cubeCorner z o t).ι ≫ φ = g ∧ φ ≫ p = τ := by
  classical
  refine Chains.exists_lift_of_retract (cubeCorner z o t) (Chains.sideFaces z z o t)
    (SSet.horn.{v} 1 0) (SSet.anodyneExtensions.horn_ι 0) (Chains.indicator o z t)
    (Chains.toggleMap hzo hot) (Chains.lift_indicator_toggleMap hzo hot) ?_ ?_ p g τ w
  · rintro d s (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, h₃, hs⟩)
    · by_cases hc : c = o
      · subst hc
        refine Or.inr ((Chains.mem_horn_one_iff 0 _).2 fun l => ?_)
        rw [Chains.asOrderHom_indicator_app, if_neg (hs l)]
      · exact Or.inl (Or.inl ⟨c, h₁, h₂, hc, hs⟩)
    · exact Or.inl (Or.inr ⟨c, h₁, h₂, h₃, hs⟩)
  · intro d x hx
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ x).1 hx with h | ⟨c, h₁, h₂, h₃, hs⟩ |
      ⟨c, h₁, h₂, h₃, hs⟩
    · refine Or.inl ⟨o, hzo, hot, fun l hl => ?_⟩
      rw [Chains.toggleMap_app_obj] at hl
      rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
      · exact hl rfl
      · rw [(Chains.mem_horn_one_iff 0 _).1 h l] at hl
        exact absurd hl (by decide)
    · exact Or.inl ⟨c, h₁, h₂, Chains.toggleMap_app_mem_avoid hzo hot h₃ x hs⟩
    · exact Or.inr ⟨c, h₁, h₂, h₃, Chains.toggleMap_app_mem_through hzo hot h₃ x hs⟩

end Corner

end InfinityCat.ConeCylinder
