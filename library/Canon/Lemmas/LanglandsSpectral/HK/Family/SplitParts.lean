import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.LanglandsSpectral.HK.Family.LevelParts
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Moving the parts of a chain to an intermediate level

For a level `k` of a chain of operators and a position `b` at `k`, a part of level at most `k`
passes through `b` when its output is connected with `b`; it moves to its piece at `b`, the part
with output `b` if its last level is above `k`. These pieces form an inert partition of the
positions of the part. The parts ending above `k` move to those whose first level is at least `k`.
A move gives a homotopy of simplices of parts that adds no level but `k`.

## Main definitions and results

* `LanglandsSpectral.moveHomotopy`
* `LanglandsSpectral.throughPosition`, `LanglandsSpectral.throughMap`
* `LanglandsSpectral.existsUnique_leg`
* `LanglandsSpectral.raiseMap`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}

/-- The positions at a level reached from a position at a lower one, along two steps. -/
theorem positionMap_map_map {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l)
    (a : Fin (π.obj (σ.obj i)).card) :
    positionMap π (σ.map (homOfLE (h.trans h'))) a =
      (positionMap π (σ.map (homOfLE h)) a).bind (positionMap π (σ.map (homOfLE h'))) := by
  rw [← positionMap_comp, SubOperation.map_map]

/-- A position stays where it is along the identity of its level. -/
theorem positionMap_map_self {i : Fin (n + 1)} (h : i ≤ i) (a : Fin (π.obj (σ.obj i)).card) :
    positionMap π (σ.map (homOfLE h)) a = some a := by
  rw [show σ.map (homOfLE h) = 𝟙 _ from σ.map_id _, positionMap_id]

/-- A chain of parts is determined by its parts. -/
theorem chain_ext {m : ℕ} {a b : ComposableArrows (SubOperation π σ) m}
    (h : ∀ i, a.obj i = b.obj i) : a = b :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _

section Move

variable {K : Set (SubOperation π σ)} (μ : K → SubOperation π σ)

/-- A move: every part maps to its new place, monotonely. -/
structure IsMove : Prop where
  /-- Each part maps to its new place. -/
  unit : ∀ x : K, Nonempty (x.1 ⟶ μ x)
  /-- The new places follow the maps of parts. -/
  monotone : ∀ x y : K, (x.1 ⟶ y.1) → Nonempty (μ x ⟶ μ y)

variable {μ}

/-- The part in the chain of a move at a point. -/
def moveObj (μ : K → SubOperation π σ) (x : K) (t : Fin 2) : SubOperation π σ :=
  if t = 0 then x.1 else μ x

theorem moveObj_zero (x : K) : moveObj μ x 0 = x.1 :=
  if_pos rfl

theorem moveObj_one (x : K) : moveObj μ x 1 = μ x :=
  if_neg (by decide)

/-- The chain of a move is monotone. -/
theorem IsMove.nonempty_hom (hμ : IsMove μ) {x y : K} (f : x.1 ⟶ y.1) {s t : Fin 2} (h : s ≤ t) :
    Nonempty (moveObj μ x s ⟶ moveObj μ y t) := by
  fin_cases s <;> fin_cases t
  · exact ⟨f⟩
  · exact ⟨f ≫ (hμ.unit y).some⟩
  · exact absurd h (by decide)
  · exact hμ.monotone x y f

/-- The homotopy of simplices of parts along a move. -/
def moveHomotopy (hμ : IsMove μ) :
    (partsIn σ K : SSet.{w}) ⊗ Δ[1] ⟶ nerve (SubOperation π σ) where
  app _ := ↾fun z =>
    { obj i := moveObj μ ⟨z.1.1.obj i, z.1.2 i⟩ (stdSimplex.asOrderHom z.2 i)
      map {i j} h := (hμ.nonempty_hom (x := ⟨_, z.1.2 i⟩) (y := ⟨_, z.1.2 j⟩) (z.1.1.map h)
        ((stdSimplex.asOrderHom z.2).monotone (leOfHom h))).some
      map_id _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
      map_comp _ _ := Subsingleton.elim (α := SubOperation.Hom _ _) _ _ }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => chain_ext fun _ => rfl

/-- A vertex of the homotopy along a move. -/
theorem moveHomotopy_obj (hμ : IsMove μ) {d : SimplexCategoryᵒᵖ}
    (z : ((partsIn σ K : SSet.{w}) ⊗ Δ[1]).obj d) (i : Fin (d.unop.len + 1)) :
    ((moveHomotopy hμ).app d z).obj i =
      moveObj μ ⟨z.1.1.obj i, z.1.2 i⟩ (stdSimplex.asOrderHom z.2 i) :=
  rfl

/-- The homotopy along a move starts at the inclusion. -/
theorem ι₀_moveHomotopy (hμ : IsMove μ) :
    SSet.ι₀ ≫ moveHomotopy hμ = (partsIn σ K).ι := by
  ext d z
  exact chain_ext fun i => moveObj_zero (μ := μ) ⟨z.1.obj i, z.2 i⟩

/-- The homotopy along a move keeps a class of sets of levels closed under adding `k` if the move
adds no level but `k`. -/
theorem moveHomotopy_mem_levelsIn (hμ : IsMove μ) {k : Fin (n + 1)}
    {𝒮 : LowerSet (Finset (Fin (n + 1)))} (h𝒮 : ∀ S ∈ 𝒮, insert k S ∈ 𝒮)
    (hlev : ∀ x : K, ∀ l ∈ [(μ x).first, (μ x).level, (μ x).last],
      l = k ∨ l = x.1.first ∨ l = x.1.level ∨ l = x.1.last)
    {d : SimplexCategoryᵒᵖ} (z : ((partsIn σ K : SSet.{w}) ⊗ Δ[1]).obj d)
    (hz : z.1.1 ∈ (levelsIn σ 𝒮).obj d) :
    (moveHomotopy hμ).app d z ∈ (levelsIn σ 𝒮).obj d := by
  refine 𝒮.lower (fun l hl => Finset.mem_insert.2 ?_) (h𝒮 _ hz)
  obtain ⟨i, hi⟩ := mem_levels.1 hl
  rw [moveHomotopy_obj, moveObj] at hi
  split_ifs at hi
  · exact Or.inr (mem_levels.2 ⟨i, hi⟩)
  · refine (hlev ⟨z.1.1.obj i, z.1.2 i⟩ l (by simpa using hi)).imp id fun h => ?_
    exact mem_levels.2 ⟨i, h⟩

/-- The homotopy along a move keeps a set of parts that the move keeps. -/
theorem moveHomotopy_mem_partsIn (hμ : IsMove μ) {L : Set (SubOperation π σ)}
    (hL : ∀ x : K, x.1 ∈ L → μ x ∈ L) {d : SimplexCategoryᵒᵖ}
    (z : ((partsIn σ K : SSet.{w}) ⊗ Δ[1]).obj d) (hz : z.1.1 ∈ (partsIn σ L).obj d) :
    (moveHomotopy hμ).app d z ∈ (partsIn σ L).obj d := fun i => by
  rw [moveHomotopy_obj, moveObj]
  split_ifs
  · exact hz i
  · exact hL _ (hz i)

end Move

section Through

variable {k : Fin (n + 1)}

/-- The parts of level at most `k` whose output is connected with the position `b` at `k`. -/
def throughPosition (b : Fin (π.obj (σ.obj k)).card) : Set (SubOperation π σ) :=
  {x | x.level ≤ k ∧
    ((∃ h : k ≤ x.last, positionMap π (σ.map (homOfLE h)) b = some x.root) ∨
      ∃ h : x.last ≤ k, positionMap π (σ.map (homOfLE h)) x.root = some b)}

variable {b : Fin (π.obj (σ.obj k)).card}

/-- The piece of a part at a position of level `k`. -/
def throughMap (x : throughPosition b) : SubOperation π σ :=
  if k < x.1.last then ⟨x.1.first, x.1.level, k, x.1.first_le, x.2.1, b⟩ else x.1

/-- A part that passes through a position and ends above its level maps to it. -/
theorem positionMap_of_le {x : SubOperation π σ} (hx : x ∈ throughPosition b)
    (h : k ≤ x.last) : positionMap π (σ.map (homOfLE h)) b = some x.root := by
  rcases hx.2 with ⟨_, h'⟩ | ⟨h', hr⟩
  · exact h'
  · calc positionMap π (σ.map (homOfLE h)) b
        = (positionMap π (σ.map (homOfLE h')) x.root).bind
            (positionMap π (σ.map (homOfLE h))) := by rw [hr]; rfl
      _ = positionMap π (σ.map (homOfLE (h'.trans h))) x.root :=
          (positionMap_map_map h' h _).symm
      _ = some x.root := positionMap_map_self _ _

/-- The output of a part that ends below the level of a position maps to it. -/
theorem positionMap_of_ge {x : SubOperation π σ} (hx : x ∈ throughPosition b)
    (h : x.last ≤ k) : positionMap π (σ.map (homOfLE h)) x.root = some b := by
  rcases hx.2 with ⟨h', hr⟩ | ⟨_, h'⟩
  · calc positionMap π (σ.map (homOfLE h)) x.root
        = (positionMap π (σ.map (homOfLE h')) b).bind
            (positionMap π (σ.map (homOfLE h))) := by rw [hr]; rfl
      _ = positionMap π (σ.map (homOfLE (h'.trans h))) b :=
          (positionMap_map_map h' h _).symm
      _ = some b := positionMap_map_self _ _
  · exact h'

/-- A part that maps to one passing through a position passes through it. -/
theorem mem_throughPosition_of_hom {x y : SubOperation π σ} (f : x ⟶ y)
    (hy : y ∈ throughPosition b) : x ∈ throughPosition b := by
  refine ⟨f.level_le.trans hy.1, ?_⟩
  rcases le_total k x.last with hx | hx
  · refine Or.inl ⟨hx, ?_⟩
    rcases le_total k y.last with h | h
    · rw [positionMap_map_map h f.last_le, positionMap_of_le hy h, Option.bind_some, f.map_root]
    · have := f.map_root
      rwa [positionMap_map_map h hx, positionMap_of_ge hy h, Option.bind_some] at this
  · refine Or.inr ⟨hx, ?_⟩
    have := positionMap_of_ge hy (f.last_le.trans hx)
    rwa [positionMap_map_map f.last_le hx, f.map_root, Option.bind_some] at this

/-- Moving to the piece at a position. -/
theorem isMove_throughMap : IsMove (throughMap (b := b) (π := π) (σ := σ)) where
  unit x := by
    rw [throughMap]
    split_ifs with h
    · exact ⟨⟨le_rfl, le_rfl, h.le, positionMap_of_le x.2 h.le⟩⟩
    · exact ⟨𝟙 _⟩
  monotone x y f := by
    rw [throughMap, throughMap]
    split_ifs with hx hy hy
    · exact ⟨⟨f.first_le, f.level_le, le_rfl, positionMap_map_self _ _⟩⟩
    · exact ⟨⟨f.first_le, f.level_le, not_lt.1 hy, positionMap_of_ge y.2 _⟩⟩
    · exact absurd (hy.trans_le f.last_le) hx
    · exact ⟨f⟩

/-- Moving to a piece adds no level but that of the position. -/
theorem throughMap_levels (x : throughPosition b) :
    ∀ l ∈ [(throughMap x).first, (throughMap x).level, (throughMap x).last],
      l = k ∨ l = x.1.first ∨ l = x.1.level ∨ l = x.1.last := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, throughMap] at hl
  split_ifs at hl <;> rcases hl with rfl | rfl | rfl <;> simp

/-- The pieces have the level of the part. -/
theorem throughMap_level (x : throughPosition b) : (throughMap x).level = x.1.level := by
  rw [throughMap]
  split_ifs <;> rfl

/-- The pieces end at or below the level of the position. -/
theorem throughMap_last_le (x : throughPosition b) : (throughMap x).last ≤ k := by
  rw [throughMap]
  split_ifs with h
  · exact le_rfl
  · exact not_lt.1 h

end Through

/-- The positions kept along a map of parts at the same level. -/
theorem leavesMap_eq_some_iff {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level)
    (i : Fin x.leaves.card) :
    SubOperation.leavesMap f i ≠ none ↔
      positionMap π (σ.map (homOfLE ((h ▸ le_rfl : x.level ≤ y.level).trans y.le_last)))
        (x.leaves.orderEmbOfFin rfl i) = some y.root := by
  obtain ⟨f', l, L', h₁, h₂, r'⟩ := y
  obtain rfl : x.level = l := h
  rw [SubOperation.leavesMap, positionMap_map_self, Option.bind_some]
  by_cases hy : x.leaves.orderEmbOfFin rfl i ∈
      (⟨f', x.level, L', h₁, h₂, r'⟩ : SubOperation π σ).leaves
  · rw [dif_pos hy]
    exact iff_of_true (by simp) (SubOperation.mem_leaves.1 hy)
  · rw [dif_neg hy]
    exact iff_of_false (by simp) fun h => hy (SubOperation.mem_leaves.2 h)

/-- A map of parts at the same level is inert on the positions. -/
theorem isInert_leavesMap {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level) :
    FinPtd.IsInert ((SubOperation.toFinPtd σ).map f) := by
  obtain ⟨f', l, L', h₁, h₂, r'⟩ := y
  obtain rfl : x.level = l := h
  intro j
  let y : SubOperation π σ := ⟨f', x.level, L', h₁, h₂, r'⟩
  have hsub : ∀ a ∈ y.leaves, a ∈ x.leaves := fun a ha =>
    SubOperation.mem_leaves_of_map f (positionMap_map_self _ a) ha
  let a := y.leaves.orderEmbOfFin rfl j
  have ha : a ∈ y.leaves := y.leaves.orderEmbOfFin_mem rfl j
  let i₀ := (x.leaves.orderIsoOfFin rfl).symm ⟨a, hsub a ha⟩
  have hi₀ : x.leaves.orderEmbOfFin rfl i₀ = a :=
    congrArg Subtype.val ((x.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨a, hsub a ha⟩)
  refine ⟨i₀, ?_, fun i hi => ?_⟩
  · change SubOperation.leavesMap f i₀ = some j
    unfold SubOperation.leavesMap
    rw [positionMap_map_self, Option.bind_some, dif_pos (hi₀ ▸ ha)]
    refine congrArg some (((y.leaves.orderIsoOfFin rfl).symm_apply_eq).2 (Subtype.ext ?_))
    exact hi₀
  · change SubOperation.leavesMap f i = some j at hi
    unfold SubOperation.leavesMap at hi
    rw [positionMap_map_self, Option.bind_some] at hi
    split_ifs at hi with hy
    have h' := congrArg Subtype.val (((y.leaves.orderIsoOfFin rfl).symm_apply_eq).1
      (Option.some.inj hi))
    exact (x.leaves.orderEmbOfFin rfl).injective (h'.trans hi₀.symm)

/-- A map of parts with the same level and output induces a degenerate edge of positions. -/
theorem toFinPtd_map_of_eq {x y : SubOperation π σ} (f : x ⟶ y) (h : x.level = y.level)
    (hl : x.last = y.last) : ∃ e : (SubOperation.toFinPtd σ).obj x =
      (SubOperation.toFinPtd σ).obj y, (SubOperation.toFinPtd σ).map f = eqToHom e := by
  obtain ⟨f', l, L', h₁, h₂, r'⟩ := y
  obtain rfl : x.level = l := h
  obtain rfl : x.last = L' := hl
  have hr : r' = x.root := Option.some.inj ((positionMap_map_self f.last_le r').symm.trans
    f.map_root)
  subst hr
  refine ⟨rfl, ?_⟩
  change (SubOperation.toFinPtd σ).map f = 𝟙 ((SubOperation.toFinPtd σ).obj x)
  funext i
  change SubOperation.leavesMap f i = some i
  unfold SubOperation.leavesMap
  rw [positionMap_map_self, Option.bind_some]
  exact (dif_pos (x.leaves.orderEmbOfFin_mem rfl i)).trans
    (congrArg some (SubOperation.orderIsoOfFin_symm_orderEmbOfFin x.leaves i _))

/-- **The legs are a partition.** Every position of a part of level at most `k` that ends above
`k` or passes through a position of `k` is kept in exactly one piece. -/
theorem existsUnique_leg {k : Fin (n + 1)} {x : SubOperation π σ} (hx : x.level ≤ k)
    (h : k < x.last ∨ ∃ b : Fin (π.obj (σ.obj k)).card, x ∈ throughPosition b)
    (i : Fin x.leaves.card) :
    ∃! b : Fin (π.obj (σ.obj k)).card, ∃ hb : x ∈ throughPosition b,
      SubOperation.leavesMap (isMove_throughMap.unit ⟨x, hb⟩).some i ≠ none := by
  let a := x.leaves.orderEmbOfFin rfl i
  have ha := SubOperation.mem_leaves.1 (x.leaves.orderEmbOfFin_mem rfl i)
  by_cases hlast : k < x.last
  · have hc := positionMap_map_map hx hlast.le a
    rw [ha] at hc
    rcases hb : positionMap π (σ.map (homOfLE hx)) a with _ | b
    · rw [hb, Option.bind_none] at hc
      exact absurd hc nofun
    rw [hb, Option.bind_some] at hc
    have hmem : x ∈ throughPosition b := ⟨hx, Or.inl ⟨hlast.le, hc.symm⟩⟩
    have key : ∀ (b' : Fin (π.obj (σ.obj k)).card) (hb' : x ∈ throughPosition b')
        (l : SubOperation π σ), l = throughMap ⟨x, hb'⟩ → ∀ f : x ⟶ l,
        (SubOperation.leavesMap f i ≠ none ↔ b' = b) := by
      intro b' hb' l hl f
      rw [throughMap, if_pos hlast] at hl
      subst hl
      rw [leavesMap_eq_some_iff f rfl]
      change positionMap π _ a = some b' ↔ _
      rw [hb]
      exact ⟨fun e => (Option.some.inj e).symm, fun e => congrArg some e.symm⟩
    exact ⟨b, ⟨hmem, (key b hmem _ rfl _).2 rfl⟩,
      fun b' ⟨hb', hne⟩ => (key b' hb' _ rfl _).1 hne⟩
  · obtain ⟨b, hb⟩ := h.resolve_left hlast
    refine ⟨b, ⟨hb, ?_⟩, fun b' ⟨hb', _⟩ => ?_⟩
    · have key : ∀ (l : SubOperation π σ), l = throughMap ⟨x, hb⟩ → ∀ f : x ⟶ l,
          SubOperation.leavesMap f i ≠ none := by
        intro l hl f
        rw [throughMap, if_neg hlast] at hl
        subst hl
        exact (leavesMap_eq_some_iff f rfl i).2 ha
      exact key _ rfl _
    · exact Option.some.inj ((positionMap_of_ge hb' (not_lt.1 hlast)).symm.trans
        (positionMap_of_ge hb (not_lt.1 hlast)))

section Raise

variable {k : Fin (n + 1)}

/-- A part that ends at `k` or above, moved to first level and level at least `k`. -/
def raiseMap (x : {x : SubOperation π σ | k ≤ x.last}) : SubOperation π σ :=
  ⟨max x.1.first k, max x.1.level k, x.1.last, max_le_max_right _ x.1.first_le,
    max_le x.1.le_last x.2, x.1.root⟩

/-- Raising the first level and the level is a move. -/
theorem isMove_raiseMap : IsMove (raiseMap (π := π) (σ := σ) (k := k)) where
  unit _ := ⟨⟨le_max_left _ _, le_max_left _ _, le_rfl, positionMap_map_self _ _⟩⟩
  monotone _ _ f := ⟨⟨max_le_max_right _ f.first_le, max_le_max_right _ f.level_le, f.last_le,
    f.map_root⟩⟩

/-- Raising adds no level but `k`. -/
theorem raiseMap_levels (x : {x : SubOperation π σ | k ≤ x.last}) :
    ∀ l ∈ [(raiseMap x).first, (raiseMap x).level, (raiseMap x).last],
      l = k ∨ l = x.1.first ∨ l = x.1.level ∨ l = x.1.last := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, raiseMap] at hl
  rcases hl with rfl | rfl | rfl
  · rcases max_choice x.1.first k with h | h <;> rw [h] <;> simp
  · rcases max_choice x.1.level k with h | h <;> rw [h] <;> simp
  · simp

end Raise

end LanglandsSpectral
