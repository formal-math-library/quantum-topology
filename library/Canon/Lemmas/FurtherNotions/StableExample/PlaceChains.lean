import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Through
import Canon.Lemmas.InfinityCat.RightComplete.TelescopeCocone
import Canon.Lemmas.FurtherNotions.StableExample.Places

/-!
# Chains of integers followed by further places

A chain of integers followed by a chain of further places is a chain in the ordered set of both.
A chain whose integers are two adjacent ones at most is read from the chain of these two integers
followed by all further places, by the positions of its terms.

## Main definitions and results

* `FurtherNotions.StableExample.Places.joinChain`: a chain of integers followed by further places.
* `FurtherNotions.StableExample.Places.position`: the position relative to two adjacent integers.
* `FurtherNotions.StableExample.Places.map_position`: a chain is read from its positions.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.RightCompleteness

noncomputable section

namespace FurtherNotions.StableExample.Places

variable {r : ℕ}

/-- Every position of a join lies in one of the two parts. -/
theorem join_cases {a n : ℕ} (z : Fin (a + n + 1 + 1)) :
    (∃ i, joinLeft a n i = z) ∨ ∃ j, joinRight a n j = z := by
  rcases Nat.lt_or_ge (z : ℕ) (a + 1) with hz | hz
  · exact .inl ⟨⟨z, hz⟩, rfl⟩
  · exact .inr ⟨⟨z - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hz)⟩

/-- A chain of integers followed by further places. -/
def joinChain {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) (θ : Fin (m + 1) →o Fin (r + 1)) :
    (nerve (Places.{w} r)) _⦋a + m + 1⦌ :=
  (show Monotone fun z : Fin (a + m + 1 + 1) => if h : (z : ℕ) < a + 1 then
      low ((κ : ComposableArrows Level.{w} a).obj ⟨z, h⟩).down
        else high (θ ⟨z - (a + 1), by omega⟩) by
    intro x y hxy
    have hxy' := Fin.le_def.1 hxy
    dsimp only
    split_ifs with hx hy
    · exact low_le_low.2 (ULift.down_le.2 ((κ : ComposableArrows Level.{w} a).monotone hxy'))
    · exact low_le_high _ _
    · omega
    · exact high_le_high.2 (θ.monotone (Fin.mk_le_mk.2 (by omega)))).functor

theorem joinChain_joinLeft {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌)
    (θ : Fin (m + 1) →o Fin (r + 1)) (i : Fin (a + 1)) :
    (joinChain κ θ : ComposableArrows (Places.{w} r) _).obj (joinLeft a m i) =
      low ((κ : ComposableArrows Level.{w} a).obj i).down :=
  dif_pos i.isLt

theorem joinChain_joinRight {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌)
    (θ : Fin (m + 1) →o Fin (r + 1)) (j : Fin (m + 1)) :
    (joinChain κ θ : ComposableArrows (Places.{w} r) _).obj (joinRight a m j) = high (θ j) :=
  (dif_neg (Nat.not_lt.2 (Nat.le_add_right (a + 1) j))).trans
    (congrArg (fun z => high (θ z)) (Fin.ext (Nat.add_sub_cancel_left (a + 1) j)))

theorem map_joinChain {a b m p : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) (θ : Fin (m + 1) →o Fin (r + 1))
    (f : Fin (b + 1) →o Fin (a + 1)) (φ : Fin (p + 1) →o Fin (m + 1)) :
    (nerve (Places.{w} r)).map (X := op ⦋a + m + 1⦌) (Y := op ⦋b + p + 1⦌)
        (SimplexCategory.mkHom (joinHom f φ)).op (joinChain κ θ) =
      joinChain ((nerve Level.{w}).map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ)
        (θ.comp φ) := by
  refine nerve.ext_of_isThin (funext fun z => ?_)
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := join_cases z
  · refine Eq.trans ?_ (joinChain_joinLeft _ _ i).symm
    refine (congrArg (joinChain κ θ : ComposableArrows (Places.{w} r) _).obj
      (joinHom_joinLeft f φ i)).trans (joinChain_joinLeft κ θ (f i))
  · refine Eq.trans ?_ (joinChain_joinRight _ _ j).symm
    refine (congrArg (joinChain κ θ : ComposableArrows (Places.{w} r) _).obj
      (joinHom_joinRight f φ j)).trans (joinChain_joinRight κ θ (φ j))

/-- A monotone map out of the places, from its values on the integers and on the further places. -/
def elim {β : Type*} [Preorder β] (f : ℤ →o β) (g : Fin (r + 1) →o β) (h : ∀ a i, f a ≤ g i) :
    Places.{w} r →o β where
  toFun x := (ofLex (ULift.down x)).elim f g
  monotone' x y hxy := by
    obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := cases x <;> obtain ⟨b, rfl⟩ | ⟨j, rfl⟩ := cases y
    · exact f.monotone (low_le_low.1 hxy)
    · exact h a j
    · exact (not_high_le_low _ _ hxy).elim
    · exact g.monotone (high_le_high.1 hxy)

/-- The position of a place relative to the integers `k` and `k + 1`. -/
def position (r : ℕ) (k : ℤ) : Places.{w} r →o Fin (1 + r + 1 + 1) :=
  elim ⟨fun a => joinLeft 1 r (if a ≤ k then 0 else 1), fun a b h => (joinLeft 1 r).monotone (by
    split_ifs <;> first | omega | decide)⟩ (joinRight 1 r)
    fun _ _ => Fin.mk_le_mk.2 (by omega)

theorem position_of_le {k a : ℤ} (h : a ≤ k) :
    position r k (low.{w} a) = joinLeft 1 r 0 :=
  congrArg (joinLeft 1 r) (if_pos h)

theorem position_of_lt {k a : ℤ} (h : k < a) :
    position r k (low.{w} a) = joinLeft 1 r 1 :=
  congrArg (joinLeft 1 r) (if_neg h.not_ge)

theorem position_high (k : ℤ) (i : Fin (r + 1)) :
    position r k (high.{w} i) = joinRight 1 r i :=
  rfl

/-- A chain as a monotone map. -/
def chainHom {d : ℕ} (x : (nerve (Places.{w} r)) _⦋d⦌) : Fin (d + 1) →o Places.{w} r :=
  ⟨(x : ComposableArrows (Places.{w} r) d).obj, (x : ComposableArrows (Places.{w} r) d).monotone⟩

/-- The integers of a chain are `k` and `k + 1` at most. -/
def IsNear {d : ℕ} (k : ℤ) (x : (nerve (Places.{w} r)) _⦋d⦌) : Prop :=
  ∀ i a, chainHom x i = low a → a = k ∨ a = k + 1

/-- A chain near two integers is read from their positions. -/
theorem map_position {d : ℕ} {k : ℤ} {x : (nerve (Places.{w} r)) _⦋d⦌} (h : IsNear k x) :
    (nerve (Places.{w} r)).map (X := op ⦋1 + r + 1⦌) (Y := op ⦋d⦌)
      (SimplexCategory.mkHom ((position r k).comp (chainHom x))).op
        (joinChain (levelEdge.{w} k).1 OrderHom.id) = x := by
  refine nerve.ext_of_isThin (funext fun i => ?_)
  change (joinChain (levelEdge.{w} k).1 OrderHom.id : ComposableArrows (Places.{w} r) _).obj
    (position r k (chainHom x i)) = chainHom x i
  obtain ⟨a, ha⟩ | ⟨j, hj⟩ := cases (chainHom x i)
  · obtain rfl | rfl := h i a ha.symm
    · rw [← ha, position_of_le le_rfl, joinChain_joinLeft]
      rfl
    · rw [← ha, position_of_lt (by omega), joinChain_joinLeft]
      rfl
  · rw [← hj, position_high, joinChain_joinRight]
    rfl

/-- The chains of integers. -/
def lows (r : ℕ) : nerve Level.{w} ⟶ nerve (Places.{w} r) :=
  nerveMap (show Monotone fun l : Level.{w} => (low l.down : Places.{w} r) from
    fun _ _ h => low_le_low.2 (ULift.down_le.2 h)).functor

/-- The integers of a chain of integers followed by further places. -/
theorem map_joinLeft {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) (θ : Fin (m + 1) →o Fin (r + 1)) :
    (nerve (Places.{w} r)).map (X := op ⦋a + m + 1⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom (joinLeft a m)).op (joinChain κ θ) = (lows r).app _ κ :=
  nerve.ext_of_isThin (funext fun i => joinChain_joinLeft κ θ i)

/-- A chain of further places. -/
def highs {m : ℕ} (θ : Fin (m + 1) →o Fin (r + 1)) : (nerve (Places.{w} r)) _⦋m⦌ :=
  (show Monotone fun i => (high (θ i) : Places.{w} r) from
    fun _ _ h => high_le_high.2 (θ.monotone h)).functor

/-- The further places of a chain of integers followed by further places. -/
theorem map_joinRight {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) (θ : Fin (m + 1) →o Fin (r + 1)) :
    (nerve (Places.{w} r)).map (X := op ⦋a + m + 1⦌) (Y := op ⦋m⦌)
      (SimplexCategory.mkHom (joinRight a m)).op (joinChain κ θ) = highs θ :=
  nerve.ext_of_isThin (funext fun i => joinChain_joinRight κ θ i)

/-- The integers are not the further places. -/
theorem misses_lows {a : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) :
    Misses (Set.range ((lows r).app (op ⦋a⦌) κ).obj) :=
  ⟨0, fun ⟨_, h⟩ => low_ne_high _ _ h⟩

/-- A chain that omits a further place misses it. -/
theorem misses_joinChain {a m : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) {θ : Fin (m + 1) →o Fin (r + 1)}
    (h : ¬ Function.Surjective θ) :
    Misses (Set.range (joinChain κ θ : ComposableArrows (Places.{w} r) _).obj) := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  refine ⟨i, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := join_cases z
  · exact low_ne_high _ _ ((joinChain_joinLeft κ θ j).symm.trans hz)
  · exact hi ⟨j, high_injective ((joinChain_joinRight κ θ j).symm.trans hz)⟩

/-- A chain with values in two adjacent integers is a restriction of their edge. -/
theorem exists_map_levelEdge {a : ℕ} (κ : (nerve Level.{w}) _⦋a⦌) (l : ℤ)
    (hκ : ∀ i, ((κ : ComposableArrows Level.{w} a).obj i).down = l ∨
      ((κ : ComposableArrows Level.{w} a).obj i).down = l + 1) :
    ∃ h : Fin (a + 1) →o Fin (1 + 1), (nerve Level.{w}).map (X := op ⦋1⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom h).op (levelEdge.{w} l).1 = κ := by
  refine ⟨⟨fun i => if ((κ : ComposableArrows Level.{w} a).obj i).down ≤ l then 0 else 1,
    fun i j hij => ?_⟩, nerve.ext_of_isThin (funext fun i => ?_)⟩
  · have := ULift.down_le.2 ((κ : ComposableArrows Level.{w} a).monotone hij)
    dsimp only
    split_ifs <;> first | omega | decide
  · refine ULift.ext _ _ ?_
    change levelOf (levelEdge.{w} l)
      (if ((κ : ComposableArrows Level.{w} a).obj i).down ≤ l then 0 else 1) = _
    obtain h | h := hκ i
    · rw [if_pos h.le, h]
      rfl
    · rw [if_neg (by omega), h]
      rfl

/-- The positions of two adjacent integers and the further places. -/
theorem position_comp_joinChain (l : ℤ) :
    (position r l).comp (chainHom (joinChain (levelEdge.{w} l).1 OrderHom.id)) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun z => ?_)
  change position r l ((joinChain (levelEdge.{w} l).1 OrderHom.id :
    ComposableArrows (Places.{w} r) _).obj z) = z
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := join_cases z
  · rw [joinChain_joinLeft]
    match i with
    | 0 => exact position_of_le (a := l) le_rfl
    | 1 => exact position_of_lt (a := l + 1) (by omega)
  · rw [joinChain_joinRight]
    rfl

/-- The positions of the places of a chain near two integers. -/
theorem position_comp_chainHom {a m : ℕ} {l : ℤ} {κ : (nerve Level.{w}) _⦋a⦌}
    {h : Fin (a + 1) →o Fin (1 + 1)} (hh : (nerve Level.{w}).map (X := op ⦋1⦌) (Y := op ⦋a⦌)
      (SimplexCategory.mkHom h).op (levelEdge.{w} l).1 = κ) (θ : Fin (m + 1) →o Fin (r + 1)) :
    (position r l).comp (chainHom (joinChain κ θ)) = joinHom h θ := by
  subst hh
  have e := map_joinChain (levelEdge.{w} l).1 (OrderHom.id (α := Fin (r + 1))) h θ
  refine (congrArg (fun x => (position r l).comp (chainHom x)) e).symm.trans ?_
  exact congrArg (OrderHom.comp · (joinHom h θ)) (position_comp_joinChain l)

/-- Chains of integers are determined by their places. -/
theorem lows_injective {a : ℕ} : Function.Injective ((lows.{w} r).app (op ⦋a⦌)) := fun _ _ h =>
  nerve.ext_of_isThin (funext fun i => ULift.ext _ _ (low_injective (r := r)
    (congrArg (fun x : ComposableArrows (Places.{w} r) a => x.obj i) h)))

/-- A chain that misses the only further place is a chain of integers. -/
theorem exists_lows_eq {d : ℕ} {x : (nerve (Places.{w} 0)) _⦋d⦌} (h : Misses (Set.range x.obj)) :
    ∃ κ, (lows 0).app (op ⦋d⦌) κ = x := by
  have hx : ∀ i, ∃ a, low a = chainHom x i := fun i => by
    obtain ⟨j, hj⟩ := h
    obtain ha | ⟨l, hl⟩ := cases (chainHom x i)
    · exact ha
    · exact absurd ⟨i, hl.symm.trans (congrArg high (Subsingleton.elim (α := Fin 1) l j))⟩ hj
  choose a ha using hx
  refine ⟨(show Monotone fun i => (⟨a i⟩ : Level.{w}) from fun i j hij => ULift.up_le.2
    (low_le_low.1 (((ha i).trans_le ((chainHom x).monotone hij)).trans_eq (ha j).symm))).functor,
    nerve.ext_of_isThin (funext ha)⟩

end FurtherNotions.StableExample.Places
