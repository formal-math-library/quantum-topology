import Canon.FurtherTheory.IntervalModules
import Canon.Lemmas.ChainFactorization.CubeProduct
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleIntervals

/-!
# Intervals placed in a given order

An operation of associative algebras and, for every interval of the source, a rectilinear map of
the interval, such that the images follow each other in the order of the operation, give a
morphism of families of unions of intervals.  Every morphism arises in this way from its operation
and its coefficients, so the morphisms with a given operation form a convex set in the
coefficients.  Hence the space of these morphisms is contractible
(Lurie, *Higher algebra*, Example 5.1.0.7).

## Main definitions and results

* `FurtherTheory.LittleIntervals.place`: the morphism with given operation and coefficients.
* `FurtherTheory.LittleIntervals.operation_place`, `FurtherTheory.LittleIntervals.place_operation`.
* `FurtherTheory.LittleIntervals.contractibleSpace_operation`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology ChainFactorization Opposite
open FieldTheoryResults.DefectTriple.HalfIntervals (lo hi Apart lo_lt_hi disjoint_of_apart apart_of_disjoint
  continuous_mix hi_mix_le_lo_mix slot hi_slot_le_lo_slot)
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace LittleIntervals

variable {m l : ℕ} {c : Fin m → ℕ} {r : Fin l → ℕ}

/-! ### Operations on numbered intervals -/

section Operations

variable (φ : modulesOf (RectFam.cubes.{w} (n := 1) c) ⟶ modulesOf (RectFam.cubes.{w} r))

/-- The map of the members under an operation. -/
def memberGoal : Fin m → Option (Fin l) :=
  φ.1.2

/-- The interval into which an interval goes under an operation. -/
def goal (p : Σ i, Fin (c i)) : Option (Σ j, Fin (r j)) :=
  (φ.1.1.map (finSigmaFinEquiv p)).map (finSigmaFinEquiv (n := r)).symm

/-- The intervals that go into a given one under an operation, in their order. -/
def goalFibre (q : Σ j, Fin (r j)) : List (Σ i, Fin (c i)) :=
  (φ.1.1.fibre (finSigmaFinEquiv q)).map (finSigmaFinEquiv (n := c)).symm

/-- The member into which an interval goes. -/
theorem memberGoal_eq (p : Σ i, Fin (c i)) : memberGoal φ p.1 = (goal φ p).map Sigma.fst := by
  have h := φ.2 (finSigmaFinEquiv p)
  refine Eq.trans (congrArg φ.1.2 (congrArg Sigma.fst
    (Equiv.symm_apply_apply (finSigmaFinEquiv (n := c)) p)).symm) (h.trans ?_)
  exact (Option.map_map Sigma.fst (finSigmaFinEquiv (n := r)).symm
    (φ.1.1.map (finSigmaFinEquiv p))).symm

/-- The intervals of a fibre are those that go into the given one. -/
theorem mem_goalFibre (p : Σ i, Fin (c i)) (q : Σ j, Fin (r j)) :
    p ∈ goalFibre φ q ↔ goal φ p = some q := by
  have h₁ : p ∈ goalFibre φ q ↔ finSigmaFinEquiv p ∈ φ.1.1.fibre (finSigmaFinEquiv q) :=
    List.mem_map.trans ⟨fun ⟨a, ha, hp⟩ => hp ▸ (finSigmaFinEquiv.apply_symm_apply a).symm ▸ ha,
      fun h => ⟨_, h, Equiv.symm_apply_apply (finSigmaFinEquiv (n := c)) p⟩⟩
  refine h₁.trans ((φ.1.1.mem_fibre _ _).trans ⟨fun h => ?_, fun h => ?_⟩)
  · exact (congrArg (Option.map (finSigmaFinEquiv (n := r)).symm) h).trans
      (congrArg some (Equiv.symm_apply_apply (finSigmaFinEquiv (n := r)) q))
  · obtain ⟨b, hb, hq⟩ := Option.map_eq_some_iff.1 h
    exact hb.trans (congrArg some ((Equiv.symm_apply_eq _).1 hq))

/-- No interval occurs twice in a fibre. -/
theorem nodup_goalFibre (q : Σ j, Fin (r j)) : (goalFibre φ q).Nodup :=
  (φ.1.1.nodup_fibre _).map (finSigmaFinEquiv (n := c)).symm.injective

end Operations

section Images

variable (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r)

/-- What a morphism does to a member. -/
def memberSlot (i : Fin m) : FrFam.Slot (Sum.inl (c i) : Piece 1) (RectFam.cubesFam.{w} r) :=
  F.1.1 i

/-- The image of a point of an interval under a morphism. -/
def imageOf (p : Σ i, Fin (c i)) (y : Cube 1) : Option ((Σ j, Fin (r j)) × Cube 1) :=
  pointImage F.1 (p, y)

/-- The position of an interval is that of the image of its middle. -/
def positionOf (p : Σ i, Fin (c i)) : ℝ :=
  (imageOf F p middle).elim 0 fun u => u.2.1 0

end Images

/-! ### The morphism with given operation and coefficients -/

variable {φ : modulesOf (RectFam.cubes.{w} (n := 1) c) ⟶ modulesOf (RectFam.cubes.{w} r)}
  {ρ : (Σ i, Fin (c i)) → RectMap 1}

variable (φ ρ) in
/-- The rectilinear maps `ρ` put the intervals of every fibre of `φ` one after the other. -/
def Follows : Prop :=
  ∀ q, (goalFibre φ q).Pairwise fun p p' => hi (ρ p) ≤ lo (ρ p')

/-- An interval of a member that is kept goes into an interval of the target of the member. -/
theorem exists_goal {i : Fin m} {j : Fin l} (h : memberGoal φ i = some j) (d : Fin (c i)) :
    ∃ d' : Fin (r j), goal φ ⟨i, d⟩ = some ⟨j, d'⟩ := by
  obtain ⟨⟨j', d'⟩, hb, hj⟩ := Option.map_eq_some_iff.1 ((memberGoal_eq φ ⟨i, d⟩).symm.trans h)
  obtain rfl : j' = j := hj
  exact ⟨d', hb⟩

/-- The number of the interval into which an interval of a kept member goes. -/
def inner {i : Fin m} {j : Fin l} (h : memberGoal φ i = some j) (d : Fin (c i)) : Fin (r j) :=
  (exists_goal h d).choose

/-- The goal of an interval of a kept member. -/
theorem goal_eq {i : Fin m} {j : Fin l} (h : memberGoal φ i = some j) (d : Fin (c i)) :
    goal φ ⟨i, d⟩ = some ⟨j, inner h d⟩ :=
  (exists_goal h d).choose_spec

/-- Different intervals with one goal lie one after the other. -/
theorem Follows.apart (hρ : Follows φ ρ) {p p' : Σ i, Fin (c i)} (hne : p ≠ p')
    {q : Σ j, Fin (r j)} (h : goal φ p = some q) (h' : goal φ p' = some q) :
    Apart (ρ p) (ρ p') :=
  @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩
    ((hρ q).imp fun {p p'} h => (Or.inl h : Apart (ρ p) (ρ p'))) _ ((mem_goalFibre φ p q).2 h) _
      ((mem_goalFibre φ p' q).2 h') hne

/-- The images of two different intervals with one goal are disjoint. -/
theorem Follows.ne (hρ : Follows φ ρ) {i i' : Fin m} {j : Fin l} (h : memberGoal φ i = some j)
    (h' : memberGoal φ i' = some j) {d : Fin (c i)} {d' : Fin (c i')}
    (hne : (⟨i, d⟩ : Σ i, Fin (c i)) ≠ ⟨i', d'⟩) (hg : inner h d = inner h' d') (y y' : Cube 1) :
    (ρ ⟨i, d⟩).apply y ≠ (ρ ⟨i', d'⟩).apply y' := fun he =>
  Set.disjoint_left.1 (disjoint_of_apart (hρ.apart hne (goal_eq h d)
    (hg ▸ goal_eq h' d'))) ⟨y, rfl⟩ ⟨y', he.symm⟩

/-- The intervals of a kept member are embedded disjointly. -/
theorem Follows.injective (hρ : Follows φ ρ) {i : Fin m} {j : Fin l}
    (h : memberGoal φ i = some j) :
    Function.Injective (rectMap (inner h) fun d => ρ ⟨i, d⟩) := fun ⟨d, y⟩ ⟨d', y'⟩ he => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  by_cases hd : d = d'
  · subst hd
    exact Prod.ext rfl (RectMap.apply_injective _ h₂)
  · exact absurd h₂ (hρ.ne h h (fun e => hd (eq_of_heq (Sigma.mk.inj e).2)) h₁ y y')

/-- The embedding of a member that is kept. -/
def memberEmb (hρ : Follows φ ρ) {i : Fin m} {j : Fin l} (h : memberGoal φ i = some j) :
    Emb1 (Sum.inl (c i) : Piece 1) (Sum.inl (r j)) :=
  ofRectData (inner h) (fun d => ρ ⟨i, d⟩) (hρ.injective h)

/-- What the morphism does to a member. -/
def placeSlot (hρ : Follows φ ρ) (i : Fin m) :
    FrFam.Slot (Sum.inl (c i) : Piece 1) (RectFam.cubesFam.{w} r) :=
  FrFam.Slot.ofOption (memberGoal φ i) fun j =>
    if h : memberGoal φ i = some j then some (memberEmb hρ h) else none

/-- A kept member is embedded in its target. -/
theorem placeSlot_of_some (hρ : Follows φ ρ) {i : Fin m} {j : Fin l}
    (h : memberGoal φ i = some j) : placeSlot hρ i = Sum.inr ⟨j, memberEmb hρ h⟩ := by
  unfold placeSlot
  conv_lhs => arg 1; rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (dif_pos h)

/-- The target of a member is the one given by the operation. -/
theorem index_placeSlot (hρ : Follows φ ρ) (i : Fin m) :
    (placeSlot hρ i).index = memberGoal φ i :=
  FrFam.Slot.index_ofOption _ _ fun j h => by rw [dif_pos h]; exact Option.some_ne_none _

/-- An embedded member is kept. -/
theorem placeSlot_eq_inr {hρ : Follows φ ρ} {i : Fin m} {j : Fin l}
    {e : Emb1 (Sum.inl (c i) : Piece 1) (Sum.inl (r j))} (h : placeSlot hρ i = Sum.inr ⟨j, e⟩) :
    ∃ hj : memberGoal φ i = some j, e = memberEmb hρ hj := by
  obtain ⟨hj, he⟩ := FrFam.Slot.ofOption_eq_inr h
  exact ⟨hj, Option.some_injective _ (he.symm.trans (dif_pos hj))⟩

/-- The morphism in which the intervals are multiplied as in the operation `φ` and are embedded
by the rectilinear maps `ρ`. -/
def place (hρ : Follows φ ρ) : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r :=
  ⟨⟨placeSlot hρ, fun i i' j e e' hne he he' => by
    obtain ⟨h, rfl⟩ := placeSlot_eq_inr he
    obtain ⟨h', rfl⟩ := placeSlot_eq_inr he'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨d, y⟩, rfl⟩ ⟨⟨d', y'⟩, hy⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hy
    exact hρ.ne h' h (fun e => hne (congrArg Sigma.fst e).symm) h₁ y' y h₂⟩, fun i => by
    change (placeSlot hρ i).IsRect
    rcases hs : placeSlot hρ i with u | ⟨j, e⟩
    · exact trivial
    · obtain ⟨h, rfl⟩ := placeSlot_eq_inr hs
      exact isRect_ofRectData _ _ (hρ.injective h)⟩

/-- The image of a point: the operation says into which interval it goes and the coefficients
where. -/
theorem imageOf_place (hρ : Follows φ ρ) (p : Σ i, Fin (c i)) (y : Cube 1) :
    imageOf (place hρ) p y = (goal φ p).map fun q => (q, (ρ p).apply y) := by
  obtain ⟨i, d⟩ := p
  change slotImage (placeSlot hρ i) ((d : Fin (cubeCount (Sum.inl (c i) : Piece 1))), y) = _
  rcases h : memberGoal φ i with _ | j
  · rw [Option.map_eq_none_iff.1 ((memberGoal_eq φ ⟨i, d⟩).symm.trans h)]
    have hs := index_placeSlot hρ i
    rw [h] at hs
    rcases he : placeSlot hρ i with u | s
    · rfl
    · rw [he] at hs
      exact (Option.some_ne_none _ hs).elim
  · rw [placeSlot_of_some hρ h, goal_eq h d]
    rfl

/-! ### Recognising the operation of a morphism -/

/-- The position of the interval with a number. -/
theorem position_eq (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) (p : Σ i, Fin (c i)) :
    position F (finSigmaFinEquiv p) = positionOf F p :=
  congrArg (positionOf F) (Equiv.symm_apply_apply (finSigmaFinEquiv (n := c)) p)

/-- The goal of an interval under the operation of a morphism is where its middle goes. -/
theorem goal_operation (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) (p : Σ i, Fin (c i)) :
    goal (operation F) p = (imageOf F p middle).map Prod.fst := by
  have h : target F (finSigmaFinEquiv p) =
      (imageOf F p middle).map fun u => finSigmaFinEquiv u.1 :=
    congrArg (fun q => (imageOf F q middle).map
      fun u : (Σ j, Fin (r j)) × Cube 1 => finSigmaFinEquiv u.1)
        (Equiv.symm_apply_apply (finSigmaFinEquiv (n := c)) p)
  refine (congrArg (Option.map (finSigmaFinEquiv (n := r)).symm) h).trans ?_
  rw [Option.map_map]
  exact congrArg (fun f => Option.map f (imageOf F p middle))
    (funext fun u => Equiv.symm_apply_apply (finSigmaFinEquiv (n := r)) u.1)

/-- The operation of a morphism is the one with its maps of members and of intervals in which the
intervals with one goal are ordered by their positions. -/
theorem operation_eq_of (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r)
    (h₁ : ∀ i, (memberSlot F i).index = memberGoal φ i)
    (h₂ : ∀ p, (imageOf F p middle).map Prod.fst = goal φ p)
    (h₃ : ∀ q, (goalFibre φ q).Pairwise fun p p' => positionOf F p < positionOf F p') :
    operation F = φ := by
  have ht : ∀ a, target F a = φ.1.1.map a := fun a => by
    obtain ⟨p, rfl⟩ := (finSigmaFinEquiv (n := c)).surjective a
    exact Option.map_injective (finSigmaFinEquiv (n := r)).symm.injective
      ((goal_operation F p).trans (h₂ p))
  refine ModuleFamily.hom_ext (funext ht) (funext fun b => fibre_eq F b ?_ fun a =>
    (φ.1.1.mem_fibre a b).trans (Iff.of_eq (congrArg (· = some b) (ht a).symm))) (funext h₁)
  obtain ⟨q, rfl⟩ := (finSigmaFinEquiv (n := r)).surjective b
  exact (List.pairwise_map (R := fun p p' => positionOf F p < positionOf F p')).1 (h₃ q)

/-- The intervals with one goal are ordered by their positions. -/
theorem pairwise_goalFibre (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r)
    (q : Σ j, Fin (r j)) :
    (goalFibre (operation F) q).Pairwise fun p p' => positionOf F p < positionOf F p' :=
  List.pairwise_map.2 (pairwise_fibre F (finSigmaFinEquiv q))

/-- **The operation of the placed morphism is the given one.** -/
theorem operation_place (hρ : Follows φ ρ) : operation (place hρ) = φ := by
  refine operation_eq_of _ (index_placeSlot hρ) (fun p => ?_) fun q => ?_
  · rw [imageOf_place, Option.map_map]
    exact Option.map_id'
  · have hp : ∀ {p}, goal φ p = some q → positionOf (place hρ) p = (ρ p).shift 0 := fun {p} h => by
      rw [positionOf, imageOf_place, h]
      exact apply_middle _
    refine (hρ q).imp_of_mem fun {p p'} h h' hlt => ?_
    rw [hp ((mem_goalFibre φ _ q).1 h), hp ((mem_goalFibre φ _ q).1 h')]
    have h₁ := (ρ p).scale_pos 0
    have h₂ := (ρ p').scale_pos 0
    unfold lo hi at hlt
    linarith

/-! ### The coefficients of a morphism -/

/-- The rectilinear map that a morphism is on an interval; the identity where the member is sent
to the base point. -/
def coefficients (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) (p : Σ i, Fin (c i)) :
    RectMap 1 :=
  ⟨Sum.elim (fun _ => RectMap.one.1) (fun q => rectCoeffs q.2 p.2) (memberSlot F p.1), by
    have h : (memberSlot F p.1).IsRect := F.2 p.1
    rcases hs : memberSlot F p.1 with u | ⟨j, e⟩
    · exact RectMap.one.2
    · rw [hs] at h
      exact (rectPart e h p.2).2⟩

/-- On a kept member the coefficients are those of its embedding. -/
theorem coefficients_of_eq {F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r} {i : Fin m}
    {j : Fin l} {e : Emb1 (Sum.inl (c i) : Piece 1) (Sum.inl (r j))}
    (h : memberSlot F i = Sum.inr ⟨j, e⟩) (he : e.IsRect) (d : Fin (c i)) :
    coefficients F ⟨i, d⟩ = rectPart e he d :=
  Subtype.ext (by
    change Sum.elim _ _ (memberSlot F i) = _
    rw [h]
    rfl)

/-- The image of a point in terms of the operation and the coefficients. -/
theorem imageOf_eq (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) (p : Σ i, Fin (c i))
    (y : Cube 1) :
    imageOf F p y = (goal (operation F) p).map fun q => (q, (coefficients F p).apply y) := by
  rw [goal_operation, Option.map_map]
  obtain ⟨i, d⟩ := p
  have he : (memberSlot F i).IsRect := F.2 i
  have hn : ∀ z, imageOf F ⟨i, d⟩ z = slotImage (memberSlot F i) (d, z) := fun _ => rfl
  rw [hn, hn]
  rcases hi : memberSlot F i with u | ⟨j, e⟩
  · rfl
  · rw [hi] at he
    rw [coefficients_of_eq hi he]
    change some ((⟨j, (e.map (d, y)).1⟩ : Σ j, Fin (r j)), (e.map (d, y)).2) = some _
    rw [map_eq_rectPart e he d y]
    rfl

/-- The coefficients depend continuously on the morphism. -/
theorem continuous_coefficients (p : Σ i, Fin (c i)) :
    Continuous fun F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r => coefficients F p := by
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.sumElim continuous_const (continuous_sigma fun j => ?_)).comp
    (RectFam.continuous_slot (a := RectFam.cubes.{w} (n := 1) c) (b := RectFam.cubes r) p.1)
  exact ((continuous_eval_const (fun _ : Fin 1 => (1 : ℝ))).comp (Units.continuous_val.comp
    ((continuous_eval_const _).comp (Emb1.continuous_path _ _)))).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp
        ((continuous_eval_const _).comp (Emb1.continuous_map _ _))))

/-- The images of the intervals with one goal follow each other. -/
theorem follows_coefficients (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) :
    Follows (operation F) (coefficients F) := fun q => by
  refine ((pairwise_goalFibre F q).and (nodup_goalFibre (operation F) q)).imp_of_mem
    fun {p p'} h h' hlt => ?_
  replace h := (mem_goalFibre _ p q).1 h
  replace h' := (mem_goalFibre _ p' q).1 h'
  have hp : ∀ {p}, goal (operation F) p = some q → positionOf F p = (coefficients F p).shift 0 :=
    fun {p} h => by
      rw [positionOf, imageOf_eq, h]
      exact apply_middle _
  have hd : Disjoint (Set.range (coefficients F p).apply) (Set.range (coefficients F p').apply) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', hy⟩
    have e : imageOf F p y = some (q, (coefficients F p).apply y) := by rw [imageOf_eq, h]; rfl
    have e' : imageOf F p' y' = some (q, (coefficients F p).apply y) := by
      rw [imageOf_eq, h', ← hy]
      rfl
    exact hlt.2 (congrArg Prod.fst (pointImage_injective e e'))
  rcases apart_of_disjoint hd with hle | hle
  · exact hle
  · have h₁ := (coefficients F p).scale_pos 0
    have h₂ := (coefficients F p').scale_pos 0
    have h₃ := hlt.1
    rw [hp h, hp h'] at h₃
    unfold lo hi at hle
    linarith

/-- Morphisms with the same members and the same images of points are equal. -/
theorem hom_ext_imageOf {F G : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r}
    (h₁ : ∀ i, (memberSlot F i).index = (memberSlot G i).index)
    (h₂ : ∀ p y, imageOf F p y = imageOf G p y) : F = G := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  change memberSlot F i = memberSlot G i
  have hF : (memberSlot F i).IsRect := F.2 i
  have hG : (memberSlot G i).IsRect := G.2 i
  have hi := h₁ i
  have hy : ∀ d y, slotImage (memberSlot F i) (d, y) = slotImage (memberSlot G i) (d, y) :=
    fun d y => h₂ ⟨i, d⟩ y
  generalize memberSlot F i = s at *
  generalize memberSlot G i = t at *
  rcases s with u | ⟨j, e⟩ <;> rcases t with v | ⟨j', e'⟩
  · rfl
  · exact (Option.some_ne_none _ hi.symm).elim
  · exact (Option.some_ne_none _ hi).elim
  · obtain rfl : j = j' := Option.some_injective _ hi
    refine congrArg (fun e => (Sum.inr ⟨j, e⟩ : FrFam.Slot (Sum.inl (c i)) (RectFam.cubesFam r)))
      (Emb1.eq_of_isRect_of_map_eq hF hG (ContinuousMap.ext fun ⟨d, y⟩ => ?_))
    obtain ⟨h, h'⟩ := Prod.mk.inj (Option.some_injective _ (hy d y))
    exact Prod.ext (eq_of_heq (Sigma.mk.inj h).2) h'

/-- **A morphism is placed by its operation and its coefficients.** -/
theorem place_operation (F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r) :
    place (follows_coefficients F) = F :=
  hom_ext_imageOf (fun i => index_placeSlot (follows_coefficients F) i) fun p y => by
    rw [imageOf_place, imageOf_eq]

/-- The placed morphism depends continuously on the coefficients. -/
theorem continuous_place {T : Type*} [TopologicalSpace T]
    {ρ : T → (Σ i, Fin (c i)) → RectMap 1} (hc : ∀ p, Continuous fun t => ρ t p)
    (hρ : ∀ t, Follows φ (ρ t)) : Continuous fun t => place (hρ t) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
  change Continuous fun t => placeSlot (hρ t) i
  rcases h : memberGoal φ i with _ | j
  · refine continuous_const (y := Sum.inl PUnit.unit) |>.congr fun t => ?_
    unfold placeSlot
    conv_rhs => arg 1; rw [h]
    rfl
  · refine Continuous.congr ?_ fun t => (placeSlot_of_some (hρ t) h).symm
    exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_ofRectData (fun _ => inner h)
      (fun t d => ρ t ⟨i, d⟩) (fun _ => continuous_const) (fun d => hc ⟨i, d⟩)
        fun t => (hρ t).injective h))

/-! ### Contractibility -/

/-- Coefficients that follow an order mix to coefficients that follow it. -/
theorem Follows.lerp {ρ' : (Σ i, Fin (c i)) → RectMap 1} (hρ : Follows φ ρ) (hρ' : Follows φ ρ')
    (t : I) : Follows φ fun p => RectMap.lerp (ρ p) (ρ' p) t := fun q =>
  ((hρ q).and (hρ' q)).imp fun h => hi_mix_le_lo_mix h.1 h.2 t

/-- Intervals of equal length in the order of an operation. -/
theorem exists_follows
    (φ : modulesOf (RectFam.cubes.{w} (n := 1) c) ⟶ modulesOf (RectFam.cubes.{w} r)) :
    ∃ ρ, Follows φ ρ := by
  let ρ : (Σ i, Fin (c i)) → RectMap 1 := fun p => (goal φ p).elim RectMap.one fun q =>
    slot (goalFibre φ q).length ((goalFibre φ q).idxOf p)
  refine ⟨ρ, fun q => List.pairwise_iff_getElem.2 fun k k' hk hk' hlt => ?_⟩
  have h : ∀ (k : ℕ) (hk : k < (goalFibre φ q).length),
      ρ (goalFibre φ q)[k] = slot (goalFibre φ q).length k := fun k hk => by
    have hg := (mem_goalFibre φ _ q).1 (List.getElem_mem hk)
    change (goal φ _).elim _ _ = _
    rw [hg, Option.elim_some, (nodup_goalFibre φ q).idxOf_getElem k hk]
  rw [h k hk, h k' hk']
  exact hi_slot_le_lo_slot hlt hk'

/-- Equal coefficients place equal morphisms. -/
theorem place_congr {ρ' : (Σ i, Fin (c i)) → RectMap 1} (hρ : Follows φ ρ) (hρ' : Follows φ ρ')
    (h : ρ = ρ') : place hρ = place hρ' := by
  subst h
  rfl

/-- **The space of the rectilinear morphisms with a given operation is contractible.** -/
theorem contractibleSpace_operation {A B : RectFam.{w} 1} (φ : modulesOf A ⟶ modulesOf B) :
    ContractibleSpace {F : A ⟶ B // operation F = φ} := by
  obtain ⟨m, c, rfl⟩ := RectFam.exists_eq_cubes A
  obtain ⟨l, r, rfl⟩ := RectFam.exists_eq_cubes B
  obtain ⟨ρ, hρ⟩ := exists_follows φ
  have hF : ∀ F : {F : RectFam.cubes.{w} (n := 1) c ⟶ RectFam.cubes r // operation F = φ},
      Follows φ (coefficients F.1) := fun F => by
    have h := follows_coefficients F.1
    rwa [F.2] at h
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨place hρ, operation_place hρ⟩, ⟨?_⟩⟩
  refine
    { toFun := fun q => ⟨place ((hF q.2).lerp hρ q.1), operation_place _⟩
      continuous_toFun := (continuous_place (fun p => ?_) _).subtype_mk _
      map_zero_left := fun F => Subtype.ext ?_
      map_one_left := fun F => Subtype.ext ?_ }
  · exact continuous_mix.comp ((((continuous_coefficients p).comp (continuous_subtype_val.comp
      continuous_snd)).prodMk continuous_const).prodMk continuous_fst)
  · refine (place_congr _ (hF F) (funext fun p => RectMap.lerp_zero _ _)).trans ?_
    obtain ⟨F, rfl⟩ := F
    exact place_operation F
  · exact place_congr _ hρ (funext fun p => RectMap.lerp_one _ _)

end LittleIntervals

end FurtherTheory
