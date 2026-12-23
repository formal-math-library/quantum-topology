import Canon.Bridge.Proofs.LinkHomology.CubeFunctor
import Canon.Khovanov.BurnsideFunctor
import Canon.Khovanov.LadybugLeft
import Canon.Lemmas.Links2.Proofs.LinkHomology.Ladybug
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.VertexState

/-!
# The Khovanov functor to the Burnside category

The proofs about the Khovanov homotopy type describe the Khovanov functor of an oriented diagram,
`Canon.LinkHomology.IsKhovanovFunctor`, for either pair of arcs of a ladybug configuration.
Officially the functors made with the right pair are those of `KhovanovB.IsBurnsideFunctor` and the
functors made with the left pair those of `KhovanovB.IsBurnsideFunctorLeft`.  For planar diagrams
these are the same functors.

## Main results

* `Published2.Links.KhovanovFunctor.isKhovanovFunctor_iff`: the functors made with the right pair.
* `Published2.Links.KhovanovFunctor.isKhovanovFunctor_left_iff`: the functors made with the left
  pair.
-/

namespace Published2.Links.KhovanovFunctor

open CategoryTheory
open _root_.Diagram PD Burnside KhovanovB
open Canon (LinkDiagram UnorientedDiagram)
open Canon.LinkHomology

section Matching

variable {E : UnorientedDiagram} (hE : E.IsPlanar)

/-- At a crossing with the `0`-smoothing the slots `0` and `1` are joined, and so are `2` and
`3`. -/
theorem smooth_of_eq_false {s : Fin E.numCrossings → Bool} {a : Fin E.numCrossings}
    (ha : s a = false) (i : Fin 4) :
    (ofUnoriented E hE).smooth s (a, i) = (a, (![1, 0, 3, 2] : Fin 4 → Fin 4) i) :=
  (smooth_ofUnoriented E hE s (a, i)).trans
    (Prod.ext rfl (if_neg (show a ∉ trueSet s by simp [trueSet, ha])))

/-- At a crossing with the `0`-smoothing, the darts that are joined to their counterclockwise
neighbours are the slots of the right pair. -/
theorem smooth_eq_add_one_iff {s : Fin E.numCrossings → Bool} {a : Fin E.numCrossings}
    (ha : s a = false) (i : Fin 4) :
    (ofUnoriented E hE).smooth s (a, i) = (a, i + 1) ↔ (a, i) ∈ ladybugSlots false a := by
  refine (Eq.congr (smooth_of_eq_false hE ha i) rfl).trans
    ((Prod.mk_right_injective a).eq_iff.trans ?_)
  fin_cases i <;> simp [ladybugSlots]

/-- At a crossing with the `0`-smoothing, the darts that are joined to their clockwise neighbours
are the slots of the left pair. -/
theorem smooth_eq_sub_one_iff {s : Fin E.numCrossings → Bool} {a : Fin E.numCrossings}
    (ha : s a = false) (i : Fin 4) :
    (ofUnoriented E hE).smooth s (a, i) = (a, i - 1) ↔ (a, i) ∈ ladybugSlots true a := by
  refine (Eq.congr (smooth_of_eq_false hE ha i) rfl).trans
    ((Prod.mk_right_injective a).eq_iff.trans ?_)
  fin_cases i <;> simp [ladybugSlots]
  all_goals decide

/-- The slots of a pair of arcs are slots at the given crossing. -/
theorem exists_of_mem_ladybugSlots {n : ℕ} {left : Bool} {a : Fin n} {x : Fin n × Fin 4}
    (hx : x ∈ ladybugSlots left a) : ∃ i, x = (a, i) := by
  unfold ladybugSlots at hx
  split_ifs at hx <;> rcases Finset.mem_insert.1 hx with rfl | hx
  exacts [⟨1, rfl⟩, ⟨3, Finset.mem_singleton.1 hx⟩, ⟨0, rfl⟩, ⟨2, Finset.mem_singleton.1 hx⟩]

end Matching

variable {D : LinkDiagram} (hD : D.IsPlanar)

/-- The official quantum grading of a Khovanov generator. -/
abbrev grading (x : EnhancedState (ofUnoriented _ hD)) : ℤ :=
  x.qDegree +
      (Finset.univ.filter fun c => (ofUnoriented _ hD).sign (ofLinkOrientation D hD) c = 1).card -
    2 * (Finset.univ.filter fun c =>
      (ofUnoriented _ hD).sign (ofLinkOrientation D hD) c = -1).card

/-- The quantum gradings agree. -/
theorem quantumDegree_generatorEquiv (x : EnhancedState (ofUnoriented _ hD)) :
    (generatorEquiv _ hD x).quantumDegree = grading hD x := by
  rw [KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv, grading,
    card_sign_eq_one_ofLinkOrientation, card_sign_eq_neg_one_ofLinkOrientation]

variable (J : Set ℤ)

/-- The official Khovanov generators over a vertex are the generators of the proofs. -/
noncomputable def overEquiv (v : CubeVertex D.numCrossings) :
    {l : (ofUnoriented _ hD).Circle v → Bool // grading hD ⟨v, l⟩ ∈ J} ≃
      {g : KhovanovGenerator D.toUnorientedDiagram //
        g.state = vertexState v ∧ g.quantumDegree ∈ J} :=
  Equiv.ofBijective
    (fun l => ⟨generatorEquiv _ hD ⟨v, l.1⟩, rfl,
      (quantumDegree_generatorEquiv hD _).symm ▸ l.2⟩) <| by
    constructor
    · intro l l' h
      exact Subtype.ext (eq_of_heq (EnhancedState.mk.inj
        ((generatorEquiv _ hD).injective (congrArg Subtype.val h))).2)
    · rintro ⟨g, hv, hJ⟩
      obtain ⟨⟨s, l⟩, rfl⟩ := (generatorEquiv _ hD).surjective g
      obtain rfl : s = v := trueSet_injective hv
      exact ⟨⟨l, quantumDegree_generatorEquiv hD _ ▸ hJ⟩, rfl⟩

/-- Along an edge of the cube the two differentials join the same generators. -/
theorem khovanovDifferential_overEquiv_ne_zero_iff {v : CubeVertex D.numCrossings}
    {c : Fin D.numCrossings} (hc : v c = false)
    (x : {l : (ofUnoriented _ hD).Circle (Function.update v c true) → Bool //
      grading hD ⟨Function.update v c true, l⟩ ∈ J})
    (y : {l : (ofUnoriented _ hD).Circle v → Bool // grading hD ⟨v, l⟩ ∈ J}) :
    khovanovDifferential ℤ D (Pi.single (overEquiv hD J v y).1 1) (overEquiv hD J _ x).1 ≠ 0 ↔
      differentialCoeff (ofUnoriented _ hD)
        ⟨Function.update v c true, x.1⟩ ⟨v, y.1⟩ ≠ 0 :=
  bracketDifferential_generatorEquiv_ne_zero_iff D.toUnorientedDiagram hD (c := c)
    (x := ⟨v, y.1⟩) (y := ⟨Function.update v c true, x.1⟩) hc rfl

/-- A vertex lies under the one with another coordinate `1`. -/
theorem lt_update {n : ℕ} {v : CubeVertex n} {c : Fin n} (hc : v c = false) :
    v < Function.update v c true :=
  lt_update_self_iff.2 (by rw [hc]; exact Bool.false_lt_true)

/-- A vertex over another one with one coordinate `1` more is obtained by changing this
coordinate. -/
theorem exists_eq_update {n : ℕ} {u v : CubeVertex n} (h : v < u)
    (hcard : (vertexState u).card = (vertexState v).card + 1) :
    ∃ c, v c = false ∧ u = Function.update v c true := by
  obtain ⟨hle, c, hc⟩ := Pi.lt_def.1 h
  obtain ⟨hv, hu⟩ := Bool.lt_iff.1 hc
  refine ⟨c, hv, vertexState_injective (Eq.trans ?_ (trueSet_update v c).symm)⟩
  refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset (mem_vertexState.2 hu)
    fun i hi => mem_vertexState.2 (le_antisymm le_top
      ((mem_vertexState.1 hi).symm.le.trans (hle i)))) ?_).symm
  exact hcard.le.trans (Finset.card_insert_of_notMem fun h => by
    simpa [hv] using mem_vertexState.1 h).ge

/-- The Khovanov functors of the proofs are the official ones, for a matching of the circles at
ladybug configurations that is read at the slots of the first crossing. -/
theorem isKhovanovFunctor_iff_exists
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0})
    (left : Bool)
    (M : ∀ (s : (ofUnoriented _ hD).State) (a b : (ofUnoriented _ hD).Crossing),
      (ofUnoriented _ hD).Circle (Function.update s a true) →
      (ofUnoriented _ hD).Circle (Function.update s b true) → Prop)
    (hM : ∀ s a b, s a = false → ∀ Z₁ Z₂, M s a b Z₁ Z₂ ↔
      ∃ i : Fin 4, (a, i) ∈ ladybugSlots left a ∧
        Z₁ = (ofUnoriented _ hD).dartCircle _ (a, i) ∧
        Z₂ = (ofUnoriented _ hD).dartCircle _ (a, i)) :
    IsKhovanovFunctor D J (toCubeFunctor F) left ↔
      ∃ e : ∀ s : (ofUnoriented _ hD).State, (F.obj ⟨⟨s⟩⟩).carrier ≃
        {l : (ofUnoriented _ hD).Circle s → Bool // grading hD ⟨s, l⟩ ∈ J},
      (∀ (s : (ofUnoriented _ hD).State) (c : (ofUnoriented _ hD).Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
          Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
            if differentialCoeff (ofUnoriented _ hD)
              ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0 else 1) ∧
      ∀ (s : (ofUnoriented _ hD).State) (a b : (ofUnoriented _ hD).Crossing),
        KhovanovB.IsLadybug (ofUnoriented _ hD) s a b →
        ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
          (f₂ : (⟨⟨Function.update s a true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
          (g₂ : (⟨⟨Function.update s b true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
          (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
          ∀ Z₁ Z₂, M s a b Z₁ Z₂ →
            (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂ := by
  have key : ∀ (s : CubeVertex D.numCrossings) (c : Fin D.numCrossings), s c = false → ∀ x y,
      (if khovanovDifferential ℤ D (Pi.single (overEquiv hD J s y).1 1)
        (overEquiv hD J (Function.update s c true) x).1 ≠ 0 then 1 else 0) =
        if differentialCoeff (ofUnoriented _ hD)
          ⟨Function.update s c true, x.1⟩ ⟨s, y.1⟩ = 0 then 0 else 1 := by
    intro s c hc x y
    rw [← ite_not (differentialCoeff _ _ _ = 0)]
    exact if_congr (khovanovDifferential_overEquiv_ne_zero_iff hD J hc _ _) rfl rfl
  constructor
  · rintro ⟨gen, h₁, h₂⟩
    obtain ⟨e, rfl⟩ : ∃ e : ∀ s : CubeVertex D.numCrossings, (F.obj ⟨⟨s⟩⟩).carrier ≃
        {l : (ofUnoriented _ hD).Circle s → Bool // grading hD ⟨s, l⟩ ∈ J},
        gen = fun v => (e v).trans (overEquiv hD J v) :=
      ⟨fun v => (gen v).trans (overEquiv hD J v).symm, funext fun v =>
        Equiv.ext fun _ => ((overEquiv hD J v).apply_symm_apply _).symm⟩
    refine ⟨e, fun s c hc f x y => ?_, fun s a b hab f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ => ?_⟩
    · exact (h₁ _ s (lt_update hc) ((congrArg Finset.card (trueSet_update s c)).trans
        (Finset.card_insert_of_notMem fun h => by simpa [hc] using mem_vertexState.1 h)) x y).trans
          (key s c hc _ _)
    · obtain ⟨i, hi, rfl, rfl⟩ := (hM s a b hab.2.1 Z₁ Z₂).1 hZ
      have hb : Function.update s a true b = false :=
        (Function.update_of_ne hab.1.symm _ _).trans hab.2.2.1
      have ha : Function.update s b true a = false :=
        (Function.update_of_ne hab.1 _ _).trans hab.2.1
      have := h₂ _ _ _ s (lt_update hb) (lt_update hab.2.1)
        ((lt_update ha).trans_eq (Function.update_comm hab.1.symm _ _ _)) (lt_update hab.2.2.1) a b
        (trueSet_update s a) (trueSet_update s b)
        ((trueSet_update _ _).trans ((congrArg (insert b) (trueSet_update s a)).trans
          (Finset.insert_comm b a _)))
        ((Ladybug.isLadybug_iff hD s a b).2 hab) ⟨p.1, p.2.symm⟩ ⟨q.1, q.2.symm⟩ hpq (a, i) hi
      exact labelEquiv.injective (((label_generatorEquiv _ hD _ (a, i)).symm.trans this).trans
        (label_generatorEquiv _ hD _ (a, i)))
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨fun v => (e v).trans (overEquiv hD J v), fun u v huv hcard x y => ?_,
      fun u v v' w huv hvw huv' hv'w i i' hv hv' hu hlb p q hpq x hx => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := exists_eq_update huv hcard
      exact (h₁ v c hc (cubeArrow huv.le).toLoc x y).trans (key v c hc _ _).symm
    · obtain rfl : v = Function.update w i true :=
        vertexState_injective (hv.trans (trueSet_update w i).symm)
      obtain rfl : v' = Function.update w i' true :=
        vertexState_injective (hv'.trans (trueSet_update w i').symm)
      obtain rfl : u = Function.update (Function.update w i true) i' true :=
        vertexState_injective (hu.trans ((Finset.insert_comm i i' _).trans
          ((congrArg (insert i') hv.symm).trans (trueSet_update _ i').symm)))
      obtain ⟨j, rfl⟩ := exists_of_mem_ladybugSlots hx
      have hab := (Ladybug.isLadybug_iff hD w i i').1 hlb
      have := h₂ w i i' hab (cubeArrow huv.le).toLoc (cubeArrow hvw.le).toLoc
        (cubeArrow huv'.le).toLoc (cubeArrow hv'w.le).toLoc ⟨p.1, p.2.symm⟩ ⟨q.1, q.2.symm⟩ hpq
        _ _ ((hM w i i' hab.2.1 _ _).2 ⟨j, hx, rfl, rfl⟩)
      exact ((label_generatorEquiv _ hD _ (i, j)).trans (congrArg labelEquiv this)).trans
        (label_generatorEquiv _ hD _ (i, j)).symm

/-- **The Khovanov functors made with the right pair** are the official Khovanov functors. -/
theorem isKhovanovFunctor_iff
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}) :
    IsKhovanovFunctor D J (toCubeFunctor F) ↔
      IsBurnsideFunctor (ofUnoriented D.toUnorientedDiagram hD) (ofLinkOrientation D hD) J F :=
  isKhovanovFunctor_iff_exists hD J F false (LadybugMatched (ofUnoriented D.toUnorientedDiagram hD))
    fun _ _ _ ha _ _ => exists_congr fun i => and_congr (smooth_eq_add_one_iff hD ha i) Iff.rfl

/-- **The Khovanov functors made with the left pair** are the official ones. -/
theorem isKhovanovFunctor_left_iff
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}) :
    IsKhovanovFunctor D J (toCubeFunctor F) true ↔ IsBurnsideFunctorLeft
      (ofUnoriented D.toUnorientedDiagram hD) (ofLinkOrientation D hD) J F :=
  isKhovanovFunctor_iff_exists hD J F true
    (LadybugMatchedLeft (ofUnoriented D.toUnorientedDiagram hD))
    fun _ _ _ ha _ _ => exists_congr fun i => and_congr (smooth_eq_sub_one_iff hD ha i) Iff.rfl

end Published2.Links.KhovanovFunctor
