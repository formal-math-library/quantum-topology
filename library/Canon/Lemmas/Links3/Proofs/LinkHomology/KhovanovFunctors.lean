import Canon.Bridge.Proofs.LinkHomology.TorusKnotSquare
import Canon.Lemmas.Links3.Proofs.Khovanov.Ladybug
import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeFunctors
import Canon.Lemmas.Links3.Proofs.LinkHomology.LadybugMatching

/-!
# Khovanov functors to the Burnside category

Some proofs describe the Khovanov functor of a diagram `Canon.LinkDiagram` by span data on the cube
(`Canon.LinkHomology.IsKhovanovFunctor`); officially it is a lax functor of a code with an
orientation (`KhovanovB.IsBurnsideFunctor`). For a planar diagram and the matching of the right pair
a lax functor is a Khovanov functor of the code exactly when its span data are one of the diagram.

## Main results

* `Published3.Links.KhovanovFunctors.isKhovanovFunctor_toCubeFunctor_iff`: the equivalence.
-/

open CategoryTheory Burnside Diagram Diagram.PD Canon.LinkHomology
open Published3.Links.Ladybug Published3.Links.LadybugMatching

namespace Published3.Links.KhovanovFunctors

variable {D : Canon.LinkDiagram} (h : D.IsPlanar) (J : Set ℤ)

/-- Two more `1`-smoothings are two crossings more in the set of the state. -/
theorem vertexState_update_update {n : ℕ} (w : CubeVertex n) (a b : Fin n) :
    vertexState (Function.update (Function.update w a true) b true) =
      insert a (insert b (vertexState w)) := by
  refine (trueSet_update _ b).trans ?_
  rw [trueSet_update, Finset.insert_comm]
  rfl

/-- The quantum degree of an enhanced state of the code of the diagram lies in `J`. -/
def HasDegreeIn (x : KhovanovB.EnhancedState (ofUnoriented D.toUnorientedDiagram h)) : Prop :=
  x.qDegree + (Finset.univ.filter fun c => (ofUnoriented D.toUnorientedDiagram h).sign
        (ofLinkOrientation D h) c = 1).card -
      2 * (Finset.univ.filter fun c => (ofUnoriented D.toUnorientedDiagram h).sign
        (ofLinkOrientation D h) c = -1).card ∈ J

/-- The labellings of the circles of a state of the code with quantum degree in `J` are the
generators of the diagram over the vertex with quantum degree in `J`. -/
noncomputable def labellingEquiv (v : CubeVertex D.numCrossings) :
    {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h J ⟨v, l⟩} ≃
      {g : KhovanovGenerator D.toUnorientedDiagram // g.state = vertexState v ∧
        g.quantumDegree ∈ J} :=
  (KhovanovB.labellingsOverEquiv v (HasDegreeIn h J)).trans <|
    (KhovanovB.generatorEquiv D.toUnorientedDiagram h).subtypeEquiv fun x => by
      rw [KhovanovGenerator.quantumDegree, KhovanovB.bracketDegree_generatorEquiv,
        ← card_sign_eq_one_ofLinkOrientation D h, ← card_sign_eq_neg_one_ofLinkOrientation D h]
      exact and_congr_left' ⟨fun hx => congrArg trueSet hx, fun hx => trueSet_injective hx⟩

/-- The generator of a labelling is that of the enhanced state. -/
theorem labellingEquiv_apply (v : CubeVertex D.numCrossings)
    (l : {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h J ⟨v, l⟩}) :
    (labellingEquiv h J v l).1 = KhovanovB.generatorEquiv D.toUnorientedDiagram h ⟨v, l.1⟩ :=
  rfl

variable {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  (e : ∀ v : CubeVertex D.numCrossings, (L.obj ⟨⟨v⟩⟩).carrier ≃
    {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h J ⟨v, l⟩})

/-- **The edges of the cube.** For corresponding bijections at the vertices the condition on the
edges of the code is that on the edges of the diagram. -/
theorem edge_iff :
    (∀ (s : (ofUnoriented D.toUnorientedDiagram h).State) (c : Fin D.numCrossings), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (x : (L.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (L.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (L.map f).carrier // (L.map f).source t = x ∧ (L.map f).target t = y} =
          if KhovanovB.differentialCoeff (ofUnoriented D.toUnorientedDiagram h)
            ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0 else 1) ↔
    ∀ (u v : CubeVertex D.numCrossings) (huv : v < u),
      (vertexState u).card = (vertexState v).card + 1 →
        ∀ (x : (toCubeFunctor L).obj u) (y : (toCubeFunctor L).obj v),
        Nat.card {a : (toCubeFunctor L).hom _ _ huv //
            (toCubeFunctor L).src a = x ∧ (toCubeFunctor L).tgt a = y} =
          if khovanovDifferential ℤ D (Pi.single (labellingEquiv h J v (e v y)).1 1)
            (labellingEquiv h J u (e u x)).1 ≠ 0 then 1 else 0 := by
  have key : ∀ (v : CubeVertex D.numCrossings) (c : Fin D.numCrossings), v c = false →
      ∀ (x : (L.obj ⟨⟨Function.update v c true⟩⟩).carrier) (y : (L.obj ⟨⟨v⟩⟩).carrier),
      (if KhovanovB.differentialCoeff (ofUnoriented D.toUnorientedDiagram h)
        ⟨Function.update v c true, (e _ x).1⟩ ⟨v, (e v y).1⟩ = 0 then 0 else 1) =
      if khovanovDifferential ℤ D (Pi.single (labellingEquiv h J v (e v y)).1 1)
        (labellingEquiv h J _ (e _ x)).1 ≠ 0 then 1 else 0 := fun v c hc x y => by
    rw [← ite_not]
    exact if_congr (KhovanovB.bracketDifferential_generatorEquiv_ne_zero_iff
      D.toUnorientedDiagram h (c := c) (x := ⟨v, (e v y).1⟩)
      (y := ⟨Function.update v c true, (e _ x).1⟩) hc rfl).symm rfl rfl
  constructor
  · intro hedge u v huv hcard x y
    have hss := RealizationCohomology.vertexState_ssubset huv
    obtain ⟨c, hcu, hcv⟩ := Finset.exists_of_ssubset hss
    have hins : vertexState u = insert c (vertexState v) :=
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset hcu hss.subset)
        (by rw [Finset.card_insert_of_notMem hcv, hcard])).symm
    obtain rfl : u = Function.update v c true :=
      trueSet_injective (hins.trans (trueSet_update v c).symm)
    have hc : v c = false := Bool.eq_false_iff.2 fun ht => hcv (mem_vertexState.2 ht)
    exact (hedge v c hc (cubeArrow huv.le).toLoc x y).trans (key v c hc x y)
  · intro hedge v c hc f x y
    have hcv : c ∉ vertexState v := fun hm =>
      Bool.false_ne_true (hc.symm.trans (mem_vertexState.1 hm))
    have hins : vertexState (Function.update v c true) = insert c (vertexState v) :=
      trueSet_update v c
    have hle : v ≤ Function.update v c true := f.as.down.down
    have hlt : v < Function.update v c true := lt_of_le_of_ne hle fun he => hcv (by
      rw [he, hins]
      exact Finset.mem_insert_self _ _)
    exact (hedge _ v hlt ((congrArg Finset.card hins).trans (Finset.card_insert_of_notMem hcv))
      x y).trans (key v c hc x y).symm

/-- **The faces of the cube.** For corresponding bijections at the vertices the condition on the
ladybug faces of the code is that on the ladybug faces of the diagram, for the right pair. -/
theorem face_iff :
    (∀ (s : (ofUnoriented D.toUnorientedDiagram h).State) (a b : Fin D.numCrossings),
      KhovanovB.IsLadybug (ofUnoriented D.toUnorientedDiagram h) s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (L.map f₁ ≫ L.map f₂).carrier) (q : (L.map g₁ ≫ L.map g₂).carrier),
        (L.mapComp f₁ f₂).toEquiv p = (L.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, KhovanovB.LadybugMatched (ofUnoriented D.toUnorientedDiagram h) s a b Z₁ Z₂ →
          (e _ ((L.map f₁).target p.1.2)).1 Z₁ = (e _ ((L.map g₁).target q.1.2)).1 Z₂) ↔
    ∀ (u v v' w : CubeVertex D.numCrossings) (huv : v < u) (hvw : w < v) (huv' : v' < u)
      (hv'w : w < v') (i i' : Fin D.numCrossings),
      vertexState v = insert i (vertexState w) → vertexState v' = insert i' (vertexState w) →
      vertexState u = insert i (insert i' (vertexState w)) →
      IsLadybug D.toUnorientedDiagram (vertexState w) i i' →
      ∀ (p : {q : (toCubeFunctor L).hom _ _ hvw × (toCubeFunctor L).hom _ _ huv //
            (toCubeFunctor L).src q.1 = (toCubeFunctor L).tgt q.2})
        (q : {q : (toCubeFunctor L).hom _ _ hv'w × (toCubeFunctor L).hom _ _ huv' //
            (toCubeFunctor L).src q.1 = (toCubeFunctor L).tgt q.2}),
        (toCubeFunctor L).comp huv hvw p = (toCubeFunctor L).comp huv' hv'w q →
        ∀ s ∈ ladybugSlots false i,
          (labellingEquiv h J v (e v ((toCubeFunctor L).tgt p.1.2))).1.label (D.circleThrough
              (labellingEquiv h J v (e v ((toCubeFunctor L).tgt p.1.2))).1.state s) =
            (labellingEquiv h J v' (e v' ((toCubeFunctor L).tgt q.1.2))).1.label (D.circleThrough
              (labellingEquiv h J v' (e v' ((toCubeFunctor L).tgt q.1.2))).1.state s) := by
  have hlab : ∀ (v : CubeVertex D.numCrossings) (x : (L.obj ⟨⟨v⟩⟩).carrier)
      (s : Fin D.numCrossings × Fin 4), (labellingEquiv h J v (e v x)).1.label
        (D.circleThrough (labellingEquiv h J v (e v x)).1.state s) =
      KhovanovB.labelEquiv ((e v x).1 ((ofUnoriented D.toUnorientedDiagram h).dartCircle v s)) :=
    fun v x s => KhovanovB.label_generatorEquiv D.toUnorientedDiagram h ⟨v, (e v x).1⟩ s
  constructor
  · intro hface u v v' w huv hvw huv' hv'w i i' hv hv' hu hlady p q hpq s hs
    obtain rfl : v = Function.update w i true :=
      trueSet_injective (hv.trans (trueSet_update w i).symm)
    obtain rfl : v' = Function.update w i' true :=
      trueSet_injective (hv'.trans (trueSet_update w i').symm)
    obtain rfl : u = Function.update (Function.update w i true) i' true :=
      trueSet_injective (hu.trans (vertexState_update_update w i i').symm)
    have hlady' := (isLadybug_ofUnoriented_iff D.toUnorientedDiagram h w i i').2 hlady
    refine (hlab _ _ s).trans (Eq.trans (congrArg KhovanovB.labelEquiv ?_) (hlab _ _ s).symm)
    exact hface w i i' hlady' (cubeArrow huv.le).toLoc (cubeArrow hvw.le).toLoc
      (cubeArrow huv'.le).toLoc (cubeArrow hv'w.le).toLoc ⟨p.1, p.2.symm⟩ ⟨q.1, q.2.symm⟩ hpq _ _
      ((ladybugMatched_iff D.toUnorientedDiagram h w hlady'.2.1 _ _).2 ⟨s, hs, rfl, rfl⟩)
  · intro hface w a b hlady f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
    obtain ⟨s, hs, rfl, rfl⟩ := (ladybugMatched_iff D.toUnorientedDiagram h w hlady.2.1 _ _).1 hZ
    have hab : a ≠ b := hlady.1
    have hlt : ∀ {v v' : CubeVertex D.numCrossings} (c : Fin D.numCrossings), v ≤ v' → v c = false →
        v' c = true → v < v' := fun c hle hc hc' =>
      lt_of_le_of_ne hle fun he => Bool.false_ne_true (hc.symm.trans ((congrFun he c).trans hc'))
    have huv : Function.update w a true < Function.update (Function.update w a true) b true :=
      hlt b f₁.as.down.down ((Function.update_of_ne hab.symm _ _).trans hlady.2.2.1)
        (Function.update_self _ _ _)
    have hvw : w < Function.update w a true :=
      hlt a f₂.as.down.down hlady.2.1 (Function.update_self _ _ _)
    have huv' : Function.update w b true < Function.update (Function.update w a true) b true :=
      hlt a g₁.as.down.down ((Function.update_of_ne hab _ _).trans hlady.2.1)
        ((Function.update_of_ne hab _ _).trans (Function.update_self _ _ _))
    have hv'w : w < Function.update w b true :=
      hlt b g₂.as.down.down hlady.2.2.1 (Function.update_self _ _ _)
    have key := hface _ _ _ w huv hvw huv' hv'w a b (trueSet_update w a) (trueSet_update w b)
      (vertexState_update_update w a b)
      ((isLadybug_ofUnoriented_iff D.toUnorientedDiagram h w a b).1 hlady)
      ⟨p.1, p.2.symm⟩ ⟨q.1, q.2.symm⟩ hpq s hs
    exact KhovanovB.labelEquiv.injective ((hlab _ _ s).symm.trans (key.trans (hlab _ _ s)))

/-- **Khovanov functors.** A lax functor on the cube is a Khovanov functor of the code read from a
planar diagram, for a set of quantum degrees, exactly when its span data are a Khovanov functor of
the diagram built with the right pair. -/
theorem isKhovanovFunctor_toCubeFunctor_iff :
    IsKhovanovFunctor D J (toCubeFunctor L) ↔
      KhovanovB.IsBurnsideFunctor (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) J
        L := by
  constructor
  · rintro ⟨gen, hedge, hface⟩
    obtain ⟨e, rfl⟩ : ∃ e : ∀ v : CubeVertex D.numCrossings, (L.obj ⟨⟨v⟩⟩).carrier ≃
        {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h J ⟨v, l⟩},
        (fun v => (e v).trans (labellingEquiv h J v)) = gen :=
      ⟨fun v => (gen v).trans (labellingEquiv h J v).symm, funext fun v => Equiv.ext fun x =>
        (labellingEquiv h J v).apply_symm_apply (gen v x)⟩
    exact ⟨e, (edge_iff h J e).2 hedge, (face_iff h J e).2 hface⟩
  · rintro ⟨e, hedge, hface⟩
    exact ⟨fun v => (e v).trans (labellingEquiv h J v), (edge_iff h J e).1 hedge,
      (face_iff h J e).1 hface⟩

end Published3.Links.KhovanovFunctors
