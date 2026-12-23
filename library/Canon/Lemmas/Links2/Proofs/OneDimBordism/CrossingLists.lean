import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Links2.Proofs.OneDimBordism.ConnectedArc

/-!
# Bordisms of dimension one recorded by lists

The proofs on field theories of dimension one record an oriented bordism by the lists of its
crossings with a sequence of levels, one list for each component.  Over two levels the crossings are
the end points of the bordism.  The list of a point records exactly the official points of its sign.
The list of a straight component and that of the cap record exactly the bordisms that officially
represent the identity of such a point and the evaluation.

## Main definitions

* `Published2.Links.OneDimBordism.RecordsPoints F M`, `Records F W`: the family `F` of lists records
  the points `M` or the bordism `W`.

## Main results

* `Published2.Links.OneDimBordism.recordsPoints_singlePoint_iff`: the points.
* `Published2.Links.OneDimBordism.records_singleStrand_iff`: the identities.
* `Published2.Links.OneDimBordism.records_capFamily_iff`: the evaluation.
-/

open BordismB Manifold CobordismLow.DimensionOne.Lists CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.OneDimBordism

variable {M N : ClosedOrientedManifold 0}

/-- The end points of a bordism, incoming and outgoing. -/
def endPoint (W : BordismB M N) : M.carrier ⊕ N.carrier → W.carrier := Sum.elim W.inEnd W.outEnd

open Classical in
/-- The crossing of the level `i` at a point with a name: upwards at the positive points. -/
def crossingAt {k : ℕ} (i : Fin (k + 1)) (name : M.carrier → Name) (x : M.carrier) : Pt k :=
  ((i, decide (pointSign M x = 1)), name x)

/-- The crossing at an end point of a bordism: the incoming end points lie on the lower level, the
outgoing ones on the upper. -/
def crossing (name : M.carrier ⊕ N.carrier → Name) : M.carrier ⊕ N.carrier → Pt 1 :=
  Sum.elim (crossingAt 0 (name ∘ Sum.inl)) (crossingAt 1 (name ∘ Sum.inr))

/-- A family of lists over one level records the oriented points of `M` when it has one list for
each point, with one crossing, for some names of the points. -/
def RecordsPoints (F : Family 1 0) (M : ClosedOrientedManifold 0) : Prop :=
  ∃ name : M.carrier → Name, Function.Injective (crossingAt (k := 0) 0 name) ∧
    ∀ l, l ∈ F.lists 0 ↔ ∃ x, l = [crossingAt 0 name x]

/-- A family of lists over two levels records an oriented bordism of dimension one when for some
names its crossings are the end points of the bordism, two of them are on one list exactly when the
end points are on one component, and no component is closed. -/
def Records (F : Family 1 1) (W : BordismB M N) : Prop :=
  ∃ name : M.carrier ⊕ N.carrier → Name, Function.Injective (crossing name) ∧
    F.points = Set.range (crossing name) ∧
    (∀ z z', (∃ l ∈ F.lists 0, crossing name z ∈ l ∧ crossing name z' ∈ l) ↔
      endPoint W z' ∈ connectedComponent (endPoint W z)) ∧
    ∀ w, ∃ z, endPoint W z ∈ connectedComponent w

/-- A family with one list records the connected bordisms with the right end points. -/
theorem records_iff {F : Family 1 1} {l : List (Pt 1)} (hF : F.lists 0 = {l})
    {name : M.carrier ⊕ N.carrier → Name} (hinj : Function.Injective (crossing name))
    (hl : ∀ p, p ∈ l ↔ p ∈ Set.range (crossing name)) (z₀ : M.carrier ⊕ N.carrier)
    (W : BordismB M N) : Records F W ↔ ConnectedSpace W.carrier := by
  have hlF : l ∈ F.lists 0 := hF ▸ Finset.mem_singleton_self l
  have hpts : F.points = {p | p ∈ l} := by
    ext p
    constructor
    · rintro ⟨β, l', hl', hp⟩
      obtain rfl : β = 0 := Subsingleton.elim _ _
      rw [hF, Finset.mem_singleton] at hl'
      exact hl' ▸ hp
    · exact fun hp => ⟨0, l, hlF, hp⟩
  constructor
  · rintro ⟨name', -, hpts', hcomp, hw⟩
    have hmem : ∀ z, crossing name' z ∈ l := fun z => by
      have h : crossing name' z ∈ F.points := hpts' ▸ Set.mem_range_self z
      rwa [hpts] at h
    have h0 : ∀ w, w ∈ connectedComponent (endPoint W z₀) := fun w => by
      obtain ⟨z, hz⟩ := hw w
      have h := (hcomp z₀ z).1 ⟨l, hlF, hmem z₀, hmem z⟩
      rw [connectedComponent_eq h, ← connectedComponent_eq hz]
      exact mem_connectedComponent
    exact connectedSpace_iff_univ.2 (Set.eq_univ_of_forall h0 ▸ isConnected_connectedComponent)
  · intro hW
    have hcomp : ∀ w w' : W.carrier, w ∈ connectedComponent w' := fun w w' => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    exact ⟨name, hinj, hpts.trans (Set.ext hl), fun z z' => ⟨fun _ => hcomp _ _, fun _ =>
      ⟨l, hlF, (hl _).2 ⟨z, rfl⟩, (hl _).2 ⟨z', rfl⟩⟩⟩, fun w => ⟨z₀, hcomp _ _⟩⟩

/-- The connected bordisms with given ends represent one morphism. -/
theorem connectedSpace_iff_mk_eq (W W' : BordismB M N) [ConnectedSpace W'.carrier]
    (z₀ : M.carrier ⊕ N.carrier) :
    ConnectedSpace W.carrier ↔ (Hom.mk W : M ⟶ N) = Hom.mk W' := by
  constructor
  · exact fun hW => Hom.mk_eq_mk (equiv_of_connectedSpace W W' z₀)
  · intro h
    obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
    exact ψ.symm.surjective.connectedSpace ψ.symm.continuous

instance (M : ClosedOrientedManifold 0) [ConnectedSpace M.carrier] :
    ConnectedSpace (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm.surjective.connectedSpace (cylinderDiffeomorph M).symm.continuous

/-- The point with a sign. -/
def signedPoint (s : Bool) : ClosedOrientedManifold 0 := bif s then positivePoint else negativePoint

instance (s : Bool) : Unique (signedPoint s).carrier := by
  cases s <;> exact inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))

instance (s : Bool) : ConnectedSpace (signedPoint s).carrier where
  toPreconnectedSpace := inferInstance
  toNonempty := inferInstance

/-- The crossing at the point with a sign has that direction. -/
theorem crossingAt_signedPoint {k : ℕ} (i : Fin (k + 1)) (s : Bool)
    (name : (signedPoint s).carrier → Name) (x : (signedPoint s).carrier) :
    crossingAt i name x = ((i, s), name x) := by
  cases s
  · have h : pointSign (signedPoint false) x = -1 := pointSign_negPoint x
    simp [crossingAt, h]
  · have h : pointSign (signedPoint true) x = 1 := pointSign_point x
    simp [crossingAt, h]

/-- **Points.**  The list of one crossing records a manifold of dimension zero exactly when it is
the official point of that sign, up to an orientation-preserving diffeomorphism. -/
theorem recordsPoints_singlePoint_iff (s : Bool) (a : Name) (M : ClosedOrientedManifold 0) :
    RecordsPoints (singlePoint s a) M ↔
      ∃ ψ : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ (signedPoint s).carrier,
        M.orientation.Preserves (signedPoint s).orientation ψ := by
  have hF : ∀ l, l ∈ (singlePoint s a).lists 0 ↔ l = [((0, s), a)] := fun l =>
    Finset.mem_singleton
  simp only [RecordsPoints, hF]
  constructor
  · rintro ⟨name, hinj, h⟩
    obtain ⟨x, hx⟩ := (h _).1 rfl
    have hx' : crossingAt 0 name x = ((0, s), a) := (List.singleton_injective hx).symm
    have hM : ∀ y, x = y := fun y => hinj (hx'.trans
      (List.singleton_injective ((h _).2 ⟨y, rfl⟩)).symm)
    have : DiscreteTopology M.carrier := discreteTopology_of_chartedSpace_euclidean_zero _
    have : DiscreteTopology (signedPoint s).carrier :=
      discreteTopology_of_chartedSpace_euclidean_zero _
    let ψ : (signedPoint s).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ M.carrier :=
      { toFun := fun _ => x
        invFun := fun _ => default
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := hM
        contMDiff_toFun := contMDiff_of_discreteTopology
        contMDiff_invFun := contMDiff_of_discreteTopology }
    have hψ : (signedPoint s).orientation.Preserves M.orientation ψ := by
      have hs : decide (pointSign M x = 1) = s := congrArg (fun p : Pt 0 => p.1.2) hx'
      cases s
      · exact preserves_const_of_neg (by simpa using hs)
      · exact preserves_const_of_pos (by simpa using hs)
    exact ⟨ψ.symm, hψ.diffeomorph_symm⟩
  · rintro ⟨ψ, hψ⟩
    have hM : ∀ x, crossingAt (k := 0) 0 (fun _ : M.carrier => a) x = ((0, s), a) := fun x => by
      rw [← crossingAt_signedPoint 0 s (fun _ => a) (ψ x), crossingAt, crossingAt,
        pointSign_eq_of_preservesAt (hψ x)]
    refine ⟨fun _ => a, fun x y _ => ψ.injective (Subsingleton.elim _ _), fun l => ?_⟩
    simp only [hM]
    exact ⟨fun h => ⟨ψ.symm default, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Straight components.**  The list of a component that crosses both levels in the direction `s`
records exactly the bordisms that represent the identity of the official point of that sign. -/
theorem records_singleStrand_iff (s : Bool) (a a' : Name)
    (W : BordismB (signedPoint s) (signedPoint s)) :
    Records (singleStrand s a a') W ↔ Hom.mk W = 𝟙 (signedPoint s) := by
  have hl : ∀ x, crossing (M := signedPoint s) (N := signedPoint s)
      (Sum.elim (fun _ => a) fun _ => a') (.inl x) = ((0, s), a) := crossingAt_signedPoint 0 s _
  have hr : ∀ y, crossing (M := signedPoint s) (N := signedPoint s)
      (Sum.elim (fun _ => a) fun _ => a') (.inr y) = ((1, s), a') := crossingAt_signedPoint 1 s _
  refine (records_iff (name := Sum.elim (fun _ => a) fun _ => a') rfl ?_ (fun p => ?_)
    (.inl default) W).trans (connectedSpace_iff_mk_eq W (cylinder _) (.inl default))
  · rintro (x | x) (y | y) h
    · rw [Subsingleton.elim x y]
    · rw [hl, hr] at h
      exact absurd (congrArg (fun p : Pt 1 => p.1.1) h) zero_ne_one
    · rw [hl, hr] at h
      exact absurd (congrArg (fun p : Pt 1 => p.1.1) h) one_ne_zero
    · rw [Subsingleton.elim x y]
  · simp only [Set.mem_range, Sum.exists, hl, hr, exists_const]
    cases s <;> simp [or_comm, eq_comm]

/-- **The cap.**  The list of a component that crosses the lower level upwards and then downwards
records exactly the bordisms that represent the official evaluation. -/
theorem records_capFamily_iff {a b : Name} (hab : a ≠ b)
    (W : BordismB (positivePoint.sum negativePoint) (ClosedOrientedManifold.empty 0)) :
    Records (capFamily hab) W ↔ Hom.mk W = coevaluationEvaluation.2 := by
  have : ConnectedSpace evaluationInterval.carrier :=
    inferInstanceAs (ConnectedSpace (cylinder (signedPoint true)).carrier)
  let name : (positivePoint.sum negativePoint).carrier ⊕
      (ClosedOrientedManifold.empty 0).carrier → Name :=
    Sum.elim (Sum.elim (fun _ => a) fun _ => b) isEmptyElim
  have hl : ∀ x, crossing name (.inl (.inl x)) = upAt 0 a :=
    crossingAt_signedPoint 0 true fun _ => a
  have hr : ∀ y, crossing name (.inl (.inr y)) = downAt 0 b :=
    crossingAt_signedPoint 0 false fun _ => b
  let z : (positivePoint.sum negativePoint).carrier ⊕ (ClosedOrientedManifold.empty 0).carrier :=
    .inl (.inl (default : (signedPoint true).carrier))
  refine (records_iff (l := [upAt 0 a, downAt 0 b]) (name := name) rfl ?_ (fun p => ?_) z W).trans
    (connectedSpace_iff_mk_eq W evaluationInterval z)
  · rintro ((x | x) | x) ((y | y) | y) h
    · rw [Subsingleton.elim (α := (signedPoint true).carrier) x y]
    · rw [hl, hr] at h
      cases h
    · exact isEmptyElim y
    · rw [hl, hr] at h
      cases h
    · rw [Subsingleton.elim (α := (signedPoint false).carrier) x y]
    · exact isEmptyElim y
    all_goals exact isEmptyElim x
  · rw [List.mem_pair]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, hl (default : (signedPoint true).carrier)⟩
      · exact ⟨_, hr (default : (signedPoint false).carrier)⟩
    · rintro ⟨(x | x) | x, rfl⟩
      · exact .inl (hl x)
      · exact .inr (hr x)
      · exact isEmptyElim x

end Published2.Links.OneDimBordism
