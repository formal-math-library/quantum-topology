/-
The exchange of the two colours on a union of split pieces of a planar diagram, on Lee homology.
-/
import Canon.Lemmas.Khovanov.CubeConjugation
import Canon.Lemmas.Lee.Pattern

/-!
# The exchange of the colours on a part of a diagram

Let `u` be a set of arcs of a planar diagram `D` that contains, with an arc at a crossing, the
four arcs at that crossing: a union of pieces of the diagram that do not cross each other.  The
automorphism `x ↦ -x` of `ℚ[x]/(x² - 1)` on the circles of `u`, with a sign that depends on the
state, is an involution of Lee's complex that commutes with the differential and is diagonal in
the basis of the enhanced states.  On Lee homology it preserves the filtration and permutes the
canonical classes up to sign, exchanging the two colours on the arcs of `u`.

* `Diagram.PD.eq_of_circleOf_eq`: such a set of arcs is a union of circles of every state;
* `KhovanovB.EnhancedState.conj`: the enhanced state with the colours exchanged on `u`;
* `KhovanovB.leeConj`, `KhovanovB.leeConjH`: the involution on the chains and on Lee homology;
* `Khovanov.leeConjH_leeCanonical`: its values on the canonical classes;
* `Khovanov.exists_linearEquiv_leeCanonical_of_state_eq`: any two canonical classes of
  alternating enhanced states with the same state are exchanged, up to a nonzero factor, by a
  filtered automorphism of Lee homology that is monomial along the identity of the components.
-/

namespace Diagram.PD

variable {D : PD}

/-- A set of arcs that contains, with an arc at a crossing, the four arcs at that crossing is a
union of circles of every state. -/
theorem eq_of_circleOf_eq {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) (s : D.State) (e e' : D.Edge)
    (h : D.circleOf s e = D.circleOf s e') : u e = u e' := by
  induction e using D.edge_cases with
  | dart d =>
    induction e' using D.edge_cases with
    | dart d' =>
      refine Alternating.eq_of_dartCircle_eq D (s := s) (κ := fun d => u (D.edgeOf d))
        (fun d => congrArg u (D.edgeOf_edge d)) (fun d => ?_) h
      show u (D.edgeOf (D.smooth s d)) = u (D.edgeOf d)
      unfold PD.smooth
      split_ifs
      · exact hu d
      · have h1 := hu (d.1, d.2 - 1)
        have h2 : D.rot (d.1, d.2 - 1) = d := Prod.ext rfl (sub_add_cancel d.2 1)
        rw [h2] at h1
        exact h1.symm
    | loop i => exact absurd h (D.dartCircle_ne_loopCircle s d i)
  | loop i =>
    induction e' using D.edge_cases with
    | dart d' => exact absurd h.symm (D.dartCircle_ne_loopCircle s d' i)
    | loop j => rw [D.loopCircle_injective s h]

end Diagram.PD

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

namespace EnhancedState

/-- The enhanced state `x` with the labels of the circles through the set `u` of arcs changed:
the two colours are exchanged on these circles. -/
def conj (u : D.Edge → Bool) (x : EnhancedState D) : EnhancedState D :=
  ⟨x.state, fun C => xor (x.label C) (LeeCube.mask D.circleOf u x.state C)⟩

theorem conj_conj (u : D.Edge → Bool) (x : EnhancedState D) : (x.conj u).conj u = x := by
  obtain ⟨s, ℓ⟩ := x
  unfold conj
  simp

/-- The colours of the arcs in the enhanced state with the colours exchanged on `u`. -/
theorem colour_conj {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) (x : EnhancedState D)
    (e : D.Edge) : (x.conj u).colour e = xor (x.colour e) (u e) :=
  LeeCube.col_conj (circleOf := D.circleOf) (PD.eq_of_circleOf_eq hu) (equivSigma D x) e

/-- Exchanging the colours on a union of pieces keeps an enhanced state alternating. -/
theorem IsAlternating.conj {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) {x : EnhancedState D}
    (hx : x.IsAlternating) : (x.conj u).IsAlternating := by
  intro c
  have h1 := colour_conj hu x (D.edgeOf (c, 0))
  have h2 := colour_conj hu x (D.edgeOf (c, 2))
  have h3 : u (D.edgeOf (c, 2)) = u (D.edgeOf (c, 0)) := (hu (c, 1)).trans (hu (c, 0))
  have h4 : x.colour (D.edgeOf (c, 0)) ≠ x.colour (D.edgeOf (c, 2)) := hx c
  show (x.conj u).colour (D.edgeOf (c, 0)) ≠ (x.conj u).colour (D.edgeOf (c, 2))
  rw [h1, h2, h3]
  revert h4
  cases x.colour (D.edgeOf (c, 0)) <;> cases x.colour (D.edgeOf (c, 2)) <;>
    cases u (D.edgeOf (c, 0)) <;> simp

end EnhancedState

/-- The sign of a state for the exchange of the colours on `u`: `-1` to the integral part of
half the number of the circles through `u` plus the number of the crossings of `u` with the
`1`-smoothing. -/
def conjStateSign (u : D.Edge → Bool) (s : D.State) : ℚ :=
  LeeCube.conjSign D.circleOf (fun c => D.edgeOf (c, 0)) u ⟨s, fun _ => false⟩

theorem conjStateSign_mul_self (u : D.Edge → Bool) (s : D.State) :
    conjStateSign u s * conjStateSign u s = 1 :=
  LeeCube.halfSign_mul_self _

theorem conjStateSign_ne_zero (u : D.Edge → Bool) (s : D.State) : conjStateSign u s ≠ 0 :=
  LeeCube.halfSign_ne_zero _

/-- The exchange of the colours on the set `u` of arcs, on the chains of Lee's complex: the
automorphism `x ↦ -x` of `ℚ[x]/(x² - 1)` on the circles through `u`, times the sign of the
state; it multiplies the basis vector of every enhanced state by `1` or `-1`. -/
def leeConj (u : D.Edge → Bool) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) :=
  LinearMap.funLeft ℚ ℚ (EnhancedState.equivSigma D) ∘ₗ
    LeeCube.conjMap D.circleOf (fun c => D.edgeOf (c, 0)) u ∘ₗ
      LinearMap.funLeft ℚ ℚ (EnhancedState.equivSigma D).symm

theorem leeConj_apply (u : D.Edge → Bool) (f : EnhancedState D → ℚ) (x : EnhancedState D) :
    leeConj u f x = LeeCube.conjSign D.circleOf (fun c => D.edgeOf (c, 0)) u
      (EnhancedState.equivSigma D x) * f x :=
  rfl

/-- The exchange of the colours, written on pairs of a state and a labelling. -/
theorem leeConj_eq_conjMap (u : D.Edge → Bool) (f : EnhancedState D → ℚ) :
    (fun z => leeConj u f ((EnhancedState.equivSigma D).symm z)) =
      LeeCube.conjMap D.circleOf (fun c => D.edgeOf (c, 0)) u
        fun z => f ((EnhancedState.equivSigma D).symm z) :=
  rfl

/-- **The exchange of the colours on a union of pieces is a chain map.** On a planar diagram it
commutes with Lee's differential. -/
theorem leeConj_comp_leeDifferential (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) :
    leeConj u ∘ₗ leeDifferential D = leeDifferential D ∘ₗ leeConj u := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rw [leeDifferential_eq_vecMul h, leeDifferential_eq_vecMul h, leeConj_eq_conjMap,
    ← LeeCube.conjMap_vecMul_leeMatrix D.circleOf _ _ D.circleOf_surjective
      (mergeOrSplit_of_isPlanar h) (PD.eq_of_circleOf_eq hu)]
  rfl

/-- The value at a colouring `x` of a chain with the colours exchanged on `u` is the value of
the chain at the colouring `x` with the colours exchanged on `u`, times the sign of the state of
`x`. -/
theorem leeCoord_leeConj (u : D.Edge → Bool) (x : EnhancedState D) (f : EnhancedState D → ℚ) :
    leeCoord x (leeConj u f) = conjStateSign u x.state * leeCoord (x.conj u) f :=
  LeeCube.coord_conjMap D.circleOf (fun c => D.edgeOf (c, 0)) u (EnhancedState.equivSigma D x)
    fun z => f ((EnhancedState.equivSigma D).symm z)

/-- The exchange of the colours preserves the filtration of Lee's complex. -/
theorem leeConj_mem_qFiltration (o : D.Orientation) (u : D.Edge → Bool) {n : ℤ}
    {f : EnhancedState D → ℚ} (hf : f ∈ qFiltration D o n) : leeConj u f ∈ qFiltration D o n := by
  rw [mem_qFiltration_iff] at hf ⊢
  intro x hx
  rw [leeConj_apply] at hx
  exact hf x (right_ne_zero_of_mul hx)

/-- The map induced on the Lee homology of a planar diagram by the exchange of the colours on a
union `u` of pieces of the diagram. -/
noncomputable def leeConjH (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) :
    LeeHomology D →ₗ[ℚ] LeeHomology D :=
  leeHomologyMap (leeConj u) (leeConj_comp_leeDifferential h hu)

/-- The canonical coordinates of the image of a class under the exchange of the colours. -/
theorem leeCoordEquiv_leeConjH (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) (v : LeeHomology D)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h (leeConjH h hu v) x =
      conjStateSign u x.1.state * leeCoordEquiv h v ⟨x.1.conj u, x.2.conj hu⟩ := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact leeCoord_leeConj u x.1 z

/-- The exchange of the colours is an involution of Lee homology. -/
theorem leeConjH_leeConjH (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) (v : LeeHomology D) :
    leeConjH h hu (leeConjH h hu v) = v := by
  apply (leeCoordEquiv h).injective
  funext x
  have hx : (⟨(x.1.conj u).conj u, (x.2.conj hu).conj hu⟩ :
      {x : EnhancedState D // x.IsAlternating}) = x :=
    Subtype.ext (EnhancedState.conj_conj u x.1)
  rw [leeCoordEquiv_leeConjH, leeCoordEquiv_leeConjH, ← mul_assoc]
  show conjStateSign u x.1.state * conjStateSign u x.1.state * _ = _
  rw [conjStateSign_mul_self, one_mul, hx]

/-- **The exchange of the colours on the canonical classes.** It carries the canonical class of
an alternating enhanced state to the canonical class of the state with the colours exchanged on
`u`, up to the sign of the state. -/
theorem leeConjH_leeCanonical (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d))
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeConjH h hu (leeCanonical h x) =
      conjStateSign u x.1.state • leeCanonical h ⟨x.1.conj u, x.2.conj hu⟩ := by
  apply (leeCoordEquiv h).injective
  funext y
  rw [leeCoordEquiv_leeConjH, map_smul, leeCoordEquiv_leeCanonical, leeCoordEquiv_leeCanonical,
    Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = ⟨x.1.conj u, x.2.conj hu⟩
  · have hy' : (⟨y.1.conj u, y.2.conj hu⟩ : {x : EnhancedState D // x.IsAlternating}) = x := by
      rw [hy]
      exact Subtype.ext (EnhancedState.conj_conj u x.1)
    rw [hy', hy, Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · have hy' : (⟨y.1.conj u, y.2.conj hu⟩ : {x : EnhancedState D // x.IsAlternating}) ≠ x := by
      intro h'
      apply hy
      rw [← h']
      exact Subtype.ext (EnhancedState.conj_conj u y.1).symm
    rw [Pi.single_eq_of_ne hy', Pi.single_eq_of_ne hy, mul_zero, mul_zero]

/-- The exchange of the colours preserves the filtration of Lee homology. -/
theorem leeConjH_mem_leeFiltration (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) (o : D.Orientation) {n : ℤ}
    {v : LeeHomology D} (hv : v ∈ leeFiltration D o n) : leeConjH h hu v ∈ leeFiltration D o n :=
  homologyMap_mem_inducedFiltration (leeConj_comp_leeDifferential h hu)
    (fun _ hf => leeConj_mem_qFiltration o u hf) hv

/-- The exchange of the colours on a union of pieces is monomial along the identity of the
components of the diagram. -/
theorem isMonomialAlong_leeConjH (h : D.IsPlanar) {u : D.Edge → Bool}
    (hu : ∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) :
    IsMonomialAlong h h (leeConjH h hu) (Equiv.refl _) := by
  refine ⟨fun x => ⟨x.1.conj u, x.2.conj hu⟩, fun x =>
    ⟨conjStateSign u x.1.state, conjStateSign_ne_zero u _, leeConjH_leeCanonical h hu x⟩,
    fun x x' C => ?_⟩
  obtain ⟨e, rfl⟩ := D.isNumbering_edgeComponent.surjective C
  rw [Equiv.refl_apply, altDiff_comp, altDiff_comp]
  show (if (x.1.conj u).colour e = (x'.1.conj u).colour e then (0 : ZMod 2) else 1) = _
  rw [EnhancedState.colour_conj hu, EnhancedState.colour_conj hu]
  cases x.1.colour e <;> cases x'.1.colour e <;> cases u e <;> rfl

/-- Two alternating enhanced states with the same state differ on a union of pieces of the
diagram: the set of the arcs to which they give different colours contains, with an arc at a
crossing, the four arcs at that crossing. -/
theorem xor_colour_rot {x x' : EnhancedState D} (hx : x.IsAlternating) (hx' : x'.IsAlternating)
    (hs : x.state = x'.state) (d : D.Dart) :
    xor (x.colour (D.edgeOf (D.rot d))) (x'.colour (D.edgeOf (D.rot d))) =
      xor (x.colour (D.edgeOf d)) (x'.colour (D.edgeOf d)) := by
  obtain ⟨k, i⟩ := d
  have h1 := hx.state_apply k
  have h2 := hx'.state_apply k
  rw [hs, h2] at h1
  have a2 : x.colour (D.edgeOf (k, 2)) = !x.colour (D.edgeOf (k, 0)) := hx.colour_opp (k, 0)
  have a3 : x.colour (D.edgeOf (k, 3)) = !x.colour (D.edgeOf (k, 1)) := hx.colour_opp (k, 1)
  have b2 : x'.colour (D.edgeOf (k, 2)) = !x'.colour (D.edgeOf (k, 0)) := hx'.colour_opp (k, 0)
  have b3 : x'.colour (D.edgeOf (k, 3)) = !x'.colour (D.edgeOf (k, 1)) := hx'.colour_opp (k, 1)
  have key : xor (x.colour (D.edgeOf (k, 1))) (x'.colour (D.edgeOf (k, 1))) =
      xor (x.colour (D.edgeOf (k, 0))) (x'.colour (D.edgeOf (k, 0))) := by
    revert h1
    cases x.colour (D.edgeOf (k, 1)) <;> cases x'.colour (D.edgeOf (k, 1)) <;>
      cases x.colour (D.edgeOf (k, 0)) <;> cases x'.colour (D.edgeOf (k, 0)) <;>
      cases D.isOver (k, 0) <;> simp
  have hall : ∀ j : ZMod 4, xor (x.colour (D.edgeOf (k, j + 1))) (x'.colour (D.edgeOf (k, j + 1))) =
      xor (x.colour (D.edgeOf (k, j))) (x'.colour (D.edgeOf (k, j))) := by
    intro j
    fin_cases j
    · exact key
    · show xor (x.colour (D.edgeOf (k, 2))) (x'.colour (D.edgeOf (k, 2))) =
        xor (x.colour (D.edgeOf (k, 1))) (x'.colour (D.edgeOf (k, 1)))
      rw [a2, b2, key]
      cases x.colour (D.edgeOf (k, 0)) <;> cases x'.colour (D.edgeOf (k, 0)) <;> rfl
    · show xor (x.colour (D.edgeOf (k, 3))) (x'.colour (D.edgeOf (k, 3))) =
        xor (x.colour (D.edgeOf (k, 2))) (x'.colour (D.edgeOf (k, 2)))
      rw [a3, b3, a2, b2]
      revert key
      cases x.colour (D.edgeOf (k, 1)) <;> cases x'.colour (D.edgeOf (k, 1)) <;>
        cases x.colour (D.edgeOf (k, 0)) <;> cases x'.colour (D.edgeOf (k, 0)) <;> simp
    · show xor (x.colour (D.edgeOf (k, 0))) (x'.colour (D.edgeOf (k, 0))) =
        xor (x.colour (D.edgeOf (k, 3))) (x'.colour (D.edgeOf (k, 3)))
      rw [a3, b3, ← key]
      cases x.colour (D.edgeOf (k, 1)) <;> cases x'.colour (D.edgeOf (k, 1)) <;> rfl
  exact hall i

/-- **Canonical classes with the same state are exchanged by a filtered automorphism.** Let `x`
and `x'` be alternating enhanced states of a planar diagram with the same state.  There is an
automorphism of the Lee homology of the diagram that preserves the filtration, for every
orientation, in both directions, is monomial along the identity of the components, and carries
the canonical class of `x` to a nonzero multiple of the canonical class of `x'`: the exchange of
the two colours on the pieces of the diagram where `x` and `x'` differ. -/
theorem exists_linearEquiv_leeCanonical_of_state_eq {D : PD} (h : D.IsPlanar)
    (x x' : {x : EnhancedState D // x.IsAlternating}) (hs : x.1.state = x'.1.state) :
    ∃ T : LeeHomology D ≃ₗ[ℚ] LeeHomology D,
      (∀ (o : D.Orientation) (n : ℤ) (v : LeeHomology D),
        v ∈ leeFiltration D o n ↔ T v ∈ leeFiltration D o n) ∧
      IsMonomialAlong h h T.toLinearMap (Equiv.refl _) ∧
      ∃ c : ℚ, c ≠ 0 ∧ T (leeCanonical h x) = c • leeCanonical h x' := by
  obtain ⟨u, hu, hux⟩ : ∃ u : D.Edge → Bool,
      (∀ d : D.Dart, u (D.edgeOf (D.rot d)) = u (D.edgeOf d)) ∧
        ∀ e, u e = xor (x.1.colour e) (x'.1.colour e) :=
    ⟨_, xor_colour_rot x.2 x'.2 hs, fun _ => rfl⟩
  have hinv : Function.Involutive (leeConjH h hu) := leeConjH_leeConjH h hu
  refine ⟨LinearEquiv.ofInvolutive (leeConjH h hu) hinv, fun o n v =>
    ⟨fun hv => leeConjH_mem_leeFiltration h hu o hv, fun hv => ?_⟩,
    isMonomialAlong_leeConjH h hu, conjStateSign u x.1.state, conjStateSign_ne_zero _ _, ?_⟩
  · have hv' : leeConjH h hu v ∈ leeFiltration D o n := hv
    have h1 := leeConjH_mem_leeFiltration h hu o hv'
    rwa [leeConjH_leeConjH] at h1
  · show leeConjH h hu (leeCanonical h x) = _
    rw [leeConjH_leeCanonical]
    congr 2
    refine Subtype.ext ((x.2.conj hu).eq_of_colour_eq x'.2 fun e => ?_)
    rw [EnhancedState.colour_conj hu, hux]
    cases x.1.colour e <;> cases x'.1.colour e <;> rfl

end KhovanovB
