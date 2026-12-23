import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Published.Khovanov.Relabelling

/-!
# The change of the order of the crossings is an isomorphism of complexes

For a relabelling from a code `D` of a diagram to a code `D'`, the map
`Published.Khovanov.relabelChains` between the chain groups of the Khovanov brackets is bijective,
keeps the height and the degree, and commutes with the Khovanov differentials.  So it carries
cycles to cycles and boundaries to boundaries.

## Main statements

* `Published.Khovanov.relabelChains_differential`: the map commutes with the differentials.
* `Published.Khovanov.relabelEquiv`: the map as a linear equivalence.
* `Published.Khovanov.relabelCycles`: the map between the cycles of a height and degree, with
  `Published.Khovanov.map_relabelCycles` for the boundaries among them.
-/

namespace Published.Khovanov

open Diagram KhovanovB KhovanovB.CubeRelabel

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-! ### Enhanced states -/

/-- The image of a crossing is smoothed as the crossing. -/
theorem mapState_state_apply (h : D.IsIsoVia D' e r) (x : EnhancedState D) (c : D.Crossing) :
    (mapState h x).state (e c) = x.state c :=
  congrArg x.state (e.symm_apply_apply c)

/-- The circle through the image of a dart has the label of the circle through the dart. -/
theorem mapState_label_dart (h : D.IsIsoVia D' e r) (x : EnhancedState D) (d : D.Dart) :
    (mapState h x).label (D'.dartCircle (mapState h x).state (h.dartEquiv d)) =
      x.label (D.dartCircle x.state d) := by
  refine congrArg x.label ((h.dartCircle_dartEquiv_eq_iff x.state (h.dartEquiv.symm
    (D'.circleRoot (mapState h x).state (h.dartEquiv d))) d).1 ?_)
  rw [Equiv.apply_symm_apply, PD.dartCircle_eq_iff_circleSetoid]
  exact Setoid.symm' _ (D'.circleSetoid_circleRoot _ _)

/-- Going to the other code and back changes no enhanced state. -/
theorem mapState_symm_mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    mapState h.symm (mapState h x) = x := by
  refine (EnhancedState.eq_iff_label _ _).2 ⟨funext (mapState_state_apply h x), fun d => ?_,
    fun l => rfl⟩
  have hd : h.symm.dartEquiv (h.dartEquiv d) = d := by simp [PD.IsIsoVia.dartEquiv_apply]
  have h1 := mapState_label_dart h.symm (mapState h x) (h.dartEquiv d)
  rw [hd] at h1
  exact h1.trans (mapState_label_dart h x d)

/-- Coming from the other code and going back changes no enhanced state. -/
theorem mapState_mapState_symm (h : D.IsIsoVia D' e r) (x : EnhancedState D') :
    mapState h (mapState h.symm x) = x := by
  refine (EnhancedState.eq_iff_label _ _).2
    ⟨funext fun c => congrArg x.state (e.apply_symm_apply c), fun d => ?_, fun l => rfl⟩
  have hd : h.dartEquiv (h.symm.dartEquiv d) = d := by simp [PD.IsIsoVia.dartEquiv_apply]
  have h1 := mapState_label_dart h (mapState h.symm x) (h.symm.dartEquiv d)
  rw [hd] at h1
  exact h1.trans (mapState_label_dart h.symm x d)

/-- The bijection between the enhanced states of two codes that differ by a relabelling. -/
def stateEquiv (h : D.IsIsoVia D' e r) : EnhancedState D ≃ EnhancedState D' where
  toFun := mapState h
  invFun := mapState h.symm
  left_inv := mapState_symm_mapState h
  right_inv := mapState_mapState_symm h

/-- The circle of the image of an enhanced state that corresponds to a given circle. -/
def mapCircle (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    D.Circle x.state → D'.Circle (mapState h x).state
  | .inl d => D'.dartCircle _ (h.dartEquiv d.1)
  | .inr l => D'.loopCircle _ (Fin.cast h.loops_eq l)

/-- The circle through a dart corresponds to the circle through the image of the dart. -/
theorem mapCircle_dartCircle (h : D.IsIsoVia D' e r) (x : EnhancedState D) (d : D.Dart) :
    mapCircle h x (D.dartCircle x.state d) = D'.dartCircle _ (h.dartEquiv d) := by
  refine (h.dartCircle_dartEquiv_eq_iff x.state (D.circleRoot x.state d) d).2 ?_
  rw [PD.dartCircle_eq_iff_circleSetoid]
  exact Setoid.symm' _ (D.circleSetoid_circleRoot _ _)

/-- The circles of corresponding enhanced states correspond bijectively. -/
theorem mapCircle_bijective (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    Function.Bijective (mapCircle h x) := by
  constructor
  · intro C₁ C₂ H
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C₁ with ⟨d₁, rfl⟩ | ⟨l₁, rfl⟩ <;>
      rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C₂ with ⟨d₂, rfl⟩ | ⟨l₂, rfl⟩
    · rw [mapCircle_dartCircle, mapCircle_dartCircle] at H
      exact (h.dartCircle_dartEquiv_eq_iff x.state d₁ d₂).1 H
    · exact absurd H Sum.inl_ne_inr
    · exact absurd H Sum.inr_ne_inl
    · exact congrArg _ (Fin.cast_injective _ (Sum.inr.inj H))
  · intro C
    rcases D'.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨D.dartCircle x.state (h.dartEquiv.symm d), by
        rw [mapCircle_dartCircle, Equiv.apply_symm_apply]⟩
    · exact ⟨D.loopCircle x.state (Fin.cast h.loops_eq.symm l), rfl⟩

/-- Corresponding circles have the same label. -/
theorem mapState_label_mapCircle (h : D.IsIsoVia D' e r) (x : EnhancedState D)
    (C : D.Circle x.state) : (mapState h x).label (mapCircle h x C) = x.label C := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · rw [mapCircle_dartCircle, mapState_label_dart]
  · rfl

/-- Corresponding enhanced states have the same number of circles with a given label. -/
theorem card_label_mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) (b : Bool) :
    (Finset.univ.filter fun C => (mapState h x).label C = b).card =
      (Finset.univ.filter fun C => x.label C = b).card := by
  refine (Finset.card_bij (fun C _ => mapCircle h x C) (fun C hC => ?_)
    (fun C₁ _ C₂ _ H => (mapCircle_bijective h x).1 H) fun C hC => ?_).symm
  · rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, (mapState_label_mapCircle h x C).trans hC.2⟩
  · obtain ⟨C, rfl⟩ := (mapCircle_bijective h x).2 C
    rw [Finset.mem_filter, mapState_label_mapCircle] at hC
    exact ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, hC.2⟩, rfl⟩

/-- Corresponding enhanced states have the same height. -/
theorem height_mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    (mapState h x).height = x.height := by
  unfold EnhancedState.height
  rw [← h.card_filter_state]
  simp only [mapState_state_apply]

/-- Corresponding enhanced states have the same degree. -/
theorem qDegree_mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    (mapState h x).qDegree = x.qDegree := by
  unfold EnhancedState.qDegree
  rw [card_label_mapState, card_label_mapState, height_mapState]

/-! ### The matrix of the differential -/

/-- The circles through the darts `0` and `2` of the image of a crossing are the images of the
circles through the darts `0` and `2` of the crossing, in one order or the other. -/
theorem dartCircle_marked_cases (h : D.IsIsoVia D' e r) (s : D'.State) (c : D.Crossing) :
    (D'.dartCircle s (e c, 0) = D'.dartCircle s (h.dartEquiv (c, 0)) ∧
        D'.dartCircle s (e c, 2) = D'.dartCircle s (h.dartEquiv (c, 2))) ∨
      (D'.dartCircle s (e c, 0) = D'.dartCircle s (h.dartEquiv (c, 2)) ∧
        D'.dartCircle s (e c, 2) = D'.dartCircle s (h.dartEquiv (c, 0))) := by
  have h0 : h.dartEquiv (c, 0) = (e c, r c) := Prod.ext rfl (zero_add _)
  rw [h0]
  exact PD.dartCircle_rot_cases D' s (e c) (r c)

/-- The maps of the edges of the cube, without signs, do not depend on the code. -/
theorem edgeIncidence_mapState (h : D.IsIsoVia D' e r) (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence mulCoeff comulCoeff D' (e c) (mapState h x) (mapState h y) =
      edgeIncidence mulCoeff comulCoeff D c x y := by
  have hm : ∀ a b c : Bool, mulCoeff a b c = mulCoeff b a c := by decide
  have hΔ : ∀ a b c : Bool, comulCoeff a b c = comulCoeff a c b := by decide
  have hx : ∀ d₁ d₂ : D.Dart, D'.dartCircle (mapState h x).state (h.dartEquiv d₁) =
      D'.dartCircle (mapState h x).state (h.dartEquiv d₂) ↔
        D.dartCircle x.state d₁ = D.dartCircle x.state d₂ :=
    h.dartCircle_dartEquiv_eq_iff x.state
  have hy : ∀ d₁ d₂ : D.Dart, D'.dartCircle (mapState h y).state (h.dartEquiv d₁) =
      D'.dartCircle (mapState h y).state (h.dartEquiv d₂) ↔
        D.dartCircle y.state d₁ = D.dartCircle y.state d₂ :=
    h.dartCircle_dartEquiv_eq_iff y.state
  have hA := dartCircle_marked_cases h (mapState h x).state c
  have hB := dartCircle_marked_cases h (mapState h y).state c
  unfold edgeIncidence
  refine if_congr (and_congr (by rw [mapState_state_apply]) (and_congr ?_ (and_congr ?_ ?_)))
    ?_ rfl
  · rw [show (mapState h x).state = relabelState e x.state from rfl, ← relabelState_update]
    exact (relabelState e).injective.eq_iff
  · rw [h.dartEquiv.surjective.forall]
    refine forall_congr' fun d => ?_
    rw [mapState_label_dart, mapState_label_dart]
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Ne, hx, Ne, hx]
    · rw [h1, h2, Ne, hx, Ne, hx]
      exact ⟨fun H a b => H b a, fun H a b => H b a⟩
  · exact ⟨fun H l => H (Fin.cast h.loops_eq l), fun H l => H (Fin.cast h.loops_eq.symm l)⟩
  · have hPc := @eq_comm _ (D.dartCircle x.state (c, 2)) (D.dartCircle x.state (c, 0))
    have hQc := @eq_comm _ (D.dartCircle y.state (c, 2)) (D.dartCircle y.state (c, 0))
    by_cases hP : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) <;>
      by_cases hQ : D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) <;>
      rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hB with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      simp [a1, a2, b1, b2, hx, hy, hPc, hQc, hP, hQ, mapState_label_dart]
    all_goals first | exact hm _ _ _ | exact hΔ _ _ _

/-- The sign of a state is a square root of `1`. -/
theorem orderSign_mul_self (e : D.Crossing ≃ D'.Crossing) (s : D.State) :
    orderSign e s * orderSign e s = 1 := reorderSign_mul_self e s

/-- The entries of the matrices of the differentials of two codes at corresponding enhanced
states agree up to the signs of the two states. -/
theorem incidence_mapState (h : D.IsIsoVia D' e r) (x y : EnhancedState D) :
    incidence D' (mapState h x) (mapState h y) =
      orderSign e x.state * orderSign e y.state * incidence D x y := by
  unfold incidence cubeIncidence
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [edgeIncidence_mapState]
  by_cases hc : x.state c = false ∧ y.state = Function.update x.state c true
  · have h1 : orderSign e y.state = orderSign e x.state * edgeSign x.state c *
        edgeSign (mapState h x).state (e c) := by
      rw [hc.2]
      exact reorderSign_update e x.state c hc.1
    have h2 : edgeSign x.state c * edgeSign x.state c = 1 := edgeSign_mul_self x.state c
    rw [h1]
    linear_combination (-(edgeSign (mapState h x).state (e c)) *
      edgeIncidence mulCoeff comulCoeff D c x y) * (orderSign_mul_self e x.state) -
        (orderSign e x.state * orderSign e x.state *
          edgeSign (mapState h x).state (e c) * edgeIncidence mulCoeff comulCoeff D c x y) * h2
  · have h0 : edgeIncidence mulCoeff comulCoeff D c x y = 0 :=
      if_neg fun H => hc ⟨H.1, H.2.1⟩
    rw [h0, mul_zero, mul_zero, mul_zero]

/-! ### The map between the chain groups -/

/-- The coefficient of the enhanced state that corresponds to `x` in the image of a chain. -/
theorem relabelChains_apply_mapState (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r)
    (f : EnhancedState D → R) (x : EnhancedState D) :
    relabelChains R h f (mapState h x) = (orderSign e x.state : R) * f x := by
  change (orderSign e (mapState h.symm (mapState h x)).state : R) *
    f (mapState h.symm (mapState h x)) = _
  rw [mapState_symm_mapState]

/-- The map between the chain groups as a linear equivalence. -/
def relabelEquiv (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) :
    (EnhancedState D → R) ≃ₗ[R] (EnhancedState D' → R) where
  __ := relabelChains R h
  invFun f x := (orderSign e x.state : R) * f (mapState h x)
  left_inv f := by
    funext x
    change (orderSign e x.state : R) * relabelChains R h f (mapState h x) = f x
    rw [relabelChains_apply_mapState, ← mul_assoc, ← Int.cast_mul, orderSign_mul_self,
      Int.cast_one, one_mul]
  right_inv f := by
    funext x
    obtain ⟨x, rfl⟩ := (stateEquiv h).surjective x
    change relabelChains R h _ (mapState h x) = f (mapState h x)
    rw [relabelChains_apply_mapState, ← mul_assoc, ← Int.cast_mul, orderSign_mul_self,
      Int.cast_one, one_mul]

/-- **The map between the chain groups is a map of complexes**: it commutes with the Khovanov
differentials of the two codes. -/
theorem relabelChains_differential (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r)
    (f : EnhancedState D → R) :
    relabelChains R h (differential R D f) = differential R D' (relabelChains R h f) := by
  have happ : ∀ (D : PD) (f : EnhancedState D → R) (y : EnhancedState D),
      differential R D f y = ∑ x, f x * (incidence D x y : R) := fun _ _ _ => rfl
  funext y
  obtain ⟨y, rfl⟩ := (stateEquiv h).surjective y
  change relabelChains R h (differential R D f) (mapState h y) =
    differential R D' (relabelChains R h f) (mapState h y)
  rw [relabelChains_apply_mapState, happ, happ, ← (stateEquiv h).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = relabelChains R h f (mapState h x) * (incidence D' (mapState h x) (mapState h y) : R)
  rw [relabelChains_apply_mapState, incidence_mapState]
  have h1 : (orderSign e x.state : R) * (orderSign e x.state : R) = 1 := by
    rw [← Int.cast_mul, orderSign_mul_self, Int.cast_one]
  push_cast
  linear_combination (-(orderSign e y.state : R) * f x * (incidence D x y : R)) * h1

/-- The map between the chain groups keeps the height and the degree. -/
theorem relabelChains_mem_iff (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ)
    (f : EnhancedState D → R) :
    relabelChains R h f ∈ bracketPiece R D' i j ↔ f ∈ bracketPiece R D i j := by
  have hu : ∀ x : EnhancedState D, (orderSign e x.state : R) * f x ≠ 0 ↔ f x ≠ 0 := by
    intro x
    have h1 : (orderSign e x.state : R) * (orderSign e x.state : R) = 1 := by
      rw [← Int.cast_mul, orderSign_mul_self, Int.cast_one]
    refine not_congr ⟨fun H => ?_, fun H => by rw [H, mul_zero]⟩
    rw [← one_mul (f x), ← h1, mul_assoc, H, mul_zero]
  change (∀ x', relabelChains R h f x' ≠ 0 → x'.height = i ∧ x'.qDegree = j) ↔
    ∀ x, f x ≠ 0 → x.height = i ∧ x.qDegree = j
  rw [(stateEquiv h).surjective.forall]
  refine forall_congr' fun x => ?_
  change (relabelChains R h f (mapState h x) ≠ 0 →
    (mapState h x).height = i ∧ (mapState h x).qDegree = j) ↔ _
  rw [relabelChains_apply_mapState, hu, height_mapState, qDegree_mapState]

/-- The map between the chain groups carries the cycles of a height and degree onto the cycles. -/
theorem map_relabelEquiv_cycles (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ) :
    (LinearMap.ker (differential R D) ⊓ bracketPiece R D i j).map
        (relabelEquiv R h).toLinearMap =
      LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j := by
  ext g
  obtain ⟨f, rfl⟩ := (relabelEquiv R h).surjective g
  have h1 : relabelEquiv R h f = relabelChains R h f := rfl
  have h2 : relabelChains R h (differential R D f) = 0 ↔ differential R D f = 0 :=
    (relabelEquiv R h).map_eq_zero_iff
  rw [Submodule.mem_inf, h1, relabelChains_mem_iff, LinearMap.mem_ker,
    ← relabelChains_differential, h2, ← h1]
  exact (Submodule.mem_map_equiv _).trans (by rw [LinearEquiv.symm_apply_apply]; rfl)

/-- The map between the chain groups carries the boundaries of the chains of a height and degree
onto the boundaries. -/
theorem map_relabelEquiv_boundaries (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r)
    (i j : ℤ) :
    ((bracketPiece R D i j).map (differential R D)).map (relabelEquiv R h).toLinearMap =
      (bracketPiece R D' i j).map (differential R D') := by
  have h1 : (bracketPiece R D i j).map (relabelEquiv R h).toLinearMap =
      bracketPiece R D' i j := by
    ext g
    obtain ⟨f, rfl⟩ := (relabelEquiv R h).surjective g
    refine (Submodule.mem_map_equiv _).trans ?_
    rw [LinearEquiv.symm_apply_apply]
    exact (relabelChains_mem_iff R h i j f).symm
  rw [← h1, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun f => relabelChains_differential R h f

/-- The map between the chain groups, from the cycles of height `i` and degree `j` of `D` to those
of `D'`. -/
def relabelCycles (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ) :
    ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j) ≃ₗ[R]
      ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j) :=
  (relabelEquiv R h).ofSubmodules _ _ (map_relabelEquiv_cycles R h i j)

/-- The image of a cycle is its image under the map between the chain groups. -/
theorem coe_relabelCycles (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ)
    (z : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i j)) :
    (relabelCycles R h i j z : EnhancedState D' → R) = relabelChains R h z := rfl

/-- The map between the cycles carries those that are boundaries onto those that are
boundaries. -/
theorem map_relabelCycles (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r) (i j : ℤ) :
    (((bracketPiece R D (i - 1) j).map (differential R D)).comap
      (LinearMap.ker (differential R D) ⊓ bracketPiece R D i j).subtype).map
        (relabelCycles R h i j).toLinearMap =
    ((bracketPiece R D' (i - 1) j).map (differential R D')).comap
      (LinearMap.ker (differential R D') ⊓ bracketPiece R D' i j).subtype := by
  ext z
  rw [Submodule.mem_comap, ← map_relabelEquiv_boundaries R h]
  have h1 := Submodule.mem_map_equiv (e := relabelEquiv R h) (x := z.1)
    ((bracketPiece R D (i - 1) j).map (differential R D))
  exact (Submodule.mem_map_equiv _).trans h1.symm

end Published.Khovanov
