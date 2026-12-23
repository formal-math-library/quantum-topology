import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Khovanov.LeeCube

/-!
# The alternating enhanced states of a planar diagram

An enhanced state of a diagram `D` (a state together with a label on each of its circles) is
*alternating* when at every crossing the two arcs of the smoothing carry different labels.  The
labels of such an enhanced state colour the darts of `D`, the colouring changes along both strands
at every crossing, and the state and the labels are recovered from the colouring and from the
labels of the components without crossings.  On a planar diagram this gives `2 ^ numComponentsB`
alternating enhanced states, which is the dimension of the homology of Lee's differential.

## Main results

* `Diagram.PD.alternatingEquiv`: alternating enhanced states are the colourings of the darts that
  are constant along arcs and change across every crossing, with a label for each component
  without crossings.
* `Diagram.PD.IsPlanar.card_alternating_states`: a planar diagram has `2 ^ numComponentsB`
  alternating enhanced states.
* `Diagram.PD.IsPlanar.finrank_lee_homology`: on a planar diagram the homology of a rational
  matrix of Lee's incidence numbers has dimension `2 ^ numComponentsB`.
-/

namespace Diagram

namespace PD

variable (D : PD)

namespace Alternating

/-- A circle through a dart is not a component without crossings. -/
theorem dartCircle_ne_inr (s : D.State) (d : D.Dart) (i : Fin D.loops) :
    D.dartCircle s d ≠ Sum.inr i :=
  Sum.inl_ne_inr

/-- A colouring of the darts that is constant along arcs and along the smoothing of a state is
constant on the circles of that state. -/
theorem eq_of_dartCircle_eq {s : D.State} {κ : D.Dart → Bool} (h1 : ∀ d, κ (D.edge d) = κ d)
    (h2 : ∀ d, κ (D.smooth s d) = κ d) {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') : κ d = κ d' := by
  rw [D.dartCircle_eq_iff, InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm)
    (a := D.smoothPerm s) D.edge_edge (D.smooth_involutive s)] at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (h1 x).symm
    · exact (h2 x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- A labelling of the circles of a state with prescribed values on the circles through the
darts, given by a colouring that is constant on these circles, and on the components without
crossings. -/
theorem exists_label (s : D.State) (κ : D.Dart → Bool)
    (hκ : ∀ d d', D.dartCircle s d = D.dartCircle s d' → κ d = κ d') (ℓ : Fin D.loops → Bool) :
    ∃ f : D.Circle s → Bool, (∀ d, f (D.dartCircle s d) = κ d) ∧ ∀ i, f (Sum.inr i) = ℓ i := by
  classical
  refine ⟨fun C => if h : ∃ d, D.dartCircle s d = C then κ (Classical.choose h)
    else if h' : ∃ i : Fin D.loops, (Sum.inr i : D.Circle s) = C then ℓ (Classical.choose h')
    else false, fun d => ?_, fun i => ?_⟩
  · have h : ∃ d', D.dartCircle s d' = D.dartCircle s d := ⟨d, rfl⟩
    exact (dif_pos h).trans (hκ _ _ (Classical.choose_spec h))
  · have h : ¬ ∃ d, D.dartCircle s d = Sum.inr i := fun ⟨d, hd⟩ => dartCircle_ne_inr D s d i hd
    have h' : ∃ j : Fin D.loops, (Sum.inr j : D.Circle s) = Sum.inr i := ⟨i, rfl⟩
    exact (dif_neg h).trans ((dif_pos h').trans
      (congrArg ℓ (Sum.inr_injective (Classical.choose_spec h'))))

/-- The four darts of a crossing: a colouring that is constant along the smoothing of a state and
differs at the darts `0` and `2` of a crossing changes across that crossing along both strands. -/
theorem opp_of_smooth {s : D.State} {κ : D.Dart → Bool} (h2 : ∀ d, κ (D.smooth s d) = κ d)
    (c : D.Crossing) (hc : κ (c, 0) ≠ κ (c, 2)) (i : ZMod 4) : κ (c, i + 2) = !κ (c, i) := by
  have key : ∀ f : ZMod 4 → Bool, f 0 ≠ f 2 →
      ((f 1 = f 0 ∧ f 3 = f 2) ∨ (f 3 = f 0 ∧ f 1 = f 2)) → ∀ i, f (i + 2) = !f i := by decide
  refine key (fun j => κ (c, j)) hc ?_ i
  have e1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have e2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
    rw [h, e1, Bool.not_not]
  by_cases h : D.isOver (c, 0) = s c
  · left
    have a1 : D.smooth s (c, 0) = (c, 1) := if_pos h
    have a2 : D.smooth s (c, 2) = (c, 3) := if_pos (e2.trans h)
    exact ⟨by rw [← a1]; exact h2 _, by rw [← a2]; exact h2 _⟩
  · right
    have a1 : D.smooth s (c, 0) = (c, 3) := if_neg h
    have a2 : D.smooth s (c, 2) = (c, 1) := if_neg (fun h' => h (e2.symm.trans h'))
    exact ⟨by rw [← a1]; exact h2 _, by rw [← a2]; exact h2 _⟩

/-- The smoothing at a crossing is recovered from a colouring that is constant along it and
changes across the crossing. -/
theorem state_eq_of_smooth {s : D.State} {κ : D.Dart → Bool} (h2 : ∀ d, κ (D.smooth s d) = κ d)
    (c : D.Crossing) (hc : κ (c, 3) = !κ (c, 1)) :
    s c = if κ (c, 1) = κ (c, 0) then D.isOver (c, 0) else !D.isOver (c, 0) := by
  by_cases h : D.isOver (c, 0) = s c
  · have a1 : D.smooth s (c, 0) = (c, 1) := if_pos h
    have a2 := h2 (c, 0)
    rw [a1] at a2
    rw [if_pos a2, h]
  · have a1 : D.smooth s (c, 0) = (c, 3) := if_neg h
    have a2 := h2 (c, 0)
    rw [a1, hc] at a2
    have a3 : ¬ κ (c, 1) = κ (c, 0) := by
      rw [← a2]
      cases κ (c, 1) <;> simp
    rw [if_neg a3]
    revert h
    cases D.isOver (c, 0) <;> cases s c <;> simp

/-- The state determined by a colouring of the darts: at each crossing, the smoothing that joins
the dart `0` to its neighbour of the same colour. -/
def stateOfColouring (κ : D.Dart → Bool) : D.State := fun c =>
  if κ (c, 1) = κ (c, 0) then D.isOver (c, 0) else !D.isOver (c, 0)

/-- A colouring that changes across every crossing is constant along the smoothing of its
state. -/
theorem smooth_stateOfColouring {κ : D.Dart → Bool} (h : ∀ d, κ (D.opp d) = !κ d) (d : D.Dart) :
    κ (D.smooth (stateOfColouring D κ) d) = κ d := by
  have key : ∀ (f o : ZMod 4 → Bool), (∀ j, o (j + 1) = !o j) → (∀ j, f (j + 2) = !f j) →
      ∀ i, f (if o i = (if f 1 = f 0 then o 0 else !o 0) then i + 1 else i - 1) = f i := by
    decide
  obtain ⟨c, i⟩ := d
  have h' := key (fun j => κ (c, j)) (fun j => D.isOver (c, j)) (D.isOver_rot c)
    (fun j => h (c, j)) i
  unfold smooth stateOfColouring
  by_cases hc : D.isOver (c, i) = if κ (c, 1) = κ (c, 0) then D.isOver (c, 0)
      else !D.isOver (c, 0)
  · rw [if_pos hc] at h' ⊢
    exact h'
  · rw [if_neg hc] at h' ⊢
    exact h'

end Alternating

open Alternating in
/-- The alternating enhanced states of a diagram are the colourings of the darts that are constant
along arcs and change across every crossing, together with a label for each component without
crossings: the colouring is the label of the circle through each dart. -/
noncomputable def alternatingEquiv :
    {x : Σ s : D.State, D.Circle s → Bool //
      ∀ c, x.2 (D.circleOf x.1 (D.edgeOf (c, 0))) ≠ x.2 (D.circleOf x.1 (D.edgeOf (c, 2)))} ≃
    {κ : D.Dart → Bool // (∀ d, κ (D.edge d) = κ d) ∧ ∀ d, κ (D.opp d) = !κ d} ×
      (Fin D.loops → Bool) := by
  refine Equiv.ofBijective (fun x => (⟨fun d => x.1.2 (D.dartCircle x.1.1 d), ?_, ?_⟩,
    fun i => x.1.2 (Sum.inr i))) ⟨?_, ?_⟩
  · intro d
    show x.1.2 (D.dartCircle x.1.1 (D.edge d)) = x.1.2 (D.dartCircle x.1.1 d)
    rw [D.dartCircle_edge]
  · rintro ⟨c, i⟩
    refine opp_of_smooth D (s := x.1.1) (κ := fun d => x.1.2 (D.dartCircle x.1.1 d))
      (fun d => ?_) c ?_ i
    · show x.1.2 (D.dartCircle x.1.1 (D.smooth x.1.1 d)) = x.1.2 (D.dartCircle x.1.1 d)
      rw [D.dartCircle_smooth]
    · exact x.2 c
  · -- the state and the labels are recovered from the colouring
    rintro ⟨⟨s, f⟩, hx⟩ ⟨⟨s', f'⟩, hy⟩ hxy
    have hκ : (fun d => f (D.dartCircle s d)) = fun d => f' (D.dartCircle s' d) :=
      congrArg (fun z => z.1.1) hxy
    have hℓ : (fun i : Fin D.loops => f (Sum.inr i)) = fun i => f' (Sum.inr i) :=
      congrArg (fun z => z.2) hxy
    have hs : s = s' := by
      funext c
      have o1 := opp_of_smooth D (s := s) (κ := fun d => f (D.dartCircle s d))
        (fun d => by
          show f (D.dartCircle s (D.smooth s d)) = f (D.dartCircle s d)
          rw [D.dartCircle_smooth]) c (hx c) 1
      have o2 := opp_of_smooth D (s := s') (κ := fun d => f' (D.dartCircle s' d))
        (fun d => by
          show f' (D.dartCircle s' (D.smooth s' d)) = f' (D.dartCircle s' d)
          rw [D.dartCircle_smooth]) c (hy c) 1
      have e1 := state_eq_of_smooth D (s := s) (κ := fun d => f (D.dartCircle s d))
        (fun d => by
          show f (D.dartCircle s (D.smooth s d)) = f (D.dartCircle s d)
          rw [D.dartCircle_smooth]) c o1
      have e2 := state_eq_of_smooth D (s := s') (κ := fun d => f' (D.dartCircle s' d))
        (fun d => by
          show f' (D.dartCircle s' (D.smooth s' d)) = f' (D.dartCircle s' d)
          rw [D.dartCircle_smooth]) c o2
      have k1 : f (D.dartCircle s (c, 1)) = f' (D.dartCircle s' (c, 1)) := congrFun hκ (c, 1)
      have k0 : f (D.dartCircle s (c, 0)) = f' (D.dartCircle s' (c, 0)) := congrFun hκ (c, 0)
      rw [e1, e2, k1, k0]
    subst hs
    have hf : f = f' := by
      funext C
      induction C using D.circle_cases with
      | dart d => exact congrFun hκ d
      | loop i => exact congrFun hℓ i
    subst hf
    rfl
  · -- every colouring comes from an alternating enhanced state
    rintro ⟨⟨κ, k1, k2⟩, ℓ⟩
    obtain ⟨f, f1, f2⟩ := exists_label D (stateOfColouring D κ) κ
      (fun d d' h => eq_of_dartCircle_eq D k1 (smooth_stateOfColouring D k2) h) ℓ
    refine ⟨⟨⟨stateOfColouring D κ, f⟩, fun c => ?_⟩, ?_⟩
    · show f (D.dartCircle _ (c, 0)) ≠ f (D.dartCircle _ (c, 2))
      rw [f1, f1]
      have h := k2 (c, 0)
      have h' : D.opp (c, 0) = (c, 2) := rfl
      rw [h'] at h
      rw [h]
      cases κ (c, 0) <;> simp
    · refine Prod.ext (Subtype.ext (funext fun d => f1 d)) (funext fun i => f2 i)

/-- **The alternating enhanced states of a planar diagram.** A planar diagram has
`2 ^ numComponentsB` enhanced states in which the two arcs of the smoothing at every crossing lie
on circles with different labels. -/
theorem IsPlanar.card_alternating_states {D : PD} (h : D.IsPlanar) :
    Fintype.card {x : Σ s : D.State, D.Circle s → Bool //
      ∀ c, x.2 (D.circleOf x.1 (D.edgeOf (c, 0))) ≠ x.2 (D.circleOf x.1 (D.edgeOf (c, 2)))} =
      2 ^ D.numComponentsB := by
  rw [Fintype.card_congr D.alternatingEquiv, Fintype.card_prod, h.card_alternating,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, numComponentsB, pow_add]

/-- **Lee's differential of a planar diagram squares to zero.** A rational matrix on the enhanced
states of a planar diagram whose entries are the incidence numbers of the cube of resolutions
for the multiplication and comultiplication of Lee's algebra squares to zero. -/
theorem IsPlanar.lee_mul_self {D : PD} (h : D.IsPlanar)
    [Fintype (Σ s : D.State, D.Circle s → Bool)]
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℚ)
    (hL : ∀ x y, L x y = (KhovanovB.CubeCommutes.cubeIncidence D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ)) :
    L * L = 0 :=
  KhovanovB.LeeCube.mul_self_eq_zero D.circleOf _ _ D.circleOf_surjective
    (fun s c hs => h.circleOf_merge_or_split s c hs) m Δ hm hΔ L hL

/-- **Lee's theorem for the cube of a planar diagram.** For a rational matrix `L` on the enhanced
states of a planar diagram whose entries are the incidence numbers of the cube of resolutions
for the multiplication and comultiplication of Lee's algebra, the homology `ker / im` of
`v ↦ v ᵥ* L` has dimension `2 ^ numComponentsB`. -/
theorem IsPlanar.finrank_lee_homology {D : PD} (h : D.IsPlanar)
    [Fintype (Σ s : D.State, D.Circle s → Bool)]
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (L : Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) ℚ)
    (hL : ∀ x y, L x y = (KhovanovB.CubeCommutes.cubeIncidence D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ)) :
    Module.finrank ℚ (LinearMap.ker L.vecMulLinear ⧸
      (LinearMap.range L.vecMulLinear).submoduleOf (LinearMap.ker L.vecMulLinear)) =
      2 ^ D.numComponentsB := by
  have e1 := KhovanovB.LeeCube.finrank_homology D.circleOf _ _ D.circleOf_surjective
    (fun s c hs => h.circleOf_merge_or_split s c hs) m Δ hm hΔ L hL
  have e2 := h.card_alternating_states
  rw [e1]
  have e3 : ∀ (T : Type) (i1 i2 : Fintype T), @Fintype.card T i1 = @Fintype.card T i2 := by
    intro T i1 i2
    rw [Subsingleton.elim i1 i2]
  exact (e3 _ _ _).trans e2

end PD

end Diagram
