/-
The reflection of the odd cube of a code along one colour of a checkerboard colouring.
-/
import Canon.Lemmas.Khovanov.Odd.PointReflection
import Canon.Lemmas.Khovanov.Odd.PointSigns
import Canon.Lemmas.Khovanov.Odd.SidePotential

/-!
# Reflection along a checkerboard colouring

Let `χ` be a checkerboard colouring of a planar code and `T` a union of components of its graph.
In each state the differences of adjacent circles split by the colour of the region that they
cross and by whether they cross it inside `T`.  Negating one sort and fixing the others gives an
involution of the vectors of every state, built here from the potentials
`Diagram.PD.IsSidePotential`.  These involutions fit together into a reflection at the crossings
of `T` on one side of the colouring; with all crossings this is the map that compares the two
conventions on ladybug configurations.

* `KhovanovOdd.exists_isReflection_sideOn`: the reflection exists.
* `KhovanovOdd.nonempty_homologyEquiv_sideFlipSign`: changing the signs of the merges on one
  side of the colouring within `T` keeps the homology.
* `KhovanovOdd.nonempty_homologyEquiv_checkerFlipSign`: changing the signs of the merges on one
  side of the colouring keeps the homology.
-/

namespace KhovanovOdd

open Diagram Function

variable {R : Type*} [CommRing R] {D : PD}

/-- Two linear functionals agree once they agree on the basis vectors. -/
theorem dual_ext_single {X : Type*} [Fintype X] [DecidableEq X] {φ ψ : Module.Dual R (X → R)}
    (h : ∀ x, φ (Pi.single x 1) = ψ (Pi.single x 1)) (v : X → R) : φ v = ψ v :=
  LinearMap.congr_fun (LinearMap.pi_ext' (f := φ) (g := ψ) fun x => LinearMap.ext_ring (h x)) v

/-- The indicator of a circle on a basis vector. -/
theorem circleIndicator_single {X A : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
    (f : X → A) (a : A) (x : X) :
    circleIndicator R f a (Pi.single x 1) = if f x = a then 1 else 0 := by
  simp only [circleIndicator, LinearMap.comp_apply, pushPoints_single, LinearMap.proj_apply]
  simp only [Pi.single_apply, eq_comm]

/-- A function on darts that is constant on arcs, as a function on arcs, zero on the components
without crossings. -/
noncomputable def arcFun (D : PD) (u : D.Dart → ℤ) : D.Edge → ℤ :=
  Sum.elim (fun q => u q.out) fun _ => 0

/-- The value of the function on arcs at the arc of a dart. -/
theorem arcFun_edgeOf {u : D.Dart → ℤ} (hu : ∀ d, u (D.edge d) = u d) (d : D.Dart) :
    arcFun D u (D.edgeOf d) = u d := by
  show u (Quotient.mk D.edgeSetoid d).out = u d
  rcases (D.edgeSetoid_iff _ _).1 (Quotient.mk_out (s := D.edgeSetoid) d) with e | e
  · rw [← e]
  · rw [← hu (Quotient.mk D.edgeSetoid d).out, ← e]

/-- A function on darts that is constant on circles gives one on arcs that is constant on
circles. -/
theorem arcFun_eq_of_circleOf {u : D.Dart → ℤ} {s : D.State}
    (hu : ∀ x y, D.dartCircle s x = D.dartCircle s y → u x = u y) {x y : D.Edge}
    (h : D.circleOf s x = D.circleOf s y) : arcFun D u x = arcFun D u y := by
  have he : ∀ d, u (D.edge d) = u d := fun d => hu _ _ (D.dartCircle_edge s d)
  induction x using PD.edge_cases with
  | dart d =>
    induction y using PD.edge_cases with
    | dart d' => rw [arcFun_edgeOf he, arcFun_edgeOf he]; exact hu _ _ h
    | loop i => exact absurd h Sum.inl_ne_inr
  | loop i =>
    induction y using PD.edge_cases with
    | dart d' => exact absurd h Sum.inr_ne_inl
    | loop j => rfl

/-- One arc on every circle. -/
noncomputable def circleArc (D : PD) (s : D.State) : D.Circle s → D.Edge :=
  surjInv (D.circleOf_surjective s)

/-- The chosen arc lies on its circle. -/
theorem circleOf_circleArc (s : D.State) (C : D.Circle s) :
    D.circleOf s (circleArc D s C) = C :=
  surjInv_eq (D.circleOf_surjective s) C

variable (R) in
/-- The vectors `e x - 2 ∑ U C x • e C` for coefficients `U` on the circles of a state. -/
noncomputable def reflectAlong (s : D.State) (U : D.Circle s → D.Edge → ℤ) :
    (D.Edge → R) →ₗ[R] (D.Edge → R) :=
  Fintype.linearCombination R fun x =>
    Pi.single x 1 - (2 : R) • ∑ C, (U C x : R) • Pi.single (circleArc D s C) 1

/-- The value of the reflection on a basis vector. -/
theorem reflectAlong_single (s : D.State) (U : D.Circle s → D.Edge → ℤ) (x : D.Edge) :
    reflectAlong R s U (Pi.single x 1) =
      Pi.single x 1 - (2 : R) • ∑ C, (U C x : R) • Pi.single (circleArc D s C) 1 := by
  rw [reflectAlong, Fintype.linearCombination_apply_single, one_smul]

/-- The components of a reflected basis vector on the circles of a state `t`. -/
theorem circleIndicator_reflectAlong (s t : D.State) (U : D.Circle s → D.Edge → ℤ) (x : D.Edge)
    (a : D.Circle t) :
    circleIndicator R (D.circleOf t) a (reflectAlong R s U (Pi.single x 1)) =
      (if D.circleOf t x = a then 1 else 0) -
        2 * ((∑ C, U C x * if D.circleOf t (circleArc D s C) = a then 1 else 0 : ℤ) : R) := by
  simp only [reflectAlong_single, map_sub, map_smul, map_sum, circleIndicator_single, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → R), Int.cast_one, Int.cast_zero]

/-- **A reflection along a checkerboard colouring exists**, on every union of components. -/
theorem exists_isReflection_sideOn {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    {T : Finset D.Crossing} (hT : ∀ Z, IsCheckerCycle D χ Z → IsCheckerCycle D χ (Z ∩ T))
    (k : D.Crossing → ZMod 4) :
    ∃ L, IsReflection R D.circleOf (tailMark D k) (headMark D k) (sideOn D χ T) L := by
  classical
  choose U hU _ using fun (s : D.State) (C : D.Circle s) =>
    PD.existsUnique_sidePotential h1 h2 hT s (fun d => if D.dartCircle s d = C then 1 else 0)
      fun x y h => if_congr (by rw [h]) rfl rfl
  -- potentials are constant on the circles
  have hc : ∀ s C x y, D.dartCircle s x = D.dartCircle s y → U s C x = U s C y := fun s C x y h =>
    (hU s C).const x y (PD.regionSetoid_of_dartCircle h)
  have he : ∀ s C d, U s C (D.edge d) = U s C d := fun s C d => hc s C _ _ (D.dartCircle_edge s d)
  have ha : ∀ s C x y, D.circleOf s x = D.circleOf s y →
      arcFun D (U s C) x = arcFun D (U s C) y := fun s C x y h => arcFun_eq_of_circleOf (hc s C) h
  -- a function on the circles is decomposed by the potentials
  have hexp : ∀ (s : D.State) (a : D.Circle s → ℤ) (u : D.Dart → ℤ),
      D.IsSidePotential χ T s (fun d => a (D.dartCircle s d)) u →
        ∀ d, ∑ C, a C * U s C d = u d := by
    intro s a u hu d
    have h := PD.IsSidePotential.sum (S := Finset.univ) a fun C _ => hU s C
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    obtain ⟨v, -, hv⟩ := PD.existsUnique_sidePotential h1 h2 hT s (fun d => a (D.dartCircle s d))
      fun x y e => by rw [e]
    exact congrFun ((hv _ h).trans (hv _ hu).symm) d
  let L : D.State → (D.Edge → R) →ₗ[R] (D.Edge → R) := fun s =>
    reflectAlong R s fun C => arcFun D (U s C)
  have hown : ∀ s x a, circleIndicator R (D.circleOf s) a (L s (Pi.single x 1)) =
      (if D.circleOf s x = a then 1 else 0) - 2 * (arcFun D (U s a) x : R) := by
    intro s x a
    simp only [L, circleIndicator_reflectAlong, circleOf_circleArc, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- along an edge the coarser circles see the same map
  have hcoarse : ∀ (t : D.State) (c : D.Crossing), D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2) →
      ∀ v (a : D.Circle (update t c (!t c))),
        circleIndicator R (D.circleOf (update t c (!t c))) a (L (update t c (!t c)) v) =
          circleIndicator R (D.circleOf (update t c (!t c))) a (L t v) := by
    intro t c hne
    set t' := update t c (!t c) with ht'
    intro v a
    have hfine : ∀ x y, D.dartCircle t x = D.dartCircle t y → D.dartCircle t' x = D.dartCircle t' y :=
      fun x y h => (PD.dartCircle_flip_iff hne x y).2 (Or.inl h)
    have hfineX : ∀ x y, D.circleOf t x = D.circleOf t y → D.circleOf t' x = D.circleOf t' y :=
      fun x y h => KhovanovB.CubeCommutes.Refines.of_fine_eq
        ((PD.mergeOrSplit_flip t c).merge hne) h
    have hR : ∀ {ψ : D.Dart → Bool}, D.regionSetoid ψ t ≤ D.regionSetoid ψ t' :=
      fun {ψ} => PD.regionSetoid_le_flip (χ := ψ) hne
    have key : ∀ x, ∑ C, (if D.circleOf t' (circleArc D t C) = a then 1 else 0) *
        arcFun D (U t C) x = arcFun D (U t' a) x := by
      intro x
      induction x using PD.edge_cases with
      | dart d =>
        simp only [arcFun_edgeOf (he _ _)]
        refine hexp t _ _ ?_ d
        have e : ∀ x, D.circleOf t' (circleArc D t (D.dartCircle t x)) = D.dartCircle t' x :=
          fun x => hfineX _ (D.edgeOf x) (circleOf_circleArc t _)
        simp only [e]
        exact (hU t' a).of_le hR hR
      | loop i => simp [arcFun]
    refine dual_ext_single (φ := circleIndicator R _ a ∘ₗ L t') (ψ := circleIndicator R _ a ∘ₗ L t)
      (fun x => ?_) v
    simp only [LinearMap.comp_apply, hown]
    simp only [L, circleIndicator_reflectAlong]
    rw [← key x]
    simp only [mul_comm (arcFun D (U t _) x)]
  refine ⟨L, ⟨fun s x y h => ?_, fun s v a => ?_, fun s c hs hne v a => ?_,
    fun s c hs he' v a => ?_, fun s c hs he' a => ?_⟩⟩
  · have e : ∀ C, arcFun D (U s C) x = arcFun D (U s C) y := fun C => ha s C x y h
    simp only [pointDiff, map_sub, L, reflectAlong_single, e]
    abel
  · refine dual_ext_single (φ := circleIndicator R _ a ∘ₗ (L s ∘ₗ L s))
      (ψ := circleIndicator R _ a) (fun x => ?_) v
    have hid : ∑ C, arcFun D (U s a) (circleArc D s C) * arcFun D (U s C) x =
        arcFun D (U s a) x := by
      induction x using PD.edge_cases with
      | dart d =>
        simp only [arcFun_edgeOf (he _ _)]
        refine hexp s _ _ ?_ d
        have e : ∀ x, arcFun D (U s a) (circleArc D s (D.dartCircle s x)) = U s a x := fun x =>
          (ha s a _ (D.edgeOf x) (circleOf_circleArc s _)).trans (arcFun_edgeOf (he _ _) x)
        simp only [e]
        exact (hU s a).self
      | loop i => simp [arcFun]
    have hcast := congrArg (Int.cast : ℤ → R) hid
    push_cast at hcast
    show circleIndicator R (D.circleOf s) a (L s (L s (Pi.single x 1))) = _
    conv_lhs => rw [show L s (Pi.single x 1) = _ from reflectAlong_single s _ x]
    simp only [map_sub, map_smul, map_sum, hown, circleOf_circleArc, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, circleIndicator_single]
    simp only [mul_left_comm _ (2 : R), ← Finset.mul_sum]
    simp only [mul_comm (arcFun D (U s _) x : R)]
    rw [hcast]
    ring
  · have hne' : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := fun e =>
      hne ((D.dartCircle_opp_iff_zero s c (k c)).2 e)
    have e := hcoarse s c hne'
    rw [hs, Bool.not_false] at e
    exact e v a
  · set t := update s c true with ht
    have e0 : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) :=
      (D.dartCircle_opp_iff_zero s c (k c)).1 he'
    have hne' : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2) := by
      have := PD.dartCircle_flip_ne e0
      rwa [hs, Bool.not_false] at this
    have hb : update t c (!t c) = s := by
      rw [ht, update_self, update_idem, update_eq_self_iff, hs, Bool.not_true]
    have e := hcoarse t c hne'
    rw [hb] at e
    exact (e v a).symm
  · have hp : ∀ {ψ : D.Dart → Bool}, D.checkerState ψ c = false →
        D.regionSetoid ψ (update s c true) (c, k c) (c, k c + 2) := by
      intro ψ hψ
      have e := PD.regionSetoid_update (χ := ψ) (t := s) (hs.trans hψ.symm) (k c)
      rw [hψ, Bool.not_false] at e
      rw [e]
      exact (le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _)
    have hval : U (update s c true) a (c, k c) - U (update s c true) a (c, k c + 2) =
        if sideOn D χ T c then
        (if D.dartCircle (update s c true) (c, k c) = a then 1 else 0) -
          (if D.dartCircle (update s c true) (c, k c + 2) = a then 1 else 0) else 0 := by
      have pair : ∀ g : D.Dart → ℤ, (∀ x y, D.dartCircle (D.checkerState χ) x =
            D.dartCircle (D.checkerState χ) y → g x = g y) →
          g (c, 0) = g (c, 2) → g (c, k c) = g (c, k c + 2) := fun g hg e => by
        rcases D.dartCircle_pair_zero (D.checkerState χ) c (k c) with ⟨p, q⟩ | ⟨p, q⟩
        · rw [hg _ _ p, hg _ _ q, e]
        · rw [hg _ _ p, hg _ _ q, e]
      have huσ := fun x y h => (hU (update s c true) a).const x y (regionSetoid_of_checkerCircle _ h)
      by_cases hcT : c ∈ T
      · obtain ⟨w, hw, hwu⟩ := (hU (update s c true) a).on
        have hdiff := pair (fun x => w x - U (update s c true) a x)
          (fun x y h => by rw [hw.const x y (regionSetoid_of_checkerCircle _ h), huσ x y h])
          (hwu c hcT)
        cases hσ : D.checkerState χ c
        · rw [if_neg (by simp [sideOn, hσ]), (hU (update s c true) a).const _ _ (hp hσ), sub_self]
        · rw [if_pos (by simp [sideOn, hσ, hcT])]
          have r := hw.rest _ _ (hp (ψ := D.oppColouring χ) (by
            rw [PD.checkerState_oppColouring, PD.compState, hσ, Bool.not_true]))
          linear_combination -r - hdiff
      · rw [if_neg (by simp [sideOn, hcT]), pair _ huσ ((hU (update s c true) a).off c hcT), sub_self]
    have hval' := congrArg (Int.cast : ℤ → R) hval
    simp only [pointDiff, map_sub, hown, circleIndicator_single, tailMark, headMark,
      arcFun_edgeOf (he _ _), PD.circleOf_edgeOf]
    cases hσ : sideOn D χ T c <;> rw [hσ] at hval'
    · simp only [Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_zero] at hval'
      simp only [Bool.false_eq_true, if_false, Int.cast_one, one_mul]
      linear_combination (-2 : R) * hval'
    · simp only [if_true, Int.cast_sub, apply_ite (Int.cast : ℤ → R), Int.cast_one,
        Int.cast_zero] at hval'
      simp only [if_true, Int.cast_neg, Int.cast_one]
      by_cases P : D.dartCircle (update s c true) (c, k c) = a <;>
        by_cases Q : D.dartCircle (update s c true) (c, k c + 2) = a <;>
        simp only [P, Q, if_true, if_false] at hval' ⊢ <;>
        linear_combination (-2 : R) * hval'

/-- **Changing the signs of the merges on one side of a checkerboard colouring keeps the
homology** of the cube on the arcs, also on a union of components alone. -/
theorem nonempty_homologyEquiv_sideFlipSign {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    {T : Finset D.Crossing} (hT : ∀ Z, IsCheckerCycle D χ Z → IsCheckerCycle D χ (Z ∩ T))
    (k : D.Crossing → ZMod 4) {ε ε' : D.State → D.Crossing → ℤˣ}
    (hε : IsOddSign R D.circleOf (tailMark D k) (headMark D k) ε)
    (hε' : IsOddSign R D.circleOf (tailMark D k) (headMark D k) ε')
    (hsign : ∀ s c, s c = false → ε' s c = ε s c * flipSign D (sideOn D χ T) s c) (i j : ℤ) :
    Nonempty ((circleCube (isPointCube_marks D k) D.circleOf_surjective hε j).Homology i ≃ₗ[R]
      (circleCube (isPointCube_marks D k) D.circleOf_surjective hε' j).Homology i) := by
  obtain ⟨L, hL⟩ := exists_isReflection_sideOn (R := R) h1 h2 hT k
  refine hL.nonempty_homologyEquiv _ _ hε hε' (fun s c hs => ?_) i j
  rw [hsign s c hs, flipSign]
  refine congrArg _ (if_congr (and_congr Iff.rfl ?_) rfl rfl)
  exact not_congr (D.dartCircle_opp_iff_zero s c (k c)).symm

/-- Changing the signs of the merges on one whole side of a checkerboard colouring keeps the
homology. -/
theorem nonempty_homologyEquiv_checkerFlipSign {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (k : D.Crossing → ZMod 4) {ε ε' : D.State → D.Crossing → ℤˣ}
    (hε : IsOddSign R D.circleOf (tailMark D k) (headMark D k) ε)
    (hε' : IsOddSign R D.circleOf (tailMark D k) (headMark D k) ε')
    (hsign : ∀ s c, s c = false → ε' s c = ε s c * flipSign D (D.checkerState χ) s c) (i j : ℤ) :
    Nonempty ((circleCube (isPointCube_marks D k) D.circleOf_surjective hε j).Homology i ≃ₗ[R]
      (circleCube (isPointCube_marks D k) D.circleOf_surjective hε' j).Homology i) := by
  have e : sideOn D χ Finset.univ = D.checkerState χ := funext fun c => by simp [sideOn]
  exact nonempty_homologyEquiv_sideFlipSign h1 h2 (T := Finset.univ)
    (fun Z hZ => by rwa [Finset.inter_univ]) k hε hε' (by rwa [e]) i j

end KhovanovOdd
