/-
The cubes of resolutions of the two diagrams of a third Reidemeister move.
-/
import Canon.Lemmas.KhovanovR3.FlipPair
import Canon.Lemmas.KhovanovR3.TriangleReduced
import Canon.Lemmas.KhovanovR3.TriangleFlip
import Canon.Lemmas.KhovanovR3.SwapSign
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.MatchingFiltration

/-!
# The cubes of the two diagrams of a third Reidemeister move

Let the planar diagram `D'` be the planar diagram `D` with a strand moved across a triangular
face (`KhovanovR3.IsFlipVia`).  This file assembles the comparison of the cubes of resolutions
of `D` and `D'`: the generators of each cube are matched in pairs at the triangle
(`KhovanovR3.IsTriangleMatching`), and the matrices left on the remaining generators after
cancelling the pairs agree up to signs.

## Degrees

A generator over a state with a small circle (`KhovanovR3.SmallLift`) has the circles of the
generator below it and one more, the small circle.  Hence a sum over its circles is the sum for
the generator below plus the term of the small circle (`KhovanovR3.SmallLift.sum_label`), and
the two generators of each matched pair of a triangle have the same degree
(`KhovanovR3.IsTriangleMatching.qDegree_matched`): splitting the small circle off with the label
`true` adds a circle labelled `true` and a crossing smoothed by `1`; merging the small circle
labelled `false` removes a circle labelled `false` and adds a crossing smoothed by `1`.
Generators of two cubes that correspond along a common set of points (`KhovanovR3.GenMatches`)
have the same circles with the same labels (`KhovanovR3.GenMatches.sum_label`), hence the same
degree when their states smooth the same number of crossings by `1`
(`KhovanovR3.GenMatches.qDegree_eq`).

## Signs

The comparison of two cubes with a triangle (`KhovanovR3.IsTrianglePair.exists_matchings`) is
stated for the signs of the second cube obtained from those of the first by exchanging two
crossings.  Any two systems of signs differ by signs of the states
(`KhovanovR3.exists_gauge_of_antisymm`), which rescales the incidence numbers
(`ReidemeisterII.IsCubeIncidence.gauge`, `ReidemeisterII.IsCubeIncidence.congr_sgn`) and the
matrix left after the cancellation (`KhovanovR3.redMatrix_gauge`); this gives the comparison for
arbitrary signs on the second cube (`KhovanovR3.IsTrianglePair.exists_matchings_of_antisymm`).

## Main results

* `KhovanovR3.exists_matchings_of_isFlipVia_flip`, for structure constants in any commutative
  ring, and `KhovanovR3.exists_cube_matchings_of_isFlipVia_flip`, for integers: the matchings of
  the cubes of `D` and `D'`, in the form in which the cancellation of matched pairs consumes
  them, together with their compatibility with the changes of the labels of the circles through
  the arcs off the triangle.
* `KhovanovR3.exists_cube_matchings_of_isFlipVia`: the matchings alone.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace Diagram

section Sum

variable {ι X : Type*} {Circ : (ι → Bool) → Type*} {circ : ∀ s, X → Circ s} {W : Set X}
  [∀ s, Fintype (Circ s)]

/-- **Sums over the circles of a lift with a small circle.**  If the generator `F` lies over a
state in which the points of `W` form a circle labelled `v`, and agrees away from `W` with the
generator `C` over a state in which this circle is absorbed, then the sum of the weights of the
labels of `F` is the sum for `C` plus the weight of `v`. -/
theorem SmallLift.sum_label {M : Type*} [AddCommMonoid M] (hsurj : ∀ s, Surjective (circ s))
    {v : Bool} {C F : Gen Circ} (hA : Absorbs (circ F.1) (circ C.1) W) (hW : W.Nonempty)
    (h : SmallLift circ W v C F) (w : Bool → M) :
    ∑ c : Circ F.1, w (F.2 c) = ∑ c : Circ C.1, w (C.2 c) + w v := by
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨Z, hZ, hZabs⟩ := hA.absorb
  rw [← h.1 w₀ hw₀]
  refine sum_label_of_spectator (hsurj C.1) (hsurj F.1) hw₀ hA.small
    (fun x hx y hy => (hA.same x hx y hy).symm) (fun x => ?_) (fun c => w (C.2 c))
    (fun c => w (F.2 c)) (fun x hx => by rw [h.2 x hx])
  by_cases hx : x ∈ W
  · exact ⟨Z, hZ, (hZabs x hx).symm⟩
  · exact ⟨x, hx, rfl⟩

omit [∀ s, Fintype (Circ s)] in
/-- The circles of a state are the circles through the common points of a matching. -/
theorem Matches.surjective_comp {Y X' A A' : Type*} {φ : Y → X} {φ' : Y → X'} {f : X → A}
    {f' : X' → A'} (h : Matches φ φ' f f') (hf : Surjective f) : Surjective (f ∘ φ) := by
  intro C
  obtain ⟨x, rfl⟩ := hf C
  obtain ⟨y, hy⟩ := h.cover x
  exact ⟨y, hy.symm⟩

/-- **Sums over the circles of corresponding generators.**  Two generators of two cubes of
circles that correspond along a common set of points (`KhovanovR3.GenMatches`) have the same
circles with the same labels, hence the same sum of the weights of their labels. -/
theorem GenMatches.sum_label {ι' X' Y : Type*} {Circ' : (ι' → Bool) → Type*}
    [∀ s, Fintype (Circ' s)] {circ' : ∀ s, X' → Circ' s} {φ : Y → X} {φ' : Y → X'}
    {M : Type*} [AddCommMonoid M] (hsurj : ∀ s, Surjective (circ s))
    (hsurj' : ∀ s, Surjective (circ' s)) {x : Gen Circ} {x' : Gen Circ'}
    (h : GenMatches φ φ' circ circ' x x') (w : Bool → M) :
    ∑ c : Circ' x'.1, w (x'.2 c) = ∑ c : Circ x.1, w (x.2 c) :=
  sum_label_of_same (h.1.surjective_comp (hsurj x.1)) (h.1.symm.surjective_comp (hsurj' x'.1))
    (fun y₁ y₂ => (h.1.iff y₁ y₂).symm) (fun c => w (x.2 c)) (fun c => w (x'.2 c))
    (fun y => by rw [comp_apply, comp_apply, h.2 y])

end Sum

section Degree

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*} {circ : ∀ s, X → Circ s}
  {p q : Fin n → X} {k₁ k₂ k₃ : Fin n} {b₃ : Bool} {W : Set X} [∀ s, Fintype (Circ s)]
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}

/-- **The two generators of a matched pair have the same degree.**  For a pair of the first
matching the target has one more circle, labelled `true`, and one more crossing smoothed by `1`
than the source; for a pair of the second matching the source has one more circle, labelled
`false`, and one crossing less smoothed by `1` than the target. -/
theorem IsTriangleMatching.qDegree_matched (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (k : Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) :
    CubeDegree.qDegree (e (Sum.inl k)) = CubeDegree.qDegree (e (Sum.inr (Sum.inl k))) := by
  rcases k with T | T
  · obtain ⟨hF, hL⟩ := hM.srcLift T
    rw [hM.src T]
    have hA : Absorbs (circ (e (Sum.inr (Sum.inl (Sum.inl T)))).1) (circ T.1.1) W := by
      rw [hF]
      exact hT.absorbs₁ T.2.1 T.2.2.1 T.2.2.2
    have h1 := hL.sum_label hT.surj hA hT.nonempty (fun b : Bool => if b then (-1 : ℤ) else 1)
    have h2 := CubeDegree.height_of_update (x := T.1) T.2.1 hF
    simp only [if_true] at h1
    unfold CubeDegree.qDegree CubeDegree.labelSum
    beta_reduce
    rw [h1, h2]
    ring
  · obtain ⟨hG, hK⟩ := hM.tgtLift T
    obtain ⟨h1, h2, h3⟩ := hM.tgtLift_state hT T
    rw [hM.tgt T]
    have hTs : T.1.1 = update (e (Sum.inl (Sum.inr T))).1 k₂ true := by
      rw [hG]
      exact (update_update_of_eq T.2.2.1 false).symm
    have hA : Absorbs (circ (e (Sum.inl (Sum.inr T))).1) (circ T.1.1) W := by
      rw [hTs]
      exact hT.absorbs₂ h1 h2 h3
    have h4 := hK.sum_label hT.surj hA hT.nonempty (fun b : Bool => if b then (-1 : ℤ) else 1)
    have h5 := CubeDegree.height_of_update (x := e (Sum.inl (Sum.inr T))) (y := T.1) h2 hTs
    simp only [Bool.false_eq_true, if_false] at h4
    unfold CubeDegree.qDegree CubeDegree.labelSum
    beta_reduce
    rw [h4, h5]
    ring

/-- **Corresponding generators over states of the same height have the same degree.** -/
theorem GenMatches.qDegree_eq {n' : ℕ} {X' Y : Type*} {Circ' : (Fin n' → Bool) → Type*}
    [∀ s, Fintype (Circ' s)] {circ' : ∀ s, X' → Circ' s} {φ : Y → X} {φ' : Y → X'}
    (hsurj : ∀ s, Surjective (circ s)) (hsurj' : ∀ s, Surjective (circ' s)) {x : Gen Circ}
    {x' : Gen Circ'} (h : GenMatches φ φ' circ circ' x x')
    (hh : CubeDegree.height x' = CubeDegree.height x) :
    CubeDegree.qDegree x' = CubeDegree.qDegree x := by
  have h1 := h.sum_label hsurj hsurj' (fun b : Bool => if b then (-1 : ℤ) else 1)
  unfold CubeDegree.qDegree CubeDegree.labelSum
  rw [h1, hh]

end Degree

section Gauge

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {Λ : Type*} [CommRing Λ]
  {m Δ : Bool → Bool → Bool → Λ} {sgn sgn' : (ι → Bool) → ι → Λ} {inc : Gen Circ → Gen Circ → Λ}

/-- An incidence function of a cube only involves the signs of the edges of the cube: two
systems of signs that agree on the edges have the same incidence functions. -/
theorem _root_.ReidemeisterII.IsCubeIncidence.congr_sgn (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (h : ∀ s c, s c = false → sgn' s c = sgn s c) : IsCubeIncidence circ p q m Δ sgn' inc where
  support := hI.support
  of_not_agree := hI.of_not_agree
  split x y c hc hy hag hpq := by
    rw [h x.1 c hc]
    exact hI.split x y c hc hy hag hpq
  merge x y c hc hy hag hpq := by
    rw [h x.1 c hc]
    exact hI.merge x y c hc hy hag hpq

omit [DecidableEq ι] in
/-- **The reduced matrix of rescaled incidence numbers.**  Multiplying the incidence numbers by
a sign `η s` at each of their two states multiplies the matrix left after cancelling the matched
pairs by the signs of its two states. -/
theorem redMatrix_gauge {K R : Type*} [Fintype K] (inc : Gen Circ → Gen Circ → Λ)
    (η : (ι → Bool) → Λ) (hη : ∀ s, η s * η s = 1) (e : K ⊕ K ⊕ R ≃ Gen Circ)
    (w w' : Gen Circ) :
    redMatrix (fun x y => η x.1 * inc x y * η y.1) e w w' =
      η w.1 * redMatrix inc e w w' * η w'.1 := by
  unfold redMatrix zig
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (η w.1 * η w'.1 * inc w (e (Sum.inr (Sum.inl k))) *
    inc (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) * inc (e (Sum.inl k)) w') *
    (η (e (Sum.inl k)).1 * η (e (Sum.inl k)).1 * hη (e (Sum.inr (Sum.inl k))).1 +
      hη (e (Sum.inl k)).1)

end Gauge

section Height

variable {n : ℕ} {Circ Circ' : (Fin n → Bool) → Type*}

/-- Exchanging the resolutions of two crossings does not change the number of crossings resolved
by `1`. -/
theorem height_eq_of_comp_swap {x : Gen Circ} {y : Gen Circ'} (k₁ k₂ : Fin n)
    (h : y.1 = x.1 ∘ Equiv.swap k₁ k₂) : CubeDegree.height y = CubeDegree.height x := by
  unfold CubeDegree.height
  congr 1
  rw [h]
  refine Finset.card_bij (fun k _ => Equiv.swap k₁ k₂ k) ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k _ k' _ hkk'
    exact (Equiv.swap k₁ k₂).injective hkk'
  · intro k hk
    exact ⟨Equiv.swap k₁ k₂ k, by simpa using hk, by simp⟩

end Height

section Pair

variable {n : ℕ} {X X' Y : Type*} [Fintype X] [Fintype X'] {Circ Circ' : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n → X'}
  {k₁ k₂ k₃ : Fin n} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {Λ : Type*} [CommRing Λ] {m Δ : Bool → Bool → Bool → Λ} {inc : Gen Circ → Gen Circ → Λ}
  {inc' : Gen Circ' → Gen Circ' → Λ}

/-- **The matchings of a pair of cubes with a triangle, for any signs on the second cube.**  Let
two cubes of circles be related as the two sides of the third Reidemeister move
(`KhovanovR3.IsTrianglePair`), the first with the standard signs of its edges and the second
with any signs of square one whose two products around every square are opposite.  Then the
generators of both cubes are matched in pairs, the remaining generators of the two cubes
correspond bijectively, and the matrices left after cancelling the pairs agree up to a sign at
each remaining generator, which depends only on its state. -/
theorem IsTrianglePair.exists_matchings_of_antisymm [Fintype (Gen Circ)] [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    {sgn' : (Fin n → Bool) → Fin n → ℤ} (hsq' : ∀ s c, sgn' s c * sgn' s c = 1)
    (hanti' : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn' s c * sgn' (update s c true) c' = -(sgn' s c' * sgn' (update s c' true) c))
    (hI : IsCubeIncidence circ p q m Δ (fun s c => (CubeCommutes.edgeSign s c : Λ)) inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ (fun s c => (sgn' s c : Λ)) inc') :
    ∃ (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
        (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ)
      (e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
        (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ')
      (β : Rest Circ k₁ k₂ k₃ b₃ ≃ Rest Circ' k₁ k₂ k₃ b₃) (u : Rest Circ k₁ k₂ k₃ b₃ → ℤ),
      IsTriangleMatching circ k₁ k₂ k₃ b₃ W e ∧ IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e' ∧
      (∀ w, u w * u w = 1) ∧ (∀ w, GenMatches φ φ' circ circ' w.1 (β w).1) ∧
      (∀ w, (β w).1.1 = if w.1.1 k₃ = b₃ then w.1.1 else w.1.1 ∘ Equiv.swap k₁ k₂) ∧
      (∀ w w', redMatrix inc' e' (β w).1 (β w').1 =
        (u w : Λ) * (u w' : Λ) * redMatrix inc e w.1 w'.1) ∧
      ∀ w w', w.1.1 = w'.1.1 → u w = u w' := by
  obtain ⟨η, hη, hg⟩ := exists_gauge_of_antisymm sgn' (swapSign k₁ k₂) hsq' hanti'
    (swapSign_mul_self k₁ k₂) (swapSign_antisymm k₁ k₂)
  have hI'' : IsCubeIncidence circ' p' q' m Δ
      (fun s c =>
        ((CubeCommutes.edgeSign (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) : ℤ) : Λ))
      (fun x y => (η x.1 : Λ) * inc' x y * (η y.1 : Λ)) :=
    (hI'.gauge fun s => (η s : Λ)).congr_sgn fun s c hc => by
      rw [← Int.cast_mul, ← Int.cast_mul]
      congr 1
      show swapSign k₁ k₂ s c = η s * sgn' s c * η (update s c true)
      rw [hg s c hc]
      linear_combination (-(swapSign k₁ k₂ s c)) *
        (η (update s c true) * η (update s c true) * hη s + hη (update s c true))
  have hηL : ∀ s, (η s : Λ) * (η s : Λ) = 1 := fun s => by
    rw [← Int.cast_mul, hη, Int.cast_one]
  obtain ⟨e, e', β, u, hM, hM', hu, hβ, hβst, hred, hust⟩ := hP.exists_matchings hm hΔ hU
    CubeRelabel.edgeSign_mul_self
    (fun s _ _ hne hc hc' => CubeCommutes.edgeSign_antisymm s hne hc hc') hI hI''
  refine ⟨e, e', β, fun w => u w * η (β w).1.1, hM, hM', fun w => ?_, hβ, hβst, fun w w' => ?_,
    fun w w' hww => ?_⟩
  · linear_combination (η (β w).1.1 * η (β w).1.1) * hu w + hη (β w).1.1
  · have h1 := hred w w'
    rw [redMatrix_gauge inc' (fun s => (η s : Λ)) hηL e'] at h1
    push_cast
    linear_combination ((η (β w).1.1 : Λ) * (η (β w').1.1 : Λ)) * h1 -
      redMatrix inc' e' (β w).1 (β w').1 *
        ((η (β w').1.1 : Λ) * (η (β w').1.1 : Λ) * hηL (β w).1.1 + hηL (β w').1.1)
  · have h1 : (β w).1.1 = (β w').1.1 := by rw [hβst w, hβst w', hww]
    show u w * η (β w).1.1 = u w' * η (β w').1.1
    rw [hust w w' hww, h1]

end Pair

section Flip


variable {D D' : PD} {a b c : D.Dart} {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- Unless the three corner darts of a triangle all lie on overcrossing strands or all on
undercrossing strands, the corners can be listed so that the corner dart of the first lies on
the overcrossing strand and the corner dart of the second on the undercrossing strand. -/
theorem exists_corners (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) :
    ∃ x₁ x₂ x₃ : Fin 3, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      D.isOver (corner a b c x₁) = true ∧ D.isOver (corner a b c x₂) = false := by
  cases ha : D.isOver a <;> cases hb : D.isOver b <;> cases hc : D.isOver c
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hov
  · exact ⟨2, 0, 1, by decide, by decide, by decide, hc, ha⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, hb, ha⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, hb, ha⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, ha, hb⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, ha, hb⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, ha, hc⟩
  · exact absurd ⟨ha.trans hb.symm, hb.trans hc.symm⟩ hov

/-- **The cubes of the two sides of a third Reidemeister move, over any ring.**  For any
incidence functions of the two cubes with the standard signs and symmetric structure constants
with a unit and a counit in a commutative ring, some generators of each cube are matched in
pairs joined by signs, with no incidence between different pairs and with equal degrees, and
the matrices left on the remaining generators agree up to signs, heights and degrees agreeing.
Changing the label of a circle through an arc off the triangle respects the matchings. -/
theorem exists_matchings_of_isFlipVia_flip (h : IsTriangle D a b c)
    (hF : IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    {Λ : Type*} [CommRing Λ] {m Δ : Bool → Bool → Bool → Λ} (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    {inc : (Σ s : D.State, D.Circle s → Bool) → (Σ s : D.State, D.Circle s → Bool) → Λ}
    {inc' : (Σ s : D'.State, D'.Circle s → Bool) → (Σ s : D'.State, D'.Circle s → Bool) → Λ}
    (hI : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ
      (fun s c => (CubeCommutes.edgeSign s c : Λ)) inc)
    (hI₂ : IsCubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) m Δ
      (fun s c => (CubeCommutes.edgeSign s c : Λ)) inc') :
    ∃ (K K' Wt : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype K')
      (_ : DecidableEq K') (_ : Fintype Wt)
      (e₁ : K ⊕ K ⊕ Wt ≃ Σ s : D.State, D.Circle s → Bool)
      (e₂ : K' ⊕ K' ⊕ Wt ≃ Σ s : D'.State, D'.Circle s → Bool)
      (ε : K → ℤ) (ε' : K' → ℤ) (u : Wt → ℤ),
      (∀ k, ε k * ε k = 1) ∧ (∀ k, ε' k * ε' k = 1) ∧ (∀ w, u w * u w = 1) ∧
      (∀ k k', inc (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inl k'))) =
        if k = k' then (ε k : Λ) else 0) ∧
      (∀ k k', inc' (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inl k'))) =
        if k = k' then (ε' k : Λ) else 0) ∧
      (∀ w w', (u w : Λ) * (inc (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inr w'))) -
          ∑ k, inc (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inl k))) * (ε k : Λ) *
            inc (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inr w')))) =
        (inc' (e₂ (Sum.inr (Sum.inr w))) (e₂ (Sum.inr (Sum.inr w'))) -
          ∑ k, inc' (e₂ (Sum.inr (Sum.inr w))) (e₂ (Sum.inr (Sum.inl k))) * (ε' k : Λ) *
            inc' (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inr w')))) * (u w' : Λ)) ∧
      (∀ k, CubeDegree.qDegree (e₁ (Sum.inl k)) =
        CubeDegree.qDegree (e₁ (Sum.inr (Sum.inl k)))) ∧
      (∀ k, CubeDegree.qDegree (e₂ (Sum.inl k)) =
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inl k)))) ∧
      (∀ w, CubeDegree.height (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.height (e₁ (Sum.inr (Sum.inr w))) ∧
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.qDegree (e₁ (Sum.inr (Sum.inr w)))) ∧
      ∀ y : Outer D a b c, ∃ (σK : Equiv.Perm K) (σK' : Equiv.Perm K') (σW : Equiv.Perm Wt),
        (∀ k, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inl k)) =
          e₁ (Sum.inl (σK k))) ∧
        (∀ k, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inr (Sum.inl k))) =
          e₁ (Sum.inr (Sum.inl (σK k)))) ∧
        (∀ w, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inr (Sum.inr w))) =
          e₁ (Sum.inr (Sum.inr (σW w)))) ∧
        (∀ k, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inl k)) =
          e₂ (Sum.inl (σK' k))) ∧
        (∀ k, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inr (Sum.inl k))) =
          e₂ (Sum.inr (Sum.inl (σK' k)))) ∧
        (∀ w, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inr (Sum.inr w))) =
          e₂ (Sum.inr (Sum.inr (σW w)))) ∧
        ∀ w, u (σW w) = u w := by
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, ho1, ho2⟩ := exists_corners hov
  have hP := isTrianglePair_of_isFlipVia h hF hl hD hD' h12 h13 h23 ho1 ho2
  have hI' : IsCubeIncidence (pullCircle e D'.circleOf) ((fun k => D'.edgeOf (k, 0)) ∘ e)
      ((fun k => D'.edgeOf (k, 2)) ∘ e) m Δ (fun s k => (pullSign e s k : Λ))
      (fun x y => inc' (push e D'.Circle x) (push e D'.Circle y)) :=
    isCubeIncidence_pull e hI₂
  obtain ⟨e₀, e₀', β, u, hM, hM', hu, hβ, hβst, hred, hust⟩ :=
    hP.exists_matchings_of_antisymm hm hΔ hU (pullSign_mul_self e) (pullSign_antisymm e) hI hI'
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e₀,
    ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr β)).trans (e₀'.trans (push e D'.Circle)),
    matchSign CubeCommutes.edgeSign _ _ _ _, matchSign (pullSign e) _ _ _ _,
    u, ?_, ?_, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the signs of the matched pairs of `D`
    rintro (T | T) <;> exact CubeRelabel.edgeSign_mul_self _ _
  · -- the signs of the matched pairs of `D'`
    rintro (T | T) <;> exact pullSign_mul_self e _ _
  · -- the matched pairs of `D`
    intro k k'
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl, matchSign_intCast]
      exact hM.inc_matched hP.tri hI hU k
    · rw [if_neg hkk]
      exact hM.inc_offdiag hP.tri hI hU hkk
  · -- the matched pairs of `D'`
    intro k k'
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl, matchSign_intCast]
      exact hM'.inc_matched hP.tri' hI' hU k
    · rw [if_neg hkk]
      exact hM'.inc_offdiag hP.tri' hI' hU hkk
  · -- the reduced matrices
    intro w w'
    have hL : inc (e₀ (Sum.inr (Sum.inr w))) (e₀ (Sum.inr (Sum.inr w'))) -
        ∑ k, inc (e₀ (Sum.inr (Sum.inr w))) (e₀ (Sum.inr (Sum.inl k))) *
            ((matchSign CubeCommutes.edgeSign _ _ _ _ k : ℤ) : Λ) *
          inc (e₀ (Sum.inl k)) (e₀ (Sum.inr (Sum.inr w'))) =
        redMatrix inc e₀ w.1 w'.1 := by
      unfold redMatrix zig
      rw [hM.rest w, hM.rest w']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hM.inc_matched hP.tri hI hU k, matchSign_intCast]
    have hR : inc' (push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w)))))
          (push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w'))))) -
        ∑ k, inc' (push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w)))))
            (push e D'.Circle (e₀' (Sum.inr (Sum.inl k)))) *
            ((matchSign (pullSign e) _ _ _ _ k : ℤ) : Λ) *
          inc' (push e D'.Circle (e₀' (Sum.inl k)))
            (push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w'))))) =
        (u w : Λ) * (u w' : Λ) * redMatrix inc e₀ w.1 w'.1 := by
      rw [← hred w w']
      unfold redMatrix zig
      rw [hM'.rest (β w), hM'.rest (β w')]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matchSign_intCast, ← hM'.inc_matched hP.tri' hI' hU k]
    have h1 : (u w' : Λ) * (u w' : Λ) = 1 := by rw [← Int.cast_mul, hu, Int.cast_one]
    rw [hL]
    refine Eq.trans ?_ (congrArg (· * (u w' : Λ)) hR.symm)
    linear_combination (-((u w : Λ) * redMatrix inc e₀ w.1 w'.1)) * h1
  · -- the degrees of the matched pairs of `D`
    exact fun k => hM.qDegree_matched hP.tri k
  · -- the degrees of the matched pairs of `D'`
    intro k
    show CubeDegree.qDegree (push e D'.Circle (e₀' (Sum.inl k))) =
      CubeDegree.qDegree (push e D'.Circle (e₀' (Sum.inr (Sum.inl k))))
    rw [qDegree_push, qDegree_push]
    exact hM'.qDegree_matched hP.tri' k
  · -- the remaining generators
    intro w
    have hst := hβst w
    have hh : CubeDegree.height (β w).1 = CubeDegree.height w.1 := by
      by_cases h3 : w.1.1 (corner a b c x₃).1 = D.isOver (corner a b c x₃)
      · rw [if_pos h3] at hst
        unfold CubeDegree.height
        rw [hst]
      · rw [if_neg h3] at hst
        exact height_eq_of_comp_swap _ _ hst
    have hq : CubeDegree.qDegree (β w).1 = CubeDegree.qDegree w.1 :=
      (hβ w).qDegree_eq D.circleOf_surjective
        (surjective_pullCircle e D'.circleOf_surjective) hh
    have e1 : e₀ (Sum.inr (Sum.inr w)) = w.1 := hM.rest w
    have e2 : (((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr β)).trans
        (e₀'.trans (push e D'.Circle))) (Sum.inr (Sum.inr w)) = push e D'.Circle (β w).1 := by
      show push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w)))) = _
      rw [hM'.rest (β w)]
    rw [e1, e2, height_push, qDegree_push]
    exact ⟨hh, hq⟩
  · -- the changes of labels
    intro y
    have hz := hP.notMem y
    have hz' := hP.notMem' y
    refine ⟨Equiv.sumCongr (flipSrc D.circleOf _ _ _ _ (outerEdge D a b c y))
        (flipTgt D.circleOf _ _ _ _ (outerEdge D a b c y)),
      Equiv.sumCongr (flipSrc (pullCircle e D'.circleOf) _ _ _ _ (flipOuterEdge Φ hl y))
        (flipTgt (pullCircle e D'.circleOf) _ _ _ _ (flipOuterEdge Φ hl y)),
      flipRest D.circleOf _ _ _ _ (outerEdge D a b c y),
      fun k => hM.flip_src hP.tri hz k, fun k => hM.flip_tgt hP.tri hz k,
      fun w => hM.flip_rest _ w, fun k => ?_, fun k => ?_, fun w => ?_,
      fun w => hust _ _ rfl⟩
    · show CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y)
        (push e D'.Circle (e₀' (Sum.inl k))) = push e D'.Circle (e₀' (Sum.inl _))
      rw [← push_flip, hM'.flip_src hP.tri' hz' k]
      rfl
    · show CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y)
        (push e D'.Circle (e₀' (Sum.inr (Sum.inl k)))) =
          push e D'.Circle (e₀' (Sum.inr (Sum.inl _)))
      rw [← push_flip, hM'.flip_tgt hP.tri' hz' k]
      rfl
    · show CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y)
        (push e D'.Circle (e₀' (Sum.inr (Sum.inr (β w))))) =
          push e D'.Circle (e₀' (Sum.inr (Sum.inr
            (β (flipRest D.circleOf _ _ _ _ (outerEdge D a b c y) w)))))
      rw [← push_flip, hM'.flip_rest _ (β w)]
      have hβw : flipRest (pullCircle e D'.circleOf) _ _ _ _ (flipOuterEdge Φ hl y) (β w) =
          β (flipRest D.circleOf _ _ _ _ (outerEdge D a b c y) w) :=
        Subtype.ext (GenMatches.unique_right (surjective_pullCircle e D'.circleOf_surjective)
          ((hβ w).flip y) (hβ (flipRest D.circleOf _ _ _ _ (outerEdge D a b c y) w))
          ((hβst w).trans (hβst (flipRest D.circleOf _ _ _ _ (outerEdge D a b c y) w)).symm))
      rw [hβw]

/-- **The cubes of the two diagrams of a third Reidemeister move, with label changes.**  Let `a`,
`b`, `c` be the corner darts of a triangular face of a planar diagram `D` whose three sides do
not alternate (the corner darts do not all lie on overcrossing strands, nor all on undercrossing
strands), and
let the planar diagram `D'` be `D` with a strand moved across the triangle.  Then, for symmetric
structure constants with a unit and a counit, some of the generators of the cube of resolutions
of each diagram are matched in pairs, with incidence number `1` or `-1` between the two
generators of a pair and `0` between different pairs; the two generators of a pair have the same
degree; and the unmatched generators of the two cubes are indexed by one type, with the same
numbers of crossings resolved by `1` and the same degrees, so that the two matrices left after
cancelling the pairs are conjugate by a diagonal matrix of signs.  Moreover, for every arc of
`D` off the sides of the triangle, changing the label of the circle through this arc in `D` and
through the corresponding arc in `D'` carries matched pairs to matched pairs in both cubes and
acts on the unmatched generators of the two cubes by one permutation of their common index,
which preserves the signs. -/
theorem exists_cube_matchings_of_isFlipVia_flip (h : IsTriangle D a b c)
    (hF : IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    {m Δ : Bool → Bool → Bool → ℤ} (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ) :
    ∃ (K K' Wt : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype K')
      (_ : DecidableEq K') (_ : Fintype Wt)
      (e₁ : K ⊕ K ⊕ Wt ≃ Σ s : D.State, D.Circle s → Bool)
      (e₂ : K' ⊕ K' ⊕ Wt ≃ Σ s : D'.State, D'.Circle s → Bool)
      (ε : K → ℤ) (ε' : K' → ℤ) (u : Wt → ℤ),
      (∀ k, ε k * ε k = 1) ∧ (∀ k, ε' k * ε' k = 1) ∧ (∀ w, u w * u w = 1) ∧
      (∀ k k', cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        m Δ (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inl k'))) = if k = k' then ε k else 0) ∧
      (∀ k k', cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) m Δ (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inl k'))) =
          if k = k' then ε' k else 0) ∧
      (∀ w w', u w * (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) m Δ (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inr w'))) -
          ∑ k, cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
            m Δ (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inl k))) * ε k *
            cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
              m Δ (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inr w')))) =
        (cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          m Δ (e₂ (Sum.inr (Sum.inr w))) (e₂ (Sum.inr (Sum.inr w'))) -
          ∑ k, cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
            (fun c => D'.edgeOf (c, 2)) m Δ (e₂ (Sum.inr (Sum.inr w)))
              (e₂ (Sum.inr (Sum.inl k))) * ε' k *
            cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
              m Δ (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inr w')))) * u w') ∧
      (∀ k, CubeDegree.qDegree (e₁ (Sum.inl k)) =
        CubeDegree.qDegree (e₁ (Sum.inr (Sum.inl k)))) ∧
      (∀ k, CubeDegree.qDegree (e₂ (Sum.inl k)) =
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inl k)))) ∧
      (∀ w, CubeDegree.height (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.height (e₁ (Sum.inr (Sum.inr w))) ∧
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.qDegree (e₁ (Sum.inr (Sum.inr w)))) ∧
      ∀ y : Outer D a b c, ∃ (σK : Equiv.Perm K) (σK' : Equiv.Perm K') (σW : Equiv.Perm Wt),
        (∀ k, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inl k)) =
          e₁ (Sum.inl (σK k))) ∧
        (∀ k, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inr (Sum.inl k))) =
          e₁ (Sum.inr (Sum.inl (σK k)))) ∧
        (∀ w, CubeDegree.flip D.circleOf (outerEdge D a b c y) (e₁ (Sum.inr (Sum.inr w))) =
          e₁ (Sum.inr (Sum.inr (σW w)))) ∧
        (∀ k, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inl k)) =
          e₂ (Sum.inl (σK' k))) ∧
        (∀ k, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inr (Sum.inl k))) =
          e₂ (Sum.inr (Sum.inl (σK' k)))) ∧
        (∀ w, CubeDegree.flip D'.circleOf (flipOuterEdge Φ hl y) (e₂ (Sum.inr (Sum.inr w))) =
          e₂ (Sum.inr (Sum.inr (σW w)))) ∧
        ∀ w, u (σW w) = u w := by
  simpa only [Int.cast_id] using exists_matchings_of_isFlipVia_flip h hF hl hD hD' hov hm hΔ hU
    (CubeFace.isCubeIncidence_cubeIncidence D.circleOf (fun k => D.edgeOf (k, 0))
      (fun k => D.edgeOf (k, 2)) m Δ)
    (CubeFace.isCubeIncidence_cubeIncidence D'.circleOf (fun k => D'.edgeOf (k, 0))
      (fun k => D'.edgeOf (k, 2)) m Δ)

/-- **The cubes of the two diagrams of a third Reidemeister move.**  Let `a`, `b`, `c` be the
corner darts of a triangular face of a planar diagram `D` whose three sides do not alternate
(the corner darts do not all lie on overcrossing strands, nor all on undercrossing strands), and
let the planar diagram `D'` be `D` with a strand moved across the triangle.  Then, for symmetric
structure constants with a unit and a counit, some of the generators of the cube of resolutions
of each diagram are matched in pairs, with incidence number `1` or `-1` between the two
generators of a pair and `0` between different pairs; the two generators of a pair have the same
degree; and the unmatched generators of the two cubes are indexed by one type, with the same
numbers of crossings resolved by `1` and the same degrees, so that the two matrices left after
cancelling the pairs are conjugate by a diagonal matrix of signs. -/
theorem exists_cube_matchings_of_isFlipVia (h : IsTriangle D a b c)
    (hF : IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    {m Δ : Bool → Bool → Bool → ℤ} (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ) :
    ∃ (K K' Wt : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype K')
      (_ : DecidableEq K') (_ : Fintype Wt)
      (e₁ : K ⊕ K ⊕ Wt ≃ Σ s : D.State, D.Circle s → Bool)
      (e₂ : K' ⊕ K' ⊕ Wt ≃ Σ s : D'.State, D'.Circle s → Bool)
      (ε : K → ℤ) (ε' : K' → ℤ) (u : Wt → ℤ),
      (∀ k, ε k * ε k = 1) ∧ (∀ k, ε' k * ε' k = 1) ∧ (∀ w, u w * u w = 1) ∧
      (∀ k k', cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        m Δ (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inl k'))) = if k = k' then ε k else 0) ∧
      (∀ k k', cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) m Δ (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inl k'))) =
          if k = k' then ε' k else 0) ∧
      (∀ w w', u w * (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) m Δ (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inr w'))) -
          ∑ k, cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
            m Δ (e₁ (Sum.inr (Sum.inr w))) (e₁ (Sum.inr (Sum.inl k))) * ε k *
            cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
              m Δ (e₁ (Sum.inl k)) (e₁ (Sum.inr (Sum.inr w')))) =
        (cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          m Δ (e₂ (Sum.inr (Sum.inr w))) (e₂ (Sum.inr (Sum.inr w'))) -
          ∑ k, cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
            (fun c => D'.edgeOf (c, 2)) m Δ (e₂ (Sum.inr (Sum.inr w)))
              (e₂ (Sum.inr (Sum.inl k))) * ε' k *
            cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
              m Δ (e₂ (Sum.inl k)) (e₂ (Sum.inr (Sum.inr w')))) * u w') ∧
      (∀ k, CubeDegree.qDegree (e₁ (Sum.inl k)) =
        CubeDegree.qDegree (e₁ (Sum.inr (Sum.inl k)))) ∧
      (∀ k, CubeDegree.qDegree (e₂ (Sum.inl k)) =
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inl k)))) ∧
      ∀ w, CubeDegree.height (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.height (e₁ (Sum.inr (Sum.inr w))) ∧
        CubeDegree.qDegree (e₂ (Sum.inr (Sum.inr w))) =
          CubeDegree.qDegree (e₁ (Sum.inr (Sum.inr w))) := by
  obtain ⟨K, K', Wt, i1, i2, i3, i4, i5, e₁, e₂, ε, ε', u, hε1, hε1', hu, hε, hε', hB, hK, hK',
    hW, -⟩ := exists_cube_matchings_of_isFlipVia_flip h hF hl hD hD' hov hm hΔ hU
  exact ⟨K, K', Wt, i1, i2, i3, i4, i5, e₁, e₂, ε, ε', u, hε1, hε1', hu, hε, hε', hB, hK, hK',
    hW⟩

end Flip

end KhovanovR3
