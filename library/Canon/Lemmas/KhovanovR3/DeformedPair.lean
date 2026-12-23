/-
The reduced matrices of two deformed cubes with a triangle.
-/
import Canon.Lemmas.KhovanovR3.DeformedTriangle
import Canon.Lemmas.KhovanovR3.TriangleReduced

/-!
# Two deformed cubes with a triangle

Let two cubes of circles agree off their triangles (`KhovanovR3.IsTrianglePair`), let the signs of
the second be those of the first read through the exchange of `k₁` and `k₂`, and let the edges of
both be read backwards too.  The coefficients of the backward edges of the two cubes are equal at
the other crossings, opposite at the three crossings of the triangle, and those at the three
crossings sum to zero (`KhovanovR3.IsTriangleWeights`).  This is what the weights of the three
strands give.

After cancelling the matchings of the two triangles the two matrices agree up to the signs
`KhovanovR3.triGauge`, exactly as the incidence matrices do.  The sum of the coefficients is used
between the states resolving `k₃` by `!b₃`: there the cancellation adds `a k₃` to the coefficient
at one of `k₁`, `k₂`, and the result is a coefficient of the second cube.

## Main results

* `KhovanovR3.IsTriangleWeights.layerWeight_swap`: the coefficients between those states.
* `KhovanovR3.deformedRed_partner`: the reduced matrix of the second cube at partners.
* `KhovanovR3.IsTrianglePair.exists_deformed_matchings`: matchings, the bijection of the remaining
  generators and the equation of the two reduced matrices.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

section States

variable {ι : Type*} [DecidableEq ι] {k₁ k₂ k₃ : ι} {b₃ : Bool}
  {sgn sgn' : (ι → Bool) → ι → ℤ}

/-- Changing a crossing and exchanging two crossings. -/
theorem flipAt_comp_swap (k₁ k₂ : ι) (s : ι → Bool) (c : ι) :
    flipAt s c ∘ Equiv.swap k₁ k₂ =
      flipAt (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) := by
  rw [flipAt, flipAt, update_comp_swap, comp_apply, Equiv.swap_apply_self]

/-- Changing both crossings of a state `(0, 1)` exchanges them. -/
theorem flipAt_flipAt_of_kept (h12 : k₁ ≠ k₂) {s : ι → Bool} (h1 : s k₁ = false)
    (h2 : s k₂ = true) : flipAt (flipAt s k₁) k₂ = s ∘ Equiv.swap k₁ k₂ := by
  rw [comp_swap_of_kept h12 h1 h2, flipAt_of_false h1,
    flipAt_of_true (by rw [update_of_ne h12.symm, h2])]

/-- The sign of an edge for the signs read through the exchange of two crossings. -/
theorem lowSign_swap
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c)) (s : ι → Bool)
    (c : ι) :
    lowSign sgn' s c = lowSign sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) := by
  rw [lowSign, lowSign, hs, update_comp_swap]

/-- The rescaling sign of a state `(0, 1, b₃)`, through either of the two paths from it to the
state with `k₁` and `k₂` exchanged. -/
theorem triGauge_kept (hS : IsSignSystem sgn) (h12 : k₁ ≠ k₂) {s : ι → Bool}
    (h1 : s k₁ = false) (h2 : s k₂ = true) (h3 : s k₃ = b₃) :
    triGauge sgn k₁ k₂ k₃ b₃ s = (if b₃ = true then -1 else 1) * lowSign sgn s k₂ *
        lowSign sgn (s ∘ Equiv.swap k₁ k₂) k₁ ∧
      triGauge sgn k₁ k₂ k₃ b₃ s = -((if b₃ = true then -1 else 1) * lowSign sgn s k₁ *
        lowSign sgn (s ∘ Equiv.swap k₁ k₂) k₂) := by
  have g : triGauge sgn k₁ k₂ k₃ b₃ s = (if b₃ = true then -1 else 1) *
      sgn (update s k₂ false) k₁ * sgn (update s k₂ false) k₂ := if_pos h3
  have hN1 : update s k₂ false k₁ = false := by rw [update_of_ne h12, h1]
  have hN2 : update s k₂ false k₂ = false := update_self k₂ false s
  have e1 : s ∘ Equiv.swap k₁ k₂ = update (update s k₂ false) k₁ true := by
    rw [comp_swap_of_kept h12 h1 h2, update_comm h12]
  have e2 : update (s ∘ Equiv.swap k₁ k₂) k₁ false = update s k₂ false := by
    rw [e1]
    exact update_update_of_eq hN1 true
  refine ⟨?_, ?_⟩
  · rw [g, lowSign, lowSign, e2]
    ring
  · have key := sgn_square_inner hS h12 hN1 hN2
    rw [update_update_of_eq h2 false] at key
    rw [g, lowSign_of_false h1,
      lowSign_of_false (show (s ∘ Equiv.swap k₁ k₂) k₂ = false by rw [comp_swap_right, h1]), e1]
    linear_combination (if b₃ = true then (-1 : ℤ) else 1) * key

/-- The sign of an outer edge between states `(0, 1, b₃)` in the cube with `k₁`, `k₂` exchanged,
read in either direction. -/
theorem lowSign_swap_of_kept (hS : IsSignSystem sgn) (h12 : k₁ ≠ k₂) {s : ι → Bool} {c : ι}
    (h1 : s k₁ = false) (h2 : s k₂ = true) (h3 : s k₃ = b₃) (hc1 : c ≠ k₁) (hc2 : c ≠ k₂)
    (hc3 : c ≠ k₃) :
    lowSign sgn (s ∘ Equiv.swap k₁ k₂) c = triGauge sgn k₁ k₂ k₃ b₃ s *
      triGauge sgn k₁ k₂ k₃ b₃ (flipAt s c) * lowSign sgn s c := by
  have e : update (s ∘ Equiv.swap k₁ k₂) c false = update s c false ∘ Equiv.swap k₁ k₂ := by
    rw [update_comp_swap, Equiv.swap_apply_of_ne_of_ne hc1 hc2]
  have key := sgn_swap_of_kept (s := update s c false) (c := c) hS h12
    (by rw [update_of_ne hc1.symm, h1]) (by rw [update_of_ne hc2.symm, h2])
    (by rw [update_of_ne hc3.symm, h3]) hc1 hc2 hc3 (update_self c false s)
  rw [update_idem] at key
  rw [lowSign, e, key]
  show triGauge sgn k₁ k₂ k₃ b₃ (update s c false) *
      triGauge sgn k₁ k₂ k₃ b₃ (update s c true) * sgn (update s c false) c = _
  rw [lowSign]
  congr 1
  cases hsc : s c
  · rw [flipAt_of_false hsc, show update s c false = s by rw [← hsc, update_eq_self]]
  · rw [flipAt_of_true hsc, show update s c true = s by rw [← hsc, update_eq_self], mul_comm]

end States

section Weights

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {k₁ k₂ k₃ : ι} {a a' : ι → R}

/-- The coefficients of the backward edges on the two sides of a third Reidemeister move: the
three at the triangle sum to zero and change sign, the others are kept. -/
structure IsTriangleWeights (k₁ k₂ k₃ : ι) (a a' : ι → R) : Prop where
  /-- the coefficients at the three crossings sum to zero -/
  sum : a k₁ + a k₂ + a k₃ = 0
  /-- the coefficient at the first crossing changes sign -/
  first : a' k₁ = -a k₁
  /-- the coefficient at the second crossing changes sign -/
  second : a' k₂ = -a k₂
  /-- the coefficient at the third crossing changes sign -/
  third : a' k₃ = -a k₃
  /-- the other coefficients are kept -/
  outer : ∀ c, c ≠ k₁ → c ≠ k₂ → c ≠ k₃ → a' c = a c

omit [DecidableEq ι] in
/-- The relation between the coefficients of the two sides is symmetric. -/
theorem IsTriangleWeights.symm (h : IsTriangleWeights k₁ k₂ k₃ a a') :
    IsTriangleWeights k₁ k₂ k₃ a' a where
  sum := by rw [h.first, h.second, h.third]; linear_combination -h.sum
  first := by rw [h.first, neg_neg]
  second := by rw [h.second, neg_neg]
  third := by rw [h.third, neg_neg]
  outer c h1 h2 h3 := (h.outer c h1 h2 h3).symm

/-- **The coefficients between states resolving `k₃` by `!b₃`** are exchanged with `k₁` and
`k₂`. -/
theorem IsTriangleWeights.layerWeight_swap (h : IsTriangleWeights k₁ k₂ k₃ a a')
    (h12 : k₁ ≠ k₂) (s : ι → Bool) {c : ι} (hc : c ≠ k₃) :
    layerWeight a' k₁ k₂ k₃ (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) =
      layerWeight a k₁ k₂ k₃ s c := by
  unfold layerWeight dirWeight
  rw [comp_swap_left, comp_swap_right, comp_apply, Equiv.swap_apply_self]
  have e1 : a' k₂ = a k₁ + a k₃ := by rw [h.second]; linear_combination -h.sum
  have e2 : a' k₁ = a k₂ + a k₃ := by rw [h.first]; linear_combination -h.sum
  by_cases h1 : c = k₁
  · subst h1
    rw [Equiv.swap_apply_left]
    cases s c <;> cases s k₂ <;> simp [h12, h12.symm, e1, h.third]
  by_cases h2 : c = k₂
  · subst h2
    rw [Equiv.swap_apply_right]
    cases s k₁ <;> cases s c <;> simp [h12, h12.symm, e2, h.third]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, h.outer c h1 h2 hc]
  simp [h1, h2]

end Weights

section Pair

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [Fintype (Gen Circ)] [Fintype (Gen Circ')] {R : Type*} [CommRing R]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn sgn' : (ι → Bool) → ι → ℤ} {a a' : ι → R}
  {A : Gen Circ → Gen Circ → R} {A' : Gen Circ' → Gen Circ' → R}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}

omit [Fintype (Gen Circ)] [Fintype (Gen Circ')] in
/-- The coefficient of an edge of the second cube between partners. -/
theorem edgeCoeff_partner (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hT' : IsTriangleCube circ' p' q' k₁ k₂ k₃ b₃ W') (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) {x y : Gen Circ} {x' y' : Gen Circ'} {c c' : ι}
    (hy : y.1 = flipAt x.1 c) (hy' : y'.1 = flipAt x'.1 c')
    (hx : GenMatches φ φ' circ circ' x x') (hyy : GenMatches φ φ' circ circ' y y') :
    edgeCoeff (circ' x'.1) (circ' y'.1) (p' c') (q' c') m Δ x'.2 y'.2 =
      edgeCoeff (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 := by
  refine edgeCoeff_eq_of_matches ?_ ?_ hx.1 hyy.1 hm hΔ hx.2 hyy.2
  · rw [hy]; exact hT.ms_flipAt _ _
  · rw [hy']; exact hT'.ms_flipAt _ _

variable (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
  (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
  (hS : IsSignSystem sgn)
  (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
  (hA : IsDeformedIncidence circ p q m Δ sgn a A)
  (hA' : IsDeformedIncidence circ' p' q' m Δ sgn' a' A')
  (hW : IsTriangleWeights k₁ k₂ k₃ a a')
  (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
  (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e')

include hP hm hΔ hS hs hA hA' hW hM hM' in
/-- **Partners of two generators over states `(0, 1, b₃)`.** -/
theorem deformedRed_partner_kept {w w' : Gen Circ} {x x' : Gen Circ'}
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (h3 : w.1 k₃ = b₃) (h3' : w'.1 k₃ = b₃) :
    deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' =
      (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w.1 : R) * (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w'.1 : R) *
        deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hw12 : w.1 k₁ = false ∧ w.1 k₂ = true := hw.resolve_left fun h => h h3
  have hw12' : w'.1 k₁ = false ∧ w'.1 k₂ = true := hw'.resolve_left fun h => h h3'
  have hx : x.1 = w.1 := hp.2.trans (if_pos h3)
  have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos h3')
  rw [deformedRed_kept hM hT hA hw12 hw12',
    deformedRed_kept hM' hT' hA' (by rw [hx]; exact hw12) (by rw [hx']; exact hw12')]
  by_cases hedge : ∃ c, w'.1 = flipAt w.1 c
  · obtain ⟨c, hc⟩ := hedge
    have hne : ∀ k, w'.1 k = w.1 k → c ≠ k := by
      rintro k hk rfl
      rw [hc, flipAt_self] at hk
      revert hk
      cases w.1 c <;> decide
    have hc1 := hne k₁ (hw12'.1.trans hw12.1.symm)
    have hc2 := hne k₂ (hw12'.2.trans hw12.2.symm)
    have hc3 := hne k₃ (h3'.trans h3.symm)
    have hc' : x'.1 = flipAt x.1 c := by rw [hx', hc, hx]
    rw [hA'.apply_eq x x' c hc', hA.apply_eq w w' c hc,
      edgeCoeff_partner hT hT' hm hΔ hc hc' hp.1 hp'.1, hx, lowSign_swap hs,
      Equiv.swap_apply_of_ne_of_ne hc1 hc2,
      lowSign_swap_of_kept hS hT.ne₁₂ hw12.1 hw12.2 h3 hc1 hc2 hc3, ← hc,
      show dirWeight a' w.1 c = dirWeight a w.1 c by
        rw [dirWeight, dirWeight, hW.outer c hc1 hc2 hc3]]
    push_cast
    ring
  · have z1 : A w w' = 0 := by
      by_contra h
      exact hedge (hA.support _ _ h)
    have z2 : A' x x' = 0 := by
      by_contra h
      obtain ⟨c, hc⟩ := hA'.support _ _ h
      exact hedge ⟨c, by rw [← hx', hc, hx]⟩
    rw [z1, z2, mul_zero]

include hP hm hΔ hU hS hs hA hA' hW hM hM' in
/-- **Partners of two generators over states resolving `k₃` by `!b₃`.** -/
theorem deformedRed_partner_layer {w w' : Gen Circ} {x x' : Gen Circ'}
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (h3 : w.1 k₃ ≠ b₃) (h3' : w'.1 k₃ ≠ b₃) :
    deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' =
      deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ := hp.2.trans (if_neg h3)
  have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ := hp'.2.trans (if_neg h3')
  have hx3 : x.1 k₃ ≠ b₃ := by rw [hx, comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact h3
  have hx'3 : x'.1 k₃ ≠ b₃ := by
    rw [hx', comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact h3'
  have hcov : ∀ s, RestState k₁ k₂ k₃ b₃ s → Matches φ φ (circ s) (circ s) := fun s hs =>
    (hP.matches_partnerState hs).trans (hP.matches_partnerState hs).symm
  have hcov' : ∀ s, RestState k₁ k₂ k₃ b₃ s → Matches φ' φ' (circ' s) (circ' s) := fun s hs =>
    (hP.symm.matches_partnerState hs).trans (hP.symm.matches_partnerState hs).symm
  by_cases hedge : ∃ c, w'.1 = flipAt w.1 c
  · obtain ⟨c, hc⟩ := hedge
    have hck : c ≠ k₃ := by
      rintro rfl
      rw [hc, flipAt_self] at h3'
      revert h3 h3'
      cases w.1 c <;> cases b₃ <;> decide
    have hck' : Equiv.swap k₁ k₂ c ≠ k₃ := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm]
      exact hck
    have hc' : x'.1 = flipAt x.1 (Equiv.swap k₁ k₂ c) := by
      rw [hx', hc, flipAt_comp_swap, hx]
    rw [deformedRed_layer hM' hT' hP.notMem' hP.surj' hcov' hm hΔ hU (hS.swap k₁ k₂ hs) hA' hx3
        hck' hc',
      deformedRed_layer hM hT hP.notMem hP.surj hcov hm hΔ hU hS hA h3 hck hc,
      edgeCoeff_partner hT hT' hm hΔ hc hc' hp.1 hp'.1, hx, hW.layerWeight_swap hT.ne₁₂ _ hck,
      lowSign_swap hs, comp_swap_comp_swap, Equiv.swap_apply_self]
  · rw [deformedRed_layer_eq_zero hM hT hA hU h3 h3' fun c hc => hedge ⟨c, hc⟩,
      deformedRed_layer_eq_zero hM' hT' hA' hU hx3 hx'3 fun c hc => hedge
        ⟨Equiv.swap k₁ k₂ c, by
          rw [← comp_swap_comp_swap k₁ k₂ w'.1, ← hx', hc, flipAt_comp_swap, hx,
            comp_swap_comp_swap]⟩]

include hP hm hΔ hU hS hs hA hA' hW hM hM' in
/-- **The edge at `k₃` out of a state `(0, 1, b₃)`** of the first cube becomes a zig-zag through
the second matching of the second. -/
theorem deformedRed_partner_out {w w' : Gen Circ} {x x' : Gen Circ'}
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (h1 : w.1 k₁ = false) (h2 : w.1 k₂ = true) (h3 : w.1 k₃ = b₃)
    (hw' : w'.1 = flipAt w.1 k₃) :
    deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' =
      (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w.1 : R) *
        deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hw'1 : w'.1 k₁ = false := by rw [hw', flipAt_of_ne hT.ne₁₃, h1]
  have hw'2 : w'.1 k₂ = true := by rw [hw', flipAt_of_ne hT.ne₂₃, h2]
  have hw'3 : w'.1 k₃ ≠ b₃ := by rw [hw', flipAt_self, h3]; cases b₃ <;> decide
  have hsw : Equiv.swap k₁ k₂ k₃ = k₃ :=
    Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm
  have hx : x.1 = w.1 := hp.2.trans (if_pos h3)
  have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ := hp'.2.trans (if_neg hw'3)
  have hx1 : x.1 k₁ = false := by rw [hx, h1]
  have hx2 : x.1 k₂ = true := by rw [hx, h2]
  have hx'1 : x'.1 k₁ = true := by rw [hx', comp_swap_left, hw'2]
  have hx'2 : x'.1 k₂ = false := by rw [hx', comp_swap_right, hw'1]
  have hx'3 : x'.1 k₃ ≠ b₃ := by
    rw [hx', comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact hw'3
  have hV : flipAt x'.1 k₃ = w.1 ∘ Equiv.swap k₁ k₂ := by
    rw [hx', hw', flipAt_comp_swap, hsw, flipAt_flipAt]
  obtain ⟨T₀, hT₀s, hAw, hA0, hl, hz⟩ := exists_tgtZig hM' hT' hA' hU hx'1 hx'2 hx'3
  have hT₀e : T₀.1 = flipAt x.1 k₁ := by
    rw [hT₀s, hV, ← flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_flipAt, hx]
  have gmT : GenMatches φ φ' circ circ' w' T₀ :=
    ⟨hp'.1.1.trans (hAw.matches hA0 hP.notMem' hP.surj'),
      fun y => (hl _ (hP.notMem' y)).trans (hp'.1.2 y)⟩
  have hC := edgeCoeff_partner hT hT' hm hΔ hw' hT₀e hp.1 gmT
  rw [deformedRed_eq hM', srcZig_eq_zero hM' hT' hA' (Or.inr ⟨hx1, hx2⟩) (by simp [hx1]), hz,
    hA'.eq_zero_of_two (x := x) (y := x') hT.ne₁₂ (by rw [hx1, hx'1]; decide)
      (by rw [hx2, hx'2]; decide),
    hA'.apply_eq x T₀ k₁ hT₀e, hC, deformedRed_eq hM,
    srcZig_eq_zero hM hT hA (Or.inr ⟨h1, h2⟩) (by simp [h1]),
    tgtZig_eq_zero hM hT hA (Or.inl hw'3) (by simp [hw'1]), hA.apply_eq w w' k₃ hw', hV, hx]
  have d1 : dirWeight a' w.1 k₁ = 1 := if_neg (by simp [h1])
  have d3 : dirWeight a' (w.1 ∘ Equiv.swap k₁ k₂) k₃ =
      ((if b₃ = true then (-1 : ℤ) else 1) : ℤ) * dirWeight a w.1 k₃ := by
    rw [dirWeight, dirWeight, comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm, h3]
    cases b₃ <;> simp [hW.third]
  have e3 : lowSign sgn w'.1 k₃ = lowSign sgn w.1 k₃ := by rw [hw', lowSign_flipAt]
  rw [d1, d3, lowSign_swap hs w.1 k₁, lowSign_swap hs (w.1 ∘ Equiv.swap k₁ k₂) k₂,
    lowSign_swap hs x'.1 k₃, comp_swap_comp_swap, hx', comp_swap_comp_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hsw, e3,
    (triGauge_kept hS hT.ne₁₂ h1 h2 h3).2]
  push_cast
  ring

include hP hm hΔ hU hS hs hA hA' hW hM hM' in
/-- **The edge at `k₃` into a state `(0, 1, b₃)`** of the first cube becomes a zig-zag through the
first matching of the second. -/
theorem deformedRed_partner_in {w w' : Gen Circ} {x x' : Gen Circ'}
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (h1 : w'.1 k₁ = false) (h2 : w'.1 k₂ = true) (h3 : w'.1 k₃ = b₃)
    (hw : w.1 = flipAt w'.1 k₃) :
    deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' =
      (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w'.1 : R) *
        deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hw1 : w.1 k₁ = false := by rw [hw, flipAt_of_ne hT.ne₁₃, h1]
  have hw2 : w.1 k₂ = true := by rw [hw, flipAt_of_ne hT.ne₂₃, h2]
  have hw3 : w.1 k₃ ≠ b₃ := by rw [hw, flipAt_self, h3]; cases b₃ <;> decide
  have hsw : Equiv.swap k₁ k₂ k₃ = k₃ :=
    Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm
  have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ := hp.2.trans (if_neg hw3)
  have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos h3)
  have hx'1 : x'.1 k₁ = false := by rw [hx', h1]
  have hx'2 : x'.1 k₂ = true := by rw [hx', h2]
  have hx1 : x.1 k₁ = true := by rw [hx, comp_swap_left, hw2]
  have hx2 : x.1 k₂ = false := by rw [hx, comp_swap_right, hw1]
  have hx3 : x.1 k₃ ≠ b₃ := by
    rw [hx, comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact hw3
  have hV : flipAt x.1 k₃ = w'.1 ∘ Equiv.swap k₁ k₂ := by
    rw [hx, hw, flipAt_comp_swap, hsw, flipAt_flipAt]
  obtain ⟨T₀, hT₀s, hAw, hA0, hl, hz⟩ := exists_srcZig hM' hT' hA' hU hx1 hx2 hx3
  have hedge : x'.1 = flipAt T₀.1 k₂ := by
    rw [hT₀s, hV, ← flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_comm w'.1 k₁ k₂,
      flipAt_flipAt, flipAt_flipAt, hx']
  have gmT : GenMatches φ φ' circ circ' w T₀ :=
    ⟨hp.1.1.trans (hAw.matches hA0 hP.notMem' hP.surj'),
      fun y => (hl _ (hP.notMem' y)).trans (hp.1.2 y)⟩
  have hwe : w'.1 = flipAt w.1 k₃ := by rw [hw, flipAt_flipAt]
  have hC := edgeCoeff_partner hT hT' hm hΔ hwe hedge gmT hp'.1
  rw [deformedRed_eq hM', tgtZig_eq_zero hM' hT' hA' (Or.inr ⟨hx'1, hx'2⟩) (by simp [hx'1]), hz,
    hA'.eq_zero_of_two (x := x) (y := x') hT.ne₁₂ (by rw [hx1, hx'1]; decide)
      (by rw [hx2, hx'2]; decide),
    hA'.apply_eq T₀ x' k₂ hedge, hC, deformedRed_eq hM,
    srcZig_eq_zero hM hT hA (Or.inl hw3) (by simp [hw1]),
    tgtZig_eq_zero hM hT hA (Or.inr ⟨h1, h2⟩) (by simp [h1]), hA.apply_eq w w' k₃ hwe, hV]
  have e2 : lowSign sgn' T₀.1 k₂ = lowSign sgn' w'.1 k₂ := by
    rw [← hx', hedge, lowSign_flipAt]
  have d2 : dirWeight a' T₀.1 k₂ = 1 := by
    have h := hx'2
    rw [hedge, flipAt_self] at h
    exact if_neg (by revert h; cases T₀.1 k₂ <;> decide)
  have d3 : dirWeight a' x.1 k₃ =
      -((if b₃ = true then (-1 : ℤ) else 1) : ℤ) * dirWeight a w.1 k₃ := by
    rw [dirWeight, dirWeight, hx, comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm, hw, flipAt_self,
      h3]
    cases b₃ <;> simp [hW.third]
  rw [d2, d3, e2, lowSign_swap hs w'.1 k₂, lowSign_swap hs (w'.1 ∘ Equiv.swap k₁ k₂) k₁,
    lowSign_swap hs x.1 k₃, comp_swap_comp_swap, hx, comp_swap_comp_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hsw,
    (triGauge_kept hS hT.ne₁₂ h1 h2 h3).1]
  push_cast
  ring

include hP hm hΔ hU hS hs hA hA' hW hM hM' in
/-- **The reduced matrices of two deformed cubes with a triangle.**  The entry of the second
between partners is the entry of the first, rescaled at both ends by `KhovanovR3.triGauge`. -/
theorem deformedRed_partner {w w' : Gen Circ} {x x' : Gen Circ'}
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1) :
    deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' =
      (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w.1 : R) * (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w'.1 : R) *
        deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hS' : IsSignSystem sgn' := hS.swap k₁ k₂ hs
  have hs' := swap_swap_sign k₁ k₂ hs
  have hu : ∀ s, (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ s : R) * (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ s : R) = 1 :=
    fun s => by rw [← Int.cast_mul, triGauge_mul_self hS, Int.cast_one]
  have hsw : Equiv.swap k₁ k₂ k₃ = k₃ :=
    Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm
  by_cases h3 : w.1 k₃ = b₃ <;> by_cases h3' : w'.1 k₃ = b₃
  · exact deformedRed_partner_kept hP hm hΔ hS hs hA hA' hW hM hM' hp hp' hw hw' h3 h3'
  · rw [triGauge_of_ne h3', Int.cast_one, mul_one]
    obtain ⟨h1, h2⟩ := hw.resolve_left fun h => h h3
    by_cases hc1 : w'.1 = flipAt w.1 k₃
    · exact deformedRed_partner_out hP hm hΔ hU hS hs hA hA' hW hM hM' hp hp' h1 h2 h3 hc1
    have hx : x.1 = w.1 := hp.2.trans (if_pos h3)
    have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ := hp'.2.trans (if_neg h3')
    by_cases hc2 : x'.1 = flipAt x.1 k₃
    · have key := deformedRed_partner_out hP.symm hm hΔ hU hS' hs' hA' hA hW.symm hM' hM
        (hp.symm hT.ne₁₃ hT.ne₂₃) (hp'.symm hT.ne₁₃ hT.ne₂₃) (by rw [hx, h1]) (by rw [hx, h2])
        (by rw [hx, h3]) hc2
      rw [hx, triGauge_swap hT.ne₁₂ hs hw] at key
      rw [key, ← mul_assoc, hu, one_mul]
    have hx'3 : x'.1 k₃ ≠ b₃ := by
      rw [hx', comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact h3'
    have z1 : deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' = 0 := by
      by_contra h
      rcases deformedRed_kept_layer_ne_zero hM hT hA hU h1 h2 h3 h3' h with h' | h'
      · exact hc1 h'
      · apply hc2
        rw [hx', h', flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_comp_swap, comp_swap_comp_swap,
          hsw, hx]
    have z2 : deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' = 0 := by
      by_contra h
      rcases deformedRed_kept_layer_ne_zero hM' hT' hA' hU (by rw [hx, h1]) (by rw [hx, h2])
        (by rw [hx, h3]) hx'3 h with h' | h'
      · exact hc2 h'
      · apply hc1
        rw [← comp_swap_comp_swap k₁ k₂ w'.1, ← hx', h', hx,
          flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_comp_swap, comp_swap_comp_swap, hsw]
    rw [z1, z2, mul_zero]
  · rw [triGauge_of_ne h3, Int.cast_one, one_mul]
    obtain ⟨h1, h2⟩ := hw'.resolve_left fun h => h h3'
    by_cases hc1 : w.1 = flipAt w'.1 k₃
    · exact deformedRed_partner_in hP hm hΔ hU hS hs hA hA' hW hM hM' hp hp' h1 h2 h3' hc1
    have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos h3')
    have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ := hp.2.trans (if_neg h3)
    by_cases hc2 : x.1 = flipAt x'.1 k₃
    · have key := deformedRed_partner_in hP.symm hm hΔ hU hS' hs' hA' hA hW.symm hM' hM
        (hp.symm hT.ne₁₃ hT.ne₂₃) (hp'.symm hT.ne₁₃ hT.ne₂₃) (by rw [hx', h1])
        (by rw [hx', h2]) (by rw [hx', h3']) hc2
      rw [hx', triGauge_swap hT.ne₁₂ hs hw'] at key
      rw [key, ← mul_assoc, hu, one_mul]
    have hx3 : x.1 k₃ ≠ b₃ := by
      rw [hx, comp_swap_of_ne _ hT.ne₁₃.symm hT.ne₂₃.symm]; exact h3
    have z1 : deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w w' = 0 := by
      by_contra h
      rcases deformedRed_layer_kept_ne_zero hM hT hA hU h1 h2 h3' h3 h with h' | h'
      · exact hc1 h'
      · apply hc2
        rw [hx, h', flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_comp_swap, comp_swap_comp_swap,
          hsw, hx']
    have z2 : deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) x x' = 0 := by
      by_contra h
      rcases deformedRed_layer_kept_ne_zero hM' hT' hA' hU (by rw [hx', h1]) (by rw [hx', h2])
        (by rw [hx', h3']) hx3 h with h' | h'
      · exact hc2 h'
      · apply hc1
        rw [← comp_swap_comp_swap k₁ k₂ w.1, ← hx, h', hx',
          flipAt_flipAt_of_kept hT.ne₁₂ h1 h2, flipAt_comp_swap, comp_swap_comp_swap, hsw]
    rw [z1, z2, mul_zero]
  · rw [triGauge_of_ne h3, triGauge_of_ne h3', Int.cast_one, one_mul, one_mul]
    exact deformedRed_partner_layer hP hm hΔ hU hS hs hA hA' hW hM hM' hp hp' h3 h3'

include hP hm hΔ hU hS hs hA hA' hW in
/-- **The matchings of two deformed cubes with a triangle.**  Both cubes have matchings, and a
bijection `β` of the remaining generators, which keeps the labels at the common points, carries
the reduced matrix of the first to that of the second up to signs. -/
theorem IsTrianglePair.exists_deformed_matchings :
    ∃ (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
        (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ)
      (e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
        (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ')
      (β : Rest Circ k₁ k₂ k₃ b₃ ≃ Rest Circ' k₁ k₂ k₃ b₃),
      IsTriangleMatching circ k₁ k₂ k₃ b₃ W e ∧ IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e' ∧
      (∀ w, Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 (β w).1) ∧
      ∀ w w', deformedRed A' e' (fun k => (matchSign (Λ := ℤ) sgn' k₁ k₂ k₃ b₃ k : R)) (β w).1 (β w').1 =
        (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w.1.1 : R) * (triGauge (Λ := ℤ) sgn k₁ k₂ k₃ b₃ w'.1.1 : R) *
          deformedRed A e (fun k => (matchSign (Λ := ℤ) sgn k₁ k₂ k₃ b₃ k : R)) w.1 w'.1 := by
  have hT := hP.tri
  have hT' := hP.tri'
  obtain ⟨e, hM⟩ := hT.exists_matching
  obtain ⟨e', hM'⟩ := hT'.exists_matching
  obtain ⟨β, hβ⟩ := exists_equiv_of_rel
    (fun (w : Rest Circ k₁ k₂ k₃ b₃) (x : Rest Circ' k₁ k₂ k₃ b₃) =>
      Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 x.1)
    (fun w => by
      obtain ⟨x, hx, gm⟩ := (hP.matches_partnerState w.2).exists_gen hT'.surj w.1
      exact ⟨⟨x, hx ▸ RestState.partnerState hT.ne₁₃ hT.ne₂₃ w.2⟩, gm, hx⟩)
    (fun x => by
      obtain ⟨w, hw, gm⟩ := (hP.symm.matches_partnerState x.2).exists_gen hT.surj x.1
      exact ⟨⟨w, hw ▸ RestState.partnerState hT.ne₁₃ hT.ne₂₃ x.2⟩,
        Partner.symm hT.ne₁₃ hT.ne₂₃ ⟨gm, hw⟩⟩)
    (fun w x x' h h' => Subtype.ext (h.1.unique_right hT'.surj h'.1 (h.2.trans h'.2.symm)))
    (fun w w' x h h' => Subtype.ext (h.1.symm.unique_right hT.surj h'.1.symm
      ((h.symm hT.ne₁₃ hT.ne₂₃).2.trans (h'.symm hT.ne₁₃ hT.ne₂₃).2.symm)))
  exact ⟨e, e', β, hM, hM', hβ, fun w w' =>
    deformedRed_partner hP hm hΔ hU hS hs hA hA' hW hM hM' (hβ w) (hβ w') w.2 w'.2⟩

end Pair

end KhovanovR3
