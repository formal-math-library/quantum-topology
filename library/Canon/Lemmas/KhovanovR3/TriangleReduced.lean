/-
The reduced matrices of the two cubes of a third Reidemeister move.
-/
import Canon.Lemmas.KhovanovR3.TrianglePair

/-!
# The reduced matrices of two cubes with a triangle

Let two cubes of circles with a triangle agree off the triangle (`KhovanovR3.IsTrianglePair`), as
the cubes of the two diagrams of a third Reidemeister move do, and let the signs of the second
cube be the signs of the first read through the exchange of the crossings `k₁` and `k₂`.
Cancelling the matched pairs of both cubes (`Canon.Lemmas.KhovanovR3.TriangleCube`) leaves the
generators over the states that resolve `k₃` by `!b₃` and over the states `(0, 1, b₃)`.  A
remaining generator of the first cube has a partner in the second cube (`KhovanovR3.Partner`):
the generator with the same labels on the circles through the common points, over the same state
`(0, 1, b₃)`, respectively over the state with the resolutions of `k₁` and `k₂` exchanged.

The main result, `KhovanovR3.IsTrianglePair.exists_matchings`, says that the reduced matrices of
the two cubes agree through this bijection up to the rescaling of the generators over the states
`(0, 1, b₃)` by the signs `KhovanovR3.triGauge`.  Between generators over states of the same kind
both reduced matrices are the incidence matrices (`KhovanovR3.inc_partner_of_same`); between
generators over states of different kinds, the edge at `k₃` of one cube corresponds to the
zig-zag through a matched pair of the other (`KhovanovR3.zig_partner_of_false`,
`KhovanovR3.zig_partner_of_true`, `KhovanovR3.zig_partner_of_mixed`).
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace

variable {Λ : Type*} [CommRing Λ]

section Key

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn sgn' : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}

/-- **The zig-zag of the second cube against the edge at `k₃` of the first, for `b₃ = false`.**
Let `w → w'` be an edge at `k₃` of the first cube out of a state `(0, 1, 0)`, and let `x`, `x'`
be the corresponding generators of the second cube, over the states `(0, 1, 0)` and `(1, 0, 1)`.
The sum over the matched pairs of the second cube from `x` to `x'` is minus the rescaling sign
times the incidence number of `w → w'`. -/
theorem zig_partner_of_false [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e') (hb : b₃ = false)
    {w w' : Gen Circ} {x x' : Gen Circ'} (h1 : w.1 k₁ = false) (h2 : w.1 k₂ = true)
    (h3 : w.1 k₃ = false) (hw' : w'.1 = update w.1 k₃ true) (hx : x.1 = w.1)
    (hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂) (gm : GenMatches φ φ' circ circ' w x)
    (gm' : GenMatches φ φ' circ circ' w' x') :
    zig inc' e' x x' = -(triGauge sgn k₁ k₂ k₃ b₃ w.1 * inc w w') := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hx1 : x.1 k₁ = false := by rw [hx, h1]
  have hx2 : x.1 k₂ = true := by rw [hx, h2]
  have hx3 : x.1 k₃ = false := by rw [hx, h3]
  have hswap : w.1 ∘ Equiv.swap k₁ k₂ = update (update x.1 k₁ true) k₂ false := by
    rw [hx, comp_swap_of_kept hT.ne₁₂ h1 h2]
  have hx'st : x'.1 = update (update (update x.1 k₁ true) k₂ false) k₃ true := by
    rw [hx', hw', update_comp_swap, Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm,
      hswap]
  obtain ⟨T₀, hT₀s, hT₀l, hz⟩ := zig_eq_of_kept_false hT' hI' hU hM' hb hx1 hx2 hx3 hx'st
  have hc1 : update (update x.1 k₁ true) k₂ false k₁ = true := by
    rw [update_of_ne hT.ne₁₂, update_self]
  have hc2 : update (update x.1 k₁ true) k₂ false k₂ = false :=
    update_self k₂ false (update x.1 k₁ true)
  have hc3 : update (update x.1 k₁ true) k₂ false k₃ = false := by
    rw [update_of_ne hT.ne₂₃.symm, update_of_ne hT.ne₁₃.symm, hx3]
  have hA3 := hT'.absorbs₃_merge hc1 hc2 hc3 hb
  have hA2 := hT'.absorbs₂ hc1 hc2 (hc3.trans hb.symm)
  have e2 : update (update (update x.1 k₁ true) k₂ false) k₂ true = T₀.1 := by
    rw [hT₀s]
    exact update_update_of_eq (by rw [update_of_ne hT.ne₁₂.symm, hx2]) false
  have hmat : Matches φ' φ' (circ' x'.1) (circ' T₀.1) := by
    rw [hx'st, ← e2]
    exact hA3.matches hA2 hP.notMem' hP.surj'
  have gmT : GenMatches φ φ' circ circ' w' T₀ :=
    ⟨gm'.1.trans hmat, fun y => by rw [hT₀l _ (hP.notMem' y)]; exact gm'.2 y⟩
  have key := inc_eq_mul_of_genMatches hI hI' hm hΔ (x := w) (y := w') (x' := x) (y' := T₀)
    (c := k₃) (c' := k₁) h3 hw' hx1 hT₀s (hT.ms _ _ h3) (hT'.ms _ _ hx1) gm gmT
    (z := sgn' x.1 k₁ * sgn w.1 k₃) (by rw [mul_assoc, hS.sq, mul_one])
  have hclθ : update (update x.1 k₁ true) k₂ false ∘ Equiv.swap k₁ k₂ = w.1 := by
    rw [← hswap, comp_swap_comp_swap]
  subst hb
  rw [hz, key, hs x.1 k₁, hs _ k₂, hs _ k₃, hclθ, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm, hx,
    triGauge_of_false hS hT.ne₁₂ h1 h2 h3]
  have s3 := hS.sq w.1 k₃
  calc sgn (w.1 ∘ Equiv.swap k₁ k₂) k₂ * sgn w.1 k₃ * inc w w' * sgn w.1 k₁ * sgn w.1 k₃
      = sgn (w.1 ∘ Equiv.swap k₁ k₂) k₂ * inc w w' * sgn w.1 k₁ * (sgn w.1 k₃ * sgn w.1 k₃) := by
        ring
    _ = _ := by
      rw [s3]
      ring

/-- **The zig-zag of the second cube against the edge at `k₃` of the first, for `b₃ = true`.**
Let `w → w'` be an edge at `k₃` of the first cube into a state `(0, 1, 1)`, and let `x`, `x'` be
the corresponding generators of the second cube, over the states `(1, 0, 0)` and `(0, 1, 1)`.
The sum over the matched pairs of the second cube from `x` to `x'` is minus the rescaling sign
times the incidence number of `w → w'`. -/
theorem zig_partner_of_true [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e') (hb : b₃ = true)
    {w w' : Gen Circ} {x x' : Gen Circ'} (h1 : w.1 k₁ = false) (h2 : w.1 k₂ = true)
    (h3 : w.1 k₃ = false) (hw' : w'.1 = update w.1 k₃ true)
    (hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂) (hx' : x'.1 = w'.1)
    (gm : GenMatches φ φ' circ circ' w x) (gm' : GenMatches φ φ' circ circ' w' x') :
    zig inc' e' x x' = -(triGauge sgn k₁ k₂ k₃ b₃ w'.1 * inc w w') := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hw'1 : w'.1 k₁ = false := by rw [hw', update_of_ne hT.ne₁₃, h1]
  have hw'2 : w'.1 k₂ = true := by rw [hw', update_of_ne hT.ne₂₃, h2]
  have hw'3 : w'.1 k₃ = true := by rw [hw', update_self]
  have hx'1 : x'.1 k₁ = false := by rw [hx', hw'1]
  have hx'2 : x'.1 k₂ = true := by rw [hx', hw'2]
  have hx'3 : x'.1 k₃ = true := by rw [hx', hw'3]
  have hxs : x.1 = update (update w.1 k₁ true) k₂ false := by
    rw [hx, comp_swap_of_kept hT.ne₁₂ h1 h2]
  have hx1 : x.1 k₁ = true := by rw [hxs, update_of_ne hT.ne₁₂, update_self]
  have hx2 : x.1 k₂ = false := by rw [hxs, update_self]
  have hx3 : x.1 k₃ = false := by
    rw [hxs, update_of_ne hT.ne₂₃.symm, update_of_ne hT.ne₁₃.symm, h3]
  have hxst : x.1 = update (update (update x'.1 k₂ false) k₁ true) k₃ false := by
    rw [hxs, hx', hw']
    funext k
    by_cases hk3 : k = k₃
    · subst hk3
      rw [update_self, update_of_ne hT.ne₂₃.symm, update_of_ne hT.ne₁₃.symm, h3]
    · by_cases hk2 : k = k₂
      · subst hk2
        rw [update_self, update_of_ne hk3, update_of_ne hT.ne₁₂.symm, update_self]
      · by_cases hk1 : k = k₁
        · subst hk1
          rw [update_of_ne hk2, update_self, update_of_ne hk3, update_self]
        · rw [update_of_ne hk2, update_of_ne hk1, update_of_ne hk3, update_of_ne hk1,
            update_of_ne hk2, update_of_ne hk3]
  obtain ⟨T₀, hT₀s, hT₀l, hz⟩ := zig_eq_of_kept_true hT' hI' hU hM' hb hx'1 hx'2 hx'3 hxst
  have hN1 : T₀.1 k₁ = false := by rw [hT₀s, update_of_ne hT.ne₁₂, hx'1]
  have hN2 : T₀.1 k₂ = false := by rw [hT₀s, update_self]
  have hN3 : T₀.1 k₃ = b₃ := by rw [hT₀s, update_of_ne hT.ne₂₃.symm, hx'3, hb]
  have hAs := hT'.absorbs₃_split hx1 hx2 hx3 hb
  have hA1 := hT'.absorbs₁ hN1 hN2 hN3
  have est : update T₀.1 k₁ true = update x.1 k₃ true := by
    rw [hxst, hT₀s, update_idem]
    funext k
    by_cases hk3 : k = k₃
    · subst hk3
      rw [update_self, update_of_ne hT.ne₁₃.symm, update_of_ne hT.ne₂₃.symm, hx'3]
    · rw [update_of_ne hk3]
  rw [est] at hA1
  have hmat : Matches φ' φ' (circ' x.1) (circ' T₀.1) :=
    hAs.matches hA1 hP.notMem' hP.surj'
  have gmT : GenMatches φ φ' circ circ' w T₀ :=
    ⟨gm.1.trans hmat, fun y => by rw [hT₀l _ (hP.notMem' y)]; exact gm.2 y⟩
  have hx'T : x'.1 = update T₀.1 k₂ true := by
    rw [hT₀s]
    exact (update_update_of_eq hx'2 false).symm
  have key := inc_eq_mul_of_genMatches hI hI' hm hΔ (x := w) (y := w') (x' := T₀) (y' := x')
    (c := k₃) (c' := k₂) h3 hw' hN2 hx'T (hT.ms _ _ h3) (hT'.ms _ _ hN2) gmT gm'
    (z := sgn' T₀.1 k₂ * sgn w.1 k₃) (by rw [mul_assoc, hS.sq, mul_one])
  have hxθ : x.1 ∘ Equiv.swap k₁ k₂ = w.1 := by rw [hx, comp_swap_comp_swap]
  have hNθ : update w'.1 k₂ false ∘ Equiv.swap k₁ k₂ = update w'.1 k₂ false :=
    comp_swap_of_eq (by rw [update_of_ne hT.ne₁₂, hw'1, update_self])
  subst hb
  rw [hz, key, hT₀s, hx', hs x.1 k₃, hs _ k₁, hs _ k₂, hxθ, hNθ, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm,
    triGauge_of_true hw'3]
  have s3 := hS.sq w.1 k₃
  calc sgn w.1 k₃ * sgn (update w'.1 k₂ false) k₂ *
        (sgn (update w'.1 k₂ false) k₁ * sgn w.1 k₃ * inc w w')
      = sgn (update w'.1 k₂ false) k₂ * sgn (update w'.1 k₂ false) k₁ * inc w w' *
        (sgn w.1 k₃ * sgn w.1 k₃) := by ring
    _ = _ := by
      rw [s3]
      ring

end Key

section Partner

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn sgn' : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}

/-- The generator `x` of the second cube is the partner of the generator `w` of the first: it
lies over the corresponding state and labels the circles through the common points as `w`
does. -/
def Partner (φ : Y → X) (φ' : Y → X') (circ : ∀ s, X → Circ s) (circ' : ∀ s, X' → Circ' s)
    (k₁ k₂ k₃ : ι) (b₃ : Bool) (w : Gen Circ) (x : Gen Circ') : Prop :=
  GenMatches φ φ' circ circ' w x ∧ x.1 = partnerState k₁ k₂ k₃ b₃ w.1

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- Being partners is symmetric. -/
theorem Partner.symm (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) {w : Gen Circ} {x : Gen Circ'}
    (h : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x) :
    Partner φ' φ circ' circ k₁ k₂ k₃ b₃ x w :=
  ⟨h.1.symm, by rw [h.2, partnerState_partnerState h13 h23]⟩

/-- The rescaling sign of the corresponding state. -/
theorem triGauge_partnerState (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (s : ι → Bool) :
    triGauge sgn k₁ k₂ k₃ b₃ (partnerState k₁ k₂ k₃ b₃ s) = triGauge sgn k₁ k₂ k₃ b₃ s := by
  by_cases h3 : s k₃ = b₃
  · have e : partnerState k₁ k₂ k₃ b₃ s = s := if_pos h3
    rw [e]
  · rw [triGauge_of_ne h3, triGauge_of_ne]
    rw [partnerState_apply₃ h13 h23]
    exact h3

/-- **Incidence numbers between partners over states of the same kind.**  For two generators
of the first cube left over by the matchings, both over states that resolve `k₃` by `b₃` or both
over states that resolve it by `!b₃`, the incidence number of their partners is their incidence
number, rescaled at both ends. -/
theorem inc_partner_of_same (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc') {w w' : Gen Circ} {x x' : Gen Circ'}
    (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (hsame : w.1 k₃ = b₃ ↔ w'.1 k₃ = b₃) :
    inc' x x' = triGauge sgn k₁ k₂ k₃ b₃ w.1 * triGauge sgn k₁ k₂ k₃ b₃ w'.1 * inc w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  by_cases h3 : w.1 k₃ = b₃
  · -- both over states `(0, 1, b₃)`
    have h3' := hsame.1 h3
    have hx : x.1 = w.1 := hp.2.trans (if_pos h3)
    have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos h3')
    have h1 : w.1 k₁ = false := by
      rcases hw with hw | hw
      · exact absurd h3 hw
      · exact hw.1
    have h2 : w.1 k₂ = true := by
      rcases hw with hw | hw
      · exact absurd h3 hw
      · exact hw.2
    have h1' : w'.1 k₁ = false := by
      rcases hw' with hw' | hw'
      · exact absurd h3' hw'
      · exact hw'.1
    by_cases hedge : ∃ c, w.1 c = false ∧ w'.1 = update w.1 c true
    · obtain ⟨c, hc, hy⟩ := hedge
      have hc1 : c ≠ k₁ := by
        rintro rfl
        rw [hy, update_self] at h1'
        exact Bool.noConfusion h1'
      have hc2 : c ≠ k₂ := by
        rintro rfl
        rw [hc] at h2
        exact Bool.noConfusion h2
      have hc3 : c ≠ k₃ := by
        rintro rfl
        rw [hy, update_self] at h3'
        rw [hc, ← h3'] at h3
        exact Bool.noConfusion h3
      refine inc_eq_mul_of_genMatches hI hI' hm hΔ (c := c) (c' := c) hc hy (by rw [hx, hc])
        (by rw [hx', hy, hx]) (hT.ms _ _ hc) (hT'.ms _ _ (by rw [hx, hc])) hp.1 hp'.1 ?_
      rw [hs, hx, Equiv.swap_apply_of_ne_of_ne hc1 hc2, hy]
      exact sgn_swap_of_kept hS hT.ne₁₂ h1 h2 h3 hc1 hc2 hc3 hc
    · have z1 : inc w w' = 0 := by
        by_contra hne
        exact hedge (hI.support _ _ hne)
      have z2 : inc' x x' = 0 := by
        by_contra hne
        obtain ⟨c, hc, hy⟩ := hI'.support _ _ hne
        exact hedge ⟨c, by rw [← hx, hc], by rw [← hx', hy, hx]⟩
      rw [z1, z2, mul_zero]
  · -- both over states that resolve `k₃` by `!b₃`
    have h3' : ¬ w'.1 k₃ = b₃ := fun h => h3 (hsame.2 h)
    have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ := hp.2.trans (if_neg h3)
    have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ := hp'.2.trans (if_neg h3')
    rw [triGauge_of_ne h3, triGauge_of_ne h3', one_mul, one_mul]
    by_cases hedge : ∃ c, w.1 c = false ∧ w'.1 = update w.1 c true
    · obtain ⟨c, hc, hy⟩ := hedge
      have hc' : x.1 (Equiv.swap k₁ k₂ c) = false := by
        rw [hx, comp_apply, Equiv.swap_apply_self, hc]
      refine inc_eq_of_genMatches hI hI' hm hΔ (c := c) (c' := Equiv.swap k₁ k₂ c) hc hy hc'
        (by rw [hx', hy, update_comp_swap, hx]) (hT.ms _ _ hc) (hT'.ms _ _ hc') hp.1 hp'.1 ?_
      rw [hs, hx, comp_swap_comp_swap, Equiv.swap_apply_self]
    · have z1 : inc w w' = 0 := by
        by_contra hne
        exact hedge (hI.support _ _ hne)
      have z2 : inc' x x' = 0 := by
        by_contra hne
        obtain ⟨c, hc, hy⟩ := hI'.support _ _ hne
        refine hedge ⟨Equiv.swap k₁ k₂ c, ?_, ?_⟩
        · rw [hx] at hc
          exact hc
        · have e1 : w'.1 = x'.1 ∘ Equiv.swap k₁ k₂ := by rw [hx', comp_swap_comp_swap]
          rw [e1, hy, update_comp_swap, hx, comp_swap_comp_swap]
      rw [z1, z2]

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The sum over the matched pairs vanishes between two remaining generators over states of the
same kind. -/
theorem zig_eq_zero_of_same [Fintype (Gen Circ)]
    (hT : IsTriangleCube circ p q k₁ k₂ k₃ b₃ W)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    {w w' : Gen Circ} (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (hsame : w.1 k₃ = b₃ ↔ w'.1 k₃ = b₃) : zig inc e w w' = 0 := by
  by_contra h
  rcases zig_ne_zero hT hI hM hw hw' h with ⟨hb, -, -, h3, hst⟩ | ⟨hb, -, -, h3, hst⟩
  · have h3' := hsame.1 (h3.trans hb.symm)
    rw [hst, update_self, hb] at h3'
    exact Bool.noConfusion h3'
  · have h3' := hsame.2 (h3.trans hb.symm)
    rw [hst, update_self, hb] at h3'
    exact Bool.noConfusion h3'

end Partner

section Mixed

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn sgn' : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}

/-- **The zig-zag of the second cube between partners over states of different kinds.**  For
two generators of the first cube left over by the matchings, one over a state that resolves
`k₃` by `b₃` and one over a state that resolves it by `!b₃`, the sum over the matched pairs of
the second cube between their partners is minus their incidence number, rescaled at both
ends. -/
theorem zig_partner_of_mixed [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e') {w w' : Gen Circ} {x x' : Gen Circ'}
    (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x')
    (hmixed : ¬ (w.1 k₃ = b₃ ↔ w'.1 k₃ = b₃)) :
    zig inc' e' x x' =
      -(triGauge sgn k₁ k₂ k₃ b₃ w.1 * triGauge sgn k₁ k₂ k₃ b₃ w'.1 * inc w w') := by
  have hT := hP.tri
  have hT' := hP.tri'
  by_cases hcfg : w.1 k₁ = false ∧ w.1 k₂ = true ∧ w.1 k₃ = false ∧ w'.1 = update w.1 k₃ true
  · obtain ⟨h1, h2, h3, hst⟩ := hcfg
    have h3' : w'.1 k₃ = true := by rw [hst, update_self]
    rcases Bool.eq_false_or_eq_true b₃ with hb | hb
    · have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ :=
        hp.2.trans (if_neg (by rw [h3, hb]; decide))
      have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos (h3'.trans hb.symm))
      have key := zig_partner_of_true hP hm hΔ hU hS hs hI hI' hM' hb h1 h2 h3 hst hx hx'
        hp.1 hp'.1
      have g : triGauge sgn k₁ k₂ k₃ b₃ w.1 = 1 :=
        triGauge_of_ne (by rw [h3, hb]; decide)
      rw [key, g, one_mul]
    · have hx : x.1 = w.1 := hp.2.trans (if_pos (h3.trans hb.symm))
      have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ :=
        hp'.2.trans (if_neg (by rw [h3', hb]; decide))
      have key := zig_partner_of_false hP hm hΔ hU hS hs hI hI' hM' hb h1 h2 h3 hst hx hx'
        hp.1 hp'.1
      have g : triGauge sgn k₁ k₂ k₃ b₃ w'.1 = 1 :=
        triGauge_of_ne (by rw [h3', hb]; decide)
      rw [key, g, mul_one]
  · have z1 : inc w w' = 0 := by
      by_contra hne
      obtain ⟨c, hc, hy⟩ := hI.support _ _ hne
      have hck : c = k₃ := by
        by_contra hck
        apply hmixed
        rw [hy, update_of_ne (Ne.symm hck)]
      subst hck
      apply hcfg
      rcases hw with hw3 | ⟨hw1, hw2⟩
      · rcases hw' with hw'3 | ⟨hw'1, hw'2⟩
        · exact absurd (iff_of_false hw3 hw'3) hmixed
        · rw [hy, update_of_ne hT.ne₁₃] at hw'1
          rw [hy, update_of_ne hT.ne₂₃] at hw'2
          exact ⟨hw'1, hw'2, hc, hy⟩
      · exact ⟨hw1, hw2, hc, hy⟩
    have z2 : zig inc' e' x x' = 0 := by
      by_contra hne
      have hxr : RestState k₁ k₂ k₃ b₃ x.1 := by
        rw [hp.2]
        exact hw.partnerState hT.ne₁₃ hT.ne₂₃
      have hx'r : RestState k₁ k₂ k₃ b₃ x'.1 := by
        rw [hp'.2]
        exact hw'.partnerState hT.ne₁₃ hT.ne₂₃
      have hx3 : x.1 k₃ = w.1 k₃ := by rw [hp.2, partnerState_apply₃ hT.ne₁₃ hT.ne₂₃]
      have hx'3 : x'.1 k₃ = w'.1 k₃ := by rw [hp'.2, partnerState_apply₃ hT.ne₁₃ hT.ne₂₃]
      apply hcfg
      rcases zig_ne_zero hT' hI' hM' hxr hx'r hne with ⟨hb, g1, g2, g3, gst⟩ |
        ⟨hb, g1, g2, g3, gst⟩
      · have hw3 : w.1 k₃ = b₃ := by rw [← hx3, g3, hb]
        have hx : x.1 = w.1 := hp.2.trans (if_pos hw3)
        have hw'3 : w'.1 k₃ ≠ b₃ := by
          rw [← hx'3, gst, update_self, hb]
          decide
        have hx' : x'.1 = w'.1 ∘ Equiv.swap k₁ k₂ := hp'.2.trans (if_neg hw'3)
        rw [hx] at g1 g2 g3 gst
        refine ⟨g1, g2, g3, ?_⟩
        have e1 : w'.1 = x'.1 ∘ Equiv.swap k₁ k₂ := by rw [hx', comp_swap_comp_swap]
        rw [e1, gst, update_comp_swap, Equiv.swap_apply_of_ne_of_ne hT.ne₁₃.symm hT.ne₂₃.symm,
          ← comp_swap_of_kept hT.ne₁₂ g1 g2, comp_swap_comp_swap]
      · have hw'3 : w'.1 k₃ = b₃ := by rw [← hx'3, g3, hb]
        have hx' : x'.1 = w'.1 := hp'.2.trans (if_pos hw'3)
        have hxk1 : x.1 k₁ = true := by
          rw [gst, update_of_ne hT.ne₁₃, update_self]
        have hxk2 : x.1 k₂ = false := by
          rw [gst, update_of_ne hT.ne₂₃, update_of_ne hT.ne₁₂.symm, update_self]
        have hxk3 : x.1 k₃ = false := by rw [gst, update_self]
        have hw3 : w.1 k₃ ≠ b₃ := by
          rw [← hx3, hxk3, hb]
          decide
        have hx : x.1 = w.1 ∘ Equiv.swap k₁ k₂ := hp.2.trans (if_neg hw3)
        have e1 : w.1 = x.1 ∘ Equiv.swap k₁ k₂ := by rw [hx, comp_swap_comp_swap]
        rw [hx'] at g1 g2 g3 gst
        have hw1 : w.1 k₁ = false := by rw [e1, comp_swap_left, hxk2]
        have hw2 : w.1 k₂ = true := by rw [e1, comp_swap_right, hxk1]
        have hw3' : w.1 k₃ = false := by rw [← hx3, hxk3]
        refine ⟨hw1, hw2, hw3', ?_⟩
        funext k
        by_cases hk3 : k = k₃
        · subst hk3
          rw [update_self, g3]
        · rw [update_of_ne hk3]
          by_cases hk1 : k = k₁
          · subst hk1
            rw [g1, hw1]
          · by_cases hk2 : k = k₂
            · subst hk2
              rw [g2, hw2]
            · rw [e1, comp_swap_of_ne _ hk1 hk2, gst, update_of_ne hk3, update_of_ne hk1,
                update_of_ne hk2]
    rw [z1, z2, mul_zero, neg_zero]

end Mixed

/-- A relation between two types under which every element of either has exactly one partner is
the graph of a bijection. -/
theorem exists_equiv_of_rel {A B : Sort*} (r : A → B → Prop) (h1 : ∀ a, ∃ b, r a b)
    (h2 : ∀ b, ∃ a, r a b) (h3 : ∀ a b b', r a b → r a b' → b = b')
    (h4 : ∀ a a' b, r a b → r a' b → a = a') : ∃ β : A ≃ B, ∀ a, r a (β a) := by
  choose f hf using h1
  choose g hg using h2
  exact ⟨⟨f, g, fun a => h4 _ _ _ (hg (f a)) (hf a), fun b => h3 _ _ _ (hf (g b)) (hg b)⟩, hf⟩

section Main

variable {ι X X' Y : Type*} [DecidableEq ι] [Fintype X] [Fintype X']
  {Circ Circ' : (ι → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι → X'}
  {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
  {m Δ : Bool → Bool → Bool → Λ} {sgn sgn' : (ι → Bool) → ι → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}
  {e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
    (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ}
  {e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
    (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ'}

/-- **The reduced matrices of the two cubes of a triangle.**  After cancelling the matched pairs
in both cubes, the entry of the reduced matrix of the second cube between the partners of two
remaining generators of the first cube is the entry of the reduced matrix of the first cube
between the two generators, rescaled at both ends. -/
theorem redMatrix_partner [Fintype (Gen Circ)] [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hS : IsSignSystem sgn)
    (hs : ∀ s c, sgn' s c = sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
    (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hM : IsTriangleMatching circ k₁ k₂ k₃ b₃ W e)
    (hM' : IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e') {w w' : Gen Circ} {x x' : Gen Circ'}
    (hw : RestState k₁ k₂ k₃ b₃ w.1) (hw' : RestState k₁ k₂ k₃ b₃ w'.1)
    (hp : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w x)
    (hp' : Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w' x') :
    redMatrix inc' e' x x' =
      triGauge sgn k₁ k₂ k₃ b₃ w.1 * triGauge sgn k₁ k₂ k₃ b₃ w'.1 * redMatrix inc e w w' := by
  have hT := hP.tri
  have hT' := hP.tri'
  have hxr : RestState k₁ k₂ k₃ b₃ x.1 := by
    rw [hp.2]
    exact hw.partnerState hT.ne₁₃ hT.ne₂₃
  have hx'r : RestState k₁ k₂ k₃ b₃ x'.1 := by
    rw [hp'.2]
    exact hw'.partnerState hT.ne₁₃ hT.ne₂₃
  have hx3 : x.1 k₃ = w.1 k₃ := by rw [hp.2, partnerState_apply₃ hT.ne₁₃ hT.ne₂₃]
  have hx'3 : x'.1 k₃ = w'.1 k₃ := by rw [hp'.2, partnerState_apply₃ hT.ne₁₃ hT.ne₂₃]
  unfold redMatrix
  by_cases hsame : w.1 k₃ = b₃ ↔ w'.1 k₃ = b₃
  · have hsame' : x.1 k₃ = b₃ ↔ x'.1 k₃ = b₃ := by rw [hx3, hx'3]; exact hsame
    rw [zig_eq_zero_of_same hT hI hM hw hw' hsame,
      zig_eq_zero_of_same hT' hI' hM' hxr hx'r hsame',
      inc_partner_of_same hP hm hΔ hS hs hI hI' hw hw' hp hp' hsame, sub_zero, sub_zero]
  · have hmixed' : ¬ (x.1 k₃ = b₃ ↔ x'.1 k₃ = b₃) := by rw [hx3, hx'3]; exact hsame
    have hS' : IsSignSystem sgn' := hS.swap k₁ k₂ hs
    have k1 := zig_partner_of_mixed hP hm hΔ hU hS hs hI hI' hM' hw hw' hp hp' hsame
    have k2 := zig_partner_of_mixed hP.symm hm hΔ hU hS' (swap_swap_sign k₁ k₂ hs) hI' hI hM
      hxr hx'r (hp.symm hT.ne₁₃ hT.ne₂₃) (hp'.symm hT.ne₁₃ hT.ne₂₃) hmixed'
    rw [triGauge_swap hT.ne₁₂ hs hxr, triGauge_swap hT.ne₁₂ hs hx'r, hp.2, hp'.2,
      triGauge_partnerState hT.ne₁₃ hT.ne₂₃, triGauge_partnerState hT.ne₁₃ hT.ne₂₃] at k2
    have u1 := triGauge_mul_self hS k₁ k₂ k₃ b₃ w.1
    have u2 := triGauge_mul_self hS k₁ k₂ k₃ b₃ w'.1
    rw [k1, k2]
    generalize triGauge sgn k₁ k₂ k₃ b₃ w.1 = a at *
    generalize triGauge sgn k₁ k₂ k₃ b₃ w'.1 = b at *
    have e1 : inc' x x' - -(a * b * inc w w') =
        (a * a) * (b * b) * inc' x x' + a * b * inc w w' := by
      rw [u1, u2]
      ring
    rw [e1]
    ring

/-- **The matchings of the two cubes of a triangle.**  Two cubes of circles with a triangle that
agree off the triangle (`KhovanovR3.IsTrianglePair`), the signs of the second being the signs of
the first read through the exchange of `k₁` and `k₂`, have matchings
(`KhovanovR3.IsTriangleMatching`) and a bijection `β` between the generators they leave over
such that the reduced matrix of the second cube, read through `β`, is the reduced matrix of the
first cube rescaled by signs, which depend only on the states of the generators.  A generator
and its image under `β` label the circles through the common points in the same way, over the
same state if it resolves `k₃` by `b₃` and over the state with the resolutions of `k₁` and `k₂`
exchanged otherwise. -/
theorem IsTrianglePair.exists_matchings [Fintype (Gen Circ)] [Fintype (Gen Circ')]
    (hP : IsTrianglePair circ p q circ' p' q' k₁ k₂ k₃ b₃ W W' φ φ')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    {sgn : (ι → Bool) → ι → ℤ} (hsq : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    (hI : IsCubeIncidence circ p q m Δ (fun s c => (sgn s c : Λ)) inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ
      (fun s c => (sgn (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c) : Λ)) inc') :
    ∃ (e : (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕
        (Src Circ k₁ k₂ k₃ b₃ ⊕ Tgt Circ k₁ k₂ k₃ b₃) ⊕ Rest Circ k₁ k₂ k₃ b₃ ≃ Gen Circ)
      (e' : (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕
        (Src Circ' k₁ k₂ k₃ b₃ ⊕ Tgt Circ' k₁ k₂ k₃ b₃) ⊕ Rest Circ' k₁ k₂ k₃ b₃ ≃ Gen Circ')
      (β : Rest Circ k₁ k₂ k₃ b₃ ≃ Rest Circ' k₁ k₂ k₃ b₃) (u : Rest Circ k₁ k₂ k₃ b₃ → ℤ),
      IsTriangleMatching circ k₁ k₂ k₃ b₃ W e ∧ IsTriangleMatching circ' k₁ k₂ k₃ b₃ W' e' ∧
      (∀ w, u w * u w = 1) ∧
      (∀ w, GenMatches φ φ' circ circ' w.1 (β w).1) ∧
      (∀ w, (β w).1.1 = if w.1.1 k₃ = b₃ then w.1.1 else w.1.1 ∘ Equiv.swap k₁ k₂) ∧
      (∀ w w', redMatrix inc' e' (β w).1 (β w').1 =
        (u w : Λ) * (u w' : Λ) * redMatrix inc e w.1 w'.1) ∧
      ∀ w w', w.1.1 = w'.1.1 → u w = u w' := by
  have hS : IsSignSystem sgn := ⟨hsq, hanti⟩
  have hSL := hS.intCast (Λ := Λ)
  have hT := hP.tri
  have hT' := hP.tri'
  obtain ⟨e, hM⟩ := hT.exists_matching
  obtain ⟨e', hM'⟩ := hT'.exists_matching
  obtain ⟨β, hβ⟩ := exists_equiv_of_rel
    (fun (w : Rest Circ k₁ k₂ k₃ b₃) (x : Rest Circ' k₁ k₂ k₃ b₃) =>
      Partner φ φ' circ circ' k₁ k₂ k₃ b₃ w.1 x.1)
    (fun w => by
      obtain ⟨x, hx, gm⟩ := (hP.matches_partnerState w.2).exists_gen hT'.surj w.1
      have hxr : RestState k₁ k₂ k₃ b₃ x.1 := by
        rw [hx]
        exact RestState.partnerState hT.ne₁₃ hT.ne₂₃ w.2
      exact ⟨⟨x, hxr⟩, gm, hx⟩)
    (fun x => by
      obtain ⟨w, hw, gm⟩ := (hP.symm.matches_partnerState x.2).exists_gen hT.surj x.1
      have hwr : RestState k₁ k₂ k₃ b₃ w.1 := by
        rw [hw]
        exact RestState.partnerState hT.ne₁₃ hT.ne₂₃ x.2
      exact ⟨⟨w, hwr⟩, gm.symm, by rw [hw, partnerState_partnerState hT.ne₁₃ hT.ne₂₃]⟩)
    (fun w x x' h h' => Subtype.ext (h.1.unique_right hT'.surj h'.1 (h.2.trans h'.2.symm)))
    (fun w w' x h h' => Subtype.ext (h.1.symm.unique_right hT.surj h'.1.symm (by
      have e1 := (h.symm hT.ne₁₃ hT.ne₂₃).2
      have e2 := (h'.symm hT.ne₁₃ hT.ne₂₃).2
      exact e1.trans e2.symm)))
  exact ⟨e, e', β, fun w => triGauge sgn k₁ k₂ k₃ b₃ w.1.1, hM, hM',
    fun w => triGauge_mul_self hS k₁ k₂ k₃ b₃ w.1.1, fun w => (hβ w).1, fun w => (hβ w).2,
    fun w w' => by
      rw [triGauge_intCast, triGauge_intCast]
      exact redMatrix_partner hP hm hΔ hU hSL (fun _ _ => rfl) hI hI' hM hM' w.2 w'.2
        (hβ w) (hβ w'),
    fun w w' hww => congrArg (triGauge sgn k₁ k₂ k₃ b₃) hww⟩

end Main

end KhovanovR3
