/-
Cancelling a matching in a cube of circles keeps the filtered homology: curls and bigons.
-/
import Canon.Lemmas.Khovanov.CurlCube
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Filtration.Cancellation

/-!
# Filtered homology of a cube of circles with a curl or a bigon

The differential of a cube of circles with structure constants of Lee type does not lower the
degree of a generator, so it respects the filtration by degree.  This file shows that the
filtered homology of a large cube is that of a small cube, up to a shift of the degree, when the
generators of the large cube outside the lifts of the generators of the small cube are matched
in pairs of equal degrees; and it applies this to a curl and to a bigon.

## Main results

* `ReidemeisterII.IsCubeIncidence.gauge`: rescaling the incidence numbers by a sign at each
  state rescales the signs of the edges.
* `KhovanovB.CubeFace.filteredEquiv_of_matching`: the cancellation of a matching of the large
  cube, in terms of the incidence numbers of `KhovanovB.CubeCommutes.cubeIncidence`.
* `KhovanovB.CubeFace.IsCurl.filteredEquiv`: the cube of a diagram with a curl.
* `KhovanovB.CubeFace.filteredEquiv_of_isBigon`: the cube of a diagram with a bigon.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes FilteredComplex

section Gauge

variable {Λ : Type*} [CommRing Λ] {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {m Δ : Bool → Bool → Bool → Λ}
  {sgn : (ι → Bool) → ι → Λ} {inc : Gen Circ → Gen Circ → Λ}

/-- Multiplying the incidence numbers of a cube by a number `η s` at each of their two states
gives an incidence function of the cube for the signs multiplied by these numbers at the two
ends of each edge. -/
theorem _root_.ReidemeisterII.IsCubeIncidence.gauge (hI : IsCubeIncidence circ p q m Δ sgn inc) (η : (ι → Bool) → Λ) :
    IsCubeIncidence circ p q m Δ (fun s c => η s * sgn s c * η (update s c true))
      (fun x y => η x.1 * inc x y * η y.1) where
  support x y h := hI.support x y fun h0 => h (by
    show η x.1 * inc x y * η y.1 = 0
    rw [h0, mul_zero, zero_mul])
  of_not_agree x y c hc hy hag := by
    show η x.1 * inc x y * η y.1 = 0
    rw [hI.of_not_agree x y c hc hy hag, mul_zero, zero_mul]
  split x y c hc hy hag hpq := by
    show η x.1 * inc x y * η y.1 = η x.1 * sgn x.1 c * η (update x.1 c true) * _
    rw [hI.split x y c hc hy hag hpq, congrArg η hy]
    ring
  merge x y c hc hy hag hpq := by
    show η x.1 * inc x y * η y.1 = η x.1 * sgn x.1 c * η (update x.1 c true) * _
    rw [hI.merge x y c hc hy hag hpq, congrArg η hy]
    ring

end Gauge

section Matching

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ}

/-- **Cancelling a matching of a cube of circles.**  Let the structure constants be of Lee type,
so that the incidence numbers of the large cube do not lower degrees, and let the incidence
matrix of the large cube square to zero.  Suppose its generators are divided into three families
by a bijection `e`: the families `e (inl k)` and `e (inr (inl k))` are matched, with incidence
number a sign `z k` on matched pairs and zero otherwise, and with equal degrees on matched pairs;
the third family `e (inr (inr w))` is indexed by the generators of the small cube, has the
incidence numbers of the small cube up to signs `η` of the states, and degrees shifted by `δ`;
and no zig-zag through a matched pair joins two generators of the third family.  Then the two
cubes have the same filtered homology, for the degree filtrations shifted by `k - δ` and by
`k`. -/
theorem filteredEquiv_of_matching {K : Type*} [Fintype K] [DecidableEq K]
    (hsurj' : ∀ s, Surjective (circ' s))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hsq : (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) *
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) = 0)
    (e : K ⊕ K ⊕ Gen Circ ≃ Gen Circ') (z : K → ℤ) (hz : ∀ k, z k * z k = 1)
    (hd : ∀ k, cubeIncidence circ' p' q' m Δ (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = z k)
    (hod : ∀ k k', k ≠ k' →
      cubeIncidence circ' p' q' m Δ (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0)
    (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1)
    (hw : ∀ w w', cubeIncidence circ' p' q' m Δ (e (Sum.inr (Sum.inr w)))
      (e (Sum.inr (Sum.inr w'))) = η w.1 * cubeIncidence circ p q m Δ w w' * η w'.1)
    (hx : ∀ k w w', cubeIncidence circ' p' q' m Δ (e (Sum.inr (Sum.inr w)))
        (e (Sum.inr (Sum.inl k))) *
      cubeIncidence circ' p' q' m Δ (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) = 0)
    (hK : ∀ k, CubeDegree.qDegree (e (Sum.inl k)) = CubeDegree.qDegree (e (Sum.inr (Sum.inl k))))
    (δ : ℤ) (hW : ∀ w, CubeDegree.qDegree (e (Sum.inr (Sum.inr w))) = CubeDegree.qDegree w + δ)
    (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ')) fun x => CubeDegree.qDegree x + (k - δ))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k) := by
  classical
  have hzQ : ∀ k, (z k : ℚ) * (z k : ℚ) = 1 := fun k => by exact_mod_cast hz k
  have hηQ : ∀ s, (η s : ℚ) * (η s : ℚ) = 1 := fun s => by exact_mod_cast hη s
  -- cancel the matching
  have key := filteredEquiv_matching
    (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) hsq e
    (fun k => Units.mkOfMulEqOne (z k : ℚ) (z k : ℚ) (hzQ k))
    (fun k k' => by
      rw [Matrix.of_apply]
      by_cases h : k = k'
      · subst h
        rw [hd, if_pos rfl]
        rfl
      · rw [hod k k' h, if_neg h, Int.cast_zero])
    (Matrix.of fun w w' : Gen Circ =>
      ((η w.1 * cubeIncidence circ p q m Δ w w' * η w'.1 : ℤ) : ℚ))
    (fun w w' => by
      rw [Matrix.of_apply, Matrix.of_apply, hw, Finset.sum_eq_zero, sub_zero]
      intro k _
      rw [Matrix.of_apply, Matrix.of_apply, mul_right_comm, ← Int.cast_mul, hx, Int.cast_zero,
        zero_mul])
    (fun x => CubeDegree.qDegree x + (k - δ))
    (fun g g' h => by
      have h0 : cubeIncidence circ' p' q' m Δ g g' ≠ 0 := fun h0 => h (by
        rw [Matrix.of_apply, h0, Int.cast_zero])
      rcases (CubeDegree.qDegree_of_cubeIncidence_ne_zero circ' p' q' hsurj'
        (fun s s' c hc hs' => hs' ▸ hMS' s c hc) m Δ hm' hΔ' h0).2 with h1 | h1 <;> omega)
    (fun k => by rw [hK])
  have hdeg : (fun w : Gen Circ => CubeDegree.qDegree (e (Sum.inr (Sum.inr w))) + (k - δ)) =
      fun w => CubeDegree.qDegree w + k := by
    funext w
    rw [hW]
    ring
  rw [hdeg] at key
  -- remove the signs of the states
  have key2 := filteredEquiv_reindex
    (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ))
    (Matrix.of fun w w' : Gen Circ =>
      ((η w.1 * cubeIncidence circ p q m Δ w w' * η w'.1 : ℤ) : ℚ))
    (Equiv.refl (Gen Circ)) (fun x => Units.mkOfMulEqOne (η x.1 : ℚ) (η x.1 : ℚ) (hηQ x.1))
    (fun x y => by
      rw [Matrix.of_apply, Matrix.of_apply]
      show (η x.1 : ℚ) * (cubeIncidence circ p q m Δ x y : ℚ) =
        ((η x.1 * cubeIncidence circ p q m Δ x y * η y.1 : ℤ) : ℚ) * (η y.1 : ℚ)
      push_cast
      linear_combination (-((η x.1 : ℚ) * (cubeIncidence circ p q m Δ x y : ℚ))) * hηQ y.1)
    (fun x => CubeDegree.qDegree x + k)
  exact key.trans key2.symm

end Matching

section Curl

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {j : Fin n → Fin n'} {κ : Fin n'}
  {ext : Bool → (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] in
/-- The crossings outside the face that a state of a cube with a curl smooths by `1`: the
crossing of the curl, if it is smoothed by `1`. -/
theorem IsCurl.card_off (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b) (t : Bool)
    (s : Fin n → Bool) :
    ((Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext t s c' = true).card : ℤ) =
      if t then 1 else 0 := by
  have h : (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext t s c' = true) =
      if t then {κ} else ∅ := by
    ext c'
    rcases hC.cases c' with rfl | ⟨c, rfl⟩
    · cases t <;> simp [hC.ext_κ, hC.j_ne]
    · have h1 : ¬ ∀ c₁, j c₁ ≠ j c := fun h => h c rfl
      cases t <;> simp [h1, hC.j_ne c]
  rw [h]
  cases t <;> rfl

/-- **The cube of a diagram with a curl.**  Let the large cube be the small cube with a curl
added, whose small circle appears when the crossing of the curl is resolved by `b`, and let the
structure constants be symmetric, unital and of Lee type.  If the incidence matrix of the large
cube squares to zero, the two cubes have the same filtered homology, the degrees of the large
cube being shifted by `1` if `b` is `false` and by `-2` if `b` is `true`. -/
theorem IsCurl.filteredEquiv (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hsurj' : ∀ s, Surjective (circ' s))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hsq : (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) *
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) = 0) (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ'))
        fun x => CubeDegree.qDegree x + (k + if b then -2 else 1))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k) := by
  classical
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face j hC.face.inj (ext b) (hC.ext_update b)
    (hC.ext_j b)
  have hI := (isCubeIncidence_cubeIncidence circ p q m Δ).gauge η
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' m Δ
  have hFO := hC.faceO hMS'
  have hF := hC.face
  have hne : W.Nonempty := hC.nonempty
  have hempty : ¬ (∅ : Set X').Nonempty := Set.not_nonempty_empty
  cases b with
  | false =>
    obtain ⟨e, hL1, hL2, hL3, hd, hod, hw, hx⟩ :=
      hC.exists_matching_false hMS' hMS hI hI' hm hΔ hU hg
    have key := filteredEquiv_of_matching hsurj' hMS' hm' hΔ' hsq e
      (fun k => edgeSign (ext false k.1) κ) (fun k => CubeRelabel.edgeSign_mul_self _ _) hd hod η hη
      hw (fun k w w' => by rw [hx k w', mul_zero])
      (fun k => by
        rw [(hL1 k).qDegree hFO, (hL2 k).qDegree hF, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      (-1) (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp) k
    have e1 : k - -1 = k + if false = true then -2 else 1 := by
      rw [if_neg Bool.false_ne_true]
      ring
    rw [e1] at key
    exact key
  | true =>
    obtain ⟨e, hL1, hL2, hL3, hd, hod, hw, hx⟩ :=
      hC.exists_matching_true hMS' hMS hI hI' hm hΔ hU hg
    have key := filteredEquiv_of_matching hsurj' hMS' hm' hΔ' hsq e
      (fun k => edgeSign (ext false k.1) κ) (fun k => CubeRelabel.edgeSign_mul_self _ _) hd hod η hη
      hw (fun k w w' => by rw [hx w k, zero_mul])
      (fun k => by
        rw [(hL1 k).qDegree hF, (hL2 k).qDegree hFO, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      2 (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp only [Bool.false_eq_true, if_false, if_true]
        ring) k
    have e1 : k - 2 = k + if true = true then -2 else 1 := by
      rw [if_pos rfl]
      ring
    rw [e1] at key
    exact key

end Curl

section Bigon

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {j : Fin n → Fin n'} {a b : Fin n'}
  {ext : (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {W : Set X'} {A B : X'}

/-- **The cube of a diagram with a bigon.**  Let the large cube have a bigon at the crossings
`a`, `b`, let the small cube be its face of the states that resolve `a` by `0` and `b` by `1`,
and let the structure constants be symmetric, unital and of Lee type.  If the incidence matrix
of the large cube squares to zero, the two cubes have the same filtered homology, the degrees of
the large cube being shifted by `-1`. -/
theorem filteredEquiv_of_isBigon (hB : IsBigon circ' p' q' a b W A B)
    (hF : IsFace circ p q circ' p' q' j ext φ ∅) (hFa : ∀ s, ext s a = false)
    (hFb : ∀ s, ext s b = true) (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c')
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hsq : (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) *
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) = 0) (k : ℤ) :
    FilteredEquiv
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ')) fun x => CubeDegree.qDegree x + (k - 1))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k) := by
  classical
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face j hF.inj ext hF.ext_update hF.ext_apply
  have hI := (isCubeIncidence_cubeIncidence circ p q m Δ).gauge η
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' m Δ
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases hMS hMS' hI hI' hm hΔ hU hg
  have hempty : ¬ (∅ : Set X').Nonempty := Set.not_nonempty_empty
  -- the only crossing outside the face that the face resolves by `1` is `b`
  have hjb : ∀ c, j c ≠ b := fun c hc => by
    have h := hFb (fun _ => false)
    rw [← hc, hF.ext_apply] at h
    exact Bool.noConfusion h
  have hoff : ∀ s, (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true) = {b} := by
    intro s
    ext c'
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, h'⟩
      rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
      · rw [hFa] at h'
        exact Bool.noConfusion h'
      · rfl
      · exact absurd rfl (h c)
    · rintro rfl
      exact ⟨Finset.mem_univ _, hjb, hFb s⟩
  refine filteredEquiv_of_matching hB.surj hMS' hm' hΔ' hsq e
    (Sum.elim (fun T => edgeSign T.1.1 a) fun T => edgeSign (e (Sum.inl (Sum.inr T))).1 b)
    ?_ ?_ h8 η hη h9 ?_ ?_ 1 ?_ k
  · rintro (T | T) <;> exact CubeRelabel.edgeSign_mul_self _ _
  · rintro (T | T)
    · exact h6 T
    · exact h7 T
  · rintro (T | T) w w'
    · rw [h10 w T, zero_mul]
    · rw [h11 T w', mul_zero]
  · rintro (T | T)
    · rw [h1 T]
      exact (qDegree_counitLift hB (h3 T)).symm
    · rw [h4 T]
      exact qDegree_unitLift hB (h2 T)
  · intro w
    rw [(h5 w).qDegree hF, if_neg hempty, hoff, Finset.card_singleton]
    simp

end Bigon

end CubeFace

end KhovanovB
