/-
Cancelling a matching in a cube of circles commutes with the changes of labels: curls and bigons.
-/
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.Filtration.Equivariant

/-!
# Label changes and the cancellation of matchings in a cube of circles

The change of the label of the circle through a fixed point (`KhovanovB.CubeDegree.flip`) is a
permutation of the generators of a cube of circles which, for structure constants of Lee type,
leaves the incidence numbers unchanged, so it gives an operator on the chains that commutes with
the differential.  This file shows that the filtered equivalences of
`Canon.Lemmas.Khovanov.MatchingFiltration` are compatible with these operators, in the sense of
`FilteredComplex.FilteredEquivOver`: the operator of a point of the small cube corresponds to the
operator of its image in the large cube.

## Main results

* `KhovanovB.CubeDegree.flipPerm`: the change of label as a permutation of the generators.
* `KhovanovB.CubeFace.Lift.flip`: changing the label at a point and at its image keeps a
  generator of the large cube over a generator of the small cube.
* `KhovanovB.CubeFace.filteredEquivOver_of_matching`: the cancellation of a matching which the
  changes of labels respect.
* `KhovanovB.CubeFace.IsCurl.filteredEquivOver`: the cube of a diagram with a curl.
* `KhovanovB.CubeFace.filteredEquivOver_of_isBigon`: the cube of a diagram with a bigon.
-/

namespace KhovanovB

namespace CubeDegree

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]

/-- The change of the label of the circle through the point `pt`, as a permutation of the
generators of a cube of circles. -/
def flipPerm (circleOf : ∀ s, X → Circ s) (pt : X) :
    Equiv.Perm (Σ s : Fin n → Bool, Circ s → Bool) :=
  Function.Involutive.toPerm (flip circleOf pt) (flip_flip circleOf pt)

/-- The permutation `flipPerm` of the generators is the change of label `flip`. -/
theorem flipPerm_apply (circleOf : ∀ s, X → Circ s) (pt : X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : flipPerm circleOf pt x = flip circleOf pt x :=
  rfl

end CubeDegree

namespace CubeFace

open Function ReidemeisterII CubeCommutes FilteredComplex

section Lift

variable {n n' : ℕ} {X X' : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {j : Fin n → Fin n'} {ext : (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {O : Set X'}

/-- If a generator of the large cube lies over a generator of the small cube, it still does
after the label of the circle through a point `pt` is changed in the small cube and the label of
the circle through a point `pt'` is changed in the large cube, provided that in every state of
the face `pt'` lies on the circle of the image of `pt`. -/
theorem Lift.flip (hF : IsFace circ p q circ' p' q' j ext φ O) {x : Gen Circ} {x' : Gen Circ'}
    {ℓ : Bool} (h : Lift circ circ' ext φ O ℓ x x') {pt : X} {pt' : X'}
    (hpt : ∀ s, circ' (ext s) pt' = circ' (ext s) (φ pt)) :
    Lift circ circ' ext φ O ℓ (CubeDegree.flip circ pt x) (CubeDegree.flip circ' pt' x') := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', L⟩ := x'
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h1
  refine ⟨rfl, fun z => ?_, fun w hw => ?_⟩
  · show update L (circ' (ext s) pt') (!L (circ' (ext s) pt')) (circ' (ext s) (φ z)) =
      update l (circ s pt) (!l (circ s pt)) (circ s z)
    rw [hpt s]
    by_cases hz : circ s z = circ s pt
    · rw [(hF.iff s z pt).2 hz, hz, update_self, update_self, h2 pt]
    · rw [update_of_ne hz, update_of_ne fun h => hz ((hF.iff s z pt).1 h), h2 z]
  · show update L (circ' (ext s) pt') (!L (circ' (ext s) pt')) (circ' (ext s) w) = ℓ
    rw [hpt s, update_of_ne (hF.circ_ne s hw pt), h3 w hw]

end Lift

section Matching

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ}

/-- **Cancelling a matching of a cube of circles, with label changes.**  In the situation of
`KhovanovB.CubeFace.filteredEquiv_of_matching`, let the structure constants be unchanged when
the label of one factor and the label of the product are changed together, and let `a i` be
points of the small cube and `a' i` points of the large cube such that the change of label at
`a' i` carries matched pairs to matched pairs and, on the third family, is the change of label
at `a i` in the small cube.  Then the two cubes have the same filtered homology compatibly with
the changes of labels at the points `a' i` and `a i`. -/
theorem filteredEquivOver_of_matching {K I : Type*} [Fintype K] [DecidableEq K]
    (hsurj' : ∀ s, Surjective (circ' s))
    (hMS : ∀ (s : Fin n → Bool) (c : Fin n), s c = false →
      MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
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
    (k : ℤ) (a : I → X) (a' : I → X') (σK : I → Equiv.Perm K)
    (hσU : ∀ i k, CubeDegree.flip circ' (a' i) (e (Sum.inl k)) = e (Sum.inl (σK i k)))
    (hσV : ∀ i k, CubeDegree.flip circ' (a' i) (e (Sum.inr (Sum.inl k))) =
      e (Sum.inr (Sum.inl (σK i k))))
    (hσW : ∀ i w, CubeDegree.flip circ' (a' i) (e (Sum.inr (Sum.inr w))) =
      e (Sum.inr (Sum.inr (CubeDegree.flip circ (a i) w)))) :
    FilteredEquivOver
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ')) fun x => CubeDegree.qDegree x + (k - δ))
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ' (a' i)))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k)
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ (a i))) := by
  classical
  have hzQ : ∀ k, (z k : ℚ) * (z k : ℚ) = 1 := fun k => by exact_mod_cast hz k
  have hηQ : ∀ s, (η s : ℚ) * (η s : ℚ) = 1 := fun s => by exact_mod_cast hη s
  have hflip' : ∀ i (x y : Gen Circ'),
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ))
        (CubeDegree.flipPerm circ' (a' i) x) (CubeDegree.flipPerm circ' (a' i) y) =
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) x y := by
    intro i x y
    rw [Matrix.of_apply, Matrix.of_apply, CubeDegree.flipPerm_apply, CubeDegree.flipPerm_apply,
      CubeDegree.cubeIncidence_flip circ' p' q' (fun s s' c hc hs' => hs' ▸ hMS' s c hc) m Δ hm1
        hm2 hΔ1 hΔ2]
  have hflip : ∀ i (x y : Gen Circ),
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ))
        (CubeDegree.flipPerm circ (a i) x) (CubeDegree.flipPerm circ (a i) y) =
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)) x y := by
    intro i x y
    rw [Matrix.of_apply, Matrix.of_apply, CubeDegree.flipPerm_apply, CubeDegree.flipPerm_apply,
      CubeDegree.cubeIncidence_flip circ p q (fun s s' c hc hs' => hs' ▸ hMS s c hc) m Δ hm1
        hm2 hΔ1 hΔ2]
  -- cancel the matching
  have key := filteredEquivOver_matching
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
    (fun i => CubeDegree.flipPerm circ' (a' i)) σK (fun i => CubeDegree.flipPerm circ (a i))
    hflip' hσU hσV hσW
  have hdeg : (fun w : Gen Circ => CubeDegree.qDegree (e (Sum.inr (Sum.inr w))) + (k - δ)) =
      fun w => CubeDegree.qDegree w + k := by
    funext w
    rw [hW]
    ring
  rw [hdeg] at key
  -- remove the signs of the states
  have key2 := filteredEquivOver_reindex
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
    (fun i => CubeDegree.flipPerm circ (a i)) (fun i => CubeDegree.flipPerm circ (a i))
    hflip (fun _ _ => rfl) (fun _ _ => rfl)
  exact key.trans key2.symm

end Matching

section Curl

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {j : Fin n → Fin n'} {κ : Fin n'}
  {ext : Bool → (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}

/-- **The cube of a diagram with a curl, with label changes.**  In the situation of
`KhovanovB.CubeFace.IsCurl.filteredEquiv`, let the structure constants be unchanged when the
label of one factor and the label of the product are changed together, and let `a i` be points
of the small cube and `a' i` points of the large cube such that, for both resolutions of the
curl, `a' i` lies on the circle of the image of `a i`.  Then the two cubes have the same
filtered homology compatibly with the changes of labels at the points `a' i` and `a i`. -/
theorem IsCurl.filteredEquivOver {I : Type*} (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hsurj' : ∀ s, Surjective (circ' s))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (hsq : (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) *
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) = 0) (k : ℤ)
    (a : I → X) (a' : I → X')
    (ha : ∀ i t s, circ' (ext t s) (a' i) = circ' (ext t s) (φ (a i))) :
    FilteredEquivOver
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ'))
        fun x => CubeDegree.qDegree x + (k + if b then -2 else 1))
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ' (a' i)))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k)
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ (a i))) := by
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
    have key := filteredEquivOver_of_matching hsurj' hMS hMS' hm' hΔ' hm1 hm2 hΔ1 hΔ2 hsq e
      (fun k => edgeSign (ext false k.1) κ) (fun k => CubeRelabel.edgeSign_mul_self _ _) hd hod η hη
      hw (fun k w w' => by rw [hx k w', mul_zero])
      (fun k => by
        rw [(hL1 k).qDegree hFO, (hL2 k).qDegree hF, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      (-1) (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp) k a a' (fun i => CubeDegree.flipPerm circ (a i))
      (fun i k => Lift.unique_right hFO ((hL1 k).flip hFO (ha i false)) (hL1 _))
      (fun i k => Lift.unique_right hF ((hL2 k).flip hF (ha i true)) (hL2 _))
      (fun i w => Lift.unique_right hFO ((hL3 w).flip hFO (ha i false)) (hL3 _))
    have e1 : k - -1 = k + if false = true then -2 else 1 := by
      rw [if_neg Bool.false_ne_true]
      ring
    rw [e1] at key
    exact key
  | true =>
    obtain ⟨e, hL1, hL2, hL3, hd, hod, hw, hx⟩ :=
      hC.exists_matching_true hMS' hMS hI hI' hm hΔ hU hg
    have key := filteredEquivOver_of_matching hsurj' hMS hMS' hm' hΔ' hm1 hm2 hΔ1 hΔ2 hsq e
      (fun k => edgeSign (ext false k.1) κ) (fun k => CubeRelabel.edgeSign_mul_self _ _) hd hod η hη
      hw (fun k w w' => by rw [hx w k, zero_mul])
      (fun k => by
        rw [(hL1 k).qDegree hF, (hL2 k).qDegree hFO, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      2 (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp only [Bool.false_eq_true, if_false, if_true]
        ring) k a a' (fun i => CubeDegree.flipPerm circ (a i))
      (fun i k => Lift.unique_right hF ((hL1 k).flip hF (ha i false)) (hL1 _))
      (fun i k => Lift.unique_right hFO ((hL2 k).flip hFO (ha i true)) (hL2 _))
      (fun i w => Lift.unique_right hFO ((hL3 w).flip hFO (ha i true)) (hL3 _))
    have e1 : k - 2 = k + if true = true then -2 else 1 := by
      rw [if_pos rfl]
      ring
    rw [e1] at key
    exact key

end Curl

section BigonLift

variable {n : ℕ} {X : Type*} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {a b : Fin n} {W : Set X} {A B : X}

/-- Changing the label of the circle through a point outside the small circle of a bigon, in a
generator and in its unit lift, gives a generator and its unit lift. -/
theorem _root_.ReidemeisterII.UnitLift.flip (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : UnitLift circ a b W T S) {z : X} (hz : z ∉ W) :
    UnitLift circ a b W (CubeDegree.flip circ z T) (CubeDegree.flip circ z S) := by
  obtain ⟨t, lT⟩ := T
  obtain ⟨s, lS⟩ := S
  obtain ⟨hSa, hSb, hT, hW, hx⟩ := h
  dsimp only at hSa hSb hT hW hx
  subst hT
  refine ⟨hSa, hSb, rfl, fun w hw => ?_, fun x hx' => ?_⟩
  · show update lS (circ s z) (!lS (circ s z)) (circ s w) = false
    rw [update_of_ne fun h => hz ((hB.small s hSa hSb w hw z).1 h), hW w hw]
  · show update lS (circ s z) (!lS (circ s z)) (circ s x) =
      update lT (circ (update s b true) z) (!lT (circ (update s b true) z))
        (circ (update s b true) x)
    by_cases hxz : circ s x = circ s z
    · rw [hxz, (hB.same_b s hSa hSb x hx' z hz).2 hxz, update_self, update_self, hx z hz]
    · rw [update_of_ne hxz,
        update_of_ne fun h => hxz ((hB.same_b s hSa hSb x hx' z hz).1 h), hx x hx']

/-- Changing the label of the circle through a point outside the small circle of a bigon, in a
generator and in its counit lift, gives a generator and its counit lift. -/
theorem _root_.ReidemeisterII.CounitLift.flip (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : CounitLift circ a b W T S) {z : X} (hz : z ∉ W) :
    CounitLift circ a b W (CubeDegree.flip circ z T) (CubeDegree.flip circ z S) := by
  obtain ⟨t, lT⟩ := T
  obtain ⟨s, lS⟩ := S
  obtain ⟨hSa, hSb, hT, hW, hx⟩ := h
  dsimp only at hSa hSb hT hW hx
  subst hT
  refine ⟨hSa, hSb, rfl, fun w hw => ?_, fun x hx' => ?_⟩
  · show update lS (circ s z) (!lS (circ s z)) (circ s w) = true
    rw [update_of_ne fun h => hz ((hB.small s hSa hSb w hw z).1 h), hW w hw]
  · show update lS (circ s z) (!lS (circ s z)) (circ s x) =
      update lT (circ (update s a false) z) (!lT (circ (update s a false) z))
        (circ (update s a false) x)
    by_cases hxz : circ s x = circ s z
    · rw [hxz, (hB.same_a s hSa hSb x hx' z hz).2 hxz, update_self, update_self, hx z hz]
    · rw [update_of_ne hxz,
        update_of_ne fun h => hxz ((hB.same_a s hSa hSb x hx' z hz).1 h), hx x hx']

end BigonLift

section Bigon

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {m Δ : Bool → Bool → Bool → ℤ} {j : Fin n → Fin n'} {a b : Fin n'}
  {ext : (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {W : Set X'} {A B : X'}

/-- **The cube of a diagram with a bigon, with label changes.**  In the situation of
`KhovanovB.CubeFace.filteredEquiv_of_isBigon`, let the structure constants be unchanged when the
label of one factor and the label of the product are changed together, and let `pt i` be points
of the small cube and `pt' i` points of the large cube outside the small circle of the bigon
such that, in every state of the face, `pt' i` lies on the circle of the image of `pt i`.  Then
the two cubes have the same filtered homology compatibly with the changes of labels at the
points `pt' i` and `pt i`. -/
theorem filteredEquivOver_of_isBigon {I : Type*} (hB : IsBigon circ' p' q' a b W A B)
    (hF : IsFace circ p q circ' p' q' j ext φ ∅) (hFa : ∀ s, ext s a = false)
    (hFb : ∀ s, ext s b = true) (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c')
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b) (hU : IsUnital m Δ)
    (hm' : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ' : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (hsq : (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) *
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)) = 0) (k : ℤ)
    (pt : I → X) (pt' : I → X')
    (hpt : ∀ i s, circ' (ext s) (pt' i) = circ' (ext s) (φ (pt i))) (hptW : ∀ i, pt' i ∉ W) :
    FilteredEquivOver
      (Matrix.of fun x y : Gen Circ' => (cubeIncidence circ' p' q' m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ')) fun x => CubeDegree.qDegree x + (k - 1))
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ' (pt' i)))
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q m Δ x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Gen Circ)) fun x => CubeDegree.qDegree x + k)
      (fun i => LinearMap.funLeft ℚ ℚ (CubeDegree.flip circ (pt i))) := by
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
  refine filteredEquivOver_of_matching hB.surj hMS hMS' hm' hΔ' hm1 hm2 hΔ1 hΔ2 hsq e
    (Sum.elim (fun T => edgeSign T.1.1 a) fun T => edgeSign (e (Sum.inl (Sum.inr T))).1 b)
    ?_ ?_ h8 η hη h9 ?_ ?_ 1 ?_ k pt pt'
    (fun i => Equiv.sumCongr
      ((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl)
      ((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl)) ?_ ?_ ?_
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
  · rintro i (T | T)
    · rw [h1 T]
      exact (h1 (((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl) T)).symm
    · exact UnitLift.unique_right hB ((h2 T).flip hB (hptW i))
        (h2 (((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl) T))
  · rintro i (T | T)
    · exact CounitLift.unique_right hB ((h3 T).flip hB (hptW i))
        (h3 (((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl) T))
    · rw [h4 T]
      exact (h4 (((CubeDegree.flipPerm circ' (pt' i)).subtypePerm fun _ => Iff.rfl) T)).symm
  · exact fun i w => Lift.unique_right hF ((h5 w).flip hF (hpt i)) (h5 _)

end Bigon

end CubeFace

end KhovanovB
