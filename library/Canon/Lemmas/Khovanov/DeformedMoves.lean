/-
The first and second Reidemeister moves on a deformed cube of circles.
-/
import Canon.Lemmas.Filtration.HomotopyEquiv
import Canon.Lemmas.Khovanov.DeformedFace

/-!
# Curls and bigons in a deformed cube of circles

The matchings that cancel a curl or a bigon in the cube of circles also cancel it in the deformed
cube: on the matched pairs the deformation is zero, and no zig-zag through a matched pair joins
two of the generators that are left.  So the deformed cube of a diagram with a curl or a bigon is
filtered homotopy equivalent to that of the diagram without, for the filtration by minus the
degree, whatever the coefficients at the crossings of the move.

## Main results

* `KhovanovB.CubeFace.filteredHomotopyEquiv_of_matching`: the cancellation of a matching.
* `KhovanovB.CubeFace.IsCurl.filteredHomotopyEquiv`: curls.
* `KhovanovB.CubeFace.filteredHomotopyEquiv_of_isBigon`: bigons.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes FilteredComplex

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X'] {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {p q : Fin n → X} {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'}
  {R : Type*} [CommRing R]

/-- **Cancelling a matching of a deformed cube.**  If the deformed matrix of the large cube is a
sign `z` on matched pairs and zero between other pairs of the two matched families, has no
zig-zag between generators of the third family, and is there the deformed matrix of the small
cube up to signs of the states, and the degrees match, then the two deformed cubes are filtered
homotopy equivalent. -/
theorem filteredHomotopyEquiv_of_matching {K : Type*} [Fintype K] [DecidableEq K]
    (hsurj' : ∀ s, Surjective (circ' s))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (a : Fin n → R) (a' : Fin n' → R)
    (hsq : deformedMatrix circ' p' q' a' * deformedMatrix circ' p' q' a' = 0)
    (e : K ⊕ K ⊕ Gen Circ ≃ Gen Circ') (z : K → ℤ) (hz : ∀ k, z k * z k = 1)
    (hd : ∀ k, deformedMatrix circ' p' q' a' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) = (z k : R))
    (hod : ∀ k k', k ≠ k' →
      deformedMatrix circ' p' q' a' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = 0)
    (η : (Fin n → Bool) → ℤ) (hη : ∀ s, η s * η s = 1)
    (hw : ∀ w w', deformedMatrix circ' p' q' a' (e (Sum.inr (Sum.inr w)))
      (e (Sum.inr (Sum.inr w'))) = (η w.1 : R) * deformedMatrix circ p q a w w' * (η w'.1 : R))
    (hx : ∀ k w w', deformedMatrix circ' p' q' a' (e (Sum.inr (Sum.inr w)))
        (e (Sum.inr (Sum.inl k))) = 0 ∨
      deformedMatrix circ' p' q' a' (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) = 0)
    (hK : ∀ k, CubeDegree.qDegree (e (Sum.inl k)) = CubeDegree.qDegree (e (Sum.inr (Sum.inl k))))
    (δ : ℤ) (hW : ∀ w, CubeDegree.qDegree (e (Sum.inr (Sum.inr w))) = CubeDegree.qDegree w + δ)
    (k : ℤ) :
    FilteredHomotopyEquiv (deformedMatrix circ' p' q' a').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ')) fun x => k + δ - CubeDegree.qDegree x)
      (deformedMatrix circ p q a).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ)) fun x => k - CubeDegree.qDegree x) := by
  classical
  have hzR : ∀ k, (z k : R) * (z k : R) = 1 := fun k => by
    rw [← Int.cast_mul, hz, Int.cast_one]
  have hηR : ∀ s, (η s : R) * (η s : R) = 1 := fun s => by
    rw [← Int.cast_mul, hη, Int.cast_one]
  have key := filteredHomotopyEquiv_matching (deformedMatrix circ' p' q' a') hsq e
    (fun k => Units.mkOfMulEqOne (z k : R) (z k : R) (hzR k))
    (fun k k' => by
      by_cases h : k = k'
      · subst h
        rw [hd, if_pos rfl, Units.val_mkOfMulEqOne]
      · rw [hod k k' h, if_neg h])
    (Matrix.of fun w w' => (η w.1 : R) * deformedMatrix circ p q a w w' * (η w'.1 : R))
    (fun w w' => by
      rw [Matrix.of_apply, hw, Finset.sum_eq_zero, sub_zero]
      intro k _
      rcases hx k w w' with h | h
      · rw [h, zero_mul, zero_mul]
      · rw [h, mul_zero])
    (fun x => k + δ - CubeDegree.qDegree x)
    (fun g g' h => by
      have := qDegree_le_of_deformedMatrix_ne_zero (fun s s' c hc hs' => hs' ▸ hMS' s c hc)
        hsurj' a' h
      omega)
    (fun k => by rw [hK])
  have hdeg : (fun w : Gen Circ => k + δ - CubeDegree.qDegree (e (Sum.inr (Sum.inr w)))) =
      fun w => k - CubeDegree.qDegree w := by
    funext w
    rw [hW]
    ring
  rw [hdeg] at key
  have key2 := filteredHomotopyEquiv_reindex (deformedMatrix circ p q a)
    (Matrix.of fun w w' => (η w.1 : R) * deformedMatrix circ p q a w w' * (η w'.1 : R))
    (Equiv.refl (Gen Circ)) (fun x => Units.mkOfMulEqOne (η x.1 : R) (η x.1 : R) (hηR x.1))
    (fun x y => by
      show (η x.1 : R) * deformedMatrix circ p q a x y =
        (η x.1 : R) * deformedMatrix circ p q a x y * (η y.1 : R) * (η y.1 : R)
      rw [mul_assoc _ (η y.1 : R), hηR, mul_one])
    (fun x => k - CubeDegree.qDegree x)
  exact key.trans key2.symm

section Curl

variable {j : Fin n → Fin n'} {κ : Fin n'} {ext : Bool → (Fin n → Bool) → Fin n' → Bool}
  {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}

/-- **The deformed cube of a diagram with a curl.**  If the deformed matrix of the large cube
squares to zero and the coefficients agree at the crossings of the small cube, the two deformed
cubes are filtered homotopy equivalent, the degrees being shifted by `-1` if the small circle
appears for the resolution `false` of the crossing of the curl and by `2` otherwise. -/
theorem IsCurl.filteredHomotopyEquiv (hC : IsCurl circ p q circ' p' q' j κ ext φ W Z b)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hsurj' : ∀ s, Surjective (circ' s)) (a : Fin n → R) (a' : Fin n' → R)
    (ha : ∀ c, a' (j c) = a c)
    (hsq : deformedMatrix circ' p' q' a' * deformedMatrix circ' p' q' a' = 0) (k : ℤ) :
    FilteredHomotopyEquiv (deformedMatrix circ' p' q' a').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ'))
        fun x => k + (if b then 2 else -1) - CubeDegree.qDegree x)
      (deformedMatrix circ p q a).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ)) fun x => k - CubeDegree.qDegree x) := by
  classical
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face j hC.face.inj (ext b) (hC.ext_update b)
    (hC.ext_j b)
  have hI := (isCubeIncidence_cubeIncidence circ p q CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff).gauge η
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff
  have hMS'' : ∀ (s s' : Fin n' → Bool) (c : Fin n'), s c = false → s' = update s c true →
      MergeOrSplit (circ' s) (circ' s') (p' c) (q' c) := fun s s' c hc hs' => hs' ▸ hMS' s c hc
  have hU : IsUnital CubeCommutes.mulCoeff CubeCommutes.comulCoeff :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hFO := hC.faceO hMS'
  have hF := hC.face
  obtain ⟨w₀, hw₀⟩ := hC.nonempty
  have hne : W.Nonempty := hC.nonempty
  have hempty : ¬ (∅ : Set X').Nonempty := Set.not_nonempty_empty
  -- the matched pairs join the two resolutions of the crossing of the curl
  cases b with
  | false =>
    obtain ⟨e, hL1, hL2, hL3, hd, hod, -, -⟩ := hC.exists_matching_false hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hU hg
    have hκ1 : ∀ u, (e (Sum.inl u)).1 κ = false := fun u => by rw [(hL1 u).1, hC.ext_κ]
    have hκ2 : ∀ v, (e (Sum.inr (Sum.inl v))).1 κ = true := fun v => by rw [(hL2 v).1, hC.ext_κ]
    refine filteredHomotopyEquiv_of_matching hsurj' hMS' a a' hsq e
      (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _)
      (fun u => by rw [deformedMatrix_eq_cubeIncidence hMS'' a' (hκ1 u) (hκ2 u), hd])
      (fun u v huv => by
        rw [deformedMatrix_eq_cubeIncidence hMS'' a' (hκ1 u) (hκ2 v), hod u v huv, Int.cast_zero])
      η hη (fun w w' => deformedMatrix_lift hFO hMS hMS' η hg a a' ha (hL3 w) (hL3 w'))
      (fun u _ w' => Or.inr
        (deformedMatrix_lift_of_ne hFO hMS' a' Bool.false_ne_true hw₀ (hL1 u) (hL3 w')))
      (fun u => by
        rw [(hL1 u).qDegree hFO, (hL2 u).qDegree hF, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      (-1) (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp) k
  | true =>
    obtain ⟨e, hL1, hL2, hL3, hd, hod, -, -⟩ := hC.exists_matching_true hMS' hMS hI hI'
      CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hU hg
    have hκ1 : ∀ u, (e (Sum.inl u)).1 κ = false := fun u => by rw [(hL1 u).1, hC.ext_κ]
    have hκ2 : ∀ v, (e (Sum.inr (Sum.inl v))).1 κ = true := fun v => by rw [(hL2 v).1, hC.ext_κ]
    refine filteredHomotopyEquiv_of_matching hsurj' hMS' a a' hsq e
      (fun k => CubeCommutes.edgeSign (ext false k.1) κ)
      (fun k => CubeRelabel.edgeSign_mul_self _ _)
      (fun u => by rw [deformedMatrix_eq_cubeIncidence hMS'' a' (hκ1 u) (hκ2 u), hd])
      (fun u v huv => by
        rw [deformedMatrix_eq_cubeIncidence hMS'' a' (hκ1 u) (hκ2 v), hod u v huv, Int.cast_zero])
      η hη (fun w w' => deformedMatrix_lift hFO hMS hMS' η hg a a' ha (hL3 w) (hL3 w'))
      (fun v w _ => Or.inl
        (deformedMatrix_lift_of_ne hFO hMS' a' Bool.false_ne_true hw₀ (hL3 w) (hL2 v)))
      (fun u => by
        rw [(hL1 u).qDegree hF, (hL2 u).qDegree hFO, hC.card_off, hC.card_off, if_pos hne,
          if_neg hempty]
        simp)
      2 (fun w => by
        rw [(hL3 w).qDegree hFO, hC.card_off, if_pos hne]
        simp only [Bool.false_eq_true, if_false, if_true]
        ring) k

end Curl

section Bigon

variable {j : Fin n → Fin n'} {a b : Fin n'} {ext : (Fin n → Bool) → Fin n' → Bool}
  {φ : X → X'} {W : Set X'} {A B : X'}

/-- **The deformed cube of a diagram with a bigon.**  If the deformed matrix of the large cube
squares to zero and the coefficients agree at the crossings of the small cube, the two deformed
cubes are filtered homotopy equivalent, the degrees being shifted by `1`. -/
theorem filteredHomotopyEquiv_of_isBigon (hB : IsBigon circ' p' q' a b W A B)
    (hF : IsFace circ p q circ' p' q' j ext φ ∅) (hFa : ∀ s, ext s a = false)
    (hFb : ∀ s, ext s b = true) (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c')
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (w : Fin n → R) (w' : Fin n' → R) (hw : ∀ c, w' (j c) = w c)
    (hsq : deformedMatrix circ' p' q' w' * deformedMatrix circ' p' q' w' = 0) (k : ℤ) :
    FilteredHomotopyEquiv (deformedMatrix circ' p' q' w').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ')) fun x => k + 1 - CubeDegree.qDegree x)
      (deformedMatrix circ p q w).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Gen Circ)) fun x => k - CubeDegree.qDegree x) := by
  classical
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face j hF.inj ext hF.ext_update hF.ext_apply
  have hI := (isCubeIncidence_cubeIncidence circ p q CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff).gauge η
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff
  have hU : IsUnital CubeCommutes.mulCoeff CubeCommutes.comulCoeff :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hMS'' : ∀ (s s' : Fin n' → Bool) (c : Fin n'), s c = false → s' = update s c true →
      MergeOrSplit (circ' s) (circ' s') (p' c) (q' c) := fun s s' c hc hs' => hs' ▸ hMS' s c hc
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩ := exists_matching_of_isBigon hB hF hFa hFb
    hcases hMS hMS' hI hI' CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hU hg
  obtain ⟨w₀, hw₀⟩ := hB.nonempty
  have hempty : ¬ (∅ : Set X').Nonempty := Set.not_nonempty_empty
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
  -- the states of the five kinds of generators at the two crossings of the bigon
  have hWa : ∀ w, (e (Sum.inr (Sum.inr w))).1 a = false := fun w => by rw [(h5 w).1, hFa]
  have hWb : ∀ w, (e (Sum.inr (Sum.inr w))).1 b = true := fun w => by rw [(h5 w).1, hFb]
  have hft : false ≠ true := Bool.false_ne_true
  refine filteredHomotopyEquiv_of_matching hB.surj hMS' w w' hsq e
    (Sum.elim (fun T => CubeCommutes.edgeSign T.1.1 a)
      fun T => CubeCommutes.edgeSign (e (Sum.inl (Sum.inr T))).1 b)
    ?_ ?_ ?_ η hη (fun u u' => deformedMatrix_lift hF hMS hMS' η hg w w' hw (h5 u) (h5 u'))
    ?_ ?_ 1 ?_ k
  · rintro (T | T) <;> exact CubeRelabel.edgeSign_mul_self _ _
  · rintro (T | T)
    · rw [deformedMatrix_eq_cubeIncidence hMS'' w' (k := a) (by rw [h1]; exact T.2.1) (h3 T).1,
        h6 T]
      rfl
    · rw [deformedMatrix_eq_cubeIncidence hMS'' w' (k := b) (h2 T).2.1 (by rw [h4]; exact T.2.2),
        h7 T]
      rfl
  · rintro (T | T) (T' | T') hne
    · rw [deformedMatrix_eq_cubeIncidence hMS'' w' (k := a) (by rw [h1]; exact T.2.1) (h3 T').1,
        h8 _ _ hne, Int.cast_zero]
    · refine deformedMatrix_eq_zero_of_two hMS'' w' hB.ne ?_ ?_
      · rw [h1, h4, T.2.1, T'.2.1]; exact hft
      · rw [h1, h4, T.2.2, T'.2.2]; exact hft
    · -- both have the small circle, labelled differently
      have hC' := h3 T'
      have hb' : (flipLabels (e (Sum.inr (Sum.inl (Sum.inl T'))))).1 b = false := hC'.2.1
      obtain ⟨T₁, hT₁⟩ :=
        exists_unitLift_left hB (S := flipLabels (e (Sum.inr (Sum.inl (Sum.inl T')))))
        hC'.1 hC'.2.1 (fun v hv => congrArg (fun t => !t) (hC'.2.2.2.1 v hv))
      rw [deformedMatrix_eq_add hMS'', h8 _ _ hne,
        inc_unitLift_eq_zero hB hI' hT₁ (flipLabels (e (Sum.inl (Sum.inr T)))) (h2 T).2.1
          ⟨w₀, hw₀, congrArg (fun t => !t) ((h2 T).2.2.2.1 w₀ hw₀)⟩,
        Int.cast_zero, mul_zero, add_zero]
    · rw [deformedMatrix_eq_cubeIncidence hMS'' w' (k := b) (h2 T).2.1 (by rw [h4]; exact T'.2.2),
        h8 _ _ hne, Int.cast_zero]
  · rintro (T | T) u u'
    · refine Or.inl (deformedMatrix_eq_zero_of_two hMS'' w' hB.ne ?_ ?_)
      · rw [hWa, (h3 T).1]; exact hft
      · rw [hWb, (h3 T).2.1]; exact hft.symm
    · refine Or.inr (deformedMatrix_eq_zero_of_two hMS'' w' hB.ne ?_ ?_)
      · rw [hWa, (h2 T).1]; exact hft.symm
      · rw [hWb, (h2 T).2.1]; exact hft
  · rintro (T | T)
    · rw [h1 T]
      exact (qDegree_counitLift hB (h3 T)).symm
    · rw [h4 T]
      exact qDegree_unitLift hB (h2 T)
  · intro u
    rw [(h5 u).qDegree hF, if_neg hempty, hoff, Finset.card_singleton]
    simp

end Bigon

end CubeFace

end KhovanovB
