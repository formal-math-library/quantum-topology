/-
Cancelling the curl of a family of cubes of circles commutes with maps between the members.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.Khovanov.CurlBigonHomology

/-!
# A curl in a family of cubes of circles

A tangle diagram gives one cube of circles for each way of closing its end points, and the arc
algebras act by maps between these cubes that keep the states and do not touch the circles away
from the end points.  For a family of cubes with a curl at the same crossing, cancelling the two
layers matched by the curl gives homotopy equivalences of graded complexes that commute with all
such maps.

## Main result

* `KhovanovB.CircleCube.exists_equiv_of_isCurl`.
-/

namespace KhovanovB

namespace CircleCube

open Function CubeCommutes ReidemeisterII CubeFace Homology Homology.LabelledHtpyEquiv

variable {n n' : ℕ}

/-- **Cancelling a curl is natural.**  Let the cubes `C' i` have curls over the cubes `C i`, all
at the crossing `κ` and with the small circle present for the resolution `b`.  Then there are
homotopy equivalences from `C' i` to `C i`, moving degree and height as a curl does, such that: if
`M'` is a chain map from `C' i` to `C' i'` that keeps states and the label of the small circle and
is `M` on the generators lying over the small cubes in the layer that is left, then `M'` and `M`
commute with the equivalences of `i` and `i'`. -/
theorem exists_equiv_of_isCurl {I : Type*} (C : I → CircleCube n) (C' : I → CircleCube n')
    {j : Fin n → Fin n'} {κ : Fin n'} {ext : Bool → (Fin n → Bool) → Fin n' → Bool} {b : Bool}
    {φ : ∀ i, (C i).Pt → (C' i).Pt} {W : ∀ i, Set (C' i).Pt} {Z : ∀ i, (C' i).Pt}
    (hC : ∀ i, IsCurl (C i).circ (C i).p (C i).q (C' i).circ (C' i).p (C' i).q j κ ext (φ i)
      (W i) (Z i) b) :
    ∃ E : ∀ i, LabelledHtpyEquiv (C' i).mat (C i).mat CubeDegree.qDegree
        (fun x => CubeDegree.qDegree x + if b then 2 else -1) CubeDegree.height
        (fun x => CubeDegree.height x + if b then 1 else 0),
      ∀ (i i' : I) (M' : Matrix (C' i).Gen (C' i').Gen ℤ) (M : Matrix (C i).Gen (C i').Gen ℤ),
        (C' i).mat * M' = M' * (C' i').mat →
        Supported M' (fun x y => x.1 = y.1) →
        (∀ x y, M' x y ≠ 0 → x.1 κ = b → ∀ w ∈ W i, ∀ w' ∈ W i',
          x.2 ((C' i).circ x.1 w) = y.2 ((C' i').circ y.1 w')) →
        (∀ w w' x y, Lift (C i).circ (C' i).circ (ext b) (φ i) (W i) (!b) w x →
          Lift (C i').circ (C' i').circ (ext b) (φ i') (W i') (!b) w' y → M' x y = M w w') →
        Intertwines (E i) (E i') M' M := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face j (hC i₀).face.inj (ext b)
    (fun s c v => (hC i₀).ext_update b s c v) ((hC i₀).ext_j b)
  have hnot : ∀ a : Bool, (if !a then -1 else 1 : ℤ) + (if a then 1 else 0) =
      if a then 2 else -1 := by decide
  -- the matched decompositions, with what is needed from them
  have key : ∀ i, ∃ (e : (C i).Gen ⊕ (C i).Gen ⊕ (C i).Gen ≃ (C' i).Gen) (ε : (C i).Gen → ℤˣ),
      (∀ k k', (C' i).mat (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
        if k = k' then ((ε k : ℤˣ) : ℤ) else 0) ∧
      (∀ w w', η w.1 * (C i).mat w w' * η w'.1 =
        (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
          ∑ k, (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
            (((ε k)⁻¹ : ℤˣ) : ℤ) * (C' i).mat (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) ∧
      (∀ k, (e (Sum.inl k)).1 κ = false ∧ (b = false → ∀ w ∈ W i,
        (e (Sum.inl k)).2 ((C' i).circ (e (Sum.inl k)).1 w) = false)) ∧
      (∀ k, (e (Sum.inr (Sum.inl k))).1 κ = true ∧ (b = true → ∀ w ∈ W i,
        (e (Sum.inr (Sum.inl k))).2 ((C' i).circ (e (Sum.inr (Sum.inl k))).1 w) = true)) ∧
      ∀ w, Lift (C i).circ (C' i).circ (ext b) (φ i) (W i) (!b) w (e (Sum.inr (Sum.inr w))) := by
    intro i
    have hI' := (C' i).isCubeIncidence
    have hI := (C i).isCubeIncidence.gauge η
    cases b with
    | false =>
      obtain ⟨e, hL1, hL2, hL3, hd, hod, hw, hx⟩ := (hC i).exists_matching_false (C' i).ms
        (C i).ms hI hI' CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
        isUnital_mulCoeff_comulCoeff hgauge
      refine ⟨e, fun k => Units.mkOfMulEqOne _ _ (CubeRelabel.edgeSign_mul_self (ext false k.1) κ),
        fun k k' => ?_, fun w w' => ?_, fun k => ⟨?_, fun _ => (hL1 k).2.2⟩,
        fun k => ⟨?_, fun h => Bool.noConfusion h⟩, hL3⟩
      · by_cases hk : k = k'
        · subst hk
          rw [if_pos rfl]
          exact hd k
        · rw [if_neg hk]
          exact hod k k' hk
      · rw [Finset.sum_eq_zero fun k _ => by
          rw [show (C' i).mat (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) = 0 from hx k w',
            mul_zero], sub_zero]
        exact (hw w w').symm
      · rw [(hL1 k).1, (hC i).ext_κ]
      · rw [(hL2 k).1, (hC i).ext_κ]
    | true =>
      obtain ⟨e, hL1, hL2, hL3, hd, hod, hw, hx⟩ := (hC i).exists_matching_true (C' i).ms
        (C i).ms hI hI' CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
        isUnital_mulCoeff_comulCoeff hgauge
      refine ⟨e, fun k => Units.mkOfMulEqOne _ _ (CubeRelabel.edgeSign_mul_self (ext false k.1) κ),
        fun k k' => ?_, fun w w' => ?_, fun k => ⟨?_, fun h => Bool.noConfusion h⟩,
        fun k => ⟨?_, fun _ => (hL2 k).2.2⟩, hL3⟩
      · by_cases hk : k = k'
        · subst hk
          rw [if_pos rfl]
          exact hd k
        · rw [if_neg hk]
          exact hod k k' hk
      · rw [Finset.sum_eq_zero fun k _ => by
          rw [show (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) = 0 from hx w k,
            zero_mul, zero_mul], sub_zero]
        exact (hw w w').symm
      · rw [(hL1 k).1, (hC i).ext_κ]
      · rw [(hL2 k).1, (hC i).ext_κ]
  choose e ε hε hB hU hV hW using key
  have hdeg : ∀ i w, CubeDegree.qDegree (e i (Sum.inr (Sum.inr w))) =
      CubeDegree.qDegree w + if b then 2 else -1 := fun i w => by
    rw [((hC i).degree_lift (C' i).ms (hW i w)).2, add_assoc, hnot]
  let u : ∀ i, (C i).Gen → ℤˣ := fun i w => Units.mkOfMulEqOne _ _ (hη w.1)
  let E₁ := fun i => LabelledHtpyEquiv.ofMatching (C' i).sq (C' i).mat_supported (e i) (ε i)
    (hε i) (Matrix.of fun w w' => η w.1 * (C i).mat w w' * η w'.1) (hB i)
    (lab' := fun x => CubeDegree.qDegree x + if b then 2 else -1)
    (ht' := fun x => CubeDegree.height x + if b then 1 else 0) (hdeg i)
    fun w => ((hC i).degree_lift (C' i).ms (hW i w)).1
  have hscale : ∀ i x y, (u i x : ℤ) *
      (Matrix.of fun w w' => η w.1 * (C i).mat w w' * η w'.1) x y =
        (C i).mat x y * (u i y : ℤ) := fun i x y => by
    show η x.1 * (η x.1 * (C i).mat x y * η y.1) = (C i).mat x y * η y.1
    rw [← mul_assoc, ← mul_assoc, hη, one_mul]
  let E₂ := fun i => LabelledHtpyEquiv.ofScaleEquiv (lab := fun x : (C i).Gen =>
      CubeDegree.qDegree x + if b then (2 : ℤ) else -1)
    (lab' := fun x : (C i).Gen => CubeDegree.qDegree x + if b then (2 : ℤ) else -1)
    (ht := fun x : (C i).Gen => CubeDegree.height x + if b then (1 : ℤ) else 0)
    (ht' := fun x : (C i).Gen => CubeDegree.height x + if b then (1 : ℤ) else 0)
    (Equiv.refl _) (u i) (hscale i) (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun i => (E₁ i).trans (E₂ i), fun i i' M' M hM hst hsmall hlift => ?_⟩
  refine Intertwines.trans (N := M) (Intertwines.ofMatching hM (fun a a' hne => ?_)
    fun w w' => hlift _ _ _ _ (hW i w) (hW i' w')) (Intertwines.ofScaleEquiv fun x y => ?_)
  · have hs := congrFun (hst _ _ hne) κ
    obtain ⟨w₀, hw₀⟩ := (hC i).nonempty
    obtain ⟨w₁, hw₁⟩ := (hC i').nonempty
    have hl := fun hκ => hsmall _ _ hne hκ w₀ hw₀ w₁ hw₁
    -- the resolution at `κ` and the label of the small circle tell the three kinds apart
    rcases a with k | k | w <;> rcases a' with k' | k' | w'
    · rfl
    · rw [(hU i k).1, (hV i' k').1] at hs
      exact Bool.noConfusion hs
    · rw [(hU i k).1, (hW i' w').1, (hC i').ext_κ] at hs
      subst hs
      rw [(hU i k).2 rfl w₀ hw₀, (hW i' w').2.2 w₁ hw₁] at hl
      exact Bool.noConfusion (hl (hU i k).1)
    · rw [(hV i k).1, (hU i' k').1] at hs
      exact Bool.noConfusion hs
    · rfl
    · rw [(hV i k).1, (hW i' w').1, (hC i').ext_κ] at hs
      subst hs
      rw [(hV i k).2 rfl w₀ hw₀, (hW i' w').2.2 w₁ hw₁] at hl
      exact Bool.noConfusion (hl (hV i k).1)
    · rw [(hW i w).1, (hC i).ext_κ, (hU i' k').1] at hs
      subst hs
      rw [(hW i w).2.2 w₀ hw₀, (hU i' k').2 rfl w₁ hw₁] at hl
      exact Bool.noConfusion (hl (by rw [(hW i w).1, (hC i).ext_κ]))
    · rw [(hW i w).1, (hC i).ext_κ, (hV i' k').1] at hs
      subst hs
      rw [(hW i w).2.2 w₀ hw₀, (hV i' k').2 rfl w₁ hw₁] at hl
      exact Bool.noConfusion (hl (by rw [(hW i w).1, (hC i).ext_κ]))
    · rfl
  · show η x.1 * M x y = M x y * η y.1
    by_cases h0 : M x y = 0
    · rw [h0]
      ring
    · have hne : M' (e i (Sum.inr (Sum.inr x))) (e i' (Sum.inr (Sum.inr y))) ≠ 0 := by
        rw [hlift _ _ _ _ (hW i x) (hW i' y)]
        exact h0
      have hxy : x.1 = y.1 := by
        funext c
        have h := congrFun (hst _ _ hne) (j c)
        rw [(hW i x).1, (hW i' y).1, (hC i).ext_j, (hC i').ext_j] at h
        exact h
      rw [hxy, mul_comm]

end CircleCube

end KhovanovB
