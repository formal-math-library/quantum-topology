/-
Cancelling the bigon of a family of cubes of circles commutes with maps between the members.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.BigonDiagram
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.Khovanov.MatchingFiltration

/-!
# A bigon in a family of cubes of circles

For a family of cubes of circles with bigons at the same two crossings, such as the closures of
two tangle diagrams that differ by a second Reidemeister move, cancelling the pairs matched at
the bigons gives homotopy equivalences of graded complexes that commute with all maps between the
members that keep the states and the label of the small circle.

## Main result

* `KhovanovB.CircleCube.exists_equiv_of_isBigon`.
-/

namespace KhovanovB

namespace CircleCube

open Function CubeCommutes ReidemeisterII CubeFace Homology Homology.LabelledHtpyEquiv

variable {n n' : ℕ}

/-- **Cancelling a bigon is natural.**  Let the cubes `C' i` have bigons at the crossings `a`,
`b`, with the cubes `C i` the faces resolving `a` by `0` and `b` by `1`.  Then there are homotopy
equivalences from `C' i` to `C i`, moving degree and height by one, such that: if `M'` is a chain
map from `C' i` to `C' i'` that keeps states and the label of the small circle and is `M` on the
generators lying over the small cubes, then `M'` and `M` commute with the equivalences of `i` and
`i'`. -/
theorem exists_equiv_of_isBigon {I : Type*} (C : I → CircleCube n) (C' : I → CircleCube n')
    {j : Fin n → Fin n'} {a b : Fin n'} {ext : (Fin n → Bool) → Fin n' → Bool}
    {φ : ∀ i, (C i).Pt → (C' i).Pt} {W : ∀ i, Set (C' i).Pt} {A B : ∀ i, (C' i).Pt}
    (hB : ∀ i, IsBigon (C' i).circ (C' i).p (C' i).q a b (W i) (A i) (B i))
    (hF : ∀ i, IsFace (C i).circ (C i).p (C i).q (C' i).circ (C' i).p (C' i).q j ext (φ i) ∅)
    (hFa : ∀ s, ext s a = false) (hFb : ∀ s, ext s b = true)
    (hcases : ∀ c', c' = a ∨ c' = b ∨ ∃ c, j c = c') :
    ∃ E : ∀ i, LabelledHtpyEquiv (C' i).mat (C i).mat CubeDegree.qDegree
        (fun x => CubeDegree.qDegree x + 1) CubeDegree.height
        (fun x => CubeDegree.height x + 1),
      ∀ (i i' : I) (M' : Matrix (C' i).Gen (C' i').Gen ℤ) (M : Matrix (C i).Gen (C i').Gen ℤ),
        (C' i).mat * M' = M' * (C' i').mat →
        Supported M' (fun x y => x.1 = y.1) →
        (∀ x y, M' x y ≠ 0 → x.1 a = true → x.1 b = false → ∀ w ∈ W i, ∀ w' ∈ W i',
          x.2 ((C' i).circ x.1 w) = y.2 ((C' i').circ y.1 w')) →
        (∀ w w' x y, Lift (C i).circ (C' i).circ ext (φ i) ∅ false w x →
          Lift (C i').circ (C' i').circ ext (φ i') ∅ false w' y → M' x y = M w w') →
        Intertwines (E i) (E i') M' M := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨η, hη, hgauge⟩ := CubeGauge.exists_gauge_face j (hF i₀).inj ext (hF i₀).ext_update
    (hF i₀).ext_apply
  -- the matched decompositions, with what is needed from them
  have key : ∀ i, ∃ (e : ({T : (C' i).Gen // T.1 a = false ∧ T.1 b = false} ⊕
        {T : (C' i).Gen // T.1 a = true ∧ T.1 b = true}) ⊕
      ({T : (C' i).Gen // T.1 a = false ∧ T.1 b = false} ⊕
        {T : (C' i).Gen // T.1 a = true ∧ T.1 b = true}) ⊕ (C i).Gen ≃ (C' i).Gen)
      (ε : ({T : (C' i).Gen // T.1 a = false ∧ T.1 b = false} ⊕
        {T : (C' i).Gen // T.1 a = true ∧ T.1 b = true}) → ℤˣ),
      (∀ k k', (C' i).mat (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
        if k = k' then ((ε k : ℤˣ) : ℤ) else 0) ∧
      (∀ w w', η w.1 * (C i).mat w w' * η w'.1 =
        (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
          ∑ k, (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) *
            (((ε k)⁻¹ : ℤˣ) : ℤ) * (C' i).mat (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) ∧
      (∀ k, ((e (Sum.inl k)).1 a = false ∧ (e (Sum.inl k)).1 b = false) ∨
        ((e (Sum.inl k)).1 a = true ∧ (e (Sum.inl k)).1 b = false ∧ ∀ w ∈ W i,
          (e (Sum.inl k)).2 ((C' i).circ (e (Sum.inl k)).1 w) = false)) ∧
      (∀ k, ((e (Sum.inr (Sum.inl k))).1 a = true ∧ (e (Sum.inr (Sum.inl k))).1 b = true) ∨
        ((e (Sum.inr (Sum.inl k))).1 a = true ∧ (e (Sum.inr (Sum.inl k))).1 b = false ∧
          ∀ w ∈ W i,
            (e (Sum.inr (Sum.inl k))).2 ((C' i).circ (e (Sum.inr (Sum.inl k))).1 w) = true)) ∧
      ∀ w, Lift (C i).circ (C' i).circ ext (φ i) ∅ false w (e (Sum.inr (Sum.inr w))) := by
    intro i
    have hI' := (C' i).isCubeIncidence
    have hI := (C i).isCubeIncidence.gauge η
    obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      exists_matching_of_isBigon (hB i) (hF i) hFa hFb hcases (C i).ms (C' i).ms hI hI'
        CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm isUnital_mulCoeff_comulCoeff hgauge
    refine ⟨e, Sum.elim
      (fun T => Units.mkOfMulEqOne _ _ (CubeRelabel.edgeSign_mul_self T.1.1 a))
      (fun T => Units.mkOfMulEqOne _ _
        (CubeRelabel.edgeSign_mul_self (e (Sum.inl (Sum.inr T))).1 b)),
      fun k k' => ?_, fun w w' => ?_, ?_, ?_, h5⟩
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl]
        rcases k with T | T
        · exact h6 T
        · exact h7 T
      · rw [if_neg hk]
        exact h8 k k' hk
    · rw [Finset.sum_eq_zero fun k _ => by
        rcases k with T | T
        · rw [show (C' i).mat (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl (Sum.inl T)))) = 0
            from h10 w T, zero_mul, zero_mul]
        · rw [show (C' i).mat (e (Sum.inl (Sum.inr T))) (e (Sum.inr (Sum.inr w'))) = 0
            from h11 T w', mul_zero], sub_zero]
      exact (h9 w w').symm
    · rintro (T | T)
      · rw [h1 T]
        exact Or.inl T.2
      · exact Or.inr ⟨(h2 T).1, (h2 T).2.1, (h2 T).2.2.2.1⟩
    · rintro (T | T)
      · exact Or.inr ⟨(h3 T).1, (h3 T).2.1, (h3 T).2.2.2.1⟩
      · rw [h4 T]
        exact Or.inl T.2
  choose e ε hε hred hU hV hW using key
  -- the only crossing outside the face that the face resolves by `1` is `b`
  have hcard : ∀ s,
      ((Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true).card : ℤ) = 1 := by
    intro s
    have hset : (Finset.univ.filter fun c' => (∀ c, j c ≠ c') ∧ ext s c' = true) = {b} := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
        · rw [hFa] at h2
          exact Bool.noConfusion h2
        · rfl
        · exact absurd rfl (h1 c)
      · rintro rfl
        refine ⟨fun c hc => ?_, hFb s⟩
        have h1 := (hF i₀).ext_apply (fun _ => false) c
        rw [hc, hFb] at h1
        exact Bool.noConfusion h1
    rw [hset, Finset.card_singleton]
    rfl
  have hdeg : ∀ i w, CubeDegree.qDegree (e i (Sum.inr (Sum.inr w))) =
      CubeDegree.qDegree w + 1 := fun i w => by
    rw [(hW i w).qDegree (hF i), hcard, if_neg Set.not_nonempty_empty, add_zero]
  have hht : ∀ i w, CubeDegree.height (e i (Sum.inr (Sum.inr w))) =
      CubeDegree.height w + 1 := fun i w => by
    rw [(hW i w).height (hF i), hcard]
  let u : ∀ i, (C i).Gen → ℤˣ := fun i w => Units.mkOfMulEqOne _ _ (hη w.1)
  let E₁ := fun i => LabelledHtpyEquiv.ofMatching (C' i).sq (C' i).mat_supported (e i) (ε i)
    (hε i) (Matrix.of fun w w' => η w.1 * (C i).mat w w' * η w'.1) (hred i)
    (lab' := fun x => CubeDegree.qDegree x + 1) (ht' := fun x => CubeDegree.height x + 1)
    (hdeg i) (hht i)
  have hscale : ∀ i x y, (u i x : ℤ) *
      (Matrix.of fun w w' => η w.1 * (C i).mat w w' * η w'.1) x y =
        (C i).mat x y * (u i y : ℤ) := fun i x y => by
    show η x.1 * (η x.1 * (C i).mat x y * η y.1) = (C i).mat x y * η y.1
    rw [← mul_assoc, ← mul_assoc, hη, one_mul]
  let E₂ := fun i => LabelledHtpyEquiv.ofScaleEquiv
    (lab := fun x : (C i).Gen => CubeDegree.qDegree x + 1)
    (lab' := fun x : (C i).Gen => CubeDegree.qDegree x + 1)
    (ht := fun x : (C i).Gen => CubeDegree.height x + 1)
    (ht' := fun x : (C i).Gen => CubeDegree.height x + 1)
    (Equiv.refl _) (u i) (hscale i) (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun i => (E₁ i).trans (E₂ i), fun i i' M' M hM hst hsmall hlift => ?_⟩
  refine Intertwines.trans (N := M) (Intertwines.ofMatching hM (fun k k' hne => ?_)
    fun w w' => hlift _ _ _ _ (hW i w) (hW i' w')) (Intertwines.ofScaleEquiv fun x y => ?_)
  · have hsa := congrFun (hst _ _ hne) a
    have hsb := congrFun (hst _ _ hne) b
    obtain ⟨w₀, hw₀⟩ := (hB i).nonempty
    obtain ⟨w₁, hw₁⟩ := (hB i').nonempty
    have hl := fun h1 h2 => hsmall _ _ hne h1 h2 w₀ hw₀ w₁ hw₁
    -- the resolutions at `a`, `b` and the label of the small circle tell the three kinds apart
    rcases k with k | k | w <;> rcases k' with k' | k' | w'
    · rfl
    · rcases hU i k with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ <;>
        rcases hV i' k' with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
      · rw [h1, h1'] at hsa
        exact Bool.noConfusion hsa
      · rw [h1, h1'] at hsa
        exact Bool.noConfusion hsa
      · rw [h2, h2'] at hsb
        exact Bool.noConfusion hsb
      · rw [h3 w₀ hw₀, h3' w₁ hw₁] at hl
        exact Bool.noConfusion (hl h1 h2)
    · have h := congrArg (fun s : Fin n' → Bool => s b) (hW i' w').1
      rcases hU i k with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;>
        · rw [h2, h.trans (hFb _)] at hsb
          exact Bool.noConfusion hsb
    · rcases hU i' k' with ⟨h1', -⟩ | ⟨h1', h2', h3'⟩ <;>
        rcases hV i k with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · rw [h1, h1'] at hsa
        exact Bool.noConfusion hsa
      · rw [h1, h1'] at hsa
        exact Bool.noConfusion hsa
      · rw [h2, h2'] at hsb
        exact Bool.noConfusion hsb
      · rw [h3 w₀ hw₀, h3' w₁ hw₁] at hl
        exact Bool.noConfusion (hl h1 h2)
    · rfl
    · have h := congrArg (fun s : Fin n' → Bool => s a) (hW i' w').1
      rcases hV i k with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;>
        · rw [h1, h.trans (hFa _)] at hsa
          exact Bool.noConfusion hsa
    · have h := congrArg (fun s : Fin n' → Bool => s b) (hW i w).1
      rcases hU i' k' with ⟨-, h2⟩ | ⟨-, h2, -⟩ <;>
        · rw [h2, h.trans (hFb _)] at hsb
          exact Bool.noConfusion hsb
    · have h := congrArg (fun s : Fin n' → Bool => s a) (hW i w).1
      rcases hV i' k' with ⟨h1, -⟩ | ⟨h1, -, -⟩ <;>
        · rw [h1, h.trans (hFa _)] at hsa
          exact Bool.noConfusion hsa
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
        rw [(hW i x).1, (hW i' y).1, (hF i).ext_apply, (hF i').ext_apply] at h
        exact h
      rw [hxy, mul_comm]

end CircleCube

end KhovanovB
