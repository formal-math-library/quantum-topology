/-
Cancelling the triangle of a family of pairs of cubes of circles commutes with maps between the
members.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.CircleCube
import Canon.Lemmas.KhovanovR3.FlipCube

/-!
# A triangle in a family of pairs of cubes of circles

For a family of pairs of cubes of circles related as the two sides of a third Reidemeister move
(`KhovanovR3.IsTrianglePair`), cancelling the pairs matched at the two triangles and matching
what is left gives homotopy equivalences of graded complexes that commute with all maps between
the members that keep the states and the labels of the small circles and correspond on the
generators that are left.

## Main result

* `KhovanovB.CircleCube.exists_equiv_of_isTrianglePair`.
-/

namespace KhovanovB

namespace CircleCube

open Function CubeCommutes ReidemeisterII CubeFace KhovanovR3 Homology Homology.LabelledHtpyEquiv

variable {n : ℕ}

/-- In a cube with a triangle, a map that keeps states and the label of the small circle joins
the sources of matched pairs only to sources, the targets to targets and the remaining generators
to each other. -/
theorem matchingKind_eq_of_isTriangleMatching {C C₁ : CircleCube n} {k₁ k₂ k₃ : Fin n} {b₃ : Bool}
    {W : Set C.Pt} {W₁ : Set C₁.Pt} (hT : IsTriangleCube C.circ C.p C.q k₁ k₂ k₃ b₃ W)
    (hT₁ : IsTriangleCube C₁.circ C₁.p C₁.q k₁ k₂ k₃ b₃ W₁)
    {e : (Src C.Circle k₁ k₂ k₃ b₃ ⊕ Tgt C.Circle k₁ k₂ k₃ b₃) ⊕
      (Src C.Circle k₁ k₂ k₃ b₃ ⊕ Tgt C.Circle k₁ k₂ k₃ b₃) ⊕ Rest C.Circle k₁ k₂ k₃ b₃ ≃ C.Gen}
    {e₁ : (Src C₁.Circle k₁ k₂ k₃ b₃ ⊕ Tgt C₁.Circle k₁ k₂ k₃ b₃) ⊕
      (Src C₁.Circle k₁ k₂ k₃ b₃ ⊕ Tgt C₁.Circle k₁ k₂ k₃ b₃) ⊕
        Rest C₁.Circle k₁ k₂ k₃ b₃ ≃ C₁.Gen}
    (he : IsTriangleMatching C.circ k₁ k₂ k₃ b₃ W e)
    (he₁ : IsTriangleMatching C₁.circ k₁ k₂ k₃ b₃ W₁ e₁) {M : Matrix C.Gen C₁.Gen ℤ}
    (hst : Supported M fun x y => x.1 = y.1)
    (hsmall : ∀ x y, M x y ≠ 0 → x.1 k₁ = true → x.1 k₂ = false → x.1 k₃ = b₃ →
      ∀ w ∈ W, ∀ w₁ ∈ W₁, x.2 (C.circ x.1 w) = y.2 (C₁.circ y.1 w₁))
    (a a₁) (hne : M (e a) (e₁ a₁) ≠ 0) : matchingKind a = matchingKind a₁ := by
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  obtain ⟨w₁, hw₁⟩ := hT₁.nonempty
  -- the generators of a kind are told apart by three resolutions and the small label
  have hU : ∀ k, ((e (Sum.inl k)).1 k₁ = false ∧ (e (Sum.inl k)).1 k₂ = false ∧
        (e (Sum.inl k)).1 k₃ = b₃) ∨
      ((e (Sum.inl k)).1 k₁ = true ∧ (e (Sum.inl k)).1 k₂ = false ∧ (e (Sum.inl k)).1 k₃ = b₃ ∧
        (e (Sum.inl k)).2 (C.circ (e (Sum.inl k)).1 w₀) = false) := by
    rintro (T | T)
    · rw [he.src T]
      exact Or.inl T.2
    · obtain ⟨h1, h2, h3⟩ := he.tgtLift_state hT T
      exact Or.inr ⟨h1, h2, h3, (he.tgtLift T).2.1 w₀ hw₀⟩
  have hU₁ : ∀ k, ((e₁ (Sum.inl k)).1 k₁ = false ∧ (e₁ (Sum.inl k)).1 k₂ = false ∧
        (e₁ (Sum.inl k)).1 k₃ = b₃) ∨
      ((e₁ (Sum.inl k)).1 k₁ = true ∧ (e₁ (Sum.inl k)).1 k₂ = false ∧
        (e₁ (Sum.inl k)).1 k₃ = b₃ ∧
        (e₁ (Sum.inl k)).2 (C₁.circ (e₁ (Sum.inl k)).1 w₁) = false) := by
    rintro (T | T)
    · rw [he₁.src T]
      exact Or.inl T.2
    · obtain ⟨h1, h2, h3⟩ := he₁.tgtLift_state hT₁ T
      exact Or.inr ⟨h1, h2, h3, (he₁.tgtLift T).2.1 w₁ hw₁⟩
  have hV : ∀ k, ((e (Sum.inr (Sum.inl k))).1 k₁ = true ∧ (e (Sum.inr (Sum.inl k))).1 k₂ = true ∧
        (e (Sum.inr (Sum.inl k))).1 k₃ = b₃) ∨
      ((e (Sum.inr (Sum.inl k))).1 k₁ = true ∧ (e (Sum.inr (Sum.inl k))).1 k₂ = false ∧
        (e (Sum.inr (Sum.inl k))).1 k₃ = b₃ ∧
        (e (Sum.inr (Sum.inl k))).2 (C.circ (e (Sum.inr (Sum.inl k))).1 w₀) = true) := by
    rintro (T | T)
    · obtain ⟨hs, hl⟩ := he.srcLift T
      refine Or.inr ⟨?_, ?_, ?_, hl.1 w₀ hw₀⟩
      · rw [hs, update_self]
      · rw [hs, update_of_ne hT.ne₁₂.symm, T.2.2.1]
      · rw [hs, update_of_ne hT.ne₁₃.symm, T.2.2.2]
    · rw [he.tgt T]
      exact Or.inl T.2
  have hV₁ : ∀ k, ((e₁ (Sum.inr (Sum.inl k))).1 k₁ = true ∧
        (e₁ (Sum.inr (Sum.inl k))).1 k₂ = true ∧ (e₁ (Sum.inr (Sum.inl k))).1 k₃ = b₃) ∨
      ((e₁ (Sum.inr (Sum.inl k))).1 k₁ = true ∧ (e₁ (Sum.inr (Sum.inl k))).1 k₂ = false ∧
        (e₁ (Sum.inr (Sum.inl k))).1 k₃ = b₃ ∧
        (e₁ (Sum.inr (Sum.inl k))).2 (C₁.circ (e₁ (Sum.inr (Sum.inl k))).1 w₁) = true) := by
    rintro (T | T)
    · obtain ⟨hs, hl⟩ := he₁.srcLift T
      refine Or.inr ⟨?_, ?_, ?_, hl.1 w₁ hw₁⟩
      · rw [hs, update_self]
      · rw [hs, update_of_ne hT₁.ne₁₂.symm, T.2.2.1]
      · rw [hs, update_of_ne hT₁.ne₁₃.symm, T.2.2.2]
    · rw [he₁.tgt T]
      exact Or.inl T.2
  have h1 := congrFun (hst _ _ hne) k₁
  have h2 := congrFun (hst _ _ hne) k₂
  have h3 := congrFun (hst _ _ hne) k₃
  have hl := fun g1 g2 g3 => hsmall _ _ hne g1 g2 g3 w₀ hw₀ w₁ hw₁
  rcases a with k | k | w <;> rcases a₁ with k' | k' | w'
  · rfl
  · rcases hU k with ⟨g1, -, -⟩ | ⟨g1, g2, g3, g4⟩ <;>
      rcases hV₁ k' with ⟨g1', g2', -⟩ | ⟨g1', g2', -, g4'⟩
    · rw [g1, g1'] at h1
      exact Bool.noConfusion h1
    · rw [g1, g1'] at h1
      exact Bool.noConfusion h1
    · rw [g2, g2'] at h2
      exact Bool.noConfusion h2
    · rw [g4, g4'] at hl
      exact Bool.noConfusion (hl g1 g2 g3)
  · rw [he₁.rest w'] at h1 h2 h3
    rcases hU k with ⟨-, g2, g3⟩ | ⟨-, g2, g3, -⟩ <;> rw [g2] at h2 <;> rw [g3] at h3 <;>
      rcases w'.2 with hw | ⟨-, hw⟩
    all_goals first
      | exact absurd h3.symm hw
      | (rw [hw] at h2; exact Bool.noConfusion h2)
  · rcases hU₁ k' with ⟨g1', -, -⟩ | ⟨g1', g2', g3', g4'⟩ <;>
      rcases hV k with ⟨g1, g2, -⟩ | ⟨g1, g2, g3, g4⟩
    · rw [g1, g1'] at h1
      exact Bool.noConfusion h1
    · rw [g1, g1'] at h1
      exact Bool.noConfusion h1
    · rw [g2, g2'] at h2
      exact Bool.noConfusion h2
    · rw [g4, g4'] at hl
      exact Bool.noConfusion (hl g1 g2 g3)
  · rfl
  · rw [he₁.rest w'] at h1 h2 h3
    rcases hV k with ⟨g1, -, g3⟩ | ⟨g1, -, g3, -⟩ <;> rw [g1] at h1 <;> rw [g3] at h3 <;>
      rcases w'.2 with hw | ⟨hw, -⟩
    all_goals first
      | exact absurd h3.symm hw
      | (rw [hw] at h1; exact Bool.noConfusion h1)
  · rw [he.rest w] at h1 h2 h3
    rcases hU₁ k' with ⟨-, g2, g3⟩ | ⟨-, g2, g3, -⟩ <;> rw [g2] at h2 <;> rw [g3] at h3 <;>
      rcases w.2 with hw | ⟨-, hw⟩
    all_goals first
      | exact absurd h3 hw
      | (rw [hw] at h2; exact Bool.noConfusion h2)
  · rw [he.rest w] at h1 h2 h3
    rcases hV₁ k' with ⟨g1, -, g3⟩ | ⟨g1, -, g3, -⟩ <;> rw [g1] at h1 <;> rw [g3] at h3 <;>
      rcases w.2 with hw | ⟨hw, -⟩
    all_goals first
      | exact absurd h3 hw
      | (rw [hw] at h1; exact Bool.noConfusion h1)
  · rfl

/-- **Cancelling a triangle is natural.**  Let the cubes `C i` and `C' i` be related as the two
sides of a third Reidemeister move at the crossings `k₁`, `k₂`, `k₃`.  Then there are homotopy
equivalences from `C i` to `C' i` that keep degree and height, such that: if `M` from `C i` to
`C i'` and `M'` from `C' i` to `C' i'` are chain maps that keep states and the labels of the small
circles and have the same entries at partner generators, then `M` and `M'` commute with the
equivalences of `i` and `i'`. -/
theorem exists_equiv_of_isTrianglePair {I : Type*} (C C' : I → CircleCube n) {Y : I → Type*}
    {k₁ k₂ k₃ : Fin n} {b₃ : Bool} {W : ∀ i, Set (C i).Pt} {W' : ∀ i, Set (C' i).Pt}
    {φ : ∀ i, Y i → (C i).Pt} {φ' : ∀ i, Y i → (C' i).Pt}
    (hP : ∀ i, IsTrianglePair (C i).circ (C i).p (C i).q (C' i).circ (C' i).p (C' i).q
      k₁ k₂ k₃ b₃ (W i) (W' i) (φ i) (φ' i)) :
    ∃ E : ∀ i, LabelledHtpyEquiv (C i).mat (C' i).mat CubeDegree.qDegree CubeDegree.qDegree
        CubeDegree.height CubeDegree.height,
      ∀ (i i' : I) (M : Matrix (C i).Gen (C i').Gen ℤ) (M' : Matrix (C' i).Gen (C' i').Gen ℤ),
        (C i).mat * M = M * (C i').mat → (C' i).mat * M' = M' * (C' i').mat →
        Supported M (fun x y => x.1 = y.1) → Supported M' (fun x y => x.1 = y.1) →
        (∀ x y, M x y ≠ 0 → x.1 k₁ = true → x.1 k₂ = false → x.1 k₃ = b₃ →
          ∀ w ∈ W i, ∀ w' ∈ W i', x.2 ((C i).circ x.1 w) = y.2 ((C i').circ y.1 w')) →
        (∀ x y, M' x y ≠ 0 → x.1 k₁ = true → x.1 k₂ = false → x.1 k₃ = b₃ →
          ∀ w ∈ W' i, ∀ w' ∈ W' i', x.2 ((C' i).circ x.1 w) = y.2 ((C' i').circ y.1 w')) →
        (∀ x y x' y', RestState k₁ k₂ k₃ b₃ x.1 → RestState k₁ k₂ k₃ b₃ y.1 →
          Partner (φ i) (φ' i) (C i).circ (C' i).circ k₁ k₂ k₃ b₃ x x' →
          Partner (φ i') (φ' i') (C i').circ (C' i').circ k₁ k₂ k₃ b₃ y y' →
          M' x' y' = M x y) →
        Intertwines (E i) (E i') M M' := by
  classical
  have hS : IsSignSystem (edgeSign (n := n)) := ⟨CubeRelabel.edgeSign_mul_self,
    fun s _ _ hne hc hc' => edgeSign_antisymm s hne hc hc'⟩
  obtain ⟨η, hη, hg⟩ := exists_gauge_of_antisymm (edgeSign (n := n)) (swapSign k₁ k₂)
    CubeRelabel.edgeSign_mul_self (fun s _ _ hne hc hc' => edgeSign_antisymm s hne hc hc')
    (swapSign_mul_self k₁ k₂) (swapSign_antisymm k₁ k₂)
  -- the sign by which a generator that is left is rescaled, a function of its state
  let ν : (Fin n → Bool) → ℤˣ := fun s =>
    Units.mkOfMulEqOne (triGauge edgeSign k₁ k₂ k₃ b₃ s * η (partnerState k₁ k₂ k₃ b₃ s))
      (triGauge edgeSign k₁ k₂ k₃ b₃ s * η (partnerState k₁ k₂ k₃ b₃ s)) (by
        linear_combination (η (partnerState k₁ k₂ k₃ b₃ s) * η (partnerState k₁ k₂ k₃ b₃ s)) *
          triGauge_mul_self hS k₁ k₂ k₃ b₃ s + hη (partnerState k₁ k₂ k₃ b₃ s))
  have key : ∀ i, ∃ (e : (Src (C i).Circle k₁ k₂ k₃ b₃ ⊕ Tgt (C i).Circle k₁ k₂ k₃ b₃) ⊕
        (Src (C i).Circle k₁ k₂ k₃ b₃ ⊕ Tgt (C i).Circle k₁ k₂ k₃ b₃) ⊕
          Rest (C i).Circle k₁ k₂ k₃ b₃ ≃ (C i).Gen)
      (e' : (Src (C' i).Circle k₁ k₂ k₃ b₃ ⊕ Tgt (C' i).Circle k₁ k₂ k₃ b₃) ⊕
        (Src (C' i).Circle k₁ k₂ k₃ b₃ ⊕ Tgt (C' i).Circle k₁ k₂ k₃ b₃) ⊕
          Rest (C' i).Circle k₁ k₂ k₃ b₃ ≃ (C' i).Gen)
      (β : Rest (C i).Circle k₁ k₂ k₃ b₃ ≃ Rest (C' i).Circle k₁ k₂ k₃ b₃),
      IsTriangleMatching (C i).circ k₁ k₂ k₃ b₃ (W i) e ∧
      IsTriangleMatching (C' i).circ k₁ k₂ k₃ b₃ (W' i) e' ∧
      (∀ w, Partner (φ i) (φ' i) (C i).circ (C' i).circ k₁ k₂ k₃ b₃ w.1 (β w).1) ∧
      ∀ w w', redMatrix (fun x y => (C' i).mat x y) e' (β w).1 (β w').1 =
        (ν w.1.1 : ℤ) * (ν w'.1.1 : ℤ) * redMatrix (fun x y => (C i).mat x y) e w.1 w'.1 := by
    intro i
    have hI := (C i).isCubeIncidence
    have hI' := (C' i).isCubeIncidence
    obtain ⟨e, e', β, -, hM, hM', -, hβ, hβst, -, -⟩ :=
      (hP i).exists_matchings_of_antisymm CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
        isUnital_mulCoeff_comulCoeff CubeRelabel.edgeSign_mul_self
        (fun s _ _ hne hc hc' => edgeSign_antisymm s hne hc hc') hI hI'
    refine ⟨e, e', β, hM, hM', fun w => ⟨hβ w, hβst w⟩, fun w w' => ?_⟩
    have hI'' : IsCubeIncidence (C' i).circ (C' i).p (C' i).q mulCoeff comulCoeff
        (fun s c => edgeSign (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c))
        (fun x y => η x.1 * (C' i).mat x y * η y.1) :=
      (hI'.gauge η).congr_sgn fun s c hc => by
        show swapSign k₁ k₂ s c = η s * edgeSign s c * η (update s c true)
        rw [hg s c hc]
        linear_combination (-(swapSign k₁ k₂ s c)) *
          (η (update s c true) * η (update s c true) * hη s + hη (update s c true))
    have h := redMatrix_partner (hP i) CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm
      isUnital_mulCoeff_comulCoeff hS (fun _ _ => rfl) hI hI'' hM hM' w.2 w'.2
      (⟨hβ w, hβst w⟩ : Partner (φ i) (φ' i) (C i).circ (C' i).circ k₁ k₂ k₃ b₃ w.1 (β w).1)
      (⟨hβ w', hβst w'⟩ : Partner (φ i) (φ' i) (C i).circ (C' i).circ k₁ k₂ k₃ b₃ w'.1 (β w').1)
    rw [redMatrix_gauge (fun x y => (C' i).mat x y) η hη e'] at h
    have h1 : (β w).1.1 = partnerState k₁ k₂ k₃ b₃ w.1.1 := hβst w
    have h2 : (β w').1.1 = partnerState k₁ k₂ k₃ b₃ w'.1.1 := hβst w'
    rw [h1, h2] at h
    show _ = (triGauge edgeSign k₁ k₂ k₃ b₃ w.1.1 * η (partnerState k₁ k₂ k₃ b₃ w.1.1)) *
      (triGauge edgeSign k₁ k₂ k₃ b₃ w'.1.1 * η (partnerState k₁ k₂ k₃ b₃ w'.1.1)) * _
    linear_combination (η (partnerState k₁ k₂ k₃ b₃ w.1.1) *
        η (partnerState k₁ k₂ k₃ b₃ w'.1.1)) * h -
      redMatrix (fun x y => (C' i).mat x y) e' (β w).1 (β w').1 *
        (η (partnerState k₁ k₂ k₃ b₃ w'.1.1) * η (partnerState k₁ k₂ k₃ b₃ w'.1.1) *
          hη (partnerState k₁ k₂ k₃ b₃ w.1.1) + hη (partnerState k₁ k₂ k₃ b₃ w'.1.1))
  choose e e' β he he' hβ hred using key
  -- the signs of the matched pairs, in either cube
  let ε : ∀ D : CircleCube n,
      Src D.Circle k₁ k₂ k₃ b₃ ⊕ Tgt D.Circle k₁ k₂ k₃ b₃ → ℤˣ := fun D => Sum.elim
    (fun T => Units.mkOfMulEqOne _ _ (CubeRelabel.edgeSign_mul_self T.1.1 k₁))
    (fun T => Units.mkOfMulEqOne _ _
      (CubeRelabel.edgeSign_mul_self (update T.1.1 k₂ false) k₂))
  have hmatch : ∀ (D : CircleCube n) (V : Set D.Pt)
      (_ : IsTriangleCube D.circ D.p D.q k₁ k₂ k₃ b₃ V)
      (f : (Src D.Circle k₁ k₂ k₃ b₃ ⊕ Tgt D.Circle k₁ k₂ k₃ b₃) ⊕
        (Src D.Circle k₁ k₂ k₃ b₃ ⊕ Tgt D.Circle k₁ k₂ k₃ b₃) ⊕
          Rest D.Circle k₁ k₂ k₃ b₃ ≃ D.Gen)
      (_ : IsTriangleMatching D.circ k₁ k₂ k₃ b₃ V f),
      (∀ k k', D.mat (f (Sum.inl k)) (f (Sum.inr (Sum.inl k'))) =
        if k = k' then ((ε D k : ℤˣ) : ℤ) else 0) ∧
      ∀ w w', (Matrix.of fun w w' : Rest D.Circle k₁ k₂ k₃ b₃ =>
          redMatrix (fun x y => D.mat x y) f w.1 w'.1) w w' =
        D.mat (f (Sum.inr (Sum.inr w))) (f (Sum.inr (Sum.inr w'))) -
          ∑ k, D.mat (f (Sum.inr (Sum.inr w))) (f (Sum.inr (Sum.inl k))) *
            (((ε D k)⁻¹ : ℤˣ) : ℤ) * D.mat (f (Sum.inl k)) (f (Sum.inr (Sum.inr w'))) := by
    intro D V hT f hf
    have hε : ∀ k, ((ε D k : ℤˣ) : ℤ) = matchSign edgeSign k₁ k₂ k₃ b₃ k ∧
        (((ε D k)⁻¹ : ℤˣ) : ℤ) = matchSign edgeSign k₁ k₂ k₃ b₃ k := by
      rintro (T | T) <;> exact ⟨rfl, rfl⟩
    refine ⟨fun k k' => ?_, fun w w' => ?_⟩
    · by_cases hk : k = k'
      · subst hk
        rw [if_pos rfl, (hε k).1]
        exact hf.inc_matched hT D.isCubeIncidence isUnital_mulCoeff_comulCoeff k
      · rw [if_neg hk]
        exact hf.inc_offdiag hT D.isCubeIncidence isUnital_mulCoeff_comulCoeff hk
    · show redMatrix (fun x y => D.mat x y) f w.1 w'.1 = _
      unfold redMatrix zig
      rw [hf.rest w, hf.rest w']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hε k).2, ← hf.inc_matched hT D.isCubeIncidence isUnital_mulCoeff_comulCoeff k]
  have hdeg : ∀ i w, CubeDegree.qDegree (β i w).1 = CubeDegree.qDegree w.1 ∧
      CubeDegree.height (β i w).1 = CubeDegree.height w.1 := by
    intro i w
    have hst := (hβ i w).2
    have hh : CubeDegree.height (β i w).1 = CubeDegree.height w.1 := by
      unfold partnerState at hst
      split_ifs at hst with h3
      · unfold CubeDegree.height
        rw [hst]
      · exact height_eq_of_comp_swap _ _ hst
    exact ⟨(hβ i w).1.qDegree_eq (C i).surj (C' i).surj hh, hh⟩
  let E₁ := fun i => LabelledHtpyEquiv.ofMatching (C i).sq (C i).mat_supported (e i) (ε (C i))
    (hmatch _ _ (hP i).tri _ (he i)).1
    (Matrix.of fun w w' => redMatrix (fun x y => (C i).mat x y) (e i) w.1 w'.1)
    (hmatch _ _ (hP i).tri _ (he i)).2
    (lab' := fun w => CubeDegree.qDegree w.1) (ht' := fun w => CubeDegree.height w.1)
    (fun w => by rw [(he i).rest w]) (fun w => by rw [(he i).rest w])
  let E₂ := fun i => LabelledHtpyEquiv.ofMatching (C' i).sq (C' i).mat_supported (e' i)
    (ε (C' i)) (hmatch _ _ (hP i).tri' _ (he' i)).1
    (Matrix.of fun w w' => redMatrix (fun x y => (C' i).mat x y) (e' i) w.1 w'.1)
    (hmatch _ _ (hP i).tri' _ (he' i)).2
    (lab' := fun w => CubeDegree.qDegree w.1) (ht' := fun w => CubeDegree.height w.1)
    (fun w => by rw [(he' i).rest w]) (fun w => by rw [(he' i).rest w])
  let E₃ := fun i => LabelledHtpyEquiv.ofScaleEquiv
    (lab := fun w : Rest (C' i).Circle k₁ k₂ k₃ b₃ => CubeDegree.qDegree w.1)
    (lab' := fun w : Rest (C i).Circle k₁ k₂ k₃ b₃ => CubeDegree.qDegree w.1)
    (ht := fun w : Rest (C' i).Circle k₁ k₂ k₃ b₃ => CubeDegree.height w.1)
    (ht' := fun w : Rest (C i).Circle k₁ k₂ k₃ b₃ => CubeDegree.height w.1)
    (A := Matrix.of fun w w' => redMatrix (fun x y => (C' i).mat x y) (e' i) w.1 w'.1)
    (B := Matrix.of fun w w' => redMatrix (fun x y => (C i).mat x y) (e i) w.1 w'.1)
    (β i) (fun w => ν w.1.1) (fun x y => by
      show (ν x.1.1 : ℤ) * redMatrix (fun x y => (C' i).mat x y) (e' i) (β i x).1 (β i y).1 = _
      rw [hred i x y, ← mul_assoc, ← mul_assoc, Int.units_coe_mul_self, one_mul, mul_comm]
      rfl)
    (fun w => (hdeg i w).1) (fun w => (hdeg i w).2)
  refine ⟨fun i => (E₁ i).trans ((E₃ i).symm.trans (E₂ i).symm),
    fun i i' M M' hM hM' hst hst' hsmall hsmall' hmap => ?_⟩
  refine Intertwines.trans (N := Matrix.of fun w w' => M w.1 w'.1)
    (Intertwines.ofMatching hM
      (matchingKind_eq_of_isTriangleMatching (hP i).tri (hP i').tri (he i) (he i') hst hsmall)
      fun w w' => by rw [(he i).rest w, (he i').rest w']; rfl) ?_
  refine Intertwines.trans (N := Matrix.of fun w w' => M' w.1 w'.1)
    (Intertwines.symm (Intertwines.ofScaleEquiv fun x y => ?_))
    (Intertwines.symm (Intertwines.ofMatching hM'
      (matchingKind_eq_of_isTriangleMatching (hP i).tri' (hP i').tri' (he' i) (he' i') hst'
        hsmall')
      fun w w' => by rw [(he' i).rest w, (he' i').rest w']; rfl))
  show (ν x.1.1 : ℤ) * M' (β i x).1 (β i' y).1 = M x.1 y.1 * (ν y.1.1 : ℤ)
  rw [hmap _ _ _ _ x.2 y.2 (hβ i x) (hβ i' y)]
  by_cases h0 : M x.1 y.1 = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [hst _ _ h0, mul_comm]

end CircleCube

end KhovanovB
