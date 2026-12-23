/-
The number of solutions on unions of two halves as a sum of the signs of glued solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LengthChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Numbers as sums of signs

The number of solutions with insertions on a union of two halves along a long neck is the sum of the
signs of the pairs of solutions on the halves which have the same limit on the neck.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.solved`: a half with data and a solution.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.glues`: solutions with the same limit may be glued.
* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.exists_isSolutionSystem`: representatives of
  the solutions on a half with limits on the neck.
* `FurtherProofs.PropertyP.TwistedHalf.exists_eventually_number_eq`: the number.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ϑ : Type}

/-- A half with data and the solution `z`, which has the limit `ξ`. -/
abbrev solved (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {l : List (Place L.toPiece)} (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ)
    (z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)) (ξ : Fin 4 → L.toPiece → ℍ[ℝ])
    (w : N → ℍ[ℝ]) : SolvedHalf ϑ f A c where
  toTwistedHalf := L
  places := l
  perturbation := P
  insertions := C
  form := z.1
  limit := ξ
  point := z.2
  gauge := w

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Fintype ϑ]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}
  {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- **Solutions with the same limit may be glued.** -/
theorem IsUnion.glues [Finite κ] [Nonempty N] (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist) (hL : L.IsCountData S V l P₁ C₁)
    (hR : R.IsCountData (S.reverse hf') V l' P₂ C₂)
    (hL' : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y)
    (hR' : ∀ U : Set R.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < R.endTime y)
    {β : Fin 3 → N → ℍ[ℝ]} (hβ : IsConnection J pairTwist β) {w w' : N → ℍ[ℝ]}
    (hw : w ∈ gaugeGroup J pairTwist) (hw' : w' ∈ gaugeGroup J pairTwist)
    {ξ : Fin 4 → L.toPiece → ℍ[ℝ]} {η : Fin 4 → R.toPiece → ℍ[ℝ]}
    {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
    {z' : (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece)}
    (hz : L.HasRegularLimit P₁ C₁ (gaugeTransform f w β) ξ z.1 z.2)
    (hz' : R.HasRegularLimit P₂ C₂ (-gaugeTransform f w' β) η z'.1 z'.2) :
    (L.solved P₁ C₁ z ξ w).Glues (R.solved P₂ C₂ z' η w') := by
  obtain ⟨D, hD⟩ := exists_abs_deriv_halfCut_le
  obtain ⟨T₀, h₀⟩ := hL.exists_union (S' := S.reverse hf') SliceTerm.reverse_toFun_neg
    SliceTerm.reverse_deriv_neg hS.inter_connectedComponent_nonempty hR hD
  obtain ⟨u, v, huv⟩ := h.exists_isMatch hX (hL.isQuietHalf ht hS.isQuietSystem hL')
    (hR.isQuietHalf ht.neg (hS.isQuietSystem.neg SliceTerm.reverse_toFun_neg) hR') hL.isAdmissible
    hR.isAdmissible hβ hw hw' hz hz'
  refine ⟨⟨u, v, huv.mem_gaugeGroup_left, huv.mem_gaugeGroup_right, huv.isRegularToward_left,
    huv.isRegularToward_right, huv.apply_neck, fun y => ?_⟩, ?_⟩
  · obtain ⟨γ, hγ⟩ := huv.exists_sign
    exact ⟨γ y, fun t t' => hγ t t' y⟩
  · filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 1] with T hT hT1
    obtain ⟨X', i', k', h'⟩ := L.exists_isUnion R hT1
    obtain ⟨φ, hφ, hφs, -⟩ := h.exists_isPart h' zero_lt_one
    obtain ⟨σ, hσ⟩ := h'.exists_isLongNeck
    obtain ⟨P, C, ⟨h1, h2, h3, h4, -⟩, ⟨h5, h6⟩, h7, h8, -⟩ :=
      h₀ X' i' k' σ T hT ((hφ.isConnected_iff hφs).1 hX) hσ h'.apply_neck
    exact ⟨X', i', k', σ, P, C, ⟨hσ, h'.apply_neck, h1, h2, h3, h4, h5, h6, h7, h8⟩,
      h'.complexField_left, h'.complexField_right⟩

/-- **Representatives of the solutions on a half** may be chosen with limits on the neck. -/
theorem IsRegularData.exists_isSolutionSystem [Finite κ] {a : ℝ}
    (hL : L.IsRegularData S V x m a l P₁ C₁) (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL' : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y) :
    ∃ F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)),
      L.IsSolutionSystem hf x m a P₁ C₁ F ∧ ∀ k, ∀ z ∈ F k, ∃ w ∈ gaugeGroup J pairTwist,
        ∃ ξ, L.HasRegularLimit P₁ C₁ (gaugeTransform f w (x k)) ξ z.1 z.2 := by
  classical
  have hq := hL.isCountData.isQuietHalf ht hS.isQuietSystem hL'
  obtain ⟨F, hF⟩ := hL.exists_finset_insertionsToward hS ht hL'
  choose w hw ξ B hB using fun k (z : F k) =>
    have hz := (hF k ((2 * l.length + a - m k) / 2) (by ring)).1 z z.2
    exists_hasRegularLimit hq hL.isCountData.isAdmissible hz (hL.isRegularInsertion (by ring) hz)
  refine ⟨fun k => Finset.univ.image fun z : F k => (B k z, z.1.2), fun k b hb => ?_,
    fun k z hz => ?_⟩
  · rw [Fintype.card_fin] at hb
    obtain ⟨h1, h2⟩ := hF k b hb
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨⟨g, hg, hB₁⟩, hB₂⟩ := hB k z
      have h3 := h1 z z.2
      have h4 := hB₂.isRegularToward
      refine ⟨h4.isSolution, h4.exists_norm_le, ?_, ?_, h4.mem_domain, h4.value_eq_zero⟩
      · dsimp only
        rw [← hB₁]
        exact IsAsymptotic.gaugeTransform L.isProductEnd L.toPiece.isLocalFrameOn L.toPiece.isTwist
          h3.2.2.1 h3.1.isConnection hg
      · dsimp only
        rw [← hB₁, charge_gaugeTransform hg h3.1.isConnection, h3.2.2.2.1]
    · obtain ⟨y, ⟨hy, hzy, hzy'⟩, hyu⟩ := h2 z hz
      refine ⟨(B k ⟨y, hy⟩, y.2), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hzy.trans (hB k ⟨y, hy⟩).1, hzy'⟩, ?_⟩
      rintro _ ⟨hy', hzy₁, hzy₂⟩
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy'
      obtain rfl := hyu y' ⟨y'.2, hzy₁.trans (hB k y').1.symm, hzy₂⟩
      rfl
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨w k z, hw k z, ξ k z, (hB k z).2⟩

variable {a₁ a₂ : ℝ} {F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))}
  {G : κ → Finset ((Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece))}

open scoped Classical in
/-- **The number of solutions on a union** along a long neck is the sum of the signs of the pairs of
solutions with trivial torus ends which have the same limit, times a number which is given by the
components. -/
theorem exists_eventually_number_eq [Fintype κ] [Nonempty N] (h : L.IsUnion R X i k T)
    (hX : X.IsConnected) (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hR : R.IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ l' P₂ C₂)
    (hL' : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y)
    (hR' : ∀ U : Set R.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < R.endTime y)
    (hi : L.HasUnionIndex R a₁ a₂) (hF : L.IsSolutionSystem hf x m a₁ P₁ C₁ F)
    (hG : R.IsSolutionSystem hf' (fun k => -x k) (fun k => -m k) a₂ P₂ C₂ G)
    {w₁ : κ → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece) → N → ℍ[ℝ]}
    {w₂ : κ → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece) → N → ℍ[ℝ]}
    {ξ : κ → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece) → Fin 4 → L.toPiece → ℍ[ℝ]}
    {η : κ → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece) → Fin 4 → R.toPiece → ℍ[ℝ]}
    (hw₁ : ∀ k, ∀ z ∈ F k, w₁ k z ∈ gaugeGroup J pairTwist ∧
      L.HasRegularLimit P₁ C₁ (gaugeTransform f (w₁ k z) (x k)) (ξ k z) z.1 z.2)
    (hw₂ : ∀ k, ∀ z ∈ G k, w₂ k z ∈ gaugeGroup J pairTwist ∧
      R.HasRegularLimit P₂ C₂ (-gaugeTransform f (w₂ k z) (x k)) (η k z) z.1 z.2)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    {s : κ → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece) →
      (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece) → ℤ}
    (hs : ∀ k, ∀ z ∈ F k, ∀ z' ∈ G k, SolvedHalf.HasSign U (L.solved P₁ C₁ z (ξ k z) (w₁ k z))
      (R.solved P₂ C₂ z' (η k z') (w₂ k z')) (s k z z')) :
    ∃ d : ℕ, d * Nat.card (signFunctions L.toPiece) * Nat.card (signFunctions R.toPiece) =
        2 * Nat.card (signFunctions N) ∧
      ∀ᶠ T in (U : Filter ℝ), ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k : OpenPartialHomeomorph R.toPiece X), L.IsUnion R X i k T → X.IsConnected →
        ∀ n n' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l n →
          List.Forall₂ (Place.IsImage k) l' n' → IsSeparated (n ++ n') → number X (n ++ n') =
            d * ∑ k, ∑ z ∈ F k with HasTrivialEnds L.toPiece.frame pairTwist L.time z.1,
              ∑ z' ∈ G k with HasTrivialEnds R.toPiece.frame pairTwist R.time z'.1, s k z z' := by
  have hqL := hL.isCountData.isQuietHalf ht hS.isQuietSystem hL'
  have hqR := hR.isCountData.isQuietHalf ht.neg
    (hS.isQuietSystem.neg SliceTerm.reverse_toFun_neg) hR'
  obtain ⟨Γ, u, v, w, hΓ, hcard, huv, hw, hfam⟩ := exists_isGluingFamily (a₁ := a₁) (a₂ := a₂)
    (m := m) h hX (fun k k' => hS.eq_of_isGaugeEquivalent) hqL hqR hL.isCountData.isAdmissible
    hR.isCountData.isAdmissible hF hG (fun k z => (hw₁ k z z.2).1) (fun k z => (hw₂ k z z.2).1)
    (fun k z => ⟨.refl _, (hw₁ k z z.2).2⟩) fun k z => ⟨.refl _, (hw₂ k z z.2).2⟩
  obtain ⟨T₀, h₀⟩ := hfam.exists_forall_number_eq_sum hS hL hR hqL hqR hi ht (fun q => (hw q).1)
    (fun q => (hw q).2.1) (fun q => (hw q).2.2) fun q => by
      have h1 := (hF q.1 ((2 * l.length + a₁ - m q.1) / 2) (by rw [Fintype.card_fin]; ring)).1 _
        q.2.1.2
      have h2 := (hG q.1 ((2 * l'.length + a₂ + m q.1) / 2) (by rw [Fintype.card_fin]; ring)).1 _
        q.2.2.1.2
      rw [charge_gaugeTransform (huv q).1 h1.1.isConnection, h1.2.2.2.1,
        charge_gaugeTransform (huv q).2.1 h2.1.isConnection, h2.2.2.2.1]
      ring
  have h₁ : ∀ q : Σ k, F k × G k × Γ, SolvedHalf.IsMatching
      (L.solved P₁ C₁ q.2.1 (ξ q.1 q.2.1) (w₁ q.1 q.2.1))
      (R.solved P₂ C₂ q.2.2.1 (η q.1 q.2.2.1) (w₂ q.1 q.2.2.1)) (u q) (v q) := fun q =>
    ⟨(huv q).1, (huv q).2.1, (hw q).2.1.isRegularToward, (hw q).2.2.isRegularToward,
      hfam.apply_neck q, fun y => ⟨_, fun t t' => (huv q).2.2 t t' y⟩⟩
  refine ⟨Γ.card, hcard, ?_⟩
  filter_upwards [hU (eventually_ge_atTop T₀), eventually_all.2 fun q : Σ k, F k × G k × Γ =>
    hs q.1 _ q.2.1.2 _ q.2.2.1.2 _ _ (h₁ q)] with T hT hTs X i k h hX n n' hn hn' hnn
  obtain ⟨σ, P, C, hD, hPC⟩ := h₀ X i k T hT h hX
  have h₂ := fun q => hTs q ⟨X, i, k, σ, P, C, hD, h.complexField_left, h.complexField_right⟩
  refine (hPC n n' hn hn' hnn).trans ((Finset.sum_congr rfl fun q _ => h₂ q).trans ?_)
  have h₃ {Y : Piece (Fin 2 → ℤˣ) pairTwist} [MeasurableSpace Y] [BorelSpace Y] {τ : Y → ℝ}
      (hτ : Continuous τ) {u : Y → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) (B) :
      HasTrivialEnds Y.frame pairTwist τ (gaugeTransform Y.frame u B) ↔
        HasTrivialEnds Y.frame pairTwist τ B := by
    refine ⟨fun h => ?_, fun h => h.gaugeTransform hτ hu⟩
    obtain ⟨v, hv, h'⟩ := IsGaugeEquivalent.symm (e := Y.frame) (A := B) ⟨u, hu, rfl⟩
    exact h' ▸ h.gaugeTransform hτ hv
  simp only [h₃ L.contMDiff_time.continuous (huv _).1, h₃ R.contMDiff_time.continuous (huv _).2.1,
    Finset.sum_filter, ite_and]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (F k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  split_ifs
  · rw [← Finset.sum_coe_sort (G k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Fintype.card_coe, ← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun _ _ => rfl
  · simp

end FurtherProofs.PropertyP.TwistedHalf
