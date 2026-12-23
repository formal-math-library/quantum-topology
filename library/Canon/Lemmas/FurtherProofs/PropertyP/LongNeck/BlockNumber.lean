/-
The number of solutions on unions with halves on which all solutions are transforms of the trivial
connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedMatch
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedSystem

/-!
# Unions with halves whose solutions are transforms of the trivial connection

Let the equations on the left halves have symmetries which carry the solutions toward one limit on
the neck to those toward some other limits.  Let the solutions on the right halves be transforms of
the trivial connection by such symmetries.  Then the number of solutions on a union is the product
of a number for the left half, a number for the right half and a number which is given by the
components.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_number_eq_mul`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

/-- Signed fields and opposite frames. -/
theorem _root_.FurtherProofs.PropertyP.signedTransform_neg_frame {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
    {e : ι → (x : M) → TangentSpace I x} (w : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) :
    signedTransform (fun i y => -e i y) w (-A) = -signedTransform e w A :=
  funext₂ fun i x => congrFun (congrFun (gaugeTransform_neg_frame (branchAt w x) A) i) x

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- On the neck the signed field `w` is, up to sign, the product of `θ` and a gauge transformation
of the slices. -/
def HasNeckTurn (L : TwistedHalf f A c) (w : L.toPiece → ℍ[ℝ]) (θ : N → ℍ[ℝ]) : Prop :=
  ∃ v ∈ gaugeGroup J pairTwist, ∀ t y, 0 < t →
    w (L.neck (t, y)) = θ y * v y ∨ w (L.neck (t, y)) = -(θ y * v y)

variable {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {ι : Type*} [Fintype ι] {ϑ : Type} [Fintype ϑ]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {w : L.toPiece → ℍ[ℝ]} {θ v w₀ : N → ℍ[ℝ]}
  {β : Fin 3 → N → ℍ[ℝ]} {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece}
  [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N]

/-- **Transforms of regular solutions** whose limit is a transform of `β`. -/
theorem IsSymmetry.exists_hasRegularLimit (hw : L.IsSymmetry P C w) (hC : C.IsAdmissible P)
    (hθ : IsSignedField J pairTwist univ θ) (hv : v ∈ gaugeGroup J pairTwist)
    (hwθ : ∀ t y, 0 < t → w (L.neck (t, y)) = θ y * v y ∨ w (L.neck (t, y)) = -(θ y * v y))
    (hw₀ : w₀ ∈ gaugeGroup J pairTwist)
    (h : L.HasRegularLimit P C (gaugeTransform f w₀ β) ξ B p) :
    ∃ w₁ ∈ gaugeGroup J pairTwist, θ * w₁ = w₀ * (θ * v) ∧
      L.HasRegularLimit P C (gaugeTransform f w₁ (signedTransform f θ β))
        (signedTransform L.toPiece.frame w ξ) (signedTransform L.toPiece.frame w B) p := by
  have hq := L.toPiece.isTwist.ne_zero
  have hv' := isSignedField_of_mem_gaugeGroup hq hv univ
  have hw₀' := isSignedField_of_mem_gaugeGroup hq hw₀ univ
  have h1 := mul_mem (hθ.conj_mem_gaugeGroup hq hw₀) hv
  have h2 : θ * ((fun x => (θ x)⁻¹ * w₀ x * θ x) * v) = w₀ * (θ * v) := by
    funext x
    simp [← mul_assoc, hθ.ne_zero x]
  refine ⟨_, h1, h2, ?_⟩
  rw [← signedTransform_of_mem_gaugeGroup h1,
    ← hθ.signedTransform_mul (isSignedField_of_mem_gaugeGroup hq h1 univ), h2,
    hw₀'.signedTransform_mul (hθ.mul hq hv'), signedTransform_of_mem_gaugeGroup hw₀]
  exact HasRegularLimit.signedTransform hw hC (hθ.mul hq hv') hwθ h

variable [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf pairTwist} {κ : Type*}
  {x : κ → Fin 3 → N → ℍ[ℝ]}

omit [J.Boundaryless] in
/-- **Signed fields** on a half without insertions are symmetries after a gauge transformation which
is trivial on the neck, if they commute with the perturbation. -/
theorem exists_isSymmetry [IsEmpty ι]
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (h : L.HasRegularLimit P C β ξ B p) (hβ : IsConnection J pairTwist β)
    (hw : IsSignedField (𝓡 4) pairTwist univ w) (hP : P.CommutesWith w)
    (hθ : IsSignedField J pairTwist univ θ)
    (hwθ : ∀ t y, 0 < t → w (L.neck (t, y)) = θ y ∨ w (L.neck (t, y)) = -θ y) :
    ∃ w', L.IsSymmetry P C w' ∧
      (∀ t y, 0 < t → w' (L.neck (t, y)) = θ y ∨ w' (L.neck (t, y)) = -θ y) ∧
      IsGaugeEquivalent L.toPiece.frame pairTwist (signedTransform L.toPiece.frame w B)
        (signedTransform L.toPiece.frame w' B) := by
  have ht := L.toPiece.isTwist
  have he := L.toPiece.isLocalFrameOn
  obtain ⟨g, hg, hg1, hgK⟩ := hL.exists_norm_gaugeTransform_le
    (hw.isSolution ht he hP h.isRegularToward.isSolution)
    (hθ.isConnection hL.isTwist_slice hf hβ)
    (h.hasExpLimit.signedTransform L.isProductEnd hθ hwθ).hasFormLimit
  have hg' := isSignedField_of_mem_gaugeGroup ht.ne_zero hg univ
  have h1 : gaugeTransform L.toPiece.frame g (signedTransform L.toPiece.frame w B) =
      signedTransform L.toPiece.frame (w * g) B := by
    rw [hw.signedTransform_mul hg', signedTransform_of_mem_gaugeGroup hg]
  rw [h1] at hgK
  exact ⟨w * g, ⟨hw.mul ht.ne_zero hg', (hw.mul ht.ne_zero hg').exists_norm_signedTransform_zero_le
    h.isRegularToward.exists_norm_le hgK, hP.mul hw ht he
      (Perturbation.commutesWith_of_mem_gaugeGroup hg) hg', isEmptyElim⟩,
    fun t y ht => by rw [Pi.mul_apply, hg1 t y ht, mul_one]; exact hwθ t y ht, g, hg, h1⟩

end Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]

open scoped Classical in
/-- **The number of solutions on unions with halves whose solutions are transforms of the trivial
connection.** -/
theorem exists_forall_number_eq_mul [Fintype κ] {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {L : ι₁ → TwistedHalf f A c} {R : ι₂ → TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    [∀ j, MeasurableSpace (R j).toPiece] [∀ j, BorelSpace (R j).toPiece]
    {l : ∀ i, List (Place (L i).toPiece)} {l' : ∀ j, List (Place (R j).toPiece)}
    [∀ j, IsEmpty (Fin (l' j).length)] {a₁ : ι₁ → ℝ} {a₂ : ι₂ → ℝ}
    {P₁ : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist}
    {P₂ : ∀ j, Perturbation (I := 𝓡 4) (R j).toPiece.frame pairTwist}
    {C₁ : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) ϑ ℂ}
    {C₂ : ∀ j, Insertions (R j).toPiece.frame (Fin 2 → ℤˣ) (Fin (l' j).length) ϑ ℂ}
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : ∀ i, (L i).IsRegularData S V x m (a₁ i) (l i) (P₁ i) (C₁ i))
    (hR : ∀ j, (R j).IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) (a₂ j) (l' j)
      (P₂ j) (C₂ j))
    (hL' : ∀ i, ∀ U : Set (L i).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (L i).endTime y)
    (hR' : ∀ j, ∀ U : Set (R j).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (R j).endTime y)
    (hi : ∀ i j, (L i).HasUnionIndex (R j) (a₁ i) (a₂ j))
    {F : ∀ i, κ → Finset ((Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece))}
    {G : ∀ j, κ → Finset ((Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece))}
    (hF : ∀ i, (L i).IsSolutionSystem hf x m (a₁ i) (P₁ i) (C₁ i) (F i))
    (hG : ∀ j, (R j).IsSolutionSystem hf' (fun k => -x k) (fun k => -m k) (a₂ j) (P₂ j) (C₂ j)
      (G j))
    {k₀ : κ} (hx₀ : x k₀ = 0) {K : Set κ} {θ : κ → N → ℍ[ℝ]} (hm : ∀ k ∈ K, m k = m k₀)
    (hθ : ∀ k ∈ K, IsSignedField J pairTwist univ (θ k) ∧ signedTransform f (θ k) 0 = x k)
    (hK : ∀ i, ∀ k ∈ K, ∃ w, (L i).IsSymmetry (P₁ i) (C₁ i) w ∧ (L i).HasNeckTurn w (θ k) ∧
      ∃ r, ∀ z, r < (L i).time z → w z = 1 ∨ w z = -1)
    (h0 : ∀ j, (R j).HasRegularLimit (P₂ j) (C₂ j) 0 0 0 isEmptyElim)
    (hG0 : ∀ j, ∃ z ∈ G j k₀, HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1)
    (hGK : ∀ j k, ∀ z ∈ G j k, HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1 →
      k ∈ K ∧ ∃ w, IsSignedField (𝓡 4) pairTwist univ w ∧ (P₂ j).CommutesWith w ∧
        (R j).HasNeckTurn w (θ k) ∧ IsGaugeEquivalent (R j).toPiece.frame pairTwist z.1
          (signedTransform (R j).toPiece.frame w 0)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (s : ι₁ → ℤ) (s' : ι₂ → ℤ) (d : ι₁ → ι₂ → ℕ), (∀ j, s' j ≠ 0) ∧
        (∀ i j, d i j * Nat.card (signFunctions (L i).toPiece) *
          Nat.card (signFunctions (R j).toPiece) = 2 * Nat.card (signFunctions N)) ∧
        ∀ i j (n n' : List (Place (X i j).toPiece)), List.Forall₂ (Place.IsImage (φ i j)) (l i) n →
          List.Forall₂ (Place.IsImage (ψ i j)) (l' j) n' → IsSeparated (n ++ n') →
          number (X i j) (n ++ n') = d i j * (s i * s' j) := by
  by_cases hne : ∀ i j, ∃ (X : TwistedSpace) (φ : OpenPartialHomeomorph (L i).toPiece X)
      (ψ : OpenPartialHomeomorph (R j).toPiece X) (T : ℝ), (L i).IsUnion (R j) X φ ψ T ∧
        X.IsConnected
  swap
  · exact ⟨0, fun T _ X φ ψ h => (hne fun i j => ⟨X i j, φ i j, ψ i j, T, h i j⟩).elim⟩
  have hqL := fun i => (hL i).isCountData.isQuietHalf ht hS.isQuietSystem (hL' i)
  have hqR := fun j => (hR j).isCountData.isQuietHalf ht.neg
    (hS.isQuietSystem.neg SliceTerm.reverse_toFun_neg) (hR' j)
  have hF' : ∀ i k, ∀ z ∈ F i k, z ∈ insertionsToward (L i).toPiece.isLocalFrameOn (P₁ i) hf A
      (L i).neck (C₁ i) (x k) ((2 * (l i).length + a₁ i - m k) / 2) := fun i k =>
    (hF i k _ (by rw [Fintype.card_fin]; ring)).1
  have hG' : ∀ j k, ∀ z ∈ G j k, z ∈ insertionsToward (R j).toPiece.isLocalFrameOn (P₂ j) hf'
      (fun y => -A y) (R j).neck (C₂ j) (-x k) ((2 * (l' j).length + a₂ j + m k) / 2) := fun j k =>
    (hG j k _ (by rw [Fintype.card_fin]; ring)).1
  have hCL := fun i => (hL i).isCountData.isAdmissible
  have hCR := fun j => (hR j).isCountData.isAdmissible
  have hq := ht.ne_zero
  -- the solutions on the left halves toward the limit zero
  choose w₀ hw₀ ξ₀ B₀ hB₀ using fun i (z : F i k₀) => exists_hasRegularLimit (hqL i) (hCL i)
    (hF' i k₀ _ z.2) ((hL i).isRegularInsertion (by ring) (hF' i k₀ _ z.2))
  -- the other solutions are transforms of them
  choose! χ hχ hχθ hχ1 using hK
  choose! v hv hχv using hχθ
  have hXθ : ∀ i, ∀ k ∈ K, IsGaugeEquivalent f pairTwist
      (signedTransform f (θ k * v i k) (x k₀)) (x k) := fun i k hk => by
    rw [hx₀, (hθ k hk).1.signedTransform_mul (isSignedField_of_mem_gaugeGroup hq (hv i k hk) univ),
      (hθ k hk).2, signedTransform_of_mem_gaugeGroup (hv i k hk)]
    exact .symm ⟨_, hv i k hk, rfl⟩
  choose e he heF using fun i k (hk : k ∈ K) => IsSolutionSystem.exists_bijective (hχ i k hk)
    (hCL i) ((hθ k hk).1.mul hq (isSignedField_of_mem_gaugeGroup hq (hv i k hk) univ))
      (hχv i k hk) (hF i) (hm k hk) (hXθ i k hk)
  have h1 : ∀ i k (z : F i k), ∃ (w : N → ℍ[ℝ]) (ξ B : Fin 4 → (L i).toPiece → ℍ[ℝ]),
      w ∈ gaugeGroup J pairTwist ∧ (IsGaugeEquivalent (L i).toPiece.frame pairTwist z.1.1 B ∧
        (L i).HasRegularLimit (P₁ i) (C₁ i) (gaugeTransform f w (x k)) ξ B z.1.2) ∧
      ∀ hk : k ∈ K, θ k * w = w₀ i (e i k hk z) * (θ k * v i k) ∧
        ξ = signedTransform (L i).toPiece.frame (χ i k) (ξ₀ i (e i k hk z)) ∧
        B = signedTransform (L i).toPiece.frame (χ i k) (B₀ i (e i k hk z)) := fun i k z => by
    by_cases hk : k ∈ K
    · obtain ⟨w, hw, h1, h2⟩ := (hχ i k hk).exists_hasRegularLimit (hCL i) (hθ k hk).1 (hv i k hk)
        (hχv i k hk) (hw₀ i (e i k hk z)) (hB₀ i (e i k hk z)).2
      rw [hx₀, (hθ k hk).2, ← (heF i k hk z).2] at h2
      exact ⟨w, _, _, hw, ⟨(heF i k hk z).1.trans ((hχ i k hk).isSignedField.isGaugeEquivalent hq
        (hB₀ i _).1), h2⟩, fun _ => ⟨h1, rfl, rfl⟩⟩
    · obtain ⟨w, hw, ξ, B, h1⟩ := exists_hasRegularLimit (hqL i) (hCL i) (hF' i k _ z.2)
        ((hL i).isRegularInsertion (by ring) (hF' i k _ z.2))
      exact ⟨w, ξ, B, hw, h1, fun h => absurd h hk⟩
  choose w₁ ξ₁ B₁ hw₁ hB₁ h1 using h1
  -- the solutions on the right halves
  have h2 : ∀ j k (z : G j k), ∃ (w : N → ℍ[ℝ]) (ξ B : Fin 4 → (R j).toPiece → ℍ[ℝ]),
      w ∈ gaugeGroup J pairTwist ∧ (IsGaugeEquivalent (R j).toPiece.frame pairTwist z.1.1 B ∧
        (R j).HasRegularLimit (P₂ j) (C₂ j) (-gaugeTransform f w (x k)) ξ B z.1.2) ∧
      (HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1 → k ∈ K ∧ ∃ χ v,
        (R j).IsSymmetry (P₂ j) (C₂ j) χ ∧ (∀ t y, 0 < t → χ ((R j).neck (t, y)) = (θ k * v) y ∨
          χ ((R j).neck (t, y)) = -(θ k * v) y) ∧ θ k * w = 1 * (θ k * v) ∧
        ξ = signedTransform (R j).toPiece.frame χ 0 ∧
        B = signedTransform (R j).toPiece.frame χ 0) := fun j k z => by
    by_cases hz : HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1
    · obtain ⟨hk, w, hw, hwP, ⟨v, hv, hwv⟩, hzw⟩ := hGK j k z.1 z.2 hz
      have hv' := isSignedField_of_mem_gaugeGroup hq hv univ
      obtain ⟨χ, hχ, hχv, hwχ⟩ := exists_isSymmetry (hqR j) (h0 j) (by
        simpa [hx₀] using (hS.isQuietSystem.isCritical k₀).1) hw hwP ((hθ k hk).1.mul hq hv') hwv
      obtain ⟨w', hw', h2, h3⟩ := hχ.exists_hasRegularLimit (hCR j) (hθ k hk).1 hv hχv (one_mem _)
        (β := 0) (by rw [gaugeTransform_one]; exact h0 j)
      rw [show signedTransform (fun i y => -f i y) (θ k) 0 = -x k by
        rw [← (hθ k hk).2, ← signedTransform_neg_frame, neg_zero], gaugeTransform_neg_frame] at h3
      exact ⟨w', _, _, hw', ⟨hzw.trans hwχ, Subsingleton.elim isEmptyElim z.1.2 ▸ h3⟩,
        fun _ => ⟨hk, χ, v, hχ, hχv, h2, rfl, rfl⟩⟩
    · obtain ⟨w, hw, ξ, B, h2⟩ := exists_hasRegularLimit (hqR j) (hCR j) (k := k) (hG' j k _ z.2)
        ((hR j).isRegularInsertion (by ring) (hG' j k _ z.2))
      simp only [gaugeTransform_neg_frame] at h2
      exact ⟨w, ξ, B, hw, h2, fun h => absurd h hz⟩
  choose w₂ ξ₂ B₂ hw₂ hB₂ h2 using h2
  -- pairs which fit together
  choose X₀ φ₀ ψ₀ T₀ hU₀ hX₀ using hne
  choose u₀ v₀ h₀ using fun i j (z : F i k₀) => (hU₀ i j).exists_isMatch (hX₀ i j) (hqL i) (hqR j)
    (hCL i) (hCR j) (hS.isQuietSystem.isCritical k₀).1 (hw₀ i z) (one_mem _) (hB₀ i z).2 (w' := 1)
    (show (R j).HasRegularLimit _ _ _ _ _ _ by
      rw [gaugeTransform_one, hx₀, neg_zero]
      exact h0 j)
  choose u u' huu' using fun i j k (a : F i k) (b : G j k) => (hU₀ i j).exists_isMatch (hX₀ i j)
    (hqL i) (hqR j) (hCL i) (hCR j) (hS.isQuietSystem.isCritical k).1 (hw₁ i k a) (hw₂ j k b)
    (hB₁ i k a).2 (hB₂ j k b).2
  obtain ⟨T₁, h₁⟩ := exists_forall_number_eq_of_isMatch hS ht hL hR hL' hR' hi hF hG hw₁ hw₂ hB₁ hB₂
    huu'
  choose r₁ hr₁ using fun i => (hL i).isCountData.exists_region_subset
  choose r₂ hr₂ using fun j => (hR j).isCountData.exists_region_subset
  choose b₀ hb₀ hb₀' using hG0
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop 4,
    eventually_all.2 fun i => eventually_ge_atTop (4 * r₁ i),
    eventually_all.2 fun j => eventually_ge_atTop (4 * r₂ j)] with T hT hT4 hTL hTR X φ ψ h
  obtain ⟨s, s', d, hs, hs', hd, hD, hn⟩ := h₁ T hT X φ ψ h
  choose σ P C hD hss using hD
  let β (i j) (z : F i k₀) : ℤ := insertionSign (P i j) (C i j)
    (gluedForm (φ i j) (ψ i j) (L i).neckTime (R j).neckTime (σ i j) (T / 4)
      (gaugeTransform (L i).toPiece.frame (u₀ i j z) (ξ₀ i z))
      (gaugeTransform (L i).toPiece.frame (u₀ i j z) (B₀ i z))
      (gaugeTransform (R j).toPiece.frame (v₀ i j z) 0)
      (gaugeTransform (R j).toPiece.frame (v₀ i j z) 0))
    (gluedPoints (φ i j) (ψ i j) (L i).toPiece.frame (R j).toPiece.frame z.1.2 isEmptyElim 0)
    (X i j).isTwist (X i j).isComplexField
  have key : ∀ i j k (hk : k ∈ K) (a : F i k) (b : G j k),
      HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time b.1.1 →
        s i k a * s' j k b = β i j (e i k hk a) := fun i j k hk a b hb => by
    obtain ⟨e1, e2, e3⟩ := h1 i k a hk
    obtain ⟨-, χ', v', hχ', hχv', e4, e5, e6⟩ := h2 j k b hb
    have e7 : a.1.2 = (e i k hk a).1.2 := (heF i k hk a).2
    have e8 : b.1.2 = isEmptyElim := Subsingleton.elim _ _
    have h3 := huu' i j k a b
    rw [e2, e3, e5, e6, e7, e8] at h3
    rw [hss, e2, e3, e5, e6, e7, e8]
    exact (hD i j).insertionSign_eq_of_isMatch (h i j).1 (hL i).isCountData (hR j).isCountData hT4
      (fun n y hy => le_trans (α := ℝ) (hr₁ i n hy) (by linarith [hTL i]))
      (fun n y hy => le_trans (α := ℝ) (hr₂ j n hy) (by linarith [hTR j])) (h₀ i j _) (hχ i k hk)
      hχ' h3 (fun t y ht => hχv i k hk t y (one_pos.trans_le ht))
      (fun t y ht => hχv' t y (one_pos.trans_le ht)) (congrFun e1) (congrFun e4)
      (ne_zero_of_mem_gaugeGroup (hw₀ i _)) fun _ => one_ne_zero
  -- the sums over the solutions with trivial ends
  have hte : ∀ i k (hk : k ∈ K) (a : F i k),
      HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time a.1.1 ↔
        HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time (e i k hk a).1.1 := by
    intro i k hk a
    obtain ⟨r, hr⟩ := hχ1 i k hk
    have hc := (L i).contMDiff_time.continuous
    have h3 (D : Fin 4 → (L i).toPiece → ℍ[ℝ]) (y) (hy : r < (L i).time y) (n) :
        signedTransform (L i).toPiece.frame (χ i k) D n y = D n y := signedTransform_eq_self
      (mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds hy) fun y hy => hr y hy) D n
    rw [← hasTrivialEnds_congr (heF i k hk a).1 hc]
    exact ⟨fun h => h.congr hc fun y hy n => (h3 _ y hy n).symm, fun h => h.congr hc (h3 _)⟩
  let Q (i j) : ℤ :=
    ∑ z : F i k₀ with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1.1, β i j z
  have hQ : ∀ i j k (b : G j k), HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time b.1.1 →
      (∑ z : F i k with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1.1, s i k z) *
        s' j k b = Q i j := fun i j k b hb => by
    have hk := (hGK j k b.1 b.2 hb).1
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (((he i k hk).sum_comp _).trans (Finset.sum_filter _ _).symm)
    rw [key i j k hk a b hb]
    exact if_congr (hte i k hk a) rfl rfl
  let M (j) : ℤ := ∑ k, ((Finset.univ.filter fun z : G j k =>
    HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1).card : ℤ)
  have hM : ∀ i j, ∑ k,
      (∑ z : F i k with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1.1, s i k z) *
        ∑ z : G j k with HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1, s' j k z =
          M j * Q i j := fun i j => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← nsmul_eq_mul]
    exact Finset.sum_eq_card_nsmul fun b hb => hQ i j k b (Finset.mem_filter.1 hb).2
  refine ⟨fun i => ∑ z : F i k₀ with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1.1,
    s i k₀ z, fun j => M j * s' j k₀ ⟨b₀ j, hb₀ j⟩, d, fun j => mul_ne_zero ?_ ?_, hd,
      fun i j n n' h3 h4 h5 => (hn i j n n' h3 h4 h5).trans (congrArg _ ?_)⟩
  · have h3 : (⟨b₀ j, hb₀ j⟩ : G j k₀) ∈ Finset.univ.filter fun z : G j k₀ =>
        HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀' j⟩
    have h4 : 0 < M j := Finset.sum_pos' (fun _ _ => Int.natCast_nonneg _) ⟨k₀, Finset.mem_univ _,
      Int.natCast_pos.2 (Finset.card_pos.2 ⟨_, h3⟩)⟩
    exact h4.ne'
  · rcases hs' j k₀ ⟨b₀ j, hb₀ j⟩ with h | h <;> simp [h]
  · rw [hM, ← hQ i j k₀ ⟨b₀ j, hb₀ j⟩ (hb₀' j)]
    exact mul_left_comm _ _ _

end FurtherProofs.PropertyP.TwistedHalf
