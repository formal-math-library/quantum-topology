/-
The number of solutions on unions of halves as a pairing of the halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily

/-!
# The pairing of the halves

Let a neck have a system of finitely many quiet critical points.  The halves on both sides of the
neck, with insertions, have integers for every critical point, and the number of solutions on the
union of two halves along a long neck is the sum of their products, up to a factor which is given by
the components.  An integer is zero unless there is a solution of the right charge which tends to
the critical point.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasSolutionToward`: solutions on a half with a given limit.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_number_eq_sum_mul`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N]

/-- On the half `L` there is a solution with the charge `d` and trivial torus ends which tends to
the connection `β` on the neck.  The perturbation is the term `S` on late slices of the neck. -/
def HasSolutionToward {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} (L : TwistedHalf f A c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} (S : SliceTerm hf pairTwist)
    (β : Fin 3 → N → ℍ[ℝ]) (d : ℝ) : Prop :=
  ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) (b : ℝ≥0)
    (B : Fin 4 → L.toPiece → ℍ[ℝ]),
    P.IsEndTerm S (L.later b).neckTime A (L.later b).neck (fun _ => 1) ∧
    (∃ r, P.support ⊆ {y | L.time y ≤ r}) ∧ IsSolution L.toPiece.isLocalFrameOn P B ∧
    (∃ K, ∀ i y, ‖B i y‖ ≤ K) ∧ IsAsymptotic pairTwist hf A L.neck B β ∧
    HasTrivialEnds L.toPiece.frame pairTwist L.time B ∧ charge L.toPiece.isLocalFrameOn B = d

variable {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
  {κ κ' : Type*} [Fintype κ] [Finite κ'] {S : SliceTerm f.isFrame pairTwist} {V : Set N}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {Ψ : κ' → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}

/-- **The pairing of the halves**: for finitely many halves with insertions on both sides of a neck
the number of solutions on the unions along long necks is given by integers for the critical points
of the neck. -/
theorem exists_forall_number_eq_sum_mul {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {L : ι₁ → TwistedHalf f.toFun A c}
    {R : ι₂ → TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    [∀ j, MeasurableSpace (R j).toPiece] [∀ j, BorelSpace (R j).toPiece]
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -f.toFun i y) univ)
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : S.IsNeckSystem V x m) (hSl : S.IsLoopSum ht V)
    (hker : ∀ k, S.HasNoKernel ht (hS.isQuietSystem.isCritical k).1)
    (hm : ∀ k, m k = S.level ht (δ • ContinuousLinearMap.id ℝ _) (hS.isQuietSystem.isCritical k).1)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ i y, ∃ z, (L i).neck (1, z) ∈ connectedComponent y)
    (hR : ∀ j y, ∃ z, (R j).neck (1, z) ∈ connectedComponent y)
    {l : ∀ i, List (Place (L i).toPiece)} {l' : ∀ j, List (Place (R j).toPiece)}
    (hl : ∀ i, IsSeparated (l i)) (hl' : ∀ j, IsSeparated (l' j))
    (hlV : ∀ i, ∀ p ∈ l i, p.zeros ⊆ (L i).startPart V ∧ ∃ z, p.zeros ⊆ connectedComponent z)
    (hlV' : ∀ j, ∀ p ∈ l' j, p.zeros ⊆ (R j).startPart V ∧ ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (u : ι₁ → κ → ℤ) (v : ι₂ → κ → ℤ) (d : ι₁ → ι₂ → ℕ),
        (∀ i k, u i k ≠ 0 → (L i).HasSolutionToward S (x k)
          ((2 * (l i).length - (L i).degree δ - m k) / 2)) ∧
        (∀ j k, v j k ≠ 0 → (R j).HasSolutionToward (S.reverse hf') (-x k)
          ((2 * (l' j).length - (R j).degree (-δ) + m k) / 2)) ∧
        (∀ i j, d i j * Nat.card (signFunctions (L i).toPiece) *
          Nat.card (signFunctions (R j).toPiece) = 2 * Nat.card (signFunctions N)) ∧
        ∀ i j (n n' : List (Place (X i j).toPiece)),
          List.Forall₂ (Place.IsImage (φ i j)) (l i) n →
          List.Forall₂ (Place.IsImage (ψ i j)) (l' j) n' → IsSeparated (n ++ n') →
          number (X i j) (n ++ n') = d i j * ∑ k, u i k * v j k := by
  classical
  obtain ⟨n₁, h1⟩ := exists_forall_isRegularData hδ hS hSl hker hm hΨ hV hVG hL hl
    (fun i p hp => (hlV i p hp).1) fun i p hp => (hlV i p hp).2
  obtain ⟨n₂, h2⟩ := exists_forall_isRegularData_neg hf' hδ hS hSl hker hm hΨ hV hVG hR hl'
    (fun i p hp => (hlV' i p hp).1) fun i p hp => (hlV' i p hp).2
  obtain ⟨P, C, F, b, h1⟩ := h1 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨P', C', F', b', h2⟩ := h2 (max n₁ n₂) (le_max_right _ _)
  obtain ⟨T₀, h⟩ := exists_forall_number_eq_of_later hS ht (fun i => (h1 i).1 b le_rfl)
    (fun j => (h2 j).1 b' le_rfl) hL hR (fun i j => hasUnionIndex_later (L i) (R j) hδ b b')
    (fun i => (h1 i).2) fun j => (h2 j).2
  refine ⟨T₀, fun T hT X φ ψ hX => ?_⟩
  obtain ⟨e, e', d, -, -, hd, h⟩ := h T hT X φ ψ hX
  refine ⟨_, _, d, fun i k hu => ?_, fun j k hv => ?_, hd, h⟩
  · obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨hz, hzt⟩ := Finset.mem_filter.1 hz
    obtain ⟨hB, hK, hk, hd, -⟩ := ((h1 i).2 k ((2 * (l i).length - (L i).degree δ - m k) / 2)
      (by rw [Fintype.card_fin]; ring)).1 z hz
    have h3 := ((h1 i).1 b le_rfl).isCountData
    obtain ⟨r, S', n, -, h4⟩ := h3.exists_isSlicedBy
    exact ⟨P i, b, z.1, h3.isEndTerm, ⟨r, fun y hy => h4.le_of_mem y hy⟩, hB, hK, hk, hzt, hd⟩
  · obtain ⟨z, hz, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨hz, hzt⟩ := Finset.mem_filter.1 hz
    obtain ⟨hB, hK, hk, hd, -⟩ := ((h2 j).2 k ((2 * (l' j).length - (R j).degree (-δ) + m k) / 2)
      (by rw [Fintype.card_fin]; ring)).1 z hz
    have h3 := ((h2 j).1 b' le_rfl).isCountData
    obtain ⟨r, S', n, -, h4⟩ := h3.exists_isSlicedBy
    exact ⟨P' j, b', z.1, h3.isEndTerm, ⟨r, fun y hy => h4.le_of_mem y hy⟩, hB, hK, hk, hzt, hd⟩

end FurtherProofs.PropertyP.TwistedHalf
