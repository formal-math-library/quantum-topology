/-
The pairing of halves over the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckColumn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PairedHalves
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.NeckSystem

/-!
# Halves over the neck of genus two

On the product of a circle and a surface of genus two there are eight classes of critical points,
one for each choice of three signs.  A half with insertions has a vector with a component for each
of them.  By the index and the charge all components which are not zero have the same level, and
their third signs agree.  So there are at most two of them, which differ by the order of the first
two signs.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.HasSolutionToward.exists_eq_chernSimons_add`
* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_number_eq_sum`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]

/-- **The charge of solutions with a given limit** is the value of the Chern-Simons function, up to
multiples of four. -/
theorem TwistedHalf.HasSolutionToward.exists_eq_chernSimons_add [Nonempty N]
    {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
    {c : N → ℍ[ℝ]} {L : TwistedHalf f.toFun A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {S : SliceTerm f.isFrame pairTwist} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {k : κ} {d : ℝ}
    (h : L.HasSolutionToward S (x k) d) (ht : IsTwist f.toFun pairTwist)
    (hS : S.IsQuietSystem x) : ∃ m : ℤ, d = chernSimons f (x k) + 4 * m := by
  obtain ⟨P, b, B, hP, -, hB, -, hk, hB0, rfl⟩ := h
  have hx := (hS.isCritical k).1
  have hflat : InstantonFloer.Closed.starCurvature f (x k) = 0 := funext fun i => funext fun y => by
    have h1 := (hS.isCritical k).2 i y
    rwa [hS.toFun_eq_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at h1
  exact (L.later b).exists_charge_eq_chernSimons_add ht hB.isConnection hB.integrable hB0 hx hflat
    (hS.exists_hasExpLimit (L.later b).isProductEnd L.toPiece.isTwist ht
      (L.later b).continuous_neckTime hP hB.isConnection hB.integrable (c := 0)
      (fun y _ i => hB.selfDualCurvature_add i y) ((isAsymptotic_later hB.isConnection b).2 hk) 0)

/-- The charge of solutions with a given limit on the other side of the neck. -/
theorem TwistedHalf.HasSolutionToward.exists_eq_neg_chernSimons_add [Nonempty N]
    {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
    {c : N → ℍ[ℝ]} {R : TwistedHalf (fun i y => -f.toFun i y) A c} [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] {S : SliceTerm f.isFrame pairTwist}
    {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -f.toFun i y) univ}
    {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {k : κ} {d : ℝ}
    (h : R.HasSolutionToward (S.reverse hf') (-x k) d) (ht : IsTwist f.toFun pairTwist)
    (hS : S.IsQuietSystem x) : ∃ m : ℤ, d = -chernSimons f (x k) + 4 * m := by
  obtain ⟨o', f', hff'⟩ := exists_orientedFrame hf'
  obtain ⟨e, he, he'⟩ := f'
  obtain rfl : e = _ := hff'
  obtain ⟨m, hm⟩ := TwistedHalf.HasSolutionToward.exists_eq_chernSimons_add (f := ⟨_, he, he'⟩)
    (x := fun s => -x s) h ht.neg (hS.neg SliceTerm.reverse_toFun_neg)
  rw [chernSimons_neg_frame (f := f) (f' := ⟨_, he, he'⟩) rfl] at hm
  exact ⟨m, hm⟩

/-- Signs with the same level are equal up to the order of the first two. -/
private theorem eq_or_eq_swap {s s' : Fin 3 → ℤˣ} {k k' j j' : ℤ} {a : ℝ}
    (hk : Odd k ↔ s 2 = -1) (hk' : Odd k' ↔ s' 2 = -1)
    (h : (Finset.card {i : Fin 2 | s (![1, 0] i) = -1} : ℝ) = a + 4 * k + 8 * j)
    (h' : (Finset.card {i : Fin 2 | s' (![1, 0] i) = -1} : ℝ) = a + 4 * k' + 8 * j') :
    s' = s ∨ s' = ![s 1, s 0, s 2] := by
  have key : ∀ s s' : Fin 3 → ℤˣ, s 2 = s' 2 → Finset.card {i : Fin 2 | s (![1, 0] i) = -1} =
      Finset.card {i : Fin 2 | s' (![1, 0] i) = -1} → s' = s ∨ s' = ![s 1, s 0, s 2] := by
    decide
  have h1 : Finset.card {i : Fin 2 | s (![1, 0] i) = -1} ≤ 2 := Finset.card_le_univ _
  have h2 : Finset.card {i : Fin 2 | s' (![1, 0] i) = -1} ≤ 2 := Finset.card_le_univ _
  have h3 : (Finset.card {i : Fin 2 | s (![1, 0] i) = -1} : ℤ) + 4 * k' + 8 * j' =
      Finset.card {i : Fin 2 | s' (![1, 0] i) = -1} + 4 * k + 8 * j := by
    have h3 : (Finset.card {i : Fin 2 | s (![1, 0] i) = -1} : ℝ) + 4 * k' + 8 * j' =
      Finset.card {i : Fin 2 | s' (![1, 0] i) = -1} + 4 * k + 8 * j := by linarith
    exact_mod_cast h3
  refine key s s' ?_ (by omega)
  have h4 : Odd k ↔ Odd k' := by
    rw [Int.odd_iff, Int.odd_iff]
    omega
  rw [hk, hk'] at h4
  rcases Int.units_eq_one_or (s 2) with h5 | h5 <;>
    rcases Int.units_eq_one_or (s' 2) with h6 | h6 <;> simp_all

variable {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {d d' : Fin 3 → Fin 2 → ℤˣ}
  {up low : ℝ × ℂ → N} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {κ : Fin 2 → ℝ → ℝ → ℝ}
  {hκ : IsLoopProfile κ} (hκ' : IsSmallProfile κ) (hκ0 : ∀ k t r, κ k t r ≤ 0)
  {x : (Fin 3 → ℤˣ) → Fin 3 → N → ℍ[ℝ]} (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
  (h : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g')
include hκ' hκ0 h

/-- The Chern-Simons function and the level of a critical point with given signs. -/
private theorem exists_eq_two_mul (δ : ℝ) (s : Fin 3 → ℤˣ) : ∃ k : ℤ, (Odd k ↔ s 2 = -1) ∧
    chernSimons f (x s) = 2 * k ∧ (hN.term f.isFrame hκ).level hN.isTwist
      (δ • ContinuousLinearMap.id ℝ _) (hx s) = (hN.term f.isFrame hκ).level hN.isTwist
        (δ • ContinuousLinearMap.id ℝ _) (isConnection_zero _) -
          Finset.card {i : Fin 2 | s (![1, 0] i) = -1} := by
  obtain ⟨g, g', hs⟩ := h s
  obtain ⟨k, hk, hk1⟩ := hs.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist
    hN.toIsNeckTwist (hx s)
  rw [IsKleinFour.card_four] at hk
  refine ⟨k, hk1, ?_, hN.level_eq_of_nonpos (hx s) hs (smul_id_mem_symmOps δ) hκ0 hκ'⟩
  push_cast at hk
  linarith

variable [ConnectedSpace N] (hq : (hN.term f.isFrame hκ).IsQuietSystem x) {δ b : ℝ}
  {s s' : Fin 3 → ℤˣ}
include hx hq

/-- Solutions on a half whose index is the same. -/
theorem eq_or_eq_swap_left {L : TwistedHalf f.toFun A c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (hs : L.HasSolutionToward (hN.term f.isFrame hκ) (x s)
      ((b - (hN.term f.isFrame hκ).level hN.isTwist (δ • ContinuousLinearMap.id ℝ _) (hx s)) / 2))
    (hs' : L.HasSolutionToward (hN.term f.isFrame hκ) (x s') ((b - (hN.term f.isFrame hκ).level
      hN.isTwist (δ • ContinuousLinearMap.id ℝ _) (hx s')) / 2)) :
    s' = s ∨ s' = ![s 1, s 0, s 2] := by
  obtain ⟨m, hm⟩ := hs.exists_eq_chernSimons_add hN.isTwist hq
  obtain ⟨m', hm'⟩ := hs'.exists_eq_chernSimons_add hN.isTwist hq
  obtain ⟨k, hk, hk1, hk2⟩ := hN.exists_eq_two_mul (hκ := hκ) hκ' hκ0 hx h δ s
  obtain ⟨k', hk', hk1', hk2'⟩ := hN.exists_eq_two_mul (hκ := hκ) hκ' hκ0 hx h δ s'
  rw [hk1, hk2] at hm
  rw [hk1', hk2'] at hm'
  generalize (hN.term f.isFrame hκ).level hN.isTwist (δ • ContinuousLinearMap.id ℝ _)
    (isConnection_zero _) = a at hm hm'
  exact eq_or_eq_swap (j := m) (j' := m') (a := a - b) hk hk' (by linarith) (by linarith)

/-- Solutions on a half on the other side whose index is the same. -/
theorem eq_or_eq_swap_right {A' : N → Matrix (Fin 4) (Fin 4) ℝ}
    {R : TwistedHalf (fun i y => -f.toFun i y) A' c} [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece]
    {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -f.toFun i y) univ}
    (hs : R.HasSolutionToward ((hN.term f.isFrame hκ).reverse hf') (-x s)
      ((b + (hN.term f.isFrame hκ).level hN.isTwist (δ • ContinuousLinearMap.id ℝ _) (hx s)) / 2))
    (hs' : R.HasSolutionToward ((hN.term f.isFrame hκ).reverse hf') (-x s') ((b +
      (hN.term f.isFrame hκ).level hN.isTwist (δ • ContinuousLinearMap.id ℝ _) (hx s')) / 2)) :
    s' = s ∨ s' = ![s 1, s 0, s 2] := by
  obtain ⟨m, hm⟩ := hs.exists_eq_neg_chernSimons_add hN.isTwist hq
  obtain ⟨m', hm'⟩ := hs'.exists_eq_neg_chernSimons_add hN.isTwist hq
  obtain ⟨k, hk, hk1, hk2⟩ := hN.exists_eq_two_mul (hκ := hκ) hκ' hκ0 hx h δ s
  obtain ⟨k', hk', hk1', hk2'⟩ := hN.exists_eq_two_mul (hκ := hκ) hκ' hκ0 hx h δ s'
  rw [hk1, hk2] at hm
  rw [hk1', hk2'] at hm'
  generalize (hN.term f.isFrame hκ).level hN.isTwist (δ • ContinuousLinearMap.id ℝ _)
    (isConnection_zero _) = a at hm hm'
  exact eq_or_eq_swap (j := -m) (j' := -m') (a := a + b) hk hk' (by push_cast; linarith)
    (by push_cast; linarith)

omit hκ0 hx h hq in
/-- The critical points are not degenerate. -/
theorem hasNoKernel {B : Fin 3 → N → ℍ[ℝ]} (hB : (hN.term f.isFrame hκ).IsCritical B) :
    (hN.term f.isFrame hκ).HasNoKernel hN.isTwist hB.1 := by
  obtain ⟨P, π, hP⟩ := (hN.isHolonomyGradient hκ).exists_gradient_eq
  exact SliceTerm.injective_of_isRegular (P := P) (π := π) hN.isTwist hB.1
    (fun b hb => SliceTerm.gradientDeriv_eq hP hB.1 hb)
    (hN.isRegular (fun _ _ => mul_comm _ _) hκ' hB)

end IsFramedNeck

/-- There are two signs on a connected space. -/
private theorem natCard_signFunctions (M : Type*) [TopologicalSpace M] [MulAction (Fin 2 → ℤˣ) M]
    [ConnectedSpace M] : Nat.card (signFunctions M) = 2 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have h : Function.Bijective fun γ : signFunctions M => γ.1 x :=
    ⟨fun γ γ' h => Subtype.ext <| funext fun y => by
      rw [PreconnectedSpace.constant inferInstance γ.2.1 (y := x),
        PreconnectedSpace.constant inferInstance γ'.2.1 (y := x)]
      exact h, fun a => ⟨⟨fun _ => a, continuous_const, fun _ _ => rfl⟩, rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h), Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- **The pairing of halves over the neck of genus two**: the numbers on the unions along long necks
are products of vectors of integers. -/
theorem IsFramedNeck.exists_forall_number_eq_sum
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {L : ι₁ → TwistedHalf f.toFun A c}
    {R : ι₂ → TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c}
    (hL : ∀ i, PreconnectedSpace (L i).toPiece) (hR : ∀ j, PreconnectedSpace (R j).toPiece)
    {l : ∀ i, List (Place (L i).toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlt : ∀ i, ∀ p ∈ l i, p.zeros ⊆ {x | (L i).neckTime x < 1 / 2}) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (u : ι₁ → (Fin 3 → ℤˣ) → ℤ) (v : ι₂ → (Fin 3 → ℤˣ) → ℤ),
        (∀ i k k', u i k ≠ 0 → u i k' ≠ 0 → k' = k ∨ k' = ![k 1, k 0, k 2]) ∧
        (∀ j k k', v j k ≠ 0 → v j k' ≠ 0 → k' = k ∨ k' = ![k 1, k 0, k 2]) ∧
        ∀ i j n, List.Forall₂ (Place.IsImage (φ i j)) (l i) n → IsSeparated n →
          number (X i j) n = ∑ k, u i k * v j k := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  have ht := hN.isTwist
  let (i : ι₁) : MeasurableSpace (L i).toPiece := borel _
  have (i : ι₁) : BorelSpace (L i).toPiece := ⟨rfl⟩
  let (j : ι₂) : MeasurableSpace (R j).toPiece := borel _
  have (j : ι₂) : BorelSpace (R j).toPiece := ⟨rfl⟩
  have (i : ι₁) : ConnectedSpace (L i).toPiece := { toNonempty := ⟨(L i).neck (1, up 0)⟩ }
  have (j : ι₂) : ConnectedSpace (R j).toPiece := { toNonempty := ⟨(R j).neck (1, up 0)⟩ }
  have hf' := isLocalFrameOn_neg_fun f.isFrame
  obtain ⟨δ, hδ0, hδ⟩ := exists_forall_injective_sliceOperator_add ht f.isFrame
  have hδ := hδ δ ⟨hδ0, le_rfl⟩
  obtain ⟨κ, hκ, hκ', hκ0, x, hx, h, hS⟩ := hN.exists_isNeckSystem one_pos
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  have hS := hS _ (smul_id_mem_symmOps δ) (lowStrip (Fin 2 → ℤˣ) low) ⟨_, hΨ.coord_mem () 0⟩
  have hq := hS.isQuietSystem
  have hneck {Y : Piece (Fin 2 → ℤˣ) pairTwist} [PreconnectedSpace Y] (y z : Y) :
      z ∈ connectedComponent y := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ z
  obtain ⟨T₀, H⟩ := TwistedHalf.exists_forall_number_eq_sum_mul (L := L) (R := R) (ht := ht) hf'
    hδ hS (hN.isLoopSum f.isFrame hκ) (fun s => hN.hasNoKernel hκ' (hq.isCritical s)) (fun s => rfl)
    hΨ (isOpen_lowStrip hN.isSheet_low fun g => (ht.contMDiff_smul g).continuous)
    (fun g y hy => smul_mem_lowStrip g hy) (fun i y => ⟨up 0, hneck y _⟩)
    (fun j y => ⟨up 0, hneck y _⟩) (l := l) (l' := fun j => []) hl (fun j => List.Pairwise.nil)
    (fun i p hp => ⟨fun y hy h => absurd h (not_le.2 (hlt i p hp hy)), (L i).neck (1, up 0),
      fun y _ => hneck _ y⟩) fun j p hp => absurd hp List.not_mem_nil
  refine ⟨T₀, fun T hT X φ ψ hX => ?_⟩
  obtain ⟨u, v, e, hu, hv, he, hn⟩ := H T hT X φ ψ hX
  refine ⟨u, v, fun i k k' hk hk' => hN.eq_or_eq_swap_left hκ' (fun k t r => (hκ0 k t r).2) hx h hq
      (hu i k hk) (hu i k' hk'),
    fun j k k' hk hk' => hN.eq_or_eq_swap_right hκ' (fun k t r => (hκ0 k t r).2) hx h hq
      (hv j k hk) (hv j k' hk'), fun i j n h1 h2 => ?_⟩
  have h3 : e i j = 1 := by
    have h3 := he i j
    simp only [natCard_signFunctions] at h3
    omega
  have h4 := hn i j n [] h1 .nil (by rwa [List.append_nil])
  rwa [List.append_nil, h3, Nat.cast_one, one_mul] at h4

end FurtherProofs.PropertyP
