/-
The number of solutions on unions of halves whose necks start later.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Unions of halves with a later start

Data for the number of solutions on a half are often in general position only if the neck of the
half starts late.  The number of solutions on unions of the halves is computed from such data, too.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isSolutionSystem_later`: representatives of the solutions
  do not depend on the start of the neck.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_number_eq_of_later`: the numbers.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]

omit [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] in
/-- Representatives of the solutions do not depend on the start of the neck. -/
theorem isSolutionSystem_later {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {b : ℝ≥0} {a : ℝ} {ι : Type*} [Fintype ι]
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ}
    {F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece))} :
    (L.later b).IsSolutionSystem hf x m a P C F ↔ L.IsSolutionSystem hf x m a P C F := by
  have h1 : ∀ k d, insertionsToward L.toPiece.isLocalFrameOn P hf A (L.later b).neck C (x k) d =
      insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) d := fun k d =>
    Set.ext fun _ => and_congr_right fun h => and_congr_right fun _ =>
      and_congr_left fun _ => isAsymptotic_later h.isConnection b
  simp only [IsSolutionSystem, h1]

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] in
/-- If the neck meets every component, then so does the late part of the end. -/
theorem exists_one_lt_endTime_later {L : TwistedHalf f A c}
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (b : ℝ≥0) {U : Set L.toPiece}
    (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 1 < (L.later b).endTime y := by
  obtain ⟨y, hy⟩ := hU'
  obtain ⟨z, hz⟩ := hL y
  have h1 : IsPreconnected ((fun t => L.neck (t, z)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ (L.neck.continuousOn.comp (Continuous.prodMk_left z).continuousOn
      fun t ht => L.isProductEnd.mem_source ht)
  have h2 : L.neck (b + 7, z) ∈ connectedComponent (L.neck (1, z)) :=
    h1.subset_connectedComponent ⟨1, mem_Ioi.2 one_pos, rfl⟩
      ⟨b + 7, mem_Ioi.2 (by positivity), rfl⟩
  rw [← connectedComponent_eq hz] at h2
  refine ⟨_, hU.connectedComponent_subset hy h2, ?_⟩
  have h3 : L.neckTime (L.neck (b + 7, z)) = b + 7 := L.isProductEnd.height _ (by positivity)
  show 1 < L.time _ + lateTime (L.neckTime _ - b) + 1
  rw [L.time_eq_of_neckTime _ (by rw [h3]; positivity), h3, lateTime_of_ge (by norm_num)]
  norm_num

open scoped Classical in
/-- **The number of solutions on unions** if the data are in general position on the halves with a
later start of the neck. -/
theorem exists_forall_number_eq_of_later [Fintype κ] {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {L : ι₁ → TwistedHalf f A c} {R : ι₂ → TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    [∀ j, MeasurableSpace (R j).toPiece] [∀ j, BorelSpace (R j).toPiece]
    {l : ∀ i, List (Place (L i).toPiece)} {l' : ∀ j, List (Place (R j).toPiece)}
    {a₁ : ι₁ → ℝ} {a₂ : ι₂ → ℝ}
    {P₁ : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist}
    {P₂ : ∀ j, Perturbation (I := 𝓡 4) (R j).toPiece.frame pairTwist}
    {C₁ : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) ϑ ℂ}
    {C₂ : ∀ j, Insertions (R j).toPiece.frame (Fin 2 → ℤˣ) (Fin (l' j).length) ϑ ℂ}
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist) {b b' : ℝ≥0}
    (hL : ∀ i, ((L i).later b).IsRegularData S V x m (a₁ i) (l i) (P₁ i) (C₁ i))
    (hR : ∀ j, ((R j).later b').IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k)
      (a₂ j) (l' j) (P₂ j) (C₂ j))
    (hL' : ∀ i y, ∃ z, (L i).neck (1, z) ∈ connectedComponent y)
    (hR' : ∀ j y, ∃ z, (R j).neck (1, z) ∈ connectedComponent y)
    (hi : ∀ i j, ((L i).later b).HasUnionIndex ((R j).later b') (a₁ i) (a₂ j))
    {F : ∀ i, κ → Finset ((Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece))}
    {G : ∀ j, κ → Finset ((Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece))}
    (hF : ∀ i, (L i).IsSolutionSystem hf x m (a₁ i) (P₁ i) (C₁ i) (F i))
    (hG : ∀ j, (R j).IsSolutionSystem hf' (fun k => -x k) (fun k => -m k) (a₂ j) (P₂ j) (C₂ j)
      (G j)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (s : ∀ i, κ → (Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece) → ℤ)
        (s' : ∀ j, κ → (Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece) → ℤ)
        (d : ι₁ → ι₂ → ℕ), (∀ i k z, s i k z = 1 ∨ s i k z = -1) ∧
        (∀ j k z, s' j k z = 1 ∨ s' j k z = -1) ∧
        (∀ i j, d i j * Nat.card (signFunctions (L i).toPiece) *
          Nat.card (signFunctions (R j).toPiece) = 2 * Nat.card (signFunctions N)) ∧
        ∀ i j (n n' : List (Place (X i j).toPiece)), List.Forall₂ (Place.IsImage (φ i j)) (l i) n →
          List.Forall₂ (Place.IsImage (ψ i j)) (l' j) n' → IsSeparated (n ++ n') →
          number (X i j) (n ++ n') = d i j * ∑ k,
            (∑ z ∈ F i k with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1,
              s i k z) *
            ∑ z ∈ G j k with HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1,
              s' j k z := by
  obtain ⟨T₀, h⟩ := exists_forall_number_eq (hf := hf) (hf' := hf') hS ht hL hR
    (fun i _ hU => exists_one_lt_endTime_later (hL' i) b hU)
    (fun j _ hU => exists_one_lt_endTime_later (hR' j) b' hU) hi
    (fun i => isSolutionSystem_later.2 (hF i)) fun j => isSolutionSystem_later.2 (hG j)
  refine ⟨max T₀ 1 + 2 + (b + b') / 2, fun T hT X φ ψ hX => ?_⟩
  have hT' : max T₀ 1 ≤ T - 2 - (b + b') / 2 := by linarith
  choose φ' ψ' h1 h2 h3 using fun i j => (hX i j).1.exists_later (b := b) (b' := b')
    ((le_max_right T₀ 1).trans hT') (by ring)
  obtain ⟨s, s', d, hs, hs', hd, h⟩ := h _ ((le_max_left T₀ 1).trans hT') X φ' ψ' fun i j =>
    ⟨h1 i j, (hX i j).2⟩
  refine ⟨s, s', d, hs, hs', hd, fun i j n n' hn hn' => h i j n n' (hn.imp fun p p' hp => ?_)
    (hn'.imp fun p p' hp => ?_)⟩
  · rwa [show (φ' i j : (L i).toPiece → X i j) = φ i j from funext (h2 i j).2]
  · rwa [show (ψ' i j : (R j).toPiece → X i j) = ψ i j from funext (h3 i j).2]

end FurtherProofs.PropertyP.TwistedHalf
