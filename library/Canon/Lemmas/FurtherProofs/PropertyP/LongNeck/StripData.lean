/-
Data on a half whose terms and insertions lie in a given open set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedSolution

/-!
# Data in a given open set

Let the slices of the neck of a half have a system of quiet critical points without perturbation.
Then data in general position can be chosen so that the perturbation and the insertions lie in a
given open set, if this contains strips of tori on the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.liesIn`: terms in strips.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegularData_liesIn`: the data.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

/-- **Terms in the strips** over columns lie in every set which contains these. -/
theorem IsLateChange.liesIn {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {κ : Type*} {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} {T : ℝ}
    {P Q : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {W : Set L.toPiece}
    (h : L.IsLateChange hf Ψ T P Q) (hW : ∀ k t x, 0 < t → L.neck (t, (Ψ k).coord x) ∈ W)
    (hP : P.LiesIn W) : Q.LiesIn W := by
  induction h with
  | refl => exact hP
  | @add r a b k Q R hR _ _ hQ =>
    have h1 : ((Ψ k).strip hf L.isProductEnd).column (Icc a b) ⊆ W := fun x hx => by
      obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
      exact hW k _ _ hp
    refine .add (.smul r ⟨fun u v huv => funext fun x => ?_, hR.support_subset.trans h1⟩) hQ
    by_cases hx : x ∈ ((Ψ k).strip hf L.isProductEnd).column (Icc a b)
    · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
      exact hR.majorant_eq u v p hp fun y z => huv (hW k _ _ hp)
    · rw [hR.majorant_eq_zero u x hx, hR.majorant_eq_zero v x hx]

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
  {κ κ' : Type*} [Finite κ] [Finite κ'] {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
  {Ψ : κ' → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}

/-- **Data in general position in a given open set**, for finitely many lists of places. -/
theorem exists_forall_isRegularData_liesIn {ι : Type*} [Finite ι] {L : TwistedHalf f.toFun A c}
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : (0 : SliceTerm f.isFrame pairTwist).IsNeckSystem univ x m)
    (hker : ∀ k, (0 : SliceTerm f.isFrame pairTwist).HasNoKernel ht
      (hS.isQuietSystem.isCritical k).1)
    (hm : ∀ k, m k = (0 : SliceTerm f.isFrame pairTwist).level ht
      (δ • ContinuousLinearMap.id ℝ _) (hS.isQuietSystem.isCritical k).1)
    (hΨ : IsColumnSystem univ Ψ) (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y)
    {W : Set L.toPiece} (hW : IsOpen W) (hWG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W)
    (hWΨ : ∀ k t x, 0 < t → L.neck (t, (Ψ k).coord x) ∈ W)
    {l : ι → List (Place L.toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlW : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponentIn W z ∧
      L.HasStrip (connectedComponentIn W z)) :
    ∃ (n : ℕ) (P : ι → Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : ∀ i, Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) (Fin n) ℂ)
      (F : ∀ i, κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin (l i).length → L.toPiece)))
      (b : ℝ≥0), ∀ i, ((P i).LiesIn W ∧ ∀ j, (C i).region j ⊆ W) ∧
        (L.later b).IsRegularData (0 : SliceTerm f.isFrame pairTwist) univ x m (-L.degree δ) (l i)
          (P i) (C i) ∧
        (L.later b).IsSolutionSystem f.isFrame x m (-L.degree δ) (P i) (C i) (F i) := by
  have hi : L.HasIndexFormula (0 : SliceTerm f.isFrame pairTwist) x m (-L.degree δ) :=
    funext hm ▸ L.hasIndexFormula hδ hS.isQuietSystem hker
  have hP₀ : L.IsStartTerm (0 : SliceTerm f.isFrame pairTwist) univ 0 :=
    { isEndTerm :=
        { isLocalOver := Perturbation.isLocalOver_zero
          toFun_eq := fun i y _ _ => by
            have h1 : ∀ B, (0 : SliceTerm f.isFrame pairTwist).toFun B = 0 := fun _ => rfl
            simp [h1]
          deriv_eq := fun i y _ _ _ => by
            have h1 : ∀ B b, (0 : SliceTerm f.isFrame pairTwist).deriv B b = 0 := fun _ _ => rfl
            simp [h1] }
      support_eq := (compl_empty_iff.2 (eq_univ_of_forall fun _ _ => trivial)).symm
      majorant_eq_zero := fun _ _ _ => rfl }
  choose n₀ h using fun i => hP₀.exists_isRegularData_of_hasStrip (.zero (ht := ht)) hS hΨ
    isOpen_univ (fun _ _ _ => trivial) hL hi hW hWG (fun _ _ _ => trivial) (hl i)
      fun j => hlW i _ ((l i).get_mem j)
  obtain ⟨n₁, hn₁⟩ := (finite_range n₀).bddAbove
  choose P C b₀ hP hC h using fun i => h i n₁ (hn₁ ⟨i, rfl⟩)
  obtain ⟨b₁, hb₁⟩ := (finite_range b₀).bddAbove
  choose F hF using fun i => (h i b₁ (hb₁ ⟨i, rfl⟩)).exists_finset_insertionsToward hS ht
    fun _ hU => exists_one_lt_endTime_later hL b₁ hU
  exact ⟨n₁, P, C, F, b₁, fun i =>
    ⟨⟨(hP i).choose_spec.2.liesIn hWΨ Perturbation.liesIn_zero, hC i⟩, h i b₁ (hb₁ ⟨i, rfl⟩),
      fun k a ha => hF i k a (by rwa [Fintype.card_fin] at ha)⟩⟩

end FurtherProofs.PropertyP.TwistedHalf
