/-
Data for the number of solutions on finitely many halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfPosition
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSystemUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionDegree

/-!
# Regular data on finitely many halves

Let the neck have a system of quiet critical points without kernel, whose levels are those of the
slices.  Then all halves with this neck have data in general position, and the index on the unions
of the halves is given by the charge and the degrees.  So the number of solutions on the unions is
computed from these data.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegularData`: data on finitely many halves.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegularData_neg`: data on the halves on the
  other side of the neck.
* `FurtherProofs.PropertyP.TwistedHalf.hasUnionIndex_later`: the index on the unions.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N] {o o' : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {f' : OrientedFrame o'} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ht : IsTwist f.toFun pairTwist} {δ : ℝ} {κ κ' : Type*} [Finite κ] [Finite κ']
  {S : SliceTerm f.isFrame pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
  {Ψ : κ' → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}

/-- **Data in general position** on finitely many halves, with any large number of paths, and
representatives of the solutions. -/
theorem exists_forall_isRegularData {ι : Type*} [Finite ι] {L : ι → TwistedHalf f.toFun A c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : S.IsNeckSystem V x m) (hSl : S.IsLoopSum ht V)
    (hker : ∀ k, S.HasNoKernel ht (hS.isQuietSystem.isCritical k).1)
    (hm : ∀ k, m k = S.level ht (δ • ContinuousLinearMap.id ℝ _) (hS.isQuietSystem.isCritical k).1)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ i y, ∃ z, (L i).neck (1, z) ∈ connectedComponent y)
    {l : ∀ i, List (Place (L i).toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlV : ∀ i, ∀ p ∈ l i, p.zeros ⊆ (L i).startPart V)
    (hlz : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist)
      (C : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) (Fin n) ℂ)
      (F : ∀ i, κ → Finset ((Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece)))
      (b₀ : ℝ≥0), ∀ i, (∀ b ≥ b₀, ((L i).later b).IsRegularData S V x m (-(L i).degree δ) (l i)
        (P i) (C i)) ∧
        (L i).IsSolutionSystem f.isFrame x m (-(L i).degree δ) (P i) (C i) (F i) := by
  have hi : ∀ i, (L i).HasIndexFormula S x m (-(L i).degree δ) := fun i =>
    funext hm ▸ (L i).hasIndexFormula hδ hS.isQuietSystem hker
  choose P₀ hP₀ using fun i => (L i).exists_isStartTerm hSl
  choose n₀ h using fun i => (hP₀ i).exists_isRegularData hSl hS hΨ hV hVG (hL i) (hi i) (hl i)
    (fun j => hlV i _ ((l i).get_mem j)) fun j => hlz i _ ((l i).get_mem j)
  obtain ⟨n₁, hn₁⟩ := (finite_range n₀).bddAbove
  refine ⟨n₁, fun n hn => ?_⟩
  choose P C b₀ h using fun i => h i n ((hn₁ ⟨i, rfl⟩).trans hn)
  obtain ⟨b₁, hb₁⟩ := (finite_range b₀).bddAbove
  choose F hF using fun i => (h i (b₀ i) le_rfl).exists_finset_insertionsToward hS ht
    fun _ hU => exists_one_lt_endTime_later (hL i) (b₀ i) hU
  exact ⟨P, C, F, b₁, fun i => ⟨fun b hb => h i b ((hb₁ ⟨i, rfl⟩).trans hb),
    isSolutionSystem_later.1 fun k a ha => hF i k a (by rwa [Fintype.card_fin] at ha)⟩⟩

/-- **Data on the other side of the neck**, where the frame of the slices is the opposite one. -/
theorem exists_forall_isRegularData_neg {ι : Type*} [Finite ι]
    {R : ι → TwistedHalf (fun i y => -f.toFun i y) A' c}
    [∀ i, MeasurableSpace (R i).toPiece] [∀ i, BorelSpace (R i).toPiece]
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -f.toFun i y) univ)
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hS : S.IsNeckSystem V x m) (hSl : S.IsLoopSum ht V)
    (hker : ∀ k, S.HasNoKernel ht (hS.isQuietSystem.isCritical k).1)
    (hm : ∀ k, m k = S.level ht (δ • ContinuousLinearMap.id ℝ _) (hS.isQuietSystem.isCritical k).1)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hR : ∀ i y, ∃ z, (R i).neck (1, z) ∈ connectedComponent y)
    {l : ∀ i, List (Place (R i).toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlV : ∀ i, ∀ p ∈ l i, p.zeros ⊆ (R i).startPart V)
    (hlz : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : ∀ i, Perturbation (I := 𝓡 4) (R i).toPiece.frame pairTwist)
      (C : ∀ i, Insertions (R i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) (Fin n) ℂ)
      (F : ∀ i, κ → Finset ((Fin 4 → (R i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (R i).toPiece)))
      (b₀ : ℝ≥0), ∀ i, (∀ b ≥ b₀, ((R i).later b).IsRegularData (S.reverse hf') V (fun k => -x k)
        (fun k => -m k) (-(R i).degree (-δ)) (l i) (P i) (C i)) ∧ (R i).IsSolutionSystem hf'
          (fun k => -x k) (fun k => -m k) (-(R i).degree (-δ)) (P i) (C i) (F i) := by
  obtain ⟨o', f', hff'⟩ := exists_orientedFrame hf'
  obtain ⟨e, he, he'⟩ := f'
  obtain rfl : e = _ := hff'
  have ht' : IsTwist (fun i y => -f.toFun i y) pairTwist := ht.neg
  have h1 : (S.reverse hf').IsNeckSystem V (fun k => -x k) fun k => -m k :=
    hS.neg SliceTerm.reverse_toFun_neg
  exact exists_forall_isRegularData (f := ⟨_, he, he'⟩) (ht := ht') (δ := -δ)
    (injective_sliceOperator_add_neg (f' := ⟨_, he, he'⟩) rfl hδ) h1 (hSl.reverse hf')
    (fun k => (hker k).neg (f' := ⟨_, he, he'⟩) rfl SliceTerm.reverse_deriv_neg) (fun k => by
      rw [hm]
      exact (SliceTerm.level_neg (f' := ⟨_, he, he'⟩) (hker k) rfl
        SliceTerm.reverse_deriv_neg hδ).symm) hΨ hV hVG hR hl hlV hlz

/-- **The index on the unions** of the halves with later starts. -/
theorem hasUnionIndex_later (L : TwistedHalf f.toFun A c)
    (R : TwistedHalf (fun i y => -f.toFun i y) A' c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _))) (b b' : ℝ≥0) :
    (L.later b).HasUnionIndex (R.later b') (-L.degree δ) (-R.degree (-δ)) := by
  obtain ⟨o', f', hff'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
  obtain ⟨e, he, he'⟩ := f'
  obtain rfl : e = _ := hff'
  obtain ⟨T₀, h⟩ := exists_index_union_eq (f' := ⟨_, he, he'⟩) (L.later b) (R.later b') rfl hδ
  refine ⟨T₀, fun X i k T hT hX hX0 P B D hP hB hb hE hB0 hD =>
    (h X i k T hT hX hX0 hP hB hb hE hB0 hD).2.trans ?_⟩
  rw [L.degree_later hδ, degree_later (f := ⟨_, he, he'⟩) (ht := ht.neg) R
    (injective_sliceOperator_add_neg (f' := ⟨_, he, he'⟩) rfl hδ)]
  ring

end FurtherProofs.PropertyP.TwistedHalf
