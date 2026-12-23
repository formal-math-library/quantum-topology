/-
Data for the number of solutions on halves whose slices are copies of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesLevel

/-!
# Regular data on halves over copies of a three-manifold

Let the slices of a neck be copies of a three-manifold `N`, each with the frame of `N` or the
opposite frame.  The levels of the critical points on the copies are the sums of those on `N`, with
signs, and the halves with this neck have data in general position for these levels.

## Main results

* `FurtherProofs.PropertyP.exists_forall_injective_sign`: small numbers are no eigenvalues.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegularData_copies`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}

/-- Small numbers of both signs are no eigenvalues of the operator on the slices. -/
theorem exists_forall_injective_sign (ht : IsTwist f.toFun pairTwist) :
    ∃ μ > 0, ∀ δ ∈ Ioc (0 : ℝ) μ, ∀ s : ℤˣ, Injective (perturbed (twistedValue
      (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
        ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)) := by
  obtain ⟨o', f', hff'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
  have ht' : IsTwist f'.toFun pairTwist := hff' ▸ ht.neg
  obtain ⟨μ, hμ, h⟩ := exists_forall_injective_sliceOperator_add ht f.isFrame
  obtain ⟨μ', hμ', h'⟩ := exists_forall_injective_sliceOperator_add ht' f'.isFrame
  refine ⟨min μ μ', lt_min hμ hμ', fun δ hδ s => ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h1 := h δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
    simpa using h1
  · have h1 := injective_sliceOperator_add_neg (f' := f) (ht' := ht)
      (by rw [hff']; simp only [neg_neg]) (h' δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩)
    simpa using h1

variable {κ : Type*} {S : SliceTerm f.isFrame pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]}
  {m : κ → ℝ}

omit [CompactSpace N] [T2Space N] in
/-- The levels of a system of critical points may be shifted. -/
theorem SliceTerm.IsNeckSystem.add_const (h : S.IsNeckSystem V x m) (t : ℝ) :
    S.IsNeckSystem V x fun k => m k + t where
  isQuietSystem := h.isQuietSystem
  eq_of_isGaugeEquivalent := h.eq_of_isGaugeEquivalent
  isSteep := by
    simpa only [SliceTerm.IsSteep, add_sub_add_right_eq_sub, ← add_assoc] using h.isSteep
  exists_abs_function_le := h.exists_abs_function_le
  inter_connectedComponent_nonempty := h.inter_connectedComponent_nonempty

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [MulAction (Fin 2 → ℤˣ) K] [IsManifold (𝓡 3) ∞ K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [T2Space K] [Nonempty K] {o₁ : Manifold.Orientation (𝓡 3) K}
  {g : OrientedFrame o₁} {A : K → Matrix (Fin 4) (Fin 4) ℝ} {c : K → ℍ[ℝ]} {α : Type*} [Fintype α]
  {ε : α → ℤˣ} {φ : α → N → K} {T : α → SliceTerm f.isFrame pairTwist}
  {S₁ : SliceTerm g.isFrame pairTwist} {ht : IsTwist f.toFun pairTwist}
  {ht₁ : IsTwist g.toFun pairTwist} {δ : ℝ} {V₁ : Set K} {x : α → κ → Fin 3 → N → ℍ[ℝ]}
  {m : α → κ → ℝ} {X : (α → κ) → Fin 3 → K → ℍ[ℝ]} [Finite κ] {κ' : Type*} [Finite κ']
  {Ψ : κ' → TorusColumn (𝓡 3) K (Fin 2 → ℤˣ)}

/-- **Data in general position** on finitely many halves whose slices are copies of `N`, with a term
`T a` for each copy.  The level of a family `X k` of critical points is the sum of those on the
copies. -/
theorem TwistedHalf.exists_forall_isRegularData_copies {ι : Type*} [Finite ι]
    {L : ι → TwistedHalf g.toFun A c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    (hφ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => ((ε a : ℤ) : ℝ) • f.toFun i y) g.toFun (φ a))
    (hb : Bijective fun p : Σ _ : α, N => φ p.1 p.2)
    (hS₁ : ∀ A b a i y, S₁.deriv A b i (φ a y) =
      (T a).deriv (fun i y => ((ε a : ℤ) : ℝ) • A i (φ a y))
        (fun i y => ((ε a : ℤ) : ℝ) • b i (φ a y)) i y)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hδ₁ : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      g.isFrame) (sliceOperator ht₁ g.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) {hx : ∀ a k, IsConnection (𝓡 3) pairTwist (x a k)}
    (hk : ∀ a k, (T a).HasNoKernel ht (hx a k)) (hm : ∀ a k, m a k = (T a).level ht K₀ (hx a k))
    (hX : ∀ k a i y, X k i (φ a y) = ((ε a : ℤ) : ℝ) • x a (k a) i y)
    (hS : S₁.IsNeckSystem V₁ X fun k => ∑ a, ((ε a : ℤ) : ℝ) * m a (k a))
    (hSl : S₁.IsLoopSum ht₁ V₁) (hΨ : IsColumnSystem V₁ Ψ) (hV : IsOpen V₁)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V₁, g • y ∈ V₁)
    (hL : ∀ i y, ∃ z, (L i).neck (1, z) ∈ connectedComponent y)
    {l : ∀ i, List (Place (L i).toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlV : ∀ i, ∀ p ∈ l i, p.zeros ⊆ (L i).startPart V₁)
    (hlz : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist)
      (C : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) (Fin n) ℂ)
      (b₀ : ℝ≥0), ∀ i, ∀ b ≥ b₀, ((L i).later b).IsRegularData S₁ V₁ X
        (fun k => ∑ a, ((ε a : ℤ) : ℝ) * m a (k a))
        (∑ a, SliceTerm.signFlow ht K₀ δ (ε a) - (L i).degree δ) (l i) (P i) (C i) := by
  have h1 : ∀ k, S₁.HasNoKernel ht₁ (hS.isQuietSystem.isCritical k).1 ∧
      ∑ a, ((ε a : ℤ) : ℝ) * m a (k a) = S₁.level ht₁ (δ • ContinuousLinearMap.id ℝ _)
        (hS.isQuietSystem.isCritical k).1 + ∑ a, SliceTerm.signFlow ht K₀ δ (ε a) := fun k => by
    simp only [hm]
    exact SliceTerm.sum_level_copies hφ hb hS₁ (hX k) _ (fun a => hk a (k a)) hδ hK₀
  obtain ⟨n₀, h2⟩ := TwistedHalf.exists_forall_isRegularData hδ₁
    (hS.add_const (-∑ a, SliceTerm.signFlow ht K₀ δ (ε a))) hSl (fun k => (h1 k).1)
    (fun k => by rw [(h1 k).2]; ring) hΨ hV hVG hL hl hlV hlz
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P, C, F, b₀, h3⟩ := h2 n hn
  refine ⟨P, C, b₀, fun i b hb => ?_⟩
  obtain ⟨h4, h5, h6⟩ := (h3 i).1 b hb
  exact ⟨h4, ⟨h5.isAdmissible, h5.isCompact, h5.ncard_lt, fun {k B K y} hB hB' hB'' hy =>
    (h5.two_mul_card_le hB hB' hB'' hy).trans (by linarith)⟩, fun {k r z} hr hz =>
      h6 (by linarith) hz⟩

end FurtherProofs.PropertyP
