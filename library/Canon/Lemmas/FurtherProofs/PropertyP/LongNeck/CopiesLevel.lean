/-
The levels of connections on copies of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumLevel

/-!
# Levels on copies of a three-manifold

A connection on copies of a three-manifold `N`, each with the frame of `N` or the opposite frame, is
given by connections on `N`.  Its level is the sum of their levels, with signs.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.level_copies`
* `FurtherProofs.PropertyP.SliceTerm.sum_level_copies`: levels for a fixed term at the start of
  the flow.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.SliceTerm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {e : OrientedFrame o'}
  {β : Fin 3 → N → ℍ[ℝ]} {S : SliceTerm f.isFrame q} {S' : SliceTerm e.isFrame q}
  {ht : IsTwist f.toFun q} {ht' : IsTwist e.toFun q} {δ : ℝ} {s : ℤˣ}

/-- The level is determined by the derivative of the term. -/
private theorem level_congr {S₁ : SliceTerm f.isFrame q} (h : ∀ A a, S₁.deriv A a = S.deriv A a)
    {hβ : IsConnection (𝓡 3) q β} (hk : S.HasNoKernel ht hβ) :
    S₁.HasNoKernel ht hβ ∧ S₁.level ht (δ • ContinuousLinearMap.id ℝ _) hβ =
      S.level ht (δ • ContinuousLinearMap.id ℝ _) hβ := by
  have h1 : S₁.operator hβ = S.operator hβ :=
    eq_operator ht hβ fun w => (coeFn_operator ht hβ w.2 (coeFn_smoothForm w)).trans
      (.of_forall fun y => by simp only [formDeriv, h])
  let F (L : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))) : Prop :=
    Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hβ + L)) ∧
    boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
      (δ • ContinuousLinearMap.id ℝ _) (connectionTerm ht f.isFrame hβ + L) -
        2 * InstantonFloer.Closed.chernSimons f β = S.level ht (δ • ContinuousLinearMap.id ℝ _) hβ
  exact (congrArg F h1).mpr ⟨hk, rfl⟩

/-- **Levels for the frame with a sign.** -/
theorem level_sign (h : e.toFun = fun i y => ((s : ℤ) : ℝ) • f.toFun i y)
    (hS : ∀ A a, S'.deriv A a = S.deriv (fun i y => ((s : ℤ) : ℝ) • A i y)
      fun i y => ((s : ℤ) : ℝ) • a i y) {hβ : IsConnection (𝓡 3) q β}
    {β' : Fin 3 → N → ℍ[ℝ]} (hββ' : β' = fun i y => ((s : ℤ) : ℝ) • β i y)
    (hβ' : IsConnection (𝓡 3) q β') (hk : S.HasNoKernel ht hβ)
    (hδ : Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) :
    S'.HasNoKernel ht' hβ' ∧ S'.level ht' (δ • ContinuousLinearMap.id ℝ _) hβ' =
      ((s : ℤ) : ℝ) * S.level ht ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _) hβ := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_smul, one_mul] at h hS hββ' hδ ⊢
    subst hββ'
    obtain ⟨e, he, he'⟩ := e
    obtain rfl : e = f.toFun := h
    exact level_congr (ht := ht) (f := f) (S₁ := S') hS hk
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      at h hS hββ'
    subst hββ'
    have h1 : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a := fun A a => by
      rw [hS]
      simp only [Pi.neg_apply, neg_neg]
    have h2 : ∀ r r' : ℝ, r = -r' → Injective (perturbed (twistedValue (twistForm q)
        imaginaryForms f.isFrame) (sliceOperator ht f.isFrame) (r' • ContinuousLinearMap.id ℝ _)) →
        S'.level ht' (r • ContinuousLinearMap.id ℝ _) hβ.neg =
          -S.level ht (r' • ContinuousLinearMap.id ℝ _) hβ := by
      rintro _ r' rfl h2
      exact level_neg hk h h1 h2
    refine ⟨hk.neg h h1, (h2 δ _ ?_ hδ).trans ?_⟩ <;> simp

omit [CompactSpace N] [T2Space N] [Fintype G] in
/-- A term for the frame with a sign. -/
private theorem exists_sign_term (S : SliceTerm f.isFrame q) (ht : IsTwist f.toFun q) (s : ℤˣ) :
    ∃ (o' : Manifold.Orientation (𝓡 3) N) (e : OrientedFrame o') (S' : SliceTerm e.isFrame q),
      e.toFun = (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) ∧ IsTwist e.toFun q ∧
        ∀ A a, S'.deriv A a = S.deriv (fun i y => ((s : ℤ) : ℝ) • A i y)
          fun i y => ((s : ℤ) : ℝ) • a i y := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨o, f, S, by simp, ht, by simp⟩
  · obtain ⟨o', f', hff'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
    obtain ⟨e, he, he'⟩ := f'
    obtain rfl : e = _ := hff'
    exact ⟨o', ⟨_, he, he'⟩, S.reverse he, by simp, ht.neg, fun A a => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      rfl⟩

/-- The level for another term at the start of the flow. -/
theorem level_eq_add {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _) (hβ : IsConnection (𝓡 3) q β) :
    S.level ht K hβ = boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K K' + S.level ht K' hβ := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 : connectionTerm ht f.isFrame hβ + S.operator hβ ∈ symmOps _ :=
    add_mem_symmOps (connectionTerm_mem_symmOps ht f.isFrame hβ) (operator_mem_symmOps ht hβ)
  have h2 := boundedFlow_add (compactResolvent_sliceOperator ht f.isFrame) hK hK' h1
  rw [level, level, ← h2]
  push_cast
  ring

variable (ht) in
/-- The flow on the slices from the operator with the term `K₀` to the operator with the number `δ`
or `-δ`, with the sign `s`. -/
def signFlow (K₀ : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))) (δ : ℝ) (s : ℤˣ) : ℝ :=
  ((s : ℤ) : ℝ) * boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
    (sliceOperator ht f.isFrame) K₀ ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  [IsManifold (𝓡 3) ∞ K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [T2Space K]
  [MulAction G K] {o₁ : Manifold.Orientation (𝓡 3) K} {g : OrientedFrame o₁} {α : Type*} [Fintype α]
  {ε : α → ℤˣ} {φ : α → N → K} {T : α → SliceTerm f.isFrame q} {S₁ : SliceTerm g.isFrame q}
  {ht₁ : IsTwist g.toFun q} {X : Fin 3 → K → ℍ[ℝ]} {x : α → Fin 3 → N → ℍ[ℝ]}

/-- A number is no eigenvalue on copies of `N`, if it is none on `N` and its opposite is none. -/
theorem injective_sliceOperator_copies (hφ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) G
      (fun i y => ((ε a : ℤ) : ℝ) • f.toFun i y) g.toFun (φ a))
    (hb : Bijective fun p : Σ _ : α, N => φ p.1 p.2)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) :
    Injective (perturbed (twistedValue (twistForm q) imaginaryForms g.isFrame)
      (sliceOperator ht₁ g.isFrame) (δ • ContinuousLinearMap.id ℝ _)) := by
  have h1 : ∀ s : ℤˣ, ∃ (o' : Manifold.Orientation (𝓡 3) N) (e : OrientedFrame o')
      (ht' : IsTwist e.toFun q), e.toFun = (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) ∧
        Injective (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht' e.isFrame) (δ • ContinuousLinearMap.id ℝ _)) := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨o, f, ht, by simp, by simpa using hδ 1⟩
    · obtain ⟨o', f', hff'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
      exact ⟨o', f', hff' ▸ ht.neg, by simpa using hff',
        by simpa using injective_sliceOperator_add_neg hff' (hδ (-1))⟩
  choose o' e ht' he hi using fun a => h1 (ε a)
  obtain ⟨U, V, hU, -⟩ := exists_isOperatorSum (fun a => (he a).symm ▸ hφ a) hb g.isFrame
    (fun a => (e a).isFrame) ht₁ ht'
  refine hU.injective_perturbed ?_ hi
  exact fun v a => congrFun (map_smul V δ v) a

/-- **Levels on copies of a three-manifold**, with signs and a term for each copy. -/
theorem level_copies (hφ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) G
      (fun i y => ((ε a : ℤ) : ℝ) • f.toFun i y) g.toFun (φ a))
    (hb : Bijective fun p : Σ _ : α, N => φ p.1 p.2)
    (hS₁ : ∀ A b a i y, S₁.deriv A b i (φ a y) =
      (T a).deriv (fun i y => ((ε a : ℤ) : ℝ) • A i (φ a y))
        (fun i y => ((ε a : ℤ) : ℝ) • b i (φ a y)) i y)
    (hX : ∀ a i y, X i (φ a y) = ((ε a : ℤ) : ℝ) • x a i y) (hXc : IsConnection (𝓡 3) q X)
    {hx : ∀ a, IsConnection (𝓡 3) q (x a)} (hk : ∀ a, (T a).HasNoKernel ht (hx a))
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) :
    S₁.HasNoKernel ht₁ hXc ∧ S₁.level ht₁ (δ • ContinuousLinearMap.id ℝ _) hXc =
      ∑ a, ((ε a : ℤ) : ℝ) *
        (T a).level ht ((((ε a : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _) (hx a) := by
  choose o' e P he ht' hP using fun a => exists_sign_term (T a) ht (ε a)
  have h1 : ∀ a, (fun i y => X i (φ a y)) = fun i y => ((ε a : ℤ) : ℝ) • x a i y := fun a =>
    funext₂ fun i y => hX a i y
  have h2 : ∀ a, IsConnection (𝓡 3) q fun i y => X i (φ a y) := fun a i =>
    ⟨(hXc i).1.comp (hφ a).isLocalDiffeomorph.contMDiff, fun y => (hXc i).2.1 _, fun k y =>
      (congrArg (X i) ((hφ a).map_smul k y)).trans ((hXc i).2.2 k _)⟩
  have h3 := fun a => level_sign (ht' := ht' a) (he a) (hP a) (h1 a) (h2 a) (hk a) (hδ (ε a))
  have h4 : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) G (e a).toFun g.toFun (φ a) := fun a => by
    rw [he]
    exact hφ a
  have h5 : ∀ a A b i y, S₁.deriv A b i (φ a y) =
      (P a).deriv (fun i y => A i (φ a y)) (fun i y => b i (φ a y)) i y := fun a A b i y => by
    rw [hS₁, hP]
  exact ⟨hasNoKernel_union h4 hb h5 hXc h2 fun a => (h3 a).1,
    (level_union h4 hb h5 hXc h2).trans (Finset.sum_congr rfl fun a _ => (h3 a).2)⟩

/-- **The levels on copies of a three-manifold** are, up to a constant, the sums of the levels on
the copies, with signs. -/
theorem sum_level_copies (hφ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) G
      (fun i y => ((ε a : ℤ) : ℝ) • f.toFun i y) g.toFun (φ a))
    (hb : Bijective fun p : Σ _ : α, N => φ p.1 p.2)
    (hS₁ : ∀ A b a i y, S₁.deriv A b i (φ a y) =
      (T a).deriv (fun i y => ((ε a : ℤ) : ℝ) • A i (φ a y))
        (fun i y => ((ε a : ℤ) : ℝ) • b i (φ a y)) i y)
    (hX : ∀ a i y, X i (φ a y) = ((ε a : ℤ) : ℝ) • x a i y) (hXc : IsConnection (𝓡 3) q X)
    {hx : ∀ a, IsConnection (𝓡 3) q (x a)} (hk : ∀ a, (T a).HasNoKernel ht (hx a))
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {K₀ : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK₀ : K₀ ∈ symmOps _) :
    S₁.HasNoKernel ht₁ hXc ∧ ∑ a, ((ε a : ℤ) : ℝ) * (T a).level ht K₀ (hx a) =
      S₁.level ht₁ (δ • ContinuousLinearMap.id ℝ _) hXc + ∑ a, signFlow ht K₀ δ (ε a) := by
  obtain ⟨h1, h2⟩ := level_copies (ht₁ := ht₁) hφ hb hS₁ hX hXc hk hδ
  have h3 : ∀ a, ((ε a : ℤ) : ℝ) * (T a).level ht K₀ (hx a) = signFlow ht K₀ δ (ε a) +
      ((ε a : ℤ) : ℝ) * (T a).level ht ((((ε a : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)
        (hx a) := fun a => (congrArg (((ε a : ℤ) : ℝ) * ·)
      (level_eq_add hK₀ (smul_id_mem_symmOps (((ε a : ℤ) : ℝ) * δ)) (hx a))).trans (mul_add _ _ _)
  exact ⟨h1, (Finset.sum_congr rfl fun a _ => h3 a).trans (Finset.sum_add_distrib.trans
    ((add_comm _ _).trans (congrArg (· + _) h2.symm)))⟩

end FurtherProofs.PropertyP.SliceTerm
