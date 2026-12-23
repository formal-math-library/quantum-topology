/-
The degree of a tube.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeSystem

/-!
# The degree of a tube

The constant solutions on a tube are regular, so that the index of the equation at them is zero.
This gives the degree of the tube, which is a sum of two numbers that belong to its ends.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.degree_eq`
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.neg_sum_signFlow_sub_degree`: the constant in nets.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {o' : Manifold.Orientation (𝓡 3) N}
  {g : OrientedFrame o'} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {κ : Type*} [Finite κ] {S : SliceTerm f.isFrame pairTwist}
  {S' : SliceTerm g.isFrame pairTwist} {x : κ → Form M} {m : κ → ℝ} {ht : IsTwist f.toFun pairTwist}
  {ht' : IsTwist g.toFun pairTwist} {V : Set M} {δ : ℝ}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [Nonempty N]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] in
/-- The slices at both ends are all slices of the neck. -/
theorem bijective_slices (h : R.IsTube f.toFun A c φ τ j) :
    Bijective fun p : Σ _ : ℤˣ, M => φ p.1 p.2 := by
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨s, y⟩ ⟨s', y'⟩ (hs : φ s y = φ s' y')
    have h1 := (h.neck_eq s 1 y one_pos).symm.trans
      ((congrArg (fun z => R.neck ((1 : ℝ), z)) hs).trans (h.neck_eq s' 1 y' one_pos))
    obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 (j.injOn (h.isProductPart.mem_source (mem_univ _))
      (h.isProductPart.mem_source (mem_univ _)) h1)
    have h3 : ((s : ℤ) : ℝ) = ((s' : ℤ) : ℝ) := by
      have h2 : -((s : ℤ) : ℝ) * (1 + 2) = -((s' : ℤ) : ℝ) * (1 + 2) := h2
      linarith
    obtain rfl : s = s' := Units.ext (by exact_mod_cast h3)
    rfl
  · obtain ⟨s, y, hy⟩ := h.exists_eq z
    exact ⟨⟨s, y⟩, hy⟩

omit [Nonempty N] [Finite κ] in
/-- The degree and the level at a solution with the index zero. -/
private theorem level_add_degree_of_index {X : (ℤˣ → κ) → Fin 3 → N → ℍ[ℝ]}
    {L : TwistedHalf g.toFun B b} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (h0 : ∀ x, L.time x ≤ 0) (hX : S'.IsQuietSystem X) {k : ℤˣ → κ}
    (hk : S'.HasNoKernel ht' (hX.isCritical k).1)
    (hδ' : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      g.isFrame) (sliceOperator ht' g.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {D : Fin 4 → L.toPiece → ℍ[ℝ]}
    {D' : TwistedJets (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume L.toPiece.frame)}
    (hP : P.IsEndTerm S' L.neckTime B L.neck fun _ => 1)
    (hD : IsSolution L.toPiece.isLocalFrameOn P D) (hDb : ∃ C, ∀ i x, ‖D i x‖ ≤ C)
    (hDk : IsAsymptotic pairTwist g.isFrame B L.neck D (X k))
    (hDc : charge L.toPiece.isLocalFrameOn D = 0)
    (hL : IsLinearization L.toPiece.isLocalFrameOn P D D') (hi : D'.toLinearMap.index = 0) :
    S'.level ht' (δ • ContinuousLinearMap.id ℝ _) (hX.isCritical k).1 + L.degree δ = 0 := by
  have h1 : P.HasDomain {x | L.time x ≤ 0} := fun u v huv =>
    congrArg _ (funext fun x => huv (h0 x))
  have h2 : P.support ⊆ {x | L.time x ≤ 0} := fun x _ => h0 x
  have h3 := (L.index_eq_degree_add hδ' hX hP h1 h2 hD hDb hDk hk hL).2
  rw [hi, hDc, Int.cast_zero] at h3
  linarith

section

variable (h : R.IsTube f.toFun A c φ τ j) (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
  (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
  (hS : S.IsFlatSystem x m) (hSl : S.IsLoopSum ht V) (hV : IsOpen V)
  (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
  (hSS' : ∀ X (s : ℤˣ) i y, S'.toFun X i (φ s y) =
    S.toFun (fun i y => -((s : ℤ) : ℝ) • X i (φ s y)) i y)
  (hSd : ∀ X Y (s : ℤˣ) i y, S'.deriv X Y i (φ s y) =
    S.deriv (fun i y => -((s : ℤ) : ℝ) • X i (φ s y))
      (fun i y => -((s : ℤ) : ℝ) • Y i (φ s y)) i y)
include h hB hφ hS hSl hV hVG hSS' hSd

/-- The constant solutions with the index zero. -/
private theorem exists_index_eq_zero {X : (ℤˣ → κ) → Fin 3 → N → ℍ[ℝ]}
    (hXx : ∀ (c : ℤˣ → κ) (s : ℤˣ) i y, X c i (φ s y) = -((s : ℤ) : ℝ) • x (c s) i y) (k : κ) :
    ∃ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) (D : Fin 4 → R.toPiece → ℍ[ℝ])
      (L : TwistedJets (twistForm pairTwist) imaginaryForms R.toPiece.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume R.toPiece.frame)),
      P.IsEndTerm S' (R.later 0).neckTime B (R.later 0).neck (fun _ => 1) ∧
      IsSolution R.toPiece.isLocalFrameOn P D ∧ (∃ C, ∀ i x, ‖D i x‖ ≤ C) ∧
      IsAsymptotic pairTwist g.isFrame B (R.later 0).neck D (X fun _ => k) ∧
      charge R.toPiece.isLocalFrameOn D = 0 ∧ IsLinearization R.toPiece.isLocalFrameOn P D L ∧
        L.toLinearMap.index = 0 := by
  classical
  obtain ⟨P, Z, -, H⟩ := h.exists_forall_isRegularData hB hφ hS hSl hV hVG
    (V' := {z | ∃ s, ∃ y ∈ V, φ s y = z}) (fun s y => ⟨fun ⟨s', y', hy', hyy'⟩ => by
      have h1 := h.bijective_slices.1 (a₁ := ⟨s', y'⟩) (a₂ := ⟨s, y⟩) hyy'
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h1
      exact eq_of_heq h2 ▸ hy', fun hy => ⟨s, y, hy, rfl⟩⟩) hSS' hSd (p := fun c => c) hXx
        (l := fun c => m (c (-1)) - m (c 1)) (fun _ => (add_zero _).symm) (Fin 0)
  have h0 : IsEmpty (Fin ([] : List (Place R.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨h1, h2⟩ := H
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨hD, hDb, hDk, hDc, -⟩ := (h2 (fun _ => k) 0 (by simp)).1 (Z k, Fin.elim0) (by simp)
  have hDk' := (isAsymptotic_later (L := R) hD.isConnection 0).2 hDk
  have h3 := (h1 0).isRegularInsertion (k := fun _ => k) (b := 0) (z := (Z k, Fin.elim0)) (by simp)
    ⟨hD, hDb, hDk', hDc, isEmptyElim, Subsingleton.elim _ _⟩
  obtain ⟨q, hq, -⟩ := id h3
  have ht := R.toPiece.isTwist
  exact ⟨P, Z k, q.1, (h1 0).isCountData.isEndTerm, hD, hDb, hDk', hDc, hq.isLinearization,
    h3.index_eq_zero (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection
      R.isExhaustion) hq.isLinearization⟩

/-- The degree and the level of the constant solutions. -/
private theorem level_add_degree_eq_zero {X : (ℤˣ → κ) → Fin 3 → N → ℍ[ℝ]}
    (hX : S'.IsQuietSystem X)
    (hXx : ∀ (c : ℤˣ → κ) (s : ℤˣ) i y, X c i (φ s y) = -((s : ℤ) : ℝ) • x (c s) i y) (k : κ)
    (hk : S'.HasNoKernel ht' (hX.isCritical fun _ => k).1)
    (hδ' : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      g.isFrame) (sliceOperator ht' g.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    S'.level ht' (δ • ContinuousLinearMap.id ℝ _) (hX.isCritical fun _ => k).1 + R.degree δ =
      0 := by
  obtain ⟨P, D, L, hP, hD, hDb, hDk, hDc, hL, hi⟩ :=
    h.exists_index_eq_zero hB hφ hS hSl hV hVG hSS' hSd hXx k
  rw [← R.degree_later hδ' 0]
  exact level_add_degree_of_index (L := R.later 0) h.time_nonpos hX hk hδ' hP hD hDb hDk hDc hL hi

omit [Nonempty N] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] hB hV hVG hSd in
/-- The critical points on the slices of the neck of a tube. -/
theorem exists_isQuietSystem (hV0 : V.Nonempty) : ∃ X : (ℤˣ → κ) → Fin 3 → N → ℍ[ℝ],
    S'.IsQuietSystem X ∧
      ∀ (c : ℤˣ → κ) (s : ℤˣ) i y, X c i (φ s y) = -((s : ℤ) : ℝ) • x (c s) i y := by
  have hs : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) = -((s : ℤ) : ℝ) := fun s => by push_cast; rfl
  have he : ∀ s : ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) univ := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using f.isFrame
    · simpa using isLocalFrameOn_neg_fun f.isFrame
  have hte : ∀ s : ℤˣ, IsTwist (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) pairTwist := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using ht
    · simpa using ht.neg
  choose P hP hPx hP1 hP2 using fun s : ℤˣ =>
    (hS.isNeckSystem ht hV0).exists_sign hSl (-s) (he (-s)) (hte (-s))
  obtain ⟨X, hX, hXx⟩ := SliceTerm.exists_isQuietSystem_union (S := S')
    (fun s => by simpa only [hs] using hφ s) h.bijective_slices
    (fun s D i y => by rw [hSS', hP1]; simp only [hs]) fun s => (hPx s).isQuietSystem
  exact ⟨X, hX, by simpa only [hs] using hXx⟩

/-- **The degree of a tube** is the sum of the flows which belong to its ends. -/
theorem degree_eq [Nonempty κ] (hV0 : V.Nonempty)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) (ht' : IsTwist g.toFun pairTwist) :
    (R.degree δ : ℝ) = ∑ s, SliceTerm.signFlow ht K₀ δ (-s) := by
  have hs : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) = -((s : ℤ) : ℝ) := fun s => by push_cast; rfl
  have hφ' : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s) := fun s => by
    simpa only [hs] using hφ s
  obtain ⟨P, π, hP⟩ := hS.isHolonomyGradient.exists_gradient_eq
  have hk : ∀ k, S.HasNoKernel ht (hS.isCritical k).1 := fun k =>
    SliceTerm.injective_of_isRegular (P := P) (π := π) ht (hS.isCritical k).1
      (fun b hb => SliceTerm.gradientDeriv_eq hP (hS.isCritical k).1 hb) (hS.isRegular k)
  obtain ⟨X, hX, hXx⟩ := h.exists_isQuietSystem hφ hS hSl hSS' hV0
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨h1, h2⟩ := SliceTerm.sum_level_copies (T := fun _ => S) (ε := fun s => -s) (S₁ := S')
    (ht₁ := ht') hφ' h.bijective_slices (fun D b s i y => by rw [hSd]; simp only [hs])
    (fun s i y => (hXx (fun _ => k) s i y).trans (by rw [hs])) (hX.isCritical _).1
    (hx := fun _ => (hS.isCritical k).1) (fun _ => hk k) hδ hK₀
  have h3 := h.level_add_degree_eq_zero hB hφ hS hSl hV hVG hSS' hSd hX hXx k h1
    (SliceTerm.injective_sliceOperator_copies hφ' h.bijective_slices hδ)
  have h4 : ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * S.level ht K₀ (hS.isCritical k).1 = 0 := by
    rw [UnitsInt.univ, Finset.sum_pair (by decide)]
    simp
  have h5 := h4.symm.trans h2
  linarith

/-- **The constant of a tube** in a net is zero. -/
theorem neg_sum_signFlow_sub_degree [Nonempty κ] (hV0 : V.Nonempty)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) (ht' : IsTwist g.toFun pairTwist) :
    -∑ s, SliceTerm.signFlow ht K₀ δ s - R.degree (-δ) = 0 := by
  have h1 : ∀ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * -δ = ((s : ℤ) : ℝ) * δ := fun s => by
    push_cast
    ring
  have h2 : ∀ s, SliceTerm.signFlow ht K₀ (-δ) (-s) = -SliceTerm.signFlow ht K₀ δ s := fun s => by
    refine (congrArg (fun r : ℝ => (((-s : ℤˣ) : ℤ) : ℝ) * boundedFlow (twistedValue
      (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame) K₀
        (r • ContinuousLinearMap.id ℝ _)) (h1 s)).trans ?_
    rw [Units.val_neg, Int.cast_neg, neg_mul]
    rfl
  rw [h.degree_eq hB hφ hS hSl hV hVG hSS' hSd hV0 (δ := -δ) (fun s => ?_) hK₀ ht']
  · simp only [h2, Finset.sum_neg_distrib, sub_self]
  · have h3 := hδ (-s)
    rwa [Units.val_neg, Int.cast_neg, neg_mul_comm] at h3

end

end FurtherProofs.PropertyP.TwistedHalf.IsTube
