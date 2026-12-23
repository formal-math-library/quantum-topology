/-
Halves with late terms have quiet ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CountHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateDetection

/-!
# The late part of the end of a half

To a perturbation on the end of a half one adds terms in strips of tori.  After a late time the sum
is the term of the slices again.  So the half with a later start of the end is quiet.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsLateEndTerm`: perturbations which are the term of the
  slices after a late time.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isAsymptotic_later`: the limits on the end.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.exists_forall_isLateEndTerm`: a common time
  for all multiples of finitely many terms.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateEndTerm.isQuietHalf`: quiet ends.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c}

section Asymptotic

variable [Nonempty N] {B : Fin 4 → L.toPiece → ℍ[ℝ]} {X : Fin 3 → N → ℍ[ℝ]}

/-- Slices of the end with a later start are slices of the end. -/
theorem isNearSlice_later (hB : IsConnection (𝓡 4) pairTwist B) (b : ℝ≥0) {t : ℝ} (ht : 0 < t)
    {ε : ℝ} : IsNearSlice pairTwist hf (productForm A (L.later b).neck B) X t ε ↔
      IsNearSlice pairTwist hf (productForm A L.neck B) X (t + 2 + b) ε := by
  have h1 : ∀ i y, productForm A (L.later b).neck B i (t, y) =
      productForm A L.neck B i (t + 2 + b, y) := fun i y =>
    Finset.sum_congr rfl fun k _ => by rw [later_neck]
  have h2 : ∀ y, energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm A (L.later b).neck B)
      (t, y) = energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm A L.neck B)
        (t + 2 + b, y) := fun y => by
    have h3 : ∀ i x, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (B i) x := fun i x =>
      (hB i).1.mdifferentiable (by simp) x
    rw [(L.later b).isProductEnd.energyDensity_productForm hf L.toPiece.isLocalFrameOn ht
      (fun i => h3 i _), L.isProductEnd.energyDensity_productForm hf L.toPiece.isLocalFrameOn
        (p := (t + 2 + b, y)) (by positivity) (fun i => h3 i _), later_neck]
  constructor <;> rintro ⟨h3, h4⟩
  · exact ⟨by simpa only [h1] using h3, fun y => h2 y ▸ h4 y⟩
  · exact ⟨by simpa only [h1] using h3, fun y => (h2 y).symm ▸ h4 y⟩

/-- **The limits on the end** do not depend on its start. -/
theorem isAsymptotic_later (hB : IsConnection (𝓡 4) pairTwist B) (b : ℝ≥0) :
    IsAsymptotic pairTwist hf A (L.later b).neck B X ↔ IsAsymptotic pairTwist hf A L.neck B X := by
  refine forall₂_congr fun ε _ => ⟨fun ⟨a, ha, h⟩ => ⟨a + 2 + b, by positivity, fun t ht => ?_⟩,
    fun ⟨a, ha, h⟩ => ⟨a, ha, fun t ht => (isNearSlice_later hB b (ha.trans_le ht)).2
      (h _ (by linarith [b.2]))⟩⟩
  have h1 := (isNearSlice_later hB b (t := t - 2 - b) (by linarith)).1 (h _ (by linarith))
  rwa [show t - 2 - b + 2 + b = t by ring] at h1

end Asymptotic

variable [BoundarylessManifold J N] [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {S : SliceTerm hf pairTwist} {P Q : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}

/-- The perturbation `P` of the half `L` is the term `S` of the slices on the end which starts after
the time `b`, and it vanishes on the torus ends. -/
structure IsLateEndTerm [Nonempty N] (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (S : SliceTerm hf pairTwist) (b : ℝ≥0)
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) : Prop where
  isEndTerm : P.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1
  hasDomain : P.HasDomain {x | L.time x ≤ 0}
  support_subset : P.support ⊆ {x | L.time x ≤ 0}

variable {V : Set N}

namespace IsLateChange

variable {κ : Type*} {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} {T : ℝ}

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- Before the time `T` nothing is added. -/
theorem toFun_eq_of_lt (h : L.IsLateChange hf Ψ T P Q) (B : Fin 4 → L.toPiece → ℍ[ℝ]) (i : Fin 3)
    {x : L.toPiece} (hx : L.neckTime x < T) : Q.toFun B i x = P.toFun B i x := by
  induction h with
  | refl => rfl
  | @add r a b k Q R hR ha _ hQ =>
    show r • R.toFun B i x + Q.toFun B i x = _
    rw [R.eq_zero i fun hxR => ?_, smul_zero, zero_add, hQ]
    obtain ⟨p, hp, hpJ, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column (hR.support_subset hxR)
    rw [neckTime_strip k hp] at hx
    exact hx.not_ge (ha.trans hpJ.1)

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- The further terms vanish before the time `T`. -/
theorem support_subset (h : L.IsLateChange hf Ψ T P Q) :
    Q.support ⊆ P.support ∪ {x | T ≤ L.neckTime x} := by
  induction h with
  | refl => exact subset_union_left
  | @add r a b k Q R hR ha _ hQ =>
    refine union_subset (fun x hx => .inr ?_) hQ
    obtain ⟨p, hp, hpJ, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column (hR.support_subset hx)
    exact (ha.trans hpJ.1).trans_eq (neckTime_strip k hp).symm

/-- **A common time** after which the perturbations with all multiples of finitely many terms are
the term of the slices. -/
theorem exists_forall_isLateEndTerm [Nonempty N] (h : L.IsLateChange hf Ψ T P Q)
    (hP : L.IsStartTerm S V P) (hT : 0 < T) {ν : Type*} [Fintype ν]
    {R : ν → FiniteTerm (𝓡 4) L.toPiece.frame pairTwist} (hR : ∀ m, R m ∈ L.lateTerms hf Ψ T) :
    ∃ b, (∀ m, (R m).1.support ⊆ {x | (L.later b).endTime x ≤ 0}) ∧
      ∀ w : ν → ℝ, L.IsLateEndTerm S b (Q.addTerms (fun m => (R m).1) w) := by
  obtain ⟨b₀, hb₀⟩ := h.exists_isEndTerm hP.isEndTerm fun t ht => startCut_eq_one ht
  choose k a b ha hR' using fun m => mem_iUnion.1 (hR m)
  obtain ⟨b₁, hb₁⟩ := (finite_range b).bddAbove
  have h1 : ∀ {x}, 0 < L.neckTime x → L.time x ≤ 0 := fun hx =>
    (L.time_eq_of_neckTime _ hx).trans_le (by norm_num)
  have h2 : ∀ m, b m ≤ max b₀ b₁.toNNReal := fun m =>
    (hb₁ ⟨m, rfl⟩).trans (Real.toNNReal_le_iff_le_coe.1 (le_max_right _ _))
  refine ⟨max b₀ b₁.toNNReal, fun m x hx => ?_, fun w => ⟨?_, (h.addTerms hR w).hasDomain le_rfl
    hP.hasDomain, (h.addTerms hR w).support_subset.trans (union_subset (fun x hx =>
      h1 (hP.support_subset hx)) fun x (hx : T ≤ _) => h1 (hT.trans_le hx))⟩⟩
  · obtain ⟨p, hp, hpJ, -, rfl⟩ :=
      TorusStrip.exists_coord_eq_of_mem_column ((hR' m).support_subset hx)
    show L.time _ + lateTime (L.neckTime _ - _) + 1 ≤ 0
    rw [neckTime_strip _ hp, lateTime_of_nonpos (sub_nonpos.2 (hpJ.2.trans (h2 m))),
      neg_add_cancel_right]
    exact h1 (hp.trans_eq (neckTime_strip _ hp).symm)
  · exact Perturbation.addTerms_induction (p := fun P' => P'.IsEndTerm S _ A _ fun _ => 1)
      (hb₀ _ (le_max_left _ _)) fun m r _ ih => isEndTerm_smul_add (hR' m) (h2 m) ih r

theorem exists_isLateEndTerm [Nonempty N] (h : L.IsLateChange hf Ψ T P Q)
    (hP : L.IsStartTerm S V P) (hT : 0 < T) : ∃ b, L.IsLateEndTerm S b Q := by
  obtain ⟨b, -, hb⟩ := h.exists_forall_isLateEndTerm hP hT (R := fun m : Empty => m.elim) nofun
  exact ⟨b, by simpa [Perturbation.addTerms] using hb 0⟩

end IsLateChange

variable {κ : Type*} [Finite κ] {x : κ → Fin 3 → N → ℍ[ℝ]} [T2Space N] [CompactSpace N]

omit [BoundarylessManifold J N] in
/-- **Quiet ends**: after a late time the term of the slices is alone on the end. -/
theorem IsLateEndTerm.isQuietHalf [J.Boundaryless] [Nonempty N] {b : ℝ≥0}
    (h : L.IsLateEndTerm S b P) (ht : IsTwist f pairTwist) (hx : S.IsQuietSystem x)
    (hL : ∀ x, ∃ y, L.neck (1, y) ∈ connectedComponent x) :
    IsQuietHalf L.toPiece.isLocalFrameOn P L.time (L.later b).neckTime (L.later b).endTime S x A
      (L.later b).neck := by
  refine (L.later b).isQuietHalf ht h.isEndTerm hx h.hasDomain h.support_subset fun U hU hne => ?_
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, hy⟩ := hL z
  have h1 := hU.connectedComponent_subset hz (connectedComponent_eq hy ▸
    L.neck_mem_connectedComponent one_pos (t' := 2 + 2 + b) (by positivity) mem_connectedComponent)
  rw [← later_neck] at h1
  refine ⟨_, h1, ?_⟩
  have h2 : (L.later b).neckTime ((L.later b).neck (2, y)) = 2 :=
    (L.later b).isProductEnd.height (2, y) two_pos
  rw [(L.later b).isTimeUnion.right _ (by rw [h2]; exact two_pos), h2]
  exact one_lt_two

end FurtherProofs.PropertyP.TwistedHalf
