/-
Further terms in strips of tori on the end of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSlicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StripBeam
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Column

/-!
# Late terms

To a perturbation on the end of a half one adds terms in strips of tori after a given time.  If the
end starts even later, then the sum is the first perturbation on the new end.

## Main definitions

* `FurtherProofs.PropertyP.IsColumnSystem V Ψ`: a column of tori in each component.
* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange`: the perturbations with further terms.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.isSlicedBy`,
  `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.hasDomain`,
  `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.exists_isEndTerm`,
  `FurtherProofs.PropertyP.TwistedHalf.IsLateChange.exists_support_subset`: their properties.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {κ : Type*}

section Column

variable {G : Type*} [Group G] [MulAction G N]

/-- One column of tori in each component, all of them in the set `V`. -/
structure IsColumnSystem (V : Set N) (Ψ : κ → TorusColumn J N G) : Prop where
  coord_mem (k : κ) (x : Fin 3 → ℝ) : (Ψ k).coord x ∈ V
  existsUnique (y : N) : ∃! k, (Ψ k).coord 0 ∈ connectedComponent y

theorem TorusColumn.coord_mem_connectedComponent (Ψ : TorusColumn J N G) (x x' : Fin 3 → ℝ) :
    Ψ.coord x' ∈ connectedComponent (Ψ.coord x) :=
  (isPreconnected_univ.image _
    Ψ.isLocalDiffeomorph.contMDiff.continuous.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ x'))

/-- The group preserves the range of the coordinates. -/
theorem TorusColumn.exists_coord_eq_smul (Ψ : TorusColumn J N G) (g : G) (x : Fin 3 → ℝ) :
    ∃ x', Ψ.coord x' = g • Ψ.coord x := by
  have h : ∀ {a : G}, (∀ x, ∃ x', Ψ.coord x' = a • Ψ.coord x) →
      ∀ (n : ℕ) x, ∃ x', Ψ.coord x' = a ^ n • Ψ.coord x := fun {a} ha n => by
    induction n with
    | zero => exact fun x => ⟨x, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := ha x
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, by rw [hz, hy, pow_succ, mul_smul]⟩
  obtain ⟨m, n, rfl⟩ := Ψ.exists_eq_pow g
  obtain ⟨y, hy⟩ := h (fun x => ⟨_, Ψ.coord_add_second x⟩) n x
  obtain ⟨z, hz⟩ := h (fun x => ⟨_, Ψ.coord_add_first x⟩) m y
  exact ⟨z, by rw [hz, hy, mul_smul]⟩

/-- **The group preserves the components**, if there are columns in all of them. -/
theorem IsColumnSystem.smul_mem_connectedComponent {V : Set N} {Ψ : κ → TorusColumn J N G}
    (h : IsColumnSystem V Ψ) (hG : ∀ g : G, Continuous (g • · : N → N)) (g : G) (y : N) :
    g • y ∈ connectedComponent y := by
  obtain ⟨k, hk, -⟩ := h.existsUnique y
  obtain ⟨x, hx⟩ := (Ψ k).exists_coord_eq_smul g 0
  have h1 := connectedComponent_eq ((Ψ k).coord_mem_connectedComponent 0 x)
  rw [hx] at h1
  rw [connectedComponent_eq hk, h1]
  exact (isPreconnected_connectedComponent.image _ (hG g).continuousOn).subset_connectedComponent
    (mem_image_of_mem _ hk) (mem_image_of_mem _ mem_connectedComponent)

end Column

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf

/-- The perturbations of the half `L` which differ from `P` by terms in the strips of tori over the
columns `Ψ` after the time `T`. -/
inductive IsLateChange (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hf : IsLocalFrameOn J E' ∞ f univ) (Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)) (T : ℝ)
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) :
    Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist → Prop
  | refl : IsLateChange L hf Ψ T P P
  | add (r : ℝ) {a b : ℝ} {k : κ} {Q R : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
      (hR : R.IsStripTerm ((Ψ k).strip hf L.isProductEnd) (Icc a b)) (ha : T ≤ a)
      (hQ : IsLateChange L hf Ψ T P Q) : IsLateChange L hf Ψ T P (r • R + Q)

variable {L : TwistedHalf f A c} {hf : IsLocalFrameOn J E' ∞ f univ}
  {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)}

theorem neckTime_strip (k : κ) {p : Fin 4 → ℝ} (hp : 0 < p 0) :
    L.neckTime (((Ψ k).strip hf L.isProductEnd).coord p) = p 0 :=
  L.isProductEnd.height ((Ψ k).productCoord p) hp

theorem strip_mem_endColumn (k : κ) {p : Fin 4 → ℝ} (hp : 0 < p 0) :
    ((Ψ k).strip hf L.isProductEnd).coord p ∈ L.endColumn ((Ψ k).coord 0) :=
  ⟨(Ψ k).productCoord p, ⟨hp, (Ψ k).coord_mem_connectedComponent _ _⟩, rfl⟩

variable [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {T : ℝ}
  {P Q : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}

namespace IsLateChange

variable (h : L.IsLateChange hf Ψ T P Q)
include h

/-- The further terms depend on the connection along the slices. -/
theorem isSlicedBy [T2Space N] [CompactSpace N]
    (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y) {s : ℝ}
    (hP : P.IsSlicedBy (L.endSlicing hf hN s)) (hT : 1 / 2 ≤ T) :
    Q.IsSlicedBy (L.endSlicing hf hN s) := by
  induction h with
  | refl => exact hP
  | add r hR ha _ hQ =>
    exact ((isSlicedBy_endSlicing_of_isStripTerm hN hR (fun t ht => hT.trans (ha.trans ht.1))
      fun p hp => ⟨strip_mem_endColumn _ hp, neckTime_strip _ hp⟩).smul r).add hQ

/-- The further terms only depend on the connection on the end. -/
theorem hasDomain {r : ℝ} (hr : 0 ≤ r) (hP : P.HasDomain {x | L.time x ≤ r}) :
    Q.HasDomain {x | L.time x ≤ r} := by
  induction h with
  | refl => exact hP
  | @add r' a b k Q R hR ha _ hQ =>
    refine fun u v huv => funext fun x => congrArg₂ (· + ·) (congrArg (_ * ·) ?_)
      (congrFun (hQ u v huv) x)
    by_cases hx : x ∈ ((Ψ k).strip hf L.isProductEnd).column (Icc a b)
    · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
      refine hR.majorant_eq u v p hp fun y z => huv ?_
      have h1 : L.time (((Ψ k).strip hf L.isProductEnd).coord ![p 0, p 1, y, z]) = -1 :=
        L.time_eq_of_neckTime _ (hp.trans_eq (neckTime_strip k (p := ![p 0, p 1, y, z]) hp).symm)
      exact h1.trans_le (by linarith)
    · rw [hR.majorant_eq_zero u x hx, hR.majorant_eq_zero v x hx]

/-- The further terms lie in the strips. -/
theorem exists_support_subset :
    ∃ b, Q.support ⊆ P.support ∪ ⋃ k, ((Ψ k).strip hf L.isProductEnd).beam (Icc T b) := by
  induction h with
  | refl => exact ⟨0, subset_union_left⟩
  | @add r a b k Q R hR ha _ hQ =>
    obtain ⟨b', hQ⟩ := hQ
    have h1 : ∀ k {a a' b b'}, a' ≤ a → b ≤ b' →
        ((Ψ k).strip hf L.isProductEnd).beam (Icc a b) ⊆
          ((Ψ k).strip hf L.isProductEnd).beam (Icc a' b') :=
      fun k a a' b b' h h' x ⟨g, p, hp, hpJ, hx⟩ => ⟨g, p, hp, Icc_subset_Icc h h' hpJ, hx⟩
    refine ⟨max b b', union_subset (hR.support_subset.trans ?_) (hQ.trans
      (union_subset_union_right _ (iUnion_mono fun k => h1 k le_rfl (le_max_right _ _))))⟩
    rintro x ⟨g, p, hp, hpJ, h2, h3, h4, h5⟩
    exact .inr (mem_iUnion.2 ⟨k, h1 k ha (le_max_left _ _)
      ⟨g, p, hp, hpJ, h2.le, h3.le, h4.le, h5⟩⟩)

end IsLateChange

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {S : SliceTerm hf pairTwist} {ρ : ℝ → ℝ}

omit [BoundarylessManifold J N] in
/-- A term on the end is a term on the end of the half with a later start. -/
theorem isEndTerm_later [Nonempty N] (hP : P.IsEndTerm S L.neckTime A L.neck ρ)
    (hρ : ∀ t, 1 ≤ t → ρ t = 1) (b : ℝ≥0) :
    P.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1 := by
  have h1 : ∀ (B : Fin 4 → L.toPiece → ℍ[ℝ]) t,
      sliceForm A (L.later b).neck B t = sliceForm A L.neck B (t + 2 + b) := fun B t =>
    funext₂ fun i y => congrArg (fun x => ∑ k, A y i.succ k • B k x) (L.later_neck b t y)
  refine ⟨fun u v x huv => hP.isLocalOver u v x fun y hy => huv y ?_, fun {B t} i y hB ht => ?_,
    fun {B a t} i y hB ha ht => ?_⟩
  · show max 0 (lateTime (L.neckTime y - b)) = max 0 (lateTime (L.neckTime x - b))
    replace hy : max 0 (L.neckTime y) = max 0 (L.neckTime x) := hy
    rcases lt_or_ge 0 (L.neckTime x) with h2 | h2
    · rw [max_eq_right h2.le] at hy
      rcases max_choice 0 (L.neckTime y) with h3 | h3
      · exact absurd (h3.symm.trans hy) h2.ne
      · rw [h3.symm.trans hy]
    · rw [max_eq_left h2] at hy
      have h3 := (le_max_right _ _).trans_eq hy
      rw [lateTime_of_nonpos (by linarith [b.2]), lateTime_of_nonpos (by linarith [b.2])]
  · have h2 := hP.toFun_eq i y hB (t := t + 2 + b) (by positivity)
    rw [hρ _ (by linarith [b.2])] at h2
    rw [later_neck, h1, h2]
  · have h2 := hP.deriv_eq i y hB ha (t := t + 2 + b) (by positivity)
    rw [hρ _ (by linarith [b.2])] at h2
    rw [later_neck, h1, h1, h2]

/-- A term in a strip vanishes on the end of the half with a later start. -/
theorem isEndTerm_smul_add [Nonempty N] {b : ℝ≥0} {a b₁ : ℝ} {k : κ}
    {R : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    (hR : R.IsStripTerm ((Ψ k).strip hf L.isProductEnd) (Icc a b₁)) (hb : b₁ ≤ b)
    (hQ : Q.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1) (r : ℝ) :
    (r • R + Q).IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1 := by
  set Φ := (Ψ k).strip hf L.isProductEnd
  have h3 : ∀ x ∈ Φ.column (Icc a b₁), L.neckTime x ≤ b := fun x hx => by
    obtain ⟨p, hp, hpJ, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
    exact (neckTime_strip k hp).trans_le (hpJ.2.trans hb)
  have h4 : ∀ {t : ℝ} (y : N), 0 < t → (L.later b).neck (t, y) ∉ Φ.column (Icc a b₁) :=
    fun {t} y ht hx => by
      have h5 := h3 _ hx
      rw [later_neck, L.isProductEnd.height (t + 2 + b, y) (by positivity)] at h5
      linarith
  refine ⟨fun u v x huv => congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (hQ.isLocalOver u v x huv),
    fun {B t} i y hB ht => ?_, fun {B a t} i y hB ha ht => ?_⟩
  · by_cases hx : x ∈ Φ.column (Icc a b₁)
    · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hx
      exact hR.majorant_eq u v p hp fun y z => huv _ (congrArg (fun t => max 0 (lateTime (t - b)))
        ((neckTime_strip k (p := ![p 0, p 1, y, z]) hp).trans (neckTime_strip k hp).symm))
    · rw [hR.majorant_eq_zero u x hx, hR.majorant_eq_zero v x hx]
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_) (hQ.toFun_eq i y hB ht)
    show r • R.toFun B j _ + Q.toFun B j _ = Q.toFun B j _
    rw [R.eq_zero j fun hx => h4 y ht (hR.support_subset hx), smul_zero, zero_add]
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_) (hQ.deriv_eq i y hB ha ht)
    show r • R.deriv B a j _ + Q.deriv B a j _ = Q.deriv B a j _
    rw [Perturbation.deriv_eq_zero_of_majorant hB ha (hR.majorant_eq_zero _ _ (h4 y ht)),
      smul_zero, zero_add]

/-- **On the end of a half which starts late** the further terms vanish. -/
theorem IsLateChange.exists_isEndTerm [Nonempty N] (h : L.IsLateChange hf Ψ T P Q)
    (hP : P.IsEndTerm S L.neckTime A L.neck ρ)
    (hρ : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ b₀ : ℝ≥0, ∀ b ≥ b₀, Q.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1 := by
  induction h with
  | refl => exact ⟨0, fun b _ => isEndTerm_later hP hρ b⟩
  | @add r a b₁ k Q R hR ha _ hQ =>
    obtain ⟨b₀, hQ⟩ := hQ
    exact ⟨max b₀ b₁.toNNReal, fun b hb => isEndTerm_smul_add hR
      (Real.toNNReal_le_iff_le_coe.1 ((le_max_right _ _).trans hb))
        (hQ b ((le_max_left _ _).trans hb)) r⟩

end TwistedHalf

end FurtherProofs.PropertyP
