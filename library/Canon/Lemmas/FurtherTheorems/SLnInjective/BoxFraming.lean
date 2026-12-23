/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxCoord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FramingField
import Canon.Lemmas.FurtherTheorems.SLnInjective.NormalField
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.Skein.SLnCut.FoldFrames
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse

/-!
# Smooth framings of webs in a box

The framing of a web is only continuous.  In a box without vertices the web can be deformed, with
fixed curves, so that its framing there comes from a smooth field of vectors on the box.

## Main definitions

* `FurtherTheorems.SLnInjective.HasFraming`: the framing of a framed point in the box.

## Main results

* `FurtherTheorems.SLnInjective.exists_deformation_field`: the deformation.
-/

open Set Filter Topology Bundle Skein Skein.SLnCut
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

section Strands

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The strand `κ` of a drawing with its velocity at the time `t`. -/
def strandPair (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE) (t : ℝ) :
    TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  ⟨(strandCurve c e κ t).proj, curveVelocity (strandCurve c e κ) (strandTimes κ) t,
    (strandCurve c e κ t).2⟩

/-- A strand is periodic if it is a circle. -/
theorem strandPair_add_int (hp : IsWebParam n c e) (i : Fin nC) (t : ℝ) (m : ℤ) :
    strandPair c e (Sum.inl i) (t + m) = strandPair c e (Sum.inl i) t := by
  have h : Function.Periodic (strandPair c e (Sum.inl i)) 1 := fun t => by
    have h1 : c i (t + 1) = c i t := (hp.1 i).2.1 t
    have h2 := curveVelocity_add_period (F := c i)
      (fun r => ((contMDiffOn_univ.1 (hp.1 i).1.1) r).mdifferentiableAt (by simp))
      (hp.1 i).2.1 t
    exact tangentPair_ext (congrArg TotalSpace.proj h1) h2
      (congrArg (fun x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        (x.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h1)
  simpa using h.int_mul m t

/-- Off the ends of edges the framed point and the velocity depend on the point only. -/
theorem strandPair_eq (hp : IsWebParam n c e) {κ κ' : Fin nC ⊕ Fin nE} {t t' : ℝ}
    (ht : t ∈ strandTimes κ) (ht' : t' ∈ strandTimes κ')
    (h : (strandCurve c e κ t).proj = (strandCurve c e κ' t').proj)
    (hend : ∀ x, (endFrame e x).proj ≠ (strandCurve c e κ t).proj) :
    strandPair c e κ t = strandPair c e κ' t' := by
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, m, rfl⟩ := hp.2.2.1 i i' t t' h
    exact (strandPair_add_int hp i t m).symm
  · exact absurd h (hp.2.2.2.1 i j' t t' ht')
  · exact absurd h.symm (hp.2.2.2.1 i' j t' t ht)
  · rcases hp.2.2.2.2.1 j j' t ht t' ht' h with ⟨rfl, rfl⟩ | ⟨h0, -, -⟩
    · rfl
    · rcases h0 with rfl | rfl
      · exact absurd rfl (hend (j, false))
      · exact absurd rfl (hend (j, true))

/-- Every framed point of a strand is reached in the unit interval. -/
theorem exists_mem_Icc_strandPair_eq (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : t ∈ strandTimes κ) :
    ∃ t' ∈ Icc (0 : ℝ) 1, t' ∈ strandTimes κ ∧ strandPair c e κ t' = strandPair c e κ t := by
  rcases κ with i | j
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, trivial, ?_⟩
    have h := strandPair_add_int hp i t (-⌊t⌋)
    rwa [show t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t by rw [Int.fract]; push_cast; ring] at h
  · exact ⟨t, ht, ht, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The framed points with their velocities belong to the web. -/
theorem strandPair_mem_webFrames (κ : Fin nC ⊕ Fin nE) {t : ℝ} (ht : t ∈ strandTimes κ) :
    strandPair c e κ t ∈ webFrames c e :=
  mem_webFrames_iff_exists_strand.2 ⟨κ, t, ht, 1, 1, 0, one_pos, one_pos, by simp [strandPair]⟩

/-- The strands of a web are framed curves. -/
theorem isFramedCurve_strandCurve (hp : IsWebParam n c e) (κ : Fin nC ⊕ Fin nE) :
    IsFramedCurve (strandCurve c e κ) (strandTimes κ) := by
  rcases κ with i | j
  · exact (hp.1 i).1
  · exact (hp.2.1 j).1

theorem uniqueDiffOn_strandTimes (κ : Fin nC ⊕ Fin nE) : UniqueDiffOn ℝ (strandTimes κ) := by
  rcases κ with i | j
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc zero_lt_one

/-- The velocities of a framed curve are continuous. -/
theorem continuousOn_velocity {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hF : IsFramedCurve F s) :
    ContinuousOn (fun t => (⟨(F t).proj, curveVelocity F s t⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) s :=
  (continuousOn_curveVelocity (F := fun p => F p.2) hs
    (hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)).comp
    (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht => ⟨trivial, ht⟩

end Strands

variable (φ) in
/-- The framing of the framed point `x` is a positive multiple of the vector with the coordinates
`u` plus a multiple of the direction. -/
def HasFraming (x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (u : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∃ b r : ℝ, 0 < b ∧ boxVec φ ⟨x.1, x.2.2⟩ = b • u + r • boxVec φ ⟨x.1, x.2.1⟩

/-- A smooth field on the side of the framing of a web. -/
theorem exists_framingField [T2Space S] (hφ : IsBoxCoord φ)
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hp : IsWebParam n c e)
    (hend : ∀ x, (endFrame e x).proj ∉ φ '' {q | 0 ≤ q 0}) {δ : ℝ} (hδ : 0 < δ)
    (hup : ∀ x ∈ webFrames c e, x.1 ∈ φ '' {q | 0 ≤ q 0 ∧ q 0 < δ} → HasFraming φ x upVector) :
    ∃ X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ X ∧
      (∀ q, q 0 ≤ δ / 2 → X q = upVector) ∧
      ∀ κ, ∀ t ∈ strandTimes κ, (strandCurve c e κ t).proj ∈ φ '' {q | 0 ≤ q 0} →
        ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![
          boxVec φ ⟨(strandPair c e κ t).1, (strandPair c e κ t).2.1⟩,
          (1 - r) • boxVec φ ⟨(strandPair c e κ t).1, (strandPair c e κ t).2.2⟩ +
            r • X (boxInv φ (strandCurve c e κ t).proj)] := by
  have hsub : ∀ κ : Fin nC ⊕ Fin nE, Icc (0 : ℝ) 1 ⊆ strandTimes κ := by
    rintro (i | j)
    · exact subset_univ _
    · exact Subset.rfl
  have hind : ∀ κ, ∀ t ∈ strandTimes κ, (strandCurve c e κ t).proj ∈ range φ →
      LinearIndependent ℝ ![boxVec φ ⟨(strandPair c e κ t).1, (strandPair c e κ t).2.1⟩,
        boxVec φ ⟨(strandPair c e κ t).1, (strandPair c e κ t).2.2⟩] := by
    intro κ t ht hr
    exact (hφ.linearIndependent_boxVec_iff hr).2 ((isFramedCurve_strandCurve hp κ).2.2 t ht)
  set N : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) → EuclideanSpace ℝ (Fin 3) := fun x =>
    normalPart (boxVec φ ⟨x.1, x.2.1⟩) (boxVec φ ⟨x.1, x.2.2⟩) with hN
  set T : Fin nC ⊕ Fin nE → Set ℝ := fun κ =>
    {t ∈ Icc (0 : ℝ) 1 | (strandCurve c e κ t).proj ∈ φ '' {q | 0 ≤ q 0}} with hT
  have hproj : ∀ κ : Fin nC ⊕ Fin nE,
      ContinuousOn (fun t => (strandCurve c e κ t).proj) (Icc 0 1) := fun κ =>
    (isFramedCurve_strandCurve hp κ).1.continuousOn.mono (hsub κ)
  have hTr : ∀ κ, ∀ t ∈ T κ, (strandCurve c e κ t).proj ∈ range φ := fun κ t ht =>
    image_subset_range _ _ ht.2
  obtain ⟨X, hX, hXu, hXN⟩ := exists_contDiff_inner_pos (u := upVector) (T := T)
    (g := fun κ t => boxInv φ (strandCurve c e κ t).proj) (N := fun κ t => N (strandPair c e κ t))
    (D := {q | q 0 ≤ δ / 2}) (O := {q | q 0 < δ})
    (fun κ => isCompact_Icc.of_isClosed_subset ((hproj κ).preimage_isClosed_of_isClosed
      isClosed_Icc (hφ.isClosed_image 0 le_rfl)) fun t ht => ht.1)
    (fun κ t ht => (hφ.contMDiffAt_boxInv (hTr κ t ht)).continuousAt.comp_continuousWithinAt
      (f := fun t => (strandCurve c e κ t).proj) ((hproj κ).mono (fun t ht => ht.1) t ht))
    (fun κ => by
      have h1 : ContinuousOn (fun t => boxVec φ ⟨(strandCurve c e κ t).proj,
          curveVelocity (strandCurve c e κ) (strandTimes κ) t⟩) (T κ) :=
        hφ.continuousOn_boxVec.comp ((continuousOn_velocity (uniqueDiffOn_strandTimes κ)
          (isFramedCurve_strandCurve hp κ)).mono fun t ht => hsub κ ht.1) (hTr κ)
      have h2 : ContinuousOn (fun t => boxVec φ (strandCurve c e κ t)) (T κ) :=
        hφ.continuousOn_boxVec.comp ((isFramedCurve_strandCurve hp κ).2.1.mono
          fun t ht => hsub κ ht.1) (hTr κ)
      exact ((h1.norm.pow 2).smul h2).sub ((h2.inner (𝕜 := ℝ) h1).smul h1))
    (fun κ t ht h0 => by
      have h := inner_normalPart_pos (hind κ t (hsub κ ht.1) (hTr κ t ht))
      exact h.ne' (by
        rw [show normalPart _ _ = (0 : EuclideanSpace ℝ (Fin 3)) from h0, inner_zero_right]))
    (fun κ κ' t ht t' ht' h => by
      refine congrArg N (strandPair_eq hp (hsub κ ht.1) (hsub κ' ht'.1) ?_ fun x hx => hend x ?_)
      · rw [← hφ.apply_boxInv (hTr κ t ht), ← hφ.apply_boxInv (hTr κ' t' ht')]
        exact congrArg φ h
      · rw [hx]
        exact ht.2)
    (isClosed_le (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
    (fun q hq => by
      have : q 0 ≤ δ / 2 := hq
      show q 0 < δ
      linarith)
    (fun κ t ht ho => by
      obtain ⟨b, r, hb, h⟩ := hup _ (strandPair_mem_webFrames κ (hsub κ ht.1))
        ⟨_, ⟨by
          obtain ⟨q, hq, hqt⟩ := ht.2
          rw [← hqt, hφ.boxInv_apply]
          exact hq, ho⟩, hφ.apply_boxInv (hTr κ t ht)⟩
      have h1 := inner_normalPart_pos (hind κ t (hsub κ ht.1) (hTr κ t ht))
      rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← h,
        inner_normalPart_right, mul_zero, add_zero] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 hb)
  refine ⟨X, hX, hXu, fun κ t ht hB r hr => ?_⟩
  obtain ⟨t', ht', h0, h⟩ := exists_mem_Icc_strandPair_eq hp ht
  have hB' : (strandCurve c e κ t').proj ∈ φ '' {q | 0 ≤ q 0} := by
    rwa [show (strandCurve c e κ t').proj = (strandCurve c e κ t).proj from congrArg Sigma.fst h]
  have h1 := linearIndependent_of_inner_pos (hind κ t' h0 (image_subset_range _ _ hB'))
    (hXN κ t' ⟨ht', hB'⟩) hr
  rwa [h, show (strandCurve c e κ t').proj = (strandCurve c e κ t).proj from
    congrArg Sigma.fst h] at h1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A fraction of the height above the bottom: `0` up to `δ / 4` and `1` from `δ / 2` on. -/
theorem exists_boxFraction (hφ : IsBoxCoord φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : S × ℝ → ℝ, Continuous η ∧ (∀ p, η p ∈ Icc (0 : ℝ) 1) ∧
      tsupport η ⊆ φ '' {q | δ / 4 ≤ q 0} ∧ ∀ q, δ / 2 ≤ q 0 → η (φ q) = 1 := by
  classical
  set η : S × ℝ → ℝ := fun p => if p ∈ φ '' {q | 0 ≤ q 0} then
    Real.smoothTransition ((boxInv φ p 0 - δ / 4) * (4 / δ)) else 0 with hη
  have h0 : ∀ p, p ∉ φ '' {q | δ / 4 ≤ q 0} → η p = 0 := by
    intro p hp
    by_cases h : p ∈ φ '' {q | 0 ≤ q 0}
    · rw [hη]
      simp only
      rw [if_pos h]
      obtain ⟨q, hq, rfl⟩ := h
      have h1 : q 0 < δ / 4 := not_le.1 fun h1 => hp ⟨q, h1, rfl⟩
      rw [hφ.boxInv_apply]
      exact Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    · exact if_neg h
  refine ⟨η, ?_, fun p => ?_, ?_, fun q hq => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ φ '' {q | δ / 8 ≤ q 0}
    · have hO : IsOpen (φ '' {q | 0 < q 0}) :=
        hφ.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))
      obtain ⟨q, hq, rfl⟩ := hp
      have hq' : δ / 8 ≤ q 0 := hq
      have h1 : ContinuousAt (fun p => Real.smoothTransition ((boxInv φ p 0 - δ / 4) * (4 / δ)))
          (φ q) := by
        have h2 := (hφ.contMDiffAt_boxInv ⟨q, rfl⟩).continuousAt
        have h3 : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
            Real.smoothTransition ((x 0 - δ / 4) * (4 / δ)) :=
          Real.smoothTransition.continuous.comp (by fun_prop)
        exact h3.continuousAt.comp h2
      refine h1.congr ?_
      filter_upwards [hO.mem_nhds ⟨q, by simp only [mem_ofPred_eq]; linarith, rfl⟩] with x hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (if_pos ⟨y, (show (0 : ℝ) < y 0 from hy).le, rfl⟩).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(hφ.isClosed_image (δ / 8) (by positivity)).isOpen_compl.mem_nhds hp]
        with x hx
      exact (h0 x fun ⟨y, hy, hyx⟩ => hx ⟨y, by
        have : δ / 4 ≤ y 0 := hy
        show δ / 8 ≤ y 0
        linarith, hyx⟩).symm
  · simp only [hη]
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · refine closure_minimal (fun p hp => ?_) (hφ.isClosed_image _ (by positivity))
    by_contra h
    exact hp (h0 p h)
  · rw [hη]
    simp only
    rw [if_pos ⟨q, by
      show 0 ≤ q 0
      linarith, rfl⟩, hφ.boxInv_apply]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [← sub_nonneg] at hq ⊢
    have : (q 0 - δ / 4) * (4 / δ) - 1 = (q 0 - δ / 2) * (4 / δ) := by field_simp; ring
    rw [this]
    positivity

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Another framing on the same side of the velocity gives the same framed points. -/
theorem framedPointsAt_eq_of_framing {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {f : ∀ t, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F t).proj} {s : Set ℝ} {t b r : ℝ} (hb : 0 < b)
    (hf : f t = b • (F t).2 + r • curveVelocity F s t) :
    framedPointsAt (fun t => ⟨(F t).proj, f t⟩) s t = framedPointsAt F s t := by
  have hv : curveVelocity (fun t => (⟨(F t).proj, f t⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) s t = curveVelocity F s t := rfl
  ext x
  constructor
  · rintro ⟨a, b', c', ha, hb', rfl⟩
    refine ⟨a, b' * b, b' * r + c', ha, mul_pos hb' hb, ?_⟩
    rw [hv]
    simp only [hf, smul_add, smul_smul, add_smul, add_assoc]
  · rintro ⟨a, b', c', ha, hb', rfl⟩
    refine ⟨a, b' / b, c' - b' / b * r, ha, div_pos hb' hb, ?_⟩
    rw [hv]
    simp only [hf, smul_add, smul_smul, sub_smul, div_mul_cancel₀ b' hb.ne']
    congr 2
    abel

/-- **The framing of a web in a box becomes a smooth field.**  Let the web `W` have no vertices
above the bottom of a box, and let its framing be upward within `δ` of the bottom.  Then it is
deformed to a web with the same curves which agrees with it up to the height `δ / 2` and whose
framing above the bottom is a smooth field, upward up to the height `δ / 2`. -/
theorem exists_deformation_field [T2Space S] (hφ : IsBoxCoord φ) (W : FramedWeb (𝓡∂ 2) S n)
    {δ : ℝ} (hδ : 0 < δ) (hv : ∀ q, 0 ≤ q 0 → φ q ∉ W.vertices)
    (hup : ∀ x ∈ W.frames, x.1 ∈ φ '' {q | 0 ≤ q 0 ∧ q 0 < δ} → HasFraming φ x upVector) :
    ∃ (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (W' : FramedWeb (𝓡∂ 2) S n),
      ContDiff ℝ ∞ X ∧ (∀ q, q 0 ≤ δ / 2 → X q = upVector) ∧ W.Deformation W' ∧
      W'.vertices = W.vertices ∧ W'.states = W.states ∧ W'.carrier = W.carrier ∧
      W'.frames \ pairsOver (φ '' {q | δ / 2 < q 0}) =
        W.frames \ pairsOver (φ '' {q | δ / 2 < q 0}) ∧
      ∀ x ∈ W'.frames, x.1 ∈ φ '' {q | 0 ≤ q 0} → HasFraming φ x (X (boxInv φ x.1)) := by
  obtain ⟨nC, nE, c, e, s, hp, hfr, hvx, hst⟩ := W.exists_param
  have hend : ∀ x, (endFrame e x).proj ∉ φ '' {q | 0 ≤ q 0} := by
    rintro x ⟨q, hq, hqx⟩
    refine hv q hq ?_
    rw [hvx]
    exact ⟨hφ.fst_mem_interior q, x, hqx.symm⟩
  rw [hfr] at hup
  obtain ⟨X, hX, hXu, hXt⟩ := exists_framingField hφ hp hend hδ hup
  obtain ⟨η, hη, hη1, hsupp, hone⟩ := exists_boxFraction hφ hδ
  set Y : ∀ p : S × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p := fun p =>
    mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ (boxInv φ p) (X (boxInv φ p)) with hY
  have hsupp' : tsupport η ⊆ φ '' {q | 0 ≤ q 0} := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hsupp hp
    have : δ / 4 ≤ q 0 := hq
    exact ⟨q, by
      show 0 ≤ q 0
      linarith, rfl⟩
  have hYc : ContinuousOn (fun p => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) × ℝ) p (Y p))
      (range φ) := by
    have h1 : ContinuousOn (boxInv φ) (range φ) := fun p hp =>
      (hφ.contMDiffAt_boxInv hp).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun p => (⟨boxInv φ p, X (boxInv φ p)⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (range φ) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp_continuousOn
        (h1.prodMk (hX.continuous.comp_continuousOn h1))
    refine ((hφ.isLocalDiffeomorph.contMDiff.continuous_tangentMap
      (by simp)).comp_continuousOn h2).congr fun p hp => ?_
    exact tangentBundle_ext (hφ.apply_boxInv hp).symm rfl
  have hYX : ∀ p ∈ range φ, boxVec φ ⟨p, Y p⟩ = X (boxInv φ p) := by
    rintro _ ⟨q, rfl⟩
    have h1 : ∀ z, z = q → boxVec φ ⟨φ q, mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ z (X z)⟩ =
        X z := by
      rintro _ rfl
      exact hφ.boxVec_mfderiv _ _
    exact h1 _ (hφ.boxInv_apply q)
  have hturn : ∀ κ, IsTurnable η Y (strandCurve c e κ) (strandTimes κ) := by
    intro κ t ht h0 r hr
    have hB := hsupp' (subset_tsupport _ h0)
    have h := hXt κ t ht hB r hr
    rw [← hYX _ (image_subset_range _ _ hB)] at h
    exact hφ.linearIndependent_of_boxVec (image_subset_range _ _ hB) h
  obtain ⟨W', hfr', hvx', hst', hdef⟩ := exists_deformation_turnFraming hp hfr hvx hst
    hφ.isOpen_range hYc hη hη1 (hsupp'.trans (image_subset_range _ _))
    (fun x => by
      by_contra h
      exact hend x (hsupp' (subset_tsupport _ h)))
    (fun i => hturn (Sum.inl i)) fun j => hturn (Sum.inr j)
  have hstrand : ∀ κ, strandCurve (fun i t => turnFraming η Y (c i t))
      (fun j t => turnFraming η Y (e j t)) κ = fun t => turnFraming η Y (strandCurve c e κ t) := by
    rintro (i | j) <;> rfl
  have hmem' : ∀ x, x ∈ W'.frames ↔ ∃ κ, ∃ t ∈ strandTimes κ,
      x ∈ framedPointsAt (fun t => turnFraming η Y (strandCurve c e κ t)) (strandTimes κ) t := by
    intro x
    rw [hfr', mem_webFrames_iff_exists_strand]
    simp only [hstrand, framedPoints_eq_iUnion, mem_iUnion, exists_prop]
  have hmem : ∀ x, x ∈ W.frames ↔ ∃ κ, ∃ t ∈ strandTimes κ,
      x ∈ framedPointsAt (strandCurve c e κ) (strandTimes κ) t := by
    intro x
    rw [hfr, mem_webFrames_iff_exists_strand]
    simp only [framedPoints_eq_iUnion, mem_iUnion, exists_prop]
  -- the framing near the bottom
  have hlow : ∀ κ, ∀ t ∈ strandTimes κ, ∀ q, φ q = (strandCurve c e κ t).proj → 0 ≤ q 0 →
      q 0 ≤ δ / 2 → HasFraming φ (strandPair c e κ t) upVector := fun κ t ht q hq h0 h1 =>
    hup _ (strandPair_mem_webFrames κ ht) ⟨q, ⟨h0, by linarith⟩, hq⟩
  refine ⟨X, W', hX, hXu, hdef, hvx', hst', ?_, ?_, ?_⟩
  · ext p
    rw [FramedWeb.carrier, FramedWeb.carrier, hfr', hfr, mem_fst_webFrames_iff,
      mem_fst_webFrames_iff]
    exact Iff.rfl
  · have key : ∀ κ, ∀ t ∈ strandTimes κ, (strandCurve c e κ t).proj ∉ φ '' {q | δ / 2 < q 0} →
        framedPointsAt (fun t => turnFraming η Y (strandCurve c e κ t)) (strandTimes κ) t =
          framedPointsAt (strandCurve c e κ) (strandTimes κ) t := by
      intro κ t ht hB
      by_cases h0 : η (strandCurve c e κ t).proj = 0
      · refine framedPointsAt_eq_of_framing (b := 1) (r := 0) one_pos ?_
        rw [h0]
        simp
      · obtain ⟨q, hq, hqt⟩ := hsupp' (subset_tsupport _ h0)
        have hq1 : q 0 ≤ δ / 2 := not_lt.1 fun h1 => hB ⟨q, h1, hqt⟩
        obtain ⟨b, r, hb, h1⟩ := hlow κ t ht q hqt hq hq1
        have hr : (strandCurve c e κ t).proj ∈ range φ := ⟨q, hqt⟩
        rw [← hXu q hq1, ← hφ.boxInv_apply q, hqt, ← hYX _ hr] at h1
        have h2 := hφ.eq_of_boxVec_eq hr h1
        have hη0 := hη1 (strandCurve c e κ t).proj
        have key : ∀ {f y v : EuclideanSpace ℝ (Fin 2) × ℝ} (u : ℝ), f = b • y + r • v →
            (1 - u) • f + u • y = (1 - u + u / b) • f + (-(u / b * r)) • v := by
          rintro _ y v u rfl
          obtain ⟨z, rfl⟩ : ∃ z, u = z * b := ⟨u / b, (div_mul_cancel₀ u hb.ne').symm⟩
          rw [mul_div_cancel_right₀ z hb.ne']
          module
        refine framedPointsAt_eq_of_framing (b := 1 - η (strandCurve c e κ t).proj +
          η (strandCurve c e κ t).proj / b) ?_ (key _ h2)
        have := div_pos (lt_of_le_of_ne hη0.1 (Ne.symm h0)) hb
        linarith [hη0.2]
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      obtain ⟨κ, t, ht, hxt⟩ := (hmem' x).1 hx
      have hxp : x.1 = (strandCurve c e κ t).proj := by
        obtain ⟨a, b, r, -, -, rfl⟩ := hxt
        rfl
      exact ⟨(hmem x).2 ⟨κ, t, ht, (key κ t ht (hxp ▸ hxB)).subset hxt⟩, hxB⟩
    · rintro ⟨hx, hxB⟩
      obtain ⟨κ, t, ht, hxt⟩ := (hmem x).1 hx
      have hxp : x.1 = (strandCurve c e κ t).proj := by
        obtain ⟨a, b, r, -, -, rfl⟩ := hxt
        rfl
      exact ⟨(hmem' x).2 ⟨κ, t, ht, (key κ t ht (hxp ▸ hxB)).superset hxt⟩, hxB⟩
  · intro x hx hB
    obtain ⟨κ, t, ht, a, b, r, ha, hb, rfl⟩ := (hmem' x).1 hx
    obtain ⟨q, hq, hqt⟩ := hB
    have hq' : φ q = (strandCurve c e κ t).proj := hqt
    have hr : (strandCurve c e κ t).proj ∈ range φ := ⟨q, hq'⟩
    obtain ⟨β, ρ, hβ, h1⟩ : ∃ β ρ : ℝ, 0 < β ∧
        boxVec φ (turnFraming η Y (strandCurve c e κ t)) =
          β • X (boxInv φ (strandCurve c e κ t).proj) + ρ • boxVec φ
            ⟨(strandCurve c e κ t).proj, curveVelocity (strandCurve c e κ) (strandTimes κ) t⟩ := by
      have h1 : boxVec φ (turnFraming η Y (strandCurve c e κ t)) =
          (1 - η (strandCurve c e κ t).proj) • boxVec φ ⟨(strandPair c e κ t).1,
            (strandPair c e κ t).2.2⟩ + η (strandCurve c e κ t).proj •
              X (boxInv φ (strandCurve c e κ t).proj) := by
        rw [← hYX _ hr]
        exact IsBoxCoord.boxVec_add_smul _ _ _ _
      rcases le_or_gt (δ / 2) (q 0) with h2 | h2
      · have h3 : η (strandCurve c e κ t).proj = 1 := by
          rw [← hq']
          exact hone q h2
        exact ⟨1, 0, one_pos, by rw [h1, h3]; simp⟩
      · obtain ⟨b', r', hb', h3⟩ := hlow κ t ht q hq' hq h2.le
        have h4 : X (boxInv φ (strandCurve c e κ t).proj) = upVector := by
          rw [← hq', hφ.boxInv_apply]
          exact hXu q h2.le
        have hη0 := hη1 (strandCurve c e κ t).proj
        refine ⟨(1 - η (strandCurve c e κ t).proj) * b' + η (strandCurve c e κ t).proj,
          (1 - η (strandCurve c e κ t).proj) * r', ?_, ?_⟩
        · rcases hη0.1.eq_or_lt with h5 | h5
          · rw [← h5]
            simpa using hb'
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hη0.2]) hb'.le) h5
        · rw [h1, h3, h4, smul_add, smul_smul, smul_smul, add_smul]
          exact add_right_comm _ _ _
    have h2 : boxVec φ ⟨(strandCurve c e κ t).proj,
        b • (show EuclideanSpace ℝ (Fin 2) × ℝ from (turnFraming η Y (strandCurve c e κ t)).2) +
          r • (show EuclideanSpace ℝ (Fin 2) × ℝ from
            curveVelocity (strandCurve c e κ) (strandTimes κ) t)⟩ =
        b • boxVec φ (turnFraming η Y (strandCurve c e κ t)) + r • boxVec φ
          ⟨(strandCurve c e κ t).proj, curveVelocity (strandCurve c e κ) (strandTimes κ) t⟩ :=
      IsBoxCoord.boxVec_add_smul _ _ _ _
    have h3 : boxVec φ ⟨(strandCurve c e κ t).proj,
        a • curveVelocity (strandCurve c e κ) (strandTimes κ) t⟩ = a • boxVec φ
          ⟨(strandCurve c e κ t).proj, curveVelocity (strandCurve c e κ) (strandTimes κ) t⟩ :=
      IsBoxCoord.boxVec_smul _ _
    refine ⟨b * β, (b * ρ + r) / a, mul_pos hb hβ, ?_⟩
    refine h2.trans ?_
    rw [h1]
    refine Eq.trans ?_ (congrArg (fun z => (b * β) • X (boxInv φ (strandCurve c e κ t).proj) +
      ((b * ρ + r) / a) • z) h3.symm)
    simp only [smul_smul, div_mul_cancel₀ _ ha.ne']
    module

end FurtherTheorems.SLnInjective
