/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Pieces
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The classes of an invariant field of projections

Let `E` be a continuous invariant field of self-adjoint compact projections on the frames of a
twisting `τ`.  A function vanishing at infinity on the base, seen as a section of a twisting `σ`
with Hilbert space `ℂ`, times `E` is a section of `τ`.  This gives maps from the suspended groups
of the parts for `σ` to those for `τ`, which commute with pull-backs, extensions by zero and the
boundaries of cuts.  For a field of lines of one weight it is the class of that weight.

## Main definitions

* `KTheory.CompactOperatorBundle.IsInvariantProjection`: the fields of projections.
* `KTheory.CompactOperatorBundle.IsInvariantProjection.lineHom`: the map of sections.
* `KTheory.CompactOperatorBundle.IsInvariantProjection.lineK`: the map of the groups of parts.

## Main results

* `KTheory.CompactOperatorBundle.IsInvariantProjection.lineK_pullK`,
  `lineK_pushK`, `lineK_boundary`: naturality.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X X' H P P' Q Q' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction G Q']

/-- An invariant continuous field of self-adjoint compact projections on the frames of `τ`. -/
structure IsInvariantProjection (τ : CompactOperatorBundle G X H P) (E : P → H →L[ℂ] H) :
    Prop where
  continuous : Continuous E
  isCompactOperator : ∀ p, IsCompactOperator (E p)
  map_act : ∀ p (u : unitary (H →L[ℂ] H)), E (τ.act p u) = star (u : H →L[ℂ] H) * E p * u
  map_smul : ∀ (g : G) p, E (g • p) = E p
  isStarProjection : ∀ p, IsStarProjection (E p)

variable (σ : CompactOperatorBundle G X ℂ Q) {τ : CompactOperatorBundle G X H P}
  {σ' : CompactOperatorBundle G X' ℂ Q'} {τ' : CompactOperatorBundle G X' H P'}
  {E : P → H →L[ℂ] H} {E' : P' → H →L[ℂ] H}

/-- The number by which a section of a twisting with Hilbert space `ℂ` multiplies over a point. -/
def lineValue (s : σ.Sections) (x : X) : ℂ :=
  s (Function.surjInv σ.surjective_proj x) 1

theorem lineValue_proj (s : σ.Sections) (q : Q) : σ.lineValue s (σ.proj q) = s q 1 := by
  obtain ⟨u, hu⟩ :=
    σ.exists_act_eq q _ (Function.surjInv_eq σ.surjective_proj (σ.proj q)).symm
  rw [lineValue, ← hu, s.isSection.2.2.1]
  have hc : ∀ T T' : ℂ →L[ℂ] ℂ, T * T' = T' * T := fun T T' => by
    refine ContinuousLinearMap.ext_ring ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_one (T' 1), ← smul_eq_mul, map_smul,
      ← mul_one (T 1), ← smul_eq_mul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hc (star _) _, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

theorem continuous_lineValue (s : σ.Sections) : Continuous (σ.lineValue s) :=
  σ.isOpenQuotientMap_proj.continuous_comp_iff.mp
    ((s.isSection.1.clm_apply continuous_const).congr fun q => (σ.lineValue_proj s q).symm)

theorem lineValue_mul (s t : σ.Sections) (x : X) :
    σ.lineValue (s * t) x = σ.lineValue s x * σ.lineValue t x := by
  simp only [lineValue, Sections.mul_apply, mul_apply_eq_comp]
  conv_lhs => rw [← mul_one (t _ 1), ← smul_eq_mul, map_smul]
  rw [smul_eq_mul, mul_comm]

namespace IsInvariantProjection

variable {σ} (hE : τ.IsInvariantProjection E)
include hE

theorem norm_le_one (p : P) : ‖E p‖ ≤ 1 :=
  (hE.isStarProjection p).norm_le

/-- **The function of a section times the field**, as a map of sections. -/
def lineHom (σ : CompactOperatorBundle G X ℂ Q) : σ.Sections →ₙₐ[ℂ] τ.Sections where
  toFun s := Sections.mk (fun p => σ.lineValue s (τ.proj p) • E p)
    ⟨((σ.continuous_lineValue s).comp τ.continuous_proj).smul hE.continuous,
      fun p => (hE.isCompactOperator p).smul _,
      fun p u => by
        simp only [τ.proj_act, hE.map_act, mul_smul_comm, smul_mul_assoc],
      fun ε hε => by
        obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 ε hε
        refine ⟨K, hK, fun p hp => ?_⟩
        refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_smul_le _ _) (lt_of_le_of_lt
          (mul_le_of_le_one_right (norm_nonneg _) (hE.norm_le_one p)) ?_)
        refine lt_of_le_of_lt ?_ (hout (Function.surjInv σ.surjective_proj (τ.proj p))
          (by rwa [Function.surjInv_eq σ.surjective_proj]))
        exact ((s _).le_opNorm 1).trans_eq (by rw [norm_one, mul_one])⟩
  map_smul' c s := Sections.ext fun p => by
    simp [lineValue, smul_smul]
  map_zero' := Sections.ext fun p => by simp [lineValue]
  map_add' s t := Sections.ext fun p => by simp [lineValue, add_smul]
  map_mul' s t := Sections.ext fun p => by
    show σ.lineValue (s * t) (τ.proj p) • E p =
      (σ.lineValue s (τ.proj p) • E p) * (σ.lineValue t (τ.proj p) • E p)
    rw [lineValue_mul, smul_mul_smul_comm, (hE.isStarProjection p).isIdempotentElem.eq]

@[simp]
theorem lineHom_apply (s : σ.Sections) (p : P) :
    hE.lineHom σ s p = σ.lineValue s (τ.proj p) • E p := rfl

theorem continuous_lineHom : Continuous (hE.lineHom σ) :=
  AddMonoidHomClass.continuous_of_bound (hE.lineHom σ) 1 fun s => by
    refine (Sections.norm_le (by positivity)).2 fun p => ?_
    rw [one_mul, lineHom_apply]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hE.norm_le_one p)).trans ?_)
    exact ((s _).le_opNorm 1).trans (by rw [norm_one, mul_one]; exact s.norm_apply_le _)

theorem isEquivariant_lineHom [IsTopologicalGroup G] [CompactSpace G] :
    σ.sectionsAction.IsEquivariant τ.sectionsAction (hE.lineHom σ) := fun g s =>
  Sections.ext fun p => by
    show σ.lineValue (σ.sectionsTranslate g s) (τ.proj p) • E p =
      σ.lineValue s (τ.proj (g⁻¹ • p)) • E (g⁻¹ • p)
    obtain ⟨q, hq⟩ := σ.surjective_proj (τ.proj p)
    rw [hE.map_smul, τ.proj_smul, ← hq, ← σ.proj_smul, σ.lineValue_proj, σ.lineValue_proj,
      sectionsTranslate_apply]

/-- The field over an invariant part. -/
theorem restrict (S : SubMulAction G X) :
    (τ.restrict S).IsInvariantProjection fun p => E p.1 :=
  ⟨hE.continuous.comp continuous_subtype_val, fun p => hE.isCompactOperator p.1,
    fun p => hE.map_act p.1, fun g p => hE.map_smul g p.1, fun p => hE.isStarProjection p.1⟩

variable (σ) [IsTopologicalGroup G] [CompactSpace G]

/-- **The map of the suspended groups of a part given by the field.** -/
def lineK (S : SubMulAction G X) (j : ℕ) : σ.PartK S j →+ τ.PartK S j :=
  AlgAction.k0Map (mapValues _ ((hE.restrict S).lineHom (σ.restrict S))
    (hE.restrict S).continuous_lineHom) ((hE.restrict S).isEquivariant_lineHom.mapValues _)

variable (hE' : τ'.IsInvariantProjection E') {σ} {f : X' → X} {F₀ : Q' → Q} {F : P' → P}
  (hb₀ : IsBundleMap σ' σ f F₀) (hb : IsBundleMap τ' τ f F) (hEF : ∀ p, E (F p) = E' p)
  {S' : SubMulAction G X'} {S : SubMulAction G X}
include hE' hEF

/-- **The map of a field commutes with pull-backs.** -/
theorem lineK_pullK (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S)) (j : ℕ)
    (x : σ.PartK S j) :
    hb.pullK h hp j (hE.lineK σ S j x) = hE'.lineK σ' S' j (hb₀.pullK h hp j x) := by
  delta lineK IsBundleMap.pullK
  refine (AlgAction.k0Map_k0Map _ _ x).trans (Eq.trans (AlgAction.k0Map_congr _ _ (fun φ =>
    ZeroAtInftyContinuousMap.ext fun y => Sections.ext (τ := τ'.restrict S') fun p => ?_) x)
    (AlgAction.k0Map_k0Map _ _ x).symm)
  show (σ.restrict S).lineValue (φ y) ⟨τ.proj (F p.1), _⟩ • E (F p.1) =
    (σ'.restrict S').lineValue ((hb₀.restrictParts h).pullback hp (φ y)) ⟨τ'.proj p.1, p.2⟩ •
      E' p.1
  obtain ⟨q, hq⟩ := (σ'.restrict S').surjective_proj ⟨τ'.proj p.1, p.2⟩
  rw [hEF, ← hq, lineValue_proj]
  have h2 : (σ.restrict S).proj ⟨F₀ q.1, show σ.proj (F₀ q.1) ∈ (S : Set X) by
      rw [hb₀.proj_map]; exact h q.2⟩ = ⟨τ.proj (F p.1), show τ.proj (F p.1) ∈ (S : Set X) by
      rw [hb.proj_map]; exact h p.2⟩ := Subtype.ext <| by
    show σ.proj (F₀ q.1) = τ.proj (F p.1)
    rw [hb₀.proj_map, hb.proj_map]
    exact congrArg f (congrArg Subtype.val hq)
  rw [← h2, lineValue_proj]
  rfl

/-- **The map of a field commutes with extensions by zero.** -/
theorem lineK_pushK [T2Space X] (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f S' S)) (j : ℕ) (x : σ'.PartK S' j) :
    hb.pushK h ho j (hE'.lineK σ' S' j x) = hE.lineK σ S j (hb₀.pushK h ho j x) := by
  delta lineK IsBundleMap.pushK
  refine (AlgAction.k0Map_k0Map _ _ x).trans (Eq.trans (AlgAction.k0Map_congr _ _ (fun φ =>
    ZeroAtInftyContinuousMap.ext fun y => Sections.ext (τ := τ.restrict S) fun p => ?_) x)
    (AlgAction.k0Map_k0Map _ _ x).symm)
  show (hb.restrictParts h).extend ho ((hE'.restrict S').lineHom (σ'.restrict S') (φ y)) p =
    (σ.restrict S).lineValue ((hb₀.restrictParts h).extend ho (φ y)) ⟨τ.proj p.1, p.2⟩ • E p.1
  obtain ⟨q, hq⟩ := (σ.restrict S).surjective_proj ⟨τ.proj p.1, p.2⟩
  rw [← hq, lineValue_proj]
  by_cases hp : (τ.restrict S).proj p ∈ Set.range (h.restrict f S' S)
  · obtain ⟨p', rfl⟩ := (hb.restrictParts h).exists_map_eq hp
    obtain ⟨q', rfl⟩ := (hb₀.restrictParts h).exists_map_eq
      (show (σ.restrict S).proj q ∈ Set.range (h.restrict f S' S) from hq ▸ hp)
    rw [(hb.restrictParts h).extend_apply_map, (hb₀.restrictParts h).extend_apply_map,
      lineHom_apply, hEF]
    have h2 : (τ'.restrict S').proj p' = (σ'.restrict S').proj q' := ho.injective <| by
      rw [← (hb.restrictParts h).proj_map, ← (hb₀.restrictParts h).proj_map]
      exact hq.symm
    rw [h2, lineValue_proj]
  · rw [(hb.restrictParts h).extend_apply_of_not_mem ho _ hp,
      (hb₀.restrictParts h).extend_apply_of_not_mem ho _ (hq ▸ hp)]
    simp

omit hE' hEF

/-- **The map of a field commutes with the boundaries of cuts.** -/
theorem lineK_boundary [T2Space X] {O U C : SubMulAction G X} [LocallyCompactSpace U]
    (hc : IsCut O U C) (j : ℕ) (x : σ.PartK C (j + 1)) :
    hE.lineK σ O j (hc.boundary j x) = hc.boundary j (hE.lineK σ C (j + 1) x) := by
  have kO := (σ.isBundleMap_id).restrictParts (S := U) (S' := O) (h := hc.left_subset)
  have iO := (τ.isBundleMap_id).restrictParts (S := U) (S' := O) (h := hc.left_subset)
  delta IsCut.boundary lineK
  refine (hc.isExtension σ).suspendedBoundary_natural (hc.isExtension τ)
    (hE.restrict O).isEquivariant_lineHom (hE.restrict U).isEquivariant_lineHom
    (hE.restrict C).isEquivariant_lineHom (hE.restrict O).continuous_lineHom
    (hE.restrict U).continuous_lineHom (hE.restrict C).continuous_lineHom
    (fun s => Sections.ext fun p => ?_) (fun s => Sections.ext fun p => ?_) j x
  · obtain ⟨q, hq⟩ := (σ.restrict U).surjective_proj ⟨τ.proj p.1, p.2⟩
    show (σ.restrict U).lineValue (kO.extend hc.isOpenEmbedding s) ⟨τ.proj p.1, p.2⟩ • E p.1 =
      iO.extend hc.isOpenEmbedding ((hE.restrict O).lineHom (σ.restrict O) s) p
    rw [← hq, lineValue_proj]
    by_cases hp : τ.proj p.1 ∈ (O : Set X)
    · have hqO : σ.proj q.1 ∈ (O : Set X) :=
        (show σ.proj q.1 = τ.proj p.1 from congrArg Subtype.val hq).symm ▸ hp
      refine (congrArg (fun T => (T : ℂ →L[ℂ] ℂ) 1 • E p.1)
        (kO.extend_apply_map hc.isOpenEmbedding s ⟨q.1, hqO⟩)).trans ?_
      refine Eq.trans ?_ (iO.extend_apply_map hc.isOpenEmbedding _ ⟨p.1, hp⟩).symm
      rw [lineHom_apply, show (τ.restrict O).proj ⟨p.1, hp⟩ = (σ.restrict O).proj ⟨q.1, hqO⟩
        from Subtype.ext (show τ.proj p.1 = σ.proj q.1 from
          (congrArg Subtype.val hq).symm), lineValue_proj]
    · refine Eq.trans ?_ (iO.extend_apply_of_not_mem hc.isOpenEmbedding _ ?_).symm
      · refine (congrArg (fun T => (T : ℂ →L[ℂ] ℂ) 1 • E p.1)
          (kO.extend_apply_of_not_mem hc.isOpenEmbedding s ?_)).trans (by simp)
        rintro ⟨z, hz⟩
        exact hp ((show z.1 = τ.proj p.1 from congrArg Subtype.val (hz.trans hq)) ▸ z.2)
      · rintro ⟨z, hz⟩
        exact hp ((show z.1 = τ.proj p.1 from congrArg Subtype.val hz) ▸ z.2)
  · obtain ⟨q, hq⟩ := (σ.restrict C).surjective_proj ⟨τ.proj p.1, p.2⟩
    show (σ.restrict C).lineValue _ ⟨τ.proj p.1, p.2⟩ • E p.1 =
      (σ.restrict U).lineValue s ⟨τ.proj p.1, hc.right_subset p.2⟩ • E p.1
    rw [← hq, lineValue_proj]
    refine congrArg (fun c : ℂ => c • E p.1) ?_
    exact ((σ.restrict U).lineValue_proj s ⟨q.1, hc.right_subset q.2⟩).symm.trans
      (congrArg ((σ.restrict U).lineValue s) (Subtype.ext
        (show σ.proj q.1 = τ.proj p.1 from congrArg Subtype.val hq)))

end IsInvariantProjection

end KTheory.CompactOperatorBundle
