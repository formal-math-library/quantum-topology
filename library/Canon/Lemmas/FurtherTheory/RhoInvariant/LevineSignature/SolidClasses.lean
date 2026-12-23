/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Collapse
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.ComplexCochain
import Canon.Lemmas.TopologicalTheories.Rank.Base.LocalClass
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Fold
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.PartialPullback
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar

/-!
# Folded classes on the solid times the circle

The fold of the open seam extends to a map from a part of the solid times the circle: a point under
the surface at depth `d` over the point `arcPoint s` of the circle goes to the height `|s| - d`.  So
a class with compact support in the seam of positive heights pulls back to a class of the solid
times the circle, and the cocycle of the collapse twists it by the generator at negative heights.

## Main definitions and results

* `FurtherTheory.RhoInvariant.arcHeight`: the height of a point of the circle.
* `FurtherTheory.RhoInvariant.solidSupport b C`: the points that go to `C`.
* `FurtherTheory.RhoInvariant.exists_solidClass`: the class.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature
open FarTopology FarTopology.Rank.Base TopologicalFour.InfiniteRank
open Knot.SliceBoundary (arcPoint re_arcPoint re_arcPoint_ge exists_arcPoint)
open Surface (StandardCut.carrier StandardCut.level)
open Manifold3 (smoothHandlebody)

noncomputable section

namespace FurtherTheory.RhoInvariant

/-! ### The height of a point of the circle -/

/-- The height of a point of the circle: the distance `|s|` from the middle at the point
`arcPoint s` of the arc, and one off the arc. -/
def arcHeight : C(Circle, ℝ) :=
  ⟨fun w => √((max (w : ℂ).re (1 / √2))⁻¹ ^ 2 - 1), by
    have h : ∀ w : Circle, max (w : ℂ).re (1 / √2) ≠ 0 := fun w =>
      (lt_max_of_lt_right (by positivity)).ne'
    have h1 : Continuous fun w : Circle => max (w : ℂ).re (1 / √2) := by fun_prop
    exact (((h1.inv₀ h).pow 2).sub continuous_const).sqrt⟩

/-- The height on the arc. -/
theorem arcHeight_arcPoint {s : ℝ} (hs : |s| ≤ 1) : arcHeight (arcPoint s) = |s| := by
  show √((max (arcPoint s : ℂ).re (1 / √2))⁻¹ ^ 2 - 1) = |s|
  rw [max_eq_left (re_arcPoint_ge ⟨s, abs_le.1 hs⟩), re_arcPoint, one_div, inv_inv,
    Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq_eq_abs]

/-- The points of height less than one are on the arc. -/
theorem exists_arcPoint_eq {w : Circle} (h : arcHeight w < 1) :
    ∃ s : ℝ, |s| < 1 ∧ arcPoint s = w := by
  by_cases hw : 1 / √2 ≤ (w : ℂ).re
  · obtain ⟨s, rfl⟩ := exists_arcPoint hw
    exact ⟨s, by rwa [arcHeight_arcPoint (abs_le.2 s.2)] at h, rfl⟩
  · refine absurd h (not_lt.2 ?_)
    show 1 ≤ √((max (w : ℂ).re (1 / √2))⁻¹ ^ 2 - 1)
    rw [max_eq_right (not_le.1 hw).le, one_div, inv_inv, Real.sq_sqrt (by positivity)]
    norm_num

/-- The height is at most one. -/
theorem arcHeight_le_one (w : Circle) : arcHeight w ≤ 1 := by
  by_contra h
  refine h (Real.sqrt_le_one.2 ?_)
  have h1 : 1 / √2 ≤ max (w : ℂ).re (1 / √2) := le_max_right _ _
  have h2 : (max (w : ℂ).re (1 / √2))⁻¹ ≤ √2 := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) h1) (by positivity), ← one_div]
    exact h1
  have h3 : (max (w : ℂ).re (1 / √2))⁻¹ ^ 2 ≤ √2 ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by positivity) h1)) h2 2
  rw [Real.sq_sqrt (by positivity)] at h3
  linarith

/-- The height of the middle. -/
theorem arcHeight_one : arcHeight 1 = 0 := by
  have h : arcPoint 0 = 1 := by rw [arcPoint, Real.arctan_zero, Circle.exp_zero]
  rw [← h, arcHeight_arcPoint (by simp), abs_zero]

/-! ### The collar of the surface -/

variable {g : ℕ}

/-- A collar of the standard surface in space whose points of the solid are those of non-positive
time. -/
structure IsStandardCollar (b : C(ℝ × Surface.standard g, EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding b
  /-- It starts at the surface. -/
  zero : ∀ y, b (0, y) = y
  /-- The points of the solid. -/
  mem_iff : ∀ p, b p ∈ smoothHandlebody g ↔ p.1 ≤ 0

/-- The standard surface has a collar. -/
theorem exists_isStandardCollar (g : ℕ) :
    ∃ b : C(ℝ × Surface.standard g, EuclideanSpace ℝ (Fin 3)), IsStandardCollar b := by
  obtain ⟨b, hb, hinj, -, h0, hH⟩ :=
    Manifold3.GenusBound.exists_standardCollar g isOpen_univ (subset_univ _)
  have hl : IsLocalDiffeomorph _ _ _ b := hb
  exact ⟨⟨b, hl.contMDiff.continuous⟩, hl.isLocalHomeomorph.isOpenEmbedding_of_injective hinj,
    h0, hH⟩

variable (b : C(ℝ × Surface.standard g, EuclideanSpace ℝ (Fin 3)))

/-- The part of the collar in the solid, times the circle, that goes to the open seam of positive
heights. -/
def solidDomain : Set ((b ⁻¹' smoothHandlebody g) × Circle) :=
  {p | (p.1.1.2 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
    arcHeight p.2 + p.1.1.1 ∈ Ioo (0 : ℝ) 1}

/-- The domain of the fold in the solid times the circle. -/
def solidChart : C(solidDomain b, smoothHandlebody g × Circle) :=
  ⟨fun p => (⟨b p.1.1.1, p.1.1.2⟩, p.1.2), by fun_prop⟩

/-- The fold of the solid times the circle. -/
def solidFold : C(solidDomain b, seamInterior g) :=
  ⟨fun p => ⟨(⟨p.1.1.1.2, p.1.1.1.2.2, p.2.1.le⟩, arcHeight p.1.2 + p.1.1.1.1), p.2.1,
    by linarith [p.2.2.1], p.2.2.2⟩, by fun_prop⟩

/-- The points of the solid times the circle that go to a set. -/
def solidSupport (C : Set (StandardCut.carrier g × ℝ)) : Set (smoothHandlebody g × Circle) :=
  {x | ∃ (r : ℝ) (y : StandardCut.carrier g), b (r, ⟨y, y.2.1⟩) = x.1 ∧
    (y, arcHeight x.2 + r) ∈ C}

variable {b} {C D : Set (StandardCut.carrier g × ℝ)}

/-- The domain is openly embedded. -/
theorem isOpenEmbedding_solidChart (hb : IsStandardCollar b) : IsOpenEmbedding (solidChart b) := by
  have h1 : IsOpenEmbedding
      (Prod.map ((smoothHandlebody g).restrictPreimage b) (id : Circle → Circle)) :=
    (hb.isOpenEmbedding.restrictPreimage (smoothHandlebody g)).prodMap IsOpenEmbedding.id
  have h2 : IsOpen (solidDomain b) := by
    have h3 : Continuous fun p : (b ⁻¹' smoothHandlebody g) × Circle =>
        (p.1.1.2 : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
    have h4 : Continuous fun p : (b ⁻¹' smoothHandlebody g) × Circle =>
        arcHeight p.2 + p.1.1.1 := by fun_prop
    exact (isOpen_lt h3 continuous_const).inter (isOpen_Ioo.preimage h4)
  exact h1.comp h2.isOpenEmbedding_subtypeVal

/-- A collar is injective. -/
theorem IsStandardCollar.eq_and_eq (hb : IsStandardCollar b) {r s : ℝ} {x y : Surface.standard g}
    (h : b (r, x) = b (s, y)) : r = s ∧ (x : EuclideanSpace ℝ (Fin 3)) = y := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb.isOpenEmbedding.injective h)
  have h3 : x = y := h2
  exact ⟨h1, congrArg Subtype.val h3⟩

/-- The support of a compact set is closed. -/
theorem isClosed_solidSupport (hb : IsStandardCollar b) (hC : IsCompact C)
    (hC0 : ∀ y ∈ C, 0 ≤ y.2) : IsClosed (solidSupport b C) := by
  have : CompactSpace (StandardCut.carrier g) :=
    (Surface.StandardCut.isOfType_carrier g).compactSpace
  let A : Set ((ℝ × StandardCut.carrier g) × Circle) :=
    {p | p.1.1 ∈ Icc (-1) 0 ∧ (p.1.2, arcHeight p.2 + p.1.1) ∈ C}
  have hA : IsCompact A :=
    ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ).of_isClosed_subset
      ((isClosed_Icc.preimage (by fun_prop)).inter (hC.isClosed.preimage (by fun_prop)))
      fun p hp => ⟨⟨hp.1, mem_univ _⟩, mem_univ _⟩
  let f : (ℝ × StandardCut.carrier g) × Circle → EuclideanSpace ℝ (Fin 3) × Circle :=
    fun p => (b (p.1.1, ⟨p.1.2, p.1.2.2.1⟩), p.2)
  have h : solidSupport b C =
      (fun x : smoothHandlebody g × Circle => ((x.1 : EuclideanSpace ℝ (Fin 3)), x.2)) ⁻¹'
        (f '' A) := by
    ext x
    constructor
    · rintro ⟨r, y, h1, h2⟩
      refine ⟨((r, y), x.2), ⟨⟨?_, (hb.mem_iff _).1 (h1 ▸ x.1.2)⟩, h2⟩, Prod.ext h1 rfl⟩
      have h3 : 0 ≤ arcHeight x.2 + r := hC0 _ h2
      linarith [arcHeight_le_one x.2]
    · rintro ⟨⟨⟨r, y⟩, w⟩, ⟨-, h2⟩, h⟩
      obtain ⟨h1, h3⟩ := Prod.ext_iff.1 h
      exact ⟨r, y, h1, (show w = x.2 from h3) ▸ h2⟩
  rw [h]
  exact (hA.image (by fun_prop)).isClosed.preimage (by fun_prop)

/-- The points of the band in a support. -/
theorem bandSolid_mem_solidSupport (hb : IsStandardCollar b) (y : StandardCut.carrier g × ℝ) :
    bandSolid g y ∈ solidSupport b C ↔ (y.1, arcHeight (arcPoint y.2)) ∈ C := by
  constructor
  · rintro ⟨r, x, h1, h2⟩
    have h3 : b (r, ⟨x, x.2.1⟩) = b (0, ⟨y.1, y.1.2.1⟩) := h1.trans (hb.zero ⟨y.1, _⟩).symm
    obtain ⟨h4, h5⟩ := hb.eq_and_eq h3
    rw [show x = y.1 from Subtype.ext h5, h4, add_zero] at h2
    exact h2
  · exact fun h => ⟨0, y.1, hb.zero _, by rwa [add_zero]⟩

/-- Supports are admissible. -/
theorem isAdmissible_solidSupport (hb : IsStandardCollar b) (hC : IsCompact C)
    (hC' : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
      y.2 ∈ Ioo (0 : ℝ) 1) : IsAdmissible (solidSupport b C) := by
  refine ⟨isClosed_solidSupport hb hC fun y hy => (hC' y hy).2.1.le, ?_⟩
  rintro x ⟨r, y, h1, h2⟩ hx
  have h3 : b (r, ⟨y, y.2.1⟩) = b (0, ⟨x.1, hx⟩) := h1.trans (hb.zero ⟨x.1, hx⟩).symm
  obtain ⟨h4, h5⟩ := hb.eq_and_eq h3
  have h6 := hC' _ h2
  rw [h4, add_zero] at h6
  obtain ⟨s, hs, hsx⟩ := exists_arcPoint_eq h6.2.2
  exact ⟨(y, s), ⟨h6.1, abs_lt.1 hs⟩, Prod.ext (Subtype.ext h5) hsx⟩

/-- The open seam meets a support in the folded set. -/
theorem seamInterior_inter_solidSupport (hb : IsStandardCollar b)
    (hC : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
      y.2 ∈ Ioo (0 : ℝ) 1) :
    seamInterior g ∩ bandSolid g ⁻¹' solidSupport b C = folded C := by
  ext y
  rw [mem_inter_iff, mem_preimage, bandSolid_mem_solidSupport hb]
  constructor
  · rintro ⟨hy, h⟩
    rwa [arcHeight_arcPoint (abs_lt.2 hy.2).le] at h
  · intro h
    have h1 := hC _ h
    exact ⟨⟨h1.1, abs_lt.1 h1.2.2⟩, by rwa [arcHeight_arcPoint h1.2.2.le]⟩

/-- Disjoint sets have disjoint supports. -/
theorem disjoint_solidSupport (hb : IsStandardCollar b) (h : Disjoint C D) :
    Disjoint (solidSupport b C) (solidSupport b D) := by
  refine disjoint_left.2 ?_
  rintro x ⟨r, y, h1, h2⟩ ⟨s, z, h3, h4⟩
  obtain ⟨h5, h6⟩ := hb.eq_and_eq (h1.trans h3.symm)
  have h7 : y = z := Subtype.ext h6
  subst h5 h7
  exact disjoint_left.1 h h2 h4

/-- Off the middle of the seam the extension of the folded cocycle is the folded cocycle. -/
theorem extension_apply_of_ne (hb : IsStandardCollar b)
    {τ : singularCochain (smoothHandlebody g × Circle) ℂ 2}
    {v : singularCochain (seamInterior g) ℂ 2}
    (h : singularCochainMap ℂ ℂ 2 (solidChart b) τ = singularCochainMap ℂ ℂ 2 (solidFold b) v)
    {σ : (TopCat.toSSet.obj (TopCat.of (seamInterior g))) _⦋2⦌}
    (hσ : ∀ t, (toMap σ t).1.2 ≠ 0) :
    singularCochainMap ℂ ℂ 2 ((bandSolid g).restrict (seamInterior g)) τ σ =
      singularCochainMap ℂ ℂ 2 (seamFold g) v σ := by
  set Y : Set (seamInterior g) := {y | y.1.2 ≠ 0}
  have hY : ∀ y : Y, arcHeight (arcPoint y.1.1.2) + 0 = |y.1.1.2| := fun y => by
    rw [add_zero, arcHeight_arcPoint (abs_lt.2 y.1.2.2).le]
  let i : C(Y, solidDomain b) :=
    ⟨fun y => ⟨(⟨(0, ⟨y.1.1.1, y.1.1.1.2.1⟩), (hb.mem_iff _).2 le_rfl⟩, arcPoint y.1.1.2), y.1.2.1,
      by
      rw [hY]
      exact ⟨abs_pos.2 y.2, abs_lt.2 y.1.2.2⟩⟩, by
      have := Knot.SliceBoundary.continuous_arcPoint
      fun_prop⟩
  have e1 : ((bandSolid g).restrict (seamInterior g)).comp (subsetInclusion Y) =
      (solidChart b).comp i := by
    ext1 y
    exact Prod.ext (Subtype.ext (hb.zero ⟨y.1.1.1, y.1.1.1.2.1⟩).symm) rfl
  have e2 : (seamFold g).comp (subsetInclusion Y) = (solidFold b).comp i := by
    ext1 y
    exact Subtype.ext (Prod.ext rfl (hY y).symm)
  have key : singularCochainMap ℂ ℂ 2 (subsetInclusion Y)
      (singularCochainMap ℂ ℂ 2 ((bandSolid g).restrict (seamInterior g)) τ) =
        singularCochainMap ℂ ℂ 2 (subsetInclusion Y) (singularCochainMap ℂ ℂ 2 (seamFold g) v) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, e1, e2, singularCochainMap_comp, singularCochainMap_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, h]
  have h1 := congrFun key (restrictSimplex σ (S := Y) hσ)
  rw [← singularSimplexMap_restrictSimplex σ (S := Y) hσ]
  exact h1

/-- **The folded class of the solid times the circle.** -/
theorem exists_solidClass (hb : IsStandardCollar b) (hC : IsCompact C)
    (hC' : ∀ y ∈ C, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
      y.2 ∈ Ioo (0 : ℝ) 1) {v : singularCochain (seamInterior g) ℂ 2}
    (hv : singularCoboundary ℂ (seamInterior g) ℂ 2 v = 0)
    (hvC : IsVanishingOn v (Subtype.val ⁻¹' C)ᶜ) :
    ∃ x : singularCochain (smoothHandlebody g × Circle) (MonoidAlgebra ℂ (Multiplicative ℤ)) 2,
      equivariantCoboundary (pullCochain ContinuousMap.snd collapseCochain) x = 0 ∧
      IsVanishingOn x (solidSupport b C)ᶜ ∧
      ∃ 𝒰 : Set (Set (seamInterior g)), (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ ∧
        ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior g))) _⦋2⦌,
          (∃ U ∈ 𝒰, ∀ t, toMap σ t ∈ U) →
            pullCochain ((bandSolid g).restrict (seamInterior g)) x σ =
              MonoidAlgebra.single 1 (v σ) + MonoidAlgebra.single (Multiplicative.ofAdd (-1))
                (singularCochainMap ℂ ℂ 2 (seamFold g) v σ - v σ) := by
  have hK : IsClosed (solidSupport b C) :=
    isClosed_solidSupport hb hC fun y hy => (hC' y hy).2.1.le
  obtain ⟨τ, hτ, hτK, hτv⟩ := exists_extended_pullback (isOpenEmbedding_solidChart hb) hK
    (fun x ⟨r, y, h1, h2⟩ => ⟨⟨(⟨(r, ⟨y, y.2.1⟩), by
      rw [mem_preimage, h1]
      exact x.1.2⟩, x.2), hC' _ h2⟩, Prod.ext (Subtype.ext h1) rfl⟩)
    (solidFold b) hv hvC fun p hp => ⟨p.1.1.1.1, ⟨p.1.1.1.2, p.1.1.1.2.2, p.2.1.le⟩, rfl, hp⟩
  set U : Set (smoothHandlebody g × Circle) := {x | x.2 ≠ 1}
  have hU : IsOpen U := isOpen_ne.preimage continuous_snd
  have hKU : solidSupport b C ⊆ U := fun x ⟨r, y, h1, h2⟩ hx => by
    have h3 := (hb.mem_iff _).1 (h1.symm ▸ x.1.2)
    have h4 : 0 < arcHeight x.2 + r := (hC' _ h2).2.1
    rw [hx, arcHeight_one] at h4
    linarith
  obtain ⟨x, hx, hxτ⟩ := Rho.exists_cocycle_eq_single
    (a := pullCochain ContinuousMap.snd collapseCochain)
    (u := fun x : smoothHandlebody g × Circle => Multiplicative.ofAdd (-level x.2))
    (fun σ => isGroupCocycle_collapseCochain
      ((TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd)).app (Opposite.op ⦋2⦌) σ)) hU hK hKU
    (fun σ hσ => by
      rw [pullCochain_collapseCochain ContinuousMap.snd hσ, ← ofAdd_neg, ← ofAdd_add]
      exact congrArg _ ((by intros; ring : ∀ m n : ℤ, m - n = -n + - -m) _ _)) hτ hτK
  have hvfold : ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior g))) _⦋2⦌,
      (∀ t, (toMap σ t).1 ∉ folded C) → singularCochainMap ℂ ℂ 2 (seamFold g) v σ = 0 := fun σ hσ =>
    hvC _ fun t => hσ t
  have hxne : ∀ σ : (TopCat.toSSet.obj (TopCat.of (seamInterior g))) _⦋2⦌,
      (∀ t, (toMap σ t).1.2 ≠ 0) → pullCochain ((bandSolid g).restrict (seamInterior g)) x σ =
        MonoidAlgebra.single
          (Multiplicative.ofAdd (-level (arcPoint (toMap σ (stdSimplex.vertex 0)).1.2)))
          (singularCochainMap ℂ ℂ 2 (seamFold g) v σ) := fun σ hσ => by
    rw [← extension_apply_of_ne hb hτv hσ]
    exact hxτ _ (Or.inl fun t h => hσ t (Knot.SliceBoundary.arcPoint_injective
      (Eq.trans h (by rw [arcPoint, Real.arctan_zero, Circle.exp_zero]))))
  refine ⟨x, hx, fun σ hσ => by rw [hxτ σ (Or.inr hσ), hτK σ hσ, MonoidAlgebra.single_zero],
    {{y | 0 < y.1.2}, {y | y.1.2 < 0}, (Subtype.val ⁻¹' folded C)ᶜ}, ?_, ?_, ?_⟩
  · rintro V (rfl | rfl | rfl)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact ((isCompact_folded hC).isClosed.preimage continuous_subtype_val).isOpen_compl
  · refine eq_univ_of_forall fun y => ?_
    rcases lt_trichotomy y.1.2 0 with h | h | h
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · refine ⟨_, Or.inr (Or.inr rfl), fun hy => ?_⟩
      have := (hC' _ hy).2.1
      simp [h] at this
    · exact ⟨_, Or.inl rfl, h⟩
  · rintro σ ⟨V, rfl | rfl | rfl, hσ⟩
    · have h0 : ∀ t, 0 < (toMap σ t).1.2 := hσ
      have h1 : singularCochainMap ℂ ℂ 2 (seamFold g) v σ = v σ := congrArg v (ext_toMap fun t =>
        Subtype.ext (Prod.ext rfl (abs_of_pos (h0 t))))
      rw [hxne σ fun t => (h0 t).ne', h1, sub_self, MonoidAlgebra.single_zero, add_zero,
        level_arcPoint_of_pos (h0 _), neg_zero, ofAdd_zero]
    · have h0 : ∀ t, (toMap σ t).1.2 < 0 := hσ
      rw [hxne σ fun t => (h0 t).ne, level_arcPoint_of_neg (h0 _),
        hvC σ fun t h => (h0 t).not_gt (hC' _ h).2.1, sub_zero, MonoidAlgebra.single_zero, zero_add]
    · have h0 : ∀ t, (toMap σ t).1 ∉ folded C := hσ
      have h1 : v σ = 0 := hvC σ fun t h => h0 t (by
        show ((toMap σ t).1.1, |(toMap σ t).1.2|) ∈ C
        rwa [abs_of_pos (hC' _ h).2.1])
      have h2 : ∀ t, toMap ((TopCat.toSSet.map (TopCat.ofHom
          ((bandSolid g).restrict (seamInterior g)))).app (op ⦋2⦌) σ) t ∈ (solidSupport b C)ᶜ :=
        fun t h => h0 t ((seamInterior_inter_solidSupport hb hC').subset ⟨(toMap σ t).2, h⟩)
      rw [hvfold σ h0, h1, sub_zero, MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]
      exact (hxτ _ (Or.inr h2)).trans (by rw [hτK _ h2, MonoidAlgebra.single_zero])

end FurtherTheory.RhoInvariant
