/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Canon.Lemmas.KTheory.Sections.SkeletaRestrict

/-!
# The maximal torus as a space of its own group

The torus elements of a compact frame form a compact commutative subgroup, which fixes every
element of the torus under conjugation.  The coordinates map onto the torus by an open map that
identifies the points differing by lattice vectors.  A twisting for conjugation gives one over
the torus for this group; restriction to it and the translations by elements that normalise the
torus are maps of twistings along homomorphisms of the groups.

## Main definitions

* `LieStrata.IsCompactFrame.torusGroup`: the torus.
* `LieStrata.IsCompactFrame.torusPart`: the torus in the group acting on itself.
* `LieStrata.IsCompactFrame.torusMap`: the coordinates.
* `LieStrata.IsCompactFrame.conjHom`: conjugation by a normalising element.

## Main results

* `LieStrata.IsCompactFrame.isOpenQuotientMap_torusMap`: the coordinates are open.
* `LieStrata.IsCompactFrame.isBundleMapAlong_torus`: restriction to the torus.
* `LieStrata.IsCompactFrame.isBundleMapAlong_translate`: translations by normalising elements.
-/

open Topology KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata.IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The origin gives the identity. -/
theorem torusElement_zero : hF.torusElement 0 = 1 := by
  have h := hF.torusElement_add 0 0
  rwa [add_zero, left_eq_mul] at h

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The negative gives the inverse. -/
theorem torusElement_neg (y : ι → ℝ) : hF.torusElement (-y) = (hF.torusElement y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hF.torusElement_add, neg_add_cancel, hF.torusElement_zero])

/-- **The torus**, the subgroup of the torus elements. -/
def torusGroup : Subgroup G where
  carrier := Set.range hF.torusElement
  one_mem' := ⟨0, hF.torusElement_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, hF.torusElement_add x y⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, hF.torusElement_neg x⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A torus element is in the torus. -/
theorem torusElement_mem (y : ι → ℝ) : hF.torusElement y ∈ hF.torusGroup := ⟨y, rfl⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Torus elements commute. -/
theorem commute_of_mem_torusGroup {s t : G} (hs : s ∈ hF.torusGroup) (ht : t ∈ hF.torusGroup) :
    Commute s t := by
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, rfl⟩ := ht
  rw [Commute, SemiconjBy, ← hF.torusElement_add, ← hF.torusElement_add, add_comm]

omit [DecidableEq ι] in
/-- Coordinates give one element exactly when they differ by a lattice vector. -/
theorem torusElement_eq_iff {x y : ι → ℝ} :
    hF.torusElement x = hF.torusElement y ↔ ∀ i, ∃ m : ℤ, x i - y i = m := by
  rw [← inv_mul_eq_one, ← hF.torusElement_neg, ← hF.torusElement_add, neg_add_eq_sub]
  constructor
  · intro h i
    have h1 := (hF.torusPoint_eq_one_iff (y - x)).1
      (by rw [← hF.toMatrix_torusElement, h]; rfl) i
    obtain ⟨m, hm⟩ := h1
    exact ⟨-m, by rw [Pi.sub_apply] at hm; push_cast; linarith⟩
  · intro h
    choose m hm using h
    rw [show y - x = fun i => ((-m i : ℤ) : ℝ) from funext fun i => by
      have := hm i
      simp only [Pi.sub_apply, Int.cast_neg]
      linarith]
    exact hF.torusElement_intCast _

omit [DecidableEq ι] in
/-- The torus is the image of a cube of coordinates. -/
theorem image_Icc_torusElement :
    hF.torusElement '' Set.Icc (0 : ι → ℝ) 1 = (hF.torusGroup : Set G) := by
  refine (Set.image_subset_range _ _).antisymm ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨fun i => Int.fract (y i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    hF.torusElement_eq_iff.2 fun i => ⟨-⌊y i⌋, by
      show y i - ⌊y i⌋ - y i = _
      push_cast
      ring⟩⟩

omit [DecidableEq ι] in
/-- The torus is compact. -/
theorem isCompact_torusGroup : IsCompact (hF.torusGroup : Set G) :=
  hF.image_Icc_torusElement ▸ isCompact_Icc.image hF.continuous_torusElement

omit [DecidableEq ι] in
instance : CompactSpace hF.torusGroup :=
  isCompact_iff_compactSpace.1 hF.isCompact_torusGroup

/-- **The torus in the group acting on itself by conjugation.** -/
def torusPart : SubMulAction hF.torusGroup (Conjugation G) where
  carrier := {x | x.out ∈ hF.torusGroup}
  smul_mem' k _ hx := mul_mem (mul_mem k.2 hx) (inv_mem k.2)

-- the search for these actions passes through the instances of matrices, so they are named here
set_option synthInstance.maxHeartbeats 80000 in
instance : MulAction hF.torusGroup hF.torusPart :=
  hF.torusPart.mulAction

-- the search for the action passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
instance : ContinuousSMul hF.torusGroup hF.torusPart :=
  ⟨((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- **The coordinates of the torus.** -/
def torusMap (y : ι → ℝ) : hF.torusPart :=
  ⟨Conjugation.mk (hF.torusElement y), hF.torusElement_mem y⟩

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus fixes its points. -/
theorem torusPart_smul (k : hF.torusGroup) (x : hF.torusPart) : k • x = x :=
  Subtype.ext <| show Conjugation.mk ((k : G) * x.1.out * (k : G)⁻¹) = x.1 from by
    rw [(hF.commute_of_mem_torusGroup k.2 (show x.1.out ∈ hF.torusGroup from x.2)).eq,
      mul_inv_cancel_right]
    rfl

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The coordinates reach every point. -/
theorem surjective_torusMap : Function.Surjective hF.torusMap := fun x => by
  obtain ⟨y, hy⟩ := x.2
  exact ⟨y, Subtype.ext hy⟩

omit [DecidableEq ι] in
/-- Coordinates give one point exactly when they differ by a lattice vector. -/
theorem torusMap_eq_iff {x y : ι → ℝ} :
    hF.torusMap x = hF.torusMap y ↔ ∀ i, ∃ m : ℤ, x i - y i = m :=
  Subtype.ext_iff.trans hF.torusElement_eq_iff

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The coordinates are continuous. -/
theorem continuous_torusMap : Continuous hF.torusMap :=
  (hF.continuous_torusElement : Continuous fun y => Conjugation.mk (hF.torusElement y)).subtype_mk _

omit [DecidableEq ι] in
/-- The torus is closed. -/
theorem isClosed_torusPart : IsClosed (hF.torusPart : Set (Conjugation G)) :=
  (hF.isCompact_torusGroup : IsCompact (hF.torusPart : Set (Conjugation G))).isClosed

omit [DecidableEq ι] in
instance : CompactSpace hF.torusPart :=
  isCompact_iff_compactSpace.1
    (hF.isCompact_torusGroup : IsCompact (hF.torusPart : Set (Conjugation G)))

omit [DecidableEq ι] in
/-- **The coordinates are an open quotient map.** -/
theorem isOpenQuotientMap_torusMap : IsOpenQuotientMap hF.torusMap := by
  refine ⟨hF.surjective_torusMap, hF.continuous_torusMap, fun U hU => ?_⟩
  -- the saturation of an open set is open, and the image is the complement of a compact image
  set V := hF.torusMap ⁻¹' (hF.torusMap '' U) with hV
  have hVeq : V = ⋃ m : ι → ℤ, (fun y : ι → ℝ => y - fun i => (m i : ℝ)) ⁻¹' U := by
    ext y
    simp only [hV, Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, huy⟩
      choose m hm using hF.torusMap_eq_iff.1 huy.symm
      refine ⟨m, ?_⟩
      convert hu using 1
      exact funext fun i => by rw [Pi.sub_apply, ← hm i, sub_sub_cancel]
    · rintro ⟨m, hm⟩
      exact ⟨_, hm, hF.torusMap_eq_iff.2 fun i => ⟨-m i, by simp⟩⟩
  have hVo : IsOpen V := hVeq ▸ isOpen_iUnion fun m => hU.preimage (continuous_sub_right _)
  have himage : (hF.torusMap '' U)ᶜ = hF.torusMap '' (Set.Icc (0 : ι → ℝ) 1 ∩ Vᶜ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hF.image_Icc_torusElement.ge x.2
      obtain rfl : hF.torusMap y = x := Subtype.ext hyx
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩ hc
      exact hy hc
  rw [← isClosed_compl_iff, himage]
  exact ((isCompact_Icc.inter_right hVo.isClosed_compl).image hF.continuous_torusMap).isClosed

variable {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) K P)

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- The twisting over the torus for its group. -/
abbrev torusTwisting :=
  (τ.onSubgroup hF.torusGroup).restrict hF.torusPart

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Restriction to the torus.** -/
theorem isBundleMapAlong_torus :
    IsBundleMapAlong hF.torusGroup.subtype (hF.torusTwisting τ) τ Subtype.val Subtype.val :=
  ⟨continuous_subtype_val, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

-- the search for this action is long, so it is recorded once
set_option synthInstance.maxHeartbeats 80000 in
instance : MulAction hF.torusGroup ((τ.onSubgroup hF.torusGroup).frames hF.torusPart) :=
  inferInstance

variable {g : G}

/-- Conjugation by an element that maps the torus to itself. -/
def conjHom (hg : ∀ t ∈ hF.torusGroup, g * t * g⁻¹ ∈ hF.torusGroup) :
    hF.torusGroup →* hF.torusGroup where
  toFun k := ⟨g * k * g⁻¹, hg k k.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' k k' := Subtype.ext (by simp [mul_assoc])

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- Conjugation by the element is continuous. -/
theorem continuous_conjHom (hg : ∀ t ∈ hF.torusGroup, g * t * g⁻¹ ∈ hF.torusGroup) :
    Continuous (hF.conjHom hg) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- The translation of the torus by such an element. -/
def translate (hg : ∀ t ∈ hF.torusGroup, g * t * g⁻¹ ∈ hF.torusGroup) (x : hF.torusPart) :
    hF.torusPart :=
  ⟨g • x.1, hg _ x.2⟩

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **Translation by an element that normalises the torus is a map along conjugation.** -/
theorem isBundleMapAlong_translate (hg : ∀ t ∈ hF.torusGroup, g * t * g⁻¹ ∈ hF.torusGroup) :
    IsBundleMapAlong (hF.conjHom hg) (hF.torusTwisting τ) (hF.torusTwisting τ) (hF.translate hg)
      (fun p => ⟨g • p.1, show τ.proj (g • p.1) ∈ hF.torusPart by
        rw [τ.proj_smul]
        exact hg _ p.2⟩) := by
  refine ⟨((τ.continuous_smul.comp (continuous_const.prodMk continuous_subtype_val))).subtype_mk _,
    fun p => Subtype.ext (τ.proj_smul g p.1), fun p u => Subtype.ext (τ.smul_act g p.1 u),
    fun k p => Subtype.ext ?_⟩
  show g • ((k : G) • p.1) = (g * (k : G) * g⁻¹) • g • p.1
  rw [smul_smul, smul_smul, inv_mul_cancel_right]

end LieStrata.IsCompactFrame
