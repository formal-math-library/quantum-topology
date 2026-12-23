/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.FHT.AlcoveTranslates
import Canon.Lemmas.KTheory.FHT.HalfBoxes
import Canon.Lemmas.KTheory.FHT.TorusExtend

/-!
# The twisting over the coordinates of the maximal torus

The twisting over the maximal torus pulls back along the coordinates to a twisting over the
coordinate space for the torus, which the translations by the lattice preserve over the torus.
The coordinates are a lattice quotient, so the classes of the coordinate space map to those of
the torus.

## Main definitions

* `LieStrata.IsCompactFrame.coordinateTwisting`: the twisting over the coordinates.
* `LieStrata.IsCompactFrame.latticeFrames`: the frames translated by a lattice vector.

## Main results

* `LieStrata.IsCompactFrame.isLatticeQuotient_torusMap`: the coordinates are a lattice quotient.
* `LieStrata.IsCompactFrame.isBundleMap_latticeFrames`: translations are maps of twistings.
-/

open Topology Function Set KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata.IsCompactFrame

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

/-- The coordinates as an equivariant map for the torus. -/
def coordinateMap :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) hF.torusPart :=
  ⟨⟨fun y => hF.torusMap y.out, hF.continuous_torusMap⟩, fun g y =>
    (hF.torusPart_smul g (hF.torusMap y.out)).symm⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
theorem coordinateMap_apply (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    hF.coordinateMap.1 y = hF.torusMap y.out :=
  rfl

omit [DecidableEq ι] in
/-- Adding a lattice vector does not move the point of the torus. -/
theorem torusMap_add_intCast (y : ι → ℝ) (m : ι → ℤ) :
    hF.torusMap (y + fun i => (m i : ℝ)) = hF.torusMap y :=
  hF.torusMap_eq_iff.2 fun i => ⟨m i, by simp⟩

/-- The points of the torus with an integral coordinate `i`. -/
def latticeWall (i : ι) : SubMulAction hF.torusGroup hF.torusPart where
  carrier := hF.torusMap '' {y | ∃ m : ℤ, y i = m}
  smul_mem' k x hx := by rwa [hF.torusPart_smul]

omit [DecidableEq ι] in
/-- A point of the torus has an integral coordinate exactly when its representatives have. -/
theorem torusMap_mem_latticeWall_iff {y : ι → ℝ} {i : ι} :
    hF.torusMap y ∈ hF.latticeWall i ↔ ∃ m : ℤ, y i = m := by
  refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
  rintro ⟨z, ⟨m, hm⟩, hz⟩
  obtain ⟨k, hk⟩ := hF.torusMap_eq_iff.1 hz i
  exact ⟨m - k, by rw [Int.cast_sub, ← hm, ← hk]; ring⟩

omit [DecidableEq ι] in
/-- The coordinates are a lattice quotient. -/
theorem isLatticeQuotient_torusMap :
    IsLatticeQuotient (fun y => hF.coordinateMap.1 y) hF.latticeWall where
  continuous_map := hF.coordinateMap.1.continuous
  isClosed i := by
    rw [← hF.isOpenQuotientMap_torusMap.isQuotientMap.isClosed_preimage,
      show hF.torusMap ⁻¹' (hF.latticeWall i : Set hF.torusPart) =
        (fun y : ι → ℝ => y i) ⁻¹' range ((↑) : ℤ → ℝ) from Set.ext fun y => by
        simp only [mem_preimage, SetLike.mem_coe, hF.torusMap_mem_latticeWall_iff, mem_range,
          eq_comm]]
    exact (Int.isClosedEmbedding_coe_real.isClosed_range).preimage (continuous_apply i)
  surjective x := by
    obtain ⟨y, hy⟩ := hF.surjective_torusMap x
    exact ⟨WithTrivialAction.mk y, hy⟩
  eq_iff _ _ := hF.torusMap_eq_iff
  mem_iff _ _ := hF.torusMap_mem_latticeWall_iff

variable {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) K P)

/-- The twisting over the coordinates for the torus. -/
abbrev coordinateTwisting :=
  (hF.torusTwisting τ).pullback hF.coordinateMap

-- the search for this action is long, so it is recorded once
instance : MulAction hF.torusGroup ((hF.torusTwisting τ).PullbackFrames hF.coordinateMap) :=
  (hF.torusTwisting τ).pullbackFramesAction hF.coordinateMap

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The projection of the frames to those of the torus. -/
theorem isBundleMap_coordinate :
    IsBundleMap (hF.coordinateTwisting τ) (hF.torusTwisting τ) (fun y => hF.coordinateMap.1 y)
      (fun q : (hF.torusTwisting τ).PullbackFrames hF.coordinateMap => q.1.2) :=
  (hF.torusTwisting τ).isBundleMap_pullback hF.coordinateMap

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The projection of the frames to those of the group. -/
theorem isBundleMapAlong_coordinate :
    IsBundleMapAlong hF.torusGroup.subtype (hF.coordinateTwisting τ) τ
      (fun y => Conjugation.mk (hF.torusElement y.out))
      (fun q : (hF.torusTwisting τ).PullbackFrames hF.coordinateMap => q.1.2.1) where
  continuous_map := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  proj_map q := congrArg Subtype.val q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The translation of the coordinates by a lattice vector. -/
def latticeMap (m : ι → ℤ) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    WithTrivialAction hF.torusGroup (ι → ℝ) :=
  WithTrivialAction.mk (y.out + fun i => (m i : ℝ))

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
theorem latticeMap_out (m : ι → ℤ) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) (i : ι) :
    (hF.latticeMap m y).out i = y.out i + (m i : ℝ) :=
  rfl

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A unit translation adds a unit vector. -/
theorem latticeMap_single_out (c : ι) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) (i : ι) :
    (hF.latticeMap (Pi.single c 1) y).out i = y.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i := by
  rw [latticeMap_out]
  rcases eq_or_ne i c with rfl | hi <;> simp [*]

/-- The frames translated by a lattice vector. -/
def latticeFrames (m : ι → ℤ)
    (q : (hF.torusTwisting τ).PullbackFrames hF.coordinateMap) :
    (hF.torusTwisting τ).PullbackFrames hF.coordinateMap :=
  ⟨(hF.latticeMap m q.1.1, q.1.2), (hF.torusMap_add_intCast q.1.1.out m).trans q.2⟩

omit [DecidableEq ι] in
/-- **Translations by the lattice are maps of twistings.** -/
theorem isBundleMap_latticeFrames (m : ι → ℤ) :
    IsBundleMap (hF.coordinateTwisting τ) (hF.coordinateTwisting τ) (hF.latticeMap m)
      (hF.latticeFrames τ m) where
  continuous_map := by
    refine (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact (continuous_id.add continuous_const : Continuous fun z : ι → ℝ =>
      z + fun i => (m i : ℝ)).comp (continuous_fst.comp continuous_subtype_val :
      Continuous fun q : (hF.torusTwisting τ).PullbackFrames hF.coordinateMap => q.1.1.out)
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

omit [DecidableEq ι] in
/-- The translated frames lie over the same frames of the torus. -/
theorem snd_comp_latticeFrames (m : ι → ℤ) :
    (fun q : (hF.torusTwisting τ).PullbackFrames hF.coordinateMap => q.1.2) ∘
      hF.latticeFrames τ m = fun q => q.1.2 :=
  rfl

end LieStrata.IsCompactFrame

end
