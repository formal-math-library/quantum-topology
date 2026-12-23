/-
The positive harmonic velocities at a tuple in SU(n).
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ComplexHarmonic
import Canon.Lemmas.FurtherProofs.LaszloCone.MinimalVectors
import Canon.Lemmas.FurtherProofs.LaszloCone.Positive
import Canon.Lemmas.FurtherProofs.LaszloCone.StableConnected

/-!
# Positive harmonic velocities

The Hermitian form of the cup product is positive on a maximal subspace of the complex harmonic
velocities, which is an inner product space of tuples of matrices.

## Main definitions

* `LaszloCone.Polarised`: the positive harmonic velocities.
* `LaszloCone.Polarised.incl`: their matrices.

## Main results

* `LaszloCone.isBimodel_incl`: the matrices that commute with the tuple act on them.
* `LaszloCone.isPathConnected_polarised`: the stable positive velocities form a connected set.
-/

open Matrix FlatConnection FurtherTheory.Faithful Module
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace LaszloCone

attribute [local instance high] InnerProductSpace.toInner

variable {g n : ℕ} {a : Tuple g n} {A B : Matrix (Fin n) (Fin n) ℂ}

variable (a) in
/-- The positive harmonic velocities. -/
def Polarised : Type := positivePart (cupOperator a)

instance : AddCommGroup (Polarised a) :=
  inferInstanceAs (AddCommGroup (positivePart (cupOperator a)))

instance : Module ℂ (Polarised a) := inferInstanceAs (Module ℂ (positivePart (cupOperator a)))

instance : FiniteDimensional ℂ (Polarised a) :=
  inferInstanceAs (FiniteDimensional ℂ (positivePart (cupOperator a)))

variable (a) in
/-- The inclusion of the positive harmonic velocities. -/
def Polarised.val : Polarised a →ₗ[ℂ] complexHarmonic a := (positivePart (cupOperator a)).subtype

/-- The positive harmonic velocities lie in the positive part. -/
theorem Polarised.val_mem (u : Polarised a) : Polarised.val a u ∈ positivePart (cupOperator a) :=
  u.2

/-- The inclusion of the positive harmonic velocities is injective. -/
theorem Polarised.val_injective : Function.Injective (Polarised.val a) := Subtype.val_injective

/-- The inner product of positive harmonic velocities. -/
@[reducible] def polarisedCore : InnerProductSpace.Core ℂ (Polarised a) where
  inner u v := ⟪cupOperator a (Polarised.val a u), Polarised.val a v⟫_ℂ
  conj_inner_symm u v := by rw [inner_conj_symm, isSymmetric_cupOperator]
  re_inner_nonneg u := by
    by_cases h : Polarised.val a u = 0
    · rw [h, inner_zero_right, map_zero]
    · exact (inner_pos isSymmetric_cupOperator u.val_mem h).le
  add_left u v w := by rw [map_add, map_add, inner_add_left]
  smul_left u v c := by
    rw [map_smul, map_smul]
    exact inner_smul_left (cupOperator a (Polarised.val a u)) (Polarised.val a v) c
  definite u h := by
    by_contra h0
    have h1 := inner_pos isSymmetric_cupOperator u.val_mem fun h => h0 (Polarised.val_injective
      (by rw [h, map_zero]))
    exact h1.ne' (congrArg Complex.re h)

instance : NormedAddCommGroup (Polarised a) := polarisedCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ (Polarised a) := .ofCore polarisedCore.toCore

/-- The inner product of positive harmonic velocities. -/
theorem inner_polarised (u v : Polarised a) :
    ⟪u, v⟫_ℂ = ⟪cupOperator a (Polarised.val a u), Polarised.val a v⟫_ℂ := rfl

variable (a) in
/-- The matrices of the positive harmonic velocities. -/
def Polarised.incl : Polarised a →ₗ[ℂ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  (complexHarmonic a).subtype ∘ₗ Polarised.val a

/-- The matrices that commute with the tuple preserve the positive harmonic velocities. -/
theorem harmonicSandwich_mem (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (hB : B ∈ Subalgebra.centralizer ℂ (letters a)) {u : complexHarmonic a}
    (hu : u ∈ positivePart (cupOperator a)) :
    harmonicSandwich hA hB u ∈ positivePart (cupOperator a) :=
  map_mem_positivePart (L' := harmonicSandwich (star_mem_centralizer_letters hA)
    (star_mem_centralizer_letters hB)) (fun x y => by
      rw [inner_harmonicSandwich]
      simp only [star_star]) (cupOperator_harmonicSandwich _ _) hu

/-- **The positive harmonic velocities form an inner product space of tuples of matrices.** -/
theorem isBimodel_incl : IsBimodel (letters a) (Polarised.incl a) where
  star_mem _ := star_mem_letters
  injective := (Submodule.subtype_injective _).comp Polarised.val_injective
  exists_sandwich A hA B hB v :=
    ⟨⟨harmonicSandwich hA hB (Polarised.val a v), harmonicSandwich_mem hA hB v.val_mem⟩, rfl⟩
  inner_sandwich A hA B hB v w v' w' hv hw := by
    have hv' : Polarised.val a v' = harmonicSandwich hA hB (Polarised.val a v) := Subtype.ext hv
    have hw' : Polarised.val a w' = harmonicSandwich (star_mem_centralizer_letters hA)
      (star_mem_centralizer_letters hB) (Polarised.val a w) := Subtype.ext hw
    rw [inner_polarised, inner_polarised, hv', hw', cupOperator_harmonicSandwich,
      inner_harmonicSandwich]

/-- The projection of a cocycle to the harmonic velocities. -/
theorem orthogonalProjectionOnto_eq {u : Velocity g n} {Z : Matrix (Fin n) (Fin n) ℂ}
    (h : u - conjugationVelocity a Z ∈ complexHarmonic a) :
    (complexHarmonic a).orthogonalProjectionOnto u = ⟨_, h⟩ := by
  refine Subtype.ext ((complexHarmonic a).eq_starProjection_of_mem_of_inner_eq_zero h
    fun w hw => ?_)
  rw [sub_sub_cancel]
  exact (mem_complexHarmonic.1 hw).2 Z

/-- The Hermitian form of the cup product of a cocycle and that of its projection. -/
theorem inner_cupOperator_projection (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    {u : Velocity g n} (hu : u ∈ velocityCocycles a) :
    ⟪cupOperator a ((complexHarmonic a).orthogonalProjectionOnto u),
      (complexHarmonic a).orthogonalProjectionOnto u⟫_ℂ = Complex.I * velocityCup a (adj u) u := by
  obtain ⟨Z, hZ⟩ := exists_sub_mem_complexHarmonic hr hu
  rw [orthogonalProjectionOnto_eq hZ, inner_cupOperator]
  show Complex.I * velocityCup a (adj (u - conjugationVelocity a Z)) (u - conjugationVelocity a Z) =
    _
  rw [adj_sub, adj_conjugationVelocity, LinearMap.map_sub₂,
    velocityCup_conjugationVelocity _ (mem_complexHarmonic.1 hZ).1, sub_zero, map_sub,
    velocityCup_swap (conjugationVelocity_mem hr Z),
    velocityCup_conjugationVelocity Z (adj_mem_velocityCocycles hu), neg_zero, sub_zero]

/-- The positive velocities that preserve the range of a projection have small dimension. -/
theorem finrank_preserving_lt (hg : 2 ≤ g)
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsStarProjection P) (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (h0 : P ≠ 0)
    (h1 : P ≠ 1) : finrank ℂ (lowerPart (letters a) P) + finrank ℂ (preserving (Polarised.incl a) P)
      < finrank ℂ (Polarised a) := by
  obtain ⟨U, hUc, hUs, hUp, hUd⟩ := exists_positive_cocycles (a := a) hg hP hPa h0 h1
  let L := harmonicSandwich (sub_mem (one_mem _) hPa) hPa
  let V : Submodule ℂ (Velocity g n) := U
  let π := (complexHarmonic a).orthogonalProjectionOnto.toLinearMap
  have h2 : finrank ℂ (V.map π) ≤ finrank ℂ ((positivePart (cupOperator a)).map L) :=
    finrank_le_of_positive isSymmetric_cupOperator (fun u v => by
      rw [inner_harmonicSandwich]
      simp only [hP.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq]
      ) (cupOperator_harmonicSandwich _ _) (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨Z, hZ⟩ := exists_sub_mem_complexHarmonic hr (hUc hu)
      have h2 := velocitySandwich_mem (sub_mem (one_mem _) hPa) hPa hZ
      have h3 : velocitySandwich g (1 - P) P u = u := hUs u hu
      rw [map_sub, h3, velocitySandwich_conjugationVelocity (sub_mem (one_mem _) hPa) hPa] at h2
      show L ((complexHarmonic a).orthogonalProjectionOnto u) =
        (complexHarmonic a).orthogonalProjectionOnto u
      conv_rhs => rw [orthogonalProjectionOnto_eq h2]
      rw [orthogonalProjectionOnto_eq hZ]
      refine Subtype.ext ?_
      show velocitySandwich g (1 - P) P (u - conjugationVelocity a Z) = _
      rw [map_sub, h3, velocitySandwich_conjugationVelocity (sub_mem (one_mem _) hPa) hPa]) (by
      rintro _ ⟨u, hu, rfl⟩ h3
      have h4 := hUp u hu fun h => h3 (by rw [h]; exact map_zero π)
      show 0 < (⟪cupOperator a ((complexHarmonic a).orthogonalProjectionOnto u),
        (complexHarmonic a).orthogonalProjectionOnto u⟫_ℂ).re
      rw [inner_cupOperator_projection hr (hUc hu)]
      exact h4)
  have h3 : finrank ℂ V ≤ finrank ℂ (V.map π) :=
    LinearMap.finrank_le_finrank_of_injective (f := π.restrict fun u => Submodule.mem_map_of_mem)
      ((injective_iff_map_eq_zero _).2 fun u hu => by
        by_contra h0
        have h4 := hUp u.1 u.2 fun h => h0 (Subtype.ext h)
        have h5 := inner_cupOperator_projection hr (hUc u.2)
        rw [show (complexHarmonic a).orthogonalProjectionOnto u.1 = 0 from congrArg Subtype.val hu,
          inner_zero_right] at h5
        exact h4.ne (congrArg Complex.re h5))
  have h4 : finrank ℂ ((positivePart (cupOperator a)).map L) +
      finrank ℂ (preserving (Polarised.incl a) P) = finrank ℂ (Polarised a) := by
    have h5 : LinearMap.range (Polarised.val a) = positivePart (cupOperator a) :=
      Submodule.range_subtype _
    have h6 : LinearMap.ker (L ∘ₗ Polarised.val a) = preserving (Polarised.incl a) P :=
      Submodule.ext fun v => Subtype.ext_iff
    rw [← LinearMap.finrank_range_add_finrank_ker (L ∘ₗ Polarised.val a), LinearMap.range_comp, h5,
      h6]
  have h5 : finrank ℂ V = finrank ℂ U := rfl
  omega

/-- **The stable positive velocities form a connected set.** -/
theorem isPathConnected_polarised (hg : 2 ≤ g)
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) :
    IsPathConnected {v | IsStable (letters a) (Polarised.incl a v)} :=
  isBimodel_incl.isPathConnected_stable fun _ hPa hP => finrank_preserving_lt hg hr hP hPa

end LaszloCone

end
