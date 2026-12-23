import Canon.Lemmas.Links2.Proofs.Hyperbolic.NormalisedCusps
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation

/-!
# The truncated core of the figure-eight orbit space

The proof about surgeries on the figure-eight knot cuts the cusp of the orbit space of the
figure-eight group off at height two.  What is left is the official truncation of a complete
hyperbolic manifold at a horoball neighbourhood of its cusp.

## Main results

* `Published2.Links.FigureEightCore.exists_truncation_eq_of_isCuspData`: for every group with cusp
  data the orbit space without the open horoballs is a truncation.
* `Published2.Links.FigureEightCore.exists_truncation_eq`: the truncated core of the figure-eight
  orbit space is a truncation.
-/

noncomputable section

open Hyperbolic Set
open scoped MatrixGroups

namespace Published2.Links.FigureEightCore

/-- **Truncations from cusp data.**  Let a group of isometries of hyperbolic space have cusp data
for finitely many cusps.  Its orbit space has a complete hyperbolic structure with the usual
projection, the horoballs of the data are an official horoball system for it, and the truncation at
this system is what remains of the orbit space when the open horoballs are removed. -/
theorem exists_truncation_eq_of_isCuspData {k : ℕ} {ι : Type*} (e : Fin k ≃ ι)
    {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
    {m l : ι → Γ} {τ : ι → ℂ} (hd : Canon.IsCuspData Γ g h m l τ) :
    ∃ (S : CompleteStructure (MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3))
      (B : S.CuspBasis k)
      (hB : B.IsHoroballSystem fun i => g (e i) * dilationMatrix (h (e i)) (hd.height_pos (e i))),
      otherGroup S.Γ = Γ ∧
      (∀ p, S.proj p = Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3)
        (UpperHalfSpace.toOther p)) ∧
      S.truncation hB = (⋃ i, Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3) ''
        {p | h i < ((g i)⁻¹ • p).height})ᶜ := by
  obtain ⟨Γ, rfl⟩ : ∃ Δ, otherGroup Δ = Γ :=
    ⟨_, Subgroup.map_comap_eq_self_of_surjective isometryGroupEquiv.surjective Γ⟩
  obtain ⟨S', hS'⟩ := HoroballSystem.exists_otherGroup_eq_of_isCuspData hd
  have hΓ : S'.Γ = Γ := Subgroup.map_injective isometryGroupEquiv.injective hS'
  let S : CompleteStructure (MulAction.orbitRel.Quotient (otherGroup Γ) Canon.UpperHalfSpace3) :=
    ⟨Γ, hΓ ▸ S'.free, hΓ ▸ S'.properlyDiscontinuous, (otherQuotientHomeomorph Γ).symm⟩
  have hproj : ∀ p, S.proj p = Quotient.mk (MulAction.orbitRel (otherGroup Γ) Canon.UpperHalfSpace3)
      (UpperHalfSpace.toOther p) := fun p => rfl
  obtain ⟨m, rfl⟩ : ∃ m' : ι → S.Γ, (fun i => otherGroupEquiv S.Γ (m' i)) = m :=
    ⟨fun i => (otherGroupEquiv S.Γ).symm (m i), funext fun i => by simp⟩
  obtain ⟨l, rfl⟩ : ∃ l' : ι → S.Γ, (fun i => otherGroupEquiv S.Γ (l' i)) = l :=
    ⟨fun i => (otherGroupEquiv S.Γ).symm (l i), funext fun i => by simp⟩
  obtain ⟨hh, B, -, -, -, -, hB⟩ := (HoroballSystem.isCuspData_iff (S := S) e).1 hd
  refine ⟨S, B, hB, rfl, hproj, congrArg compl ?_⟩
  rw [← e.surjective.iUnion_comp]
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, (mem_horoball_mul_dilationMatrix_iff _ _ _).1 hp, (hproj p).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    exact ⟨p, (mem_horoball_mul_dilationMatrix_iff _ _ _).2 hq, hproj p⟩

open Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight
  Canon.UpperHalfSpace3.FigureEight.Surgery Canon.EisensteinInt

/-- The cusp shifts are the products of powers of the meridian and the longitude. -/
theorem toGroup_cuspShift_eq (n j : ℤ) :
    toGroup (cuspShift n j) = toGroup (cuspShift 1 0) ^ n * toGroup (cuspShift 0 1) ^ j := by
  let φ : Multiplicative (ℤ × ℤ) →* figureEightGroup :=
    MonoidHom.mk' (fun x => toGroup (cuspShift x.toAdd.1 x.toAdd.2)) fun x y => by
      rw [← map_mul, ← cuspShift_add]
      rfl
  have h : Multiplicative.ofAdd (n, j) =
      Multiplicative.ofAdd (1, 0) ^ n * Multiplicative.ofAdd (0, 1) ^ j := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  have := congrArg φ h
  rwa [map_mul, map_zpow, map_zpow] at this

/-- The cusp of the figure-eight group at infinity, cut off at height two: the meridian is the
translation by one and the longitude the translation by `2 + 4ω`. -/
theorem isCuspData_figureEightGroup :
    Canon.IsCuspData figureEightGroup (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => 2)
      (fun _ => toGroup (cuspShift 1 0)) (fun _ => toGroup (cuspShift 0 1))
      fun _ => toComplex longitude where
  properlyDiscontinuous := isUniformizingGroup_figureEightGroup.properlyDiscontinuous
  eq_one_of_smul_eq := isUniformizingGroup_figureEightGroup.eq_one_of_smul_eq
  height_pos _ := two_pos
  tau_im_ne_zero _ := by
    rw [toComplex_longitude]
    positivity
  meridian_smul _ p := by
    simp [toGroup_cuspShift_smul]
  longitude_smul _ p := by
    simp [toGroup_cuspShift_smul]
  eq_of_height_le _ _ γ p hp hγ := by
    simp only [inv_one, one_smul] at hp hγ
    obtain ⟨n, j, rfl⟩ := eq_cuspShift_of_height (one_lt_two.trans_le hp) (one_lt_two.trans_le hγ)
    exact ⟨rfl, n, j, toGroup_cuspShift_eq n j⟩
  exists_isCompact := by
    obtain ⟨K, hK, hcore⟩ := exists_compact_core (M := 2) zero_le_two
    refine ⟨K, hK, fun p => ?_⟩
    rcases hcore p with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
    · exact ⟨γ, Or.inl hγ⟩
    · exact ⟨γ, Or.inr ⟨(), by simpa using hγ⟩⟩

/-- **The truncated core of the figure-eight orbit space is a truncation.**  The orbit space of the
figure-eight group has a complete hyperbolic structure with the usual projection and one cusp.  The
horoball above height two is an official horoball neighbourhood of the cusp, and the official
truncation there is the core of the proof. -/
theorem exists_truncation_eq : ∃ (S : CompleteStructure OrbitSpace) (B : S.CuspBasis 1)
    (hB : B.IsHoroballSystem fun _ => dilationMatrix 2 two_pos),
    otherGroup S.Γ = figureEightGroup ∧ (∀ p, S.proj p = orbit (UpperHalfSpace.toOther p)) ∧
      S.truncation hB = truncatedCore := by
  obtain ⟨S, B, hB, hΓ, hproj, hS⟩ :=
    exists_truncation_eq_of_isCuspData (Equiv.ofUnique (Fin 1) Unit) isCuspData_figureEightGroup
  have hB' : B.IsHoroballSystem fun _ => dilationMatrix 2 two_pos := by
    simpa only [one_mul] using hB
  refine ⟨S, B, hB', hΓ, hproj, Eq.trans ?_ (hS.trans ?_)⟩
  · simp only [CompleteStructure.truncation, CompleteStructure.horoballNeighbourhood, one_mul]
  · simp only [inv_one, one_smul, iUnion_const]
    rfl

end Published2.Links.FigureEightCore
