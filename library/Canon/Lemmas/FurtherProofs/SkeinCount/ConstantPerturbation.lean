/-
Perturbations of an almost complex structure that are the same for all bare maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation

/-!
# Constant perturbations

## Main definitions

* `SkeinCount.Perturbation.ofBranches`: a perturbation that is the same for all bare maps.
* `SkeinCount.Perturbation.copies`: the perturbation of `J` with `N` branches, all equal to `J`.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A taming form is not negative on complex lines. -/
theorem nonneg_of_isTamed (ht : σ.IsTamed J) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ σ.toFun x ![v, J x v] := by
  rcases eq_or_ne v 0 with rfl | h
  · exact ((σ.toFun x).map_coord_zero 0 rfl).ge
  · exact (ht x v h).le

/-- Every structure is close to itself. -/
theorem isWithin_self (ht : σ.IsTamed J) (ε : ℝ) (x : X)
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : IsWithin σ J ε x A A := fun v => by
  rw [sub_self]
  exact ((σ.toFun x).map_coord_zero 0 rfl).trans_le
    (mul_nonneg (sq_nonneg ε) (nonneg_of_isTamed ht x v))

/-- Tame almost complex structures that differ from `J` on a compact set off `L` only, as the
branches of a perturbation that is the same for all bare maps. -/
def Perturbation.ofBranches {L : Set X} (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {N : ℕ}
    (hN : 0 < N) {J' : Fin N → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ' : ∀ k, IsAlmostComplexStructure (J' k)) (ht' : ∀ k, σ.IsTamed (J' k)) {K : Set X}
    (hK : IsCompact K) (hKL : Disjoint K L) (h : ∀ k, ∀ x ∉ K, J' k x = J x) :
    Perturbation σ J L where
  isTamed := ht
  number := N
  number_pos := hN
  branch _ k _ := J' k
  contMDiff _ k := (hJ' k).contMDiff.comp contMDiff_snd
  isTamed_branch _ k _ := ht' k
  exists_support := ⟨K, hK, hKL, fun _ k _ => h k⟩
  branch_isomorphic _ _ _ _ _ := ⟨1, fun _ _ _ => rfl⟩
  continuity _ _ _ _ _ ε _ := Eventually.of_forall fun _ _ =>
    ⟨1, fun k _ _ x => isWithin_self ht ε x (J' k x)⟩

/-- The tame structure `J` as a perturbation of itself, with `N` equal branches. -/
def Perturbation.copies (L : Set X) (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {N : ℕ}
    (hN : 0 < N) : Perturbation σ J L :=
  .ofBranches hJ ht hN (fun _ => hJ) (fun _ => ht) isCompact_empty (empty_disjoint _)
    fun _ _ _ => rfl

/-- The perturbation whose branches are all equal to `J` is small. -/
theorem Perturbation.isSmall_copies (L : Set X) (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) {N : ℕ} (hN : 0 < N) (ε : ℝ) : (copies L hJ ht hN).IsSmall ε :=
  fun _ _ _ x => isWithin_self ht ε x (J x)

/-- A small perturbation is small for every larger bound. -/
theorem Perturbation.IsSmall.mono {L : Set X} {Λ : Perturbation σ J L} (ht : σ.IsTamed J)
    {ε ε' : ℝ} (h : Λ.IsSmall ε) (h0 : 0 ≤ ε) (hε : ε ≤ ε') : Λ.IsSmall ε' := fun u k p x v =>
  (h u k p x v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hε 2)
    (nonneg_of_isTamed ht x v))

end SkeinCount
