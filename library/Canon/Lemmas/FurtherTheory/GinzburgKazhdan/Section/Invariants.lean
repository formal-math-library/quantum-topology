/-
Invariant functions at the sum of a principal nilpotent element and a vector of the torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.ChevalleyRestriction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Frame

/-!
# Invariants on the translates of a torus

Let `(h, e, f)` be a principal `sl₂`-triple for a torus with a root decomposition and let `u` have
positive degree.  For `x` in the Lie algebra of the torus at which no root vanishes an exponential
carries `x + u` to `x`; so an invariant polynomial function has the same value at `u + x` and at
`x`, for all `x`.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.exists_map_add_eq`: the exponential.
* `FurtherTheory.KostantSection.IsPrincipalFrame.apply_add_map`: the values of invariants.
-/

noncomputable section

open HopfAlgebra Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced]

namespace IsPrincipalFrame

variable {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e : PointDerivation k H} (hF : IsPrincipalFrame F b y e)

include hF

section Exponential

variable {Γ : Type*} [Group Γ] {ρ : Representation k Γ (PointDerivation k H)}
  (hexp : LieAlgebra.HasExponentials ρ)

include hexp

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- An exponential carries `x + u` to `x`, for `x` in the torus with no vanishing root and `u` of
positive degree. -/
theorem exists_map_add_eq {x : PointDerivation k (AddMonoidAlgebra k X)}
    (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) {u : PointDerivation k H}
    (hu : u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1)) :
    ∃ g, ρ g (PointDerivation.map φ x + u) = PointDerivation.map φ x := by
  set h := PointDerivation.map φ y
  have htop := iSup_weightPiece_halfNeutral_neg (k := k) hF.iSup_weightPiece_eq_top
  have hx0 : PointDerivation.map φ x ∈ weightPiece (k := k) (halfNeutral k (-h)) 0 := by
    rw [weightPiece_halfNeutral_neg, neg_zero]
    exact map_mem_weightPiece_zero x
  obtain ⟨Q, hQ⟩ := exists_graded_inverse (halfNeutral k (-h)) htop
    (P := LieAlgebra.ad k _ (PointDerivation.map φ x))
    (fun n z hz ↦ by simpa using lie_mem_weightPiece _ hx0 hz) fun n hn z hz h0 ↦ by
      have h1 := F.isRootSpanned.mem_of_lie_eq_zero (h := ⟨PointDerivation.map φ x, x, rfl⟩)
        (fun l ↦ by rw [Function.comp_apply, F.rootForm_map]; exact hx _) h0
      have h2 : z ∈ weightPiece (k := k) (halfNeutral k (-h)) 0 := by
        rw [weightPiece_halfNeutral_neg, neg_zero, hF.weightPiece_zero]
        exact h1
      rw [← component_of_mem _ htop hz, component_of_mem_of_ne _ htop hn.ne' h2]
  obtain ⟨τ, -, hτ⟩ := exists_elimination (halfNeutral k (-h)) htop hexp hx0 (C := ⊥) Q
    fun n hn w hw ↦ by
      obtain ⟨h1, h2⟩ := hQ n hn w hw
      refine ⟨by rwa [sub_zero], ?_⟩
      rw [Submodule.mem_bot, sub_eq_zero]
      exact h2.symm
  obtain ⟨h0, -, g, -, hg⟩ := hτ u (by rwa [zero_sub])
  exact ⟨g, by rw [hg, (Submodule.mem_bot k).1 h0, add_zero]⟩

/-- **An invariant function has the same value at `u + x` and at `x`**, for `x` in the torus and
`u` of positive degree. -/
theorem apply_add_map {P : PointDerivation k H → k} (hP : P ∈ ρ.polynomialInvariantFunctions)
    {u : PointDerivation k H}
    (hu : u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    P (u + PointDerivation.map φ x) = P (PointDerivation.map φ x) := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
    Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm
  let D : PointDerivation k (AddMonoidAlgebra k X) → k := fun x ↦
    P (u + PointDerivation.map φ x) - P (PointDerivation.map φ x)
  let Δ : PointDerivation k (AddMonoidAlgebra k X) → k := fun x ↦
    ∏ i, characterDifferential (R.root i) x
  have hmap : IsPolynomialMap k fun x : PointDerivation k (AddMonoidAlgebra k X) ↦
      PointDerivation.map φ x := isPolynomialMap_linear (PointDerivation.map φ).toLinearMap
  have hD : D ∈ polynomialFunctions k _ :=
    sub_mem (((isPolynomialMap_const u).add hmap).comp_mem hP.1) (hmap.comp_mem hP.1)
  have hΔ : Δ ∈ polynomialFunctions k _ := by
    have h1 := prod_mem (S := polynomialFunctions k (PointDerivation k (AddMonoidAlgebra k X)))
      (t := Finset.univ) fun i _ ↦
        isPolynomialMap_linear (characterDifferential (k := k) (R.root i)) LinearMap.id
    convert h1 using 1
    ext x
    simp [Δ]
  refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero hD hΔ (fun x ↦ ?_) (w := y) ?_ x)
  · by_cases hx : Δ x = 0
    · rw [hx, mul_zero]
    · obtain ⟨g, hg⟩ := hF.exists_map_add_eq hexp (x := x)
        (fun i ↦ Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i)) hu
      have h1 := hP.2 g (PointDerivation.map φ x + u)
      rw [hg] at h1
      simp only [D]
      rw [add_comm u, ← h1, sub_self, zero_mul]
  · refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    rw [hF.root_eq_height]
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 (b.height_ne_zero _))

end Exponential

/-- An invariant function has the same value at `e + x` and at `x`, for `x` in the torus. -/
theorem apply_e_add_map {f : PointDerivation k H} (t : IsSl2Triple (PointDerivation.map φ y) e f)
    {Γ : Type*} [Group Γ] {ρ : Representation k Γ (PointDerivation k H)}
    (hexp : LieAlgebra.HasExponentials ρ) {P : PointDerivation k H → k}
    (hP : P ∈ ρ.polynomialInvariantFunctions) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    P (e + PointDerivation.map φ x) = P (PointDerivation.map φ x) :=
  hF.apply_add_map hexp hP (weightPiece_le_lowerPart _ le_rfl (f_mem_weightPiece t.symm)) x

end IsPrincipalFrame

end FurtherTheory.KostantSection
