/-
A connected sum of two projective spaces among the closed unions of pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeInduction
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Fibres that bound discs

A circle bundle over the Möbius band is a pair of pants times the circle with two solid tori whose
meridians run twice along the boundary circles.  If a third solid torus is glued to it so that the
fibres bound discs in it, the fundamental group is the infinite dihedral group.  An irreducible
manifold with an infinite fundamental group has no torsion in it, so the union is not irreducible.

## Main result

* `GraphManifold.ClosedCode.Realises.ne_zero_of_isIrreducible`
-/

open Topology Manifold3 Set Function
open scoped Manifold ContDiff

universe u

namespace FurtherProofs.GraphManifold

/-- If solid tori are glued to all three tori of a pair of pants times the circle, then the group is
that of the filled piece. -/
theorem ClosedCode.IsGroup.exists_isFilled {A B C : Gluing} {G : Type u} [Group G]
    (h : (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).IsGroup G) :
    ∃ p : PantsGroup →* G, IsFilled univ (fun i => (![C, A, B] i).meridian) p := by
  obtain ⟨p, hp⟩ := h.isNodeGroup
  have hc : ∀ i, ![some Code.solid, some Code.solid, some Code.solid] i = some Code.solid := by
    intro i
    fin_cases i <;> rfl
  have hs : solidSlots ![some Code.solid, some Code.solid, some Code.solid] = univ :=
    eq_univ_of_forall hc
  refine ⟨p, hp.induction (motive := fun W _ p =>
    IsFilled univ (fun i => (![C, A, B] i).meridian) p) (fun W _ p h => hs ▸ h) ?_⟩
  intro i s hi hs
  exact absurd (Option.some_injective _ (hi.symm.trans (hc i))) hs

/-- If the fibres of a bundle over the Möbius band bound meridian discs of a solid torus, then the
union is a connected sum of two projective spaces, so it is not irreducible. -/
theorem ClosedCode.Realises.ne_zero_of_isIrreducible {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (hor : Manifold.IsOrientableB (𝓡 3) Y) (hirr : IsIrreducible Y)
    {A B G : Gluing} (hA : A.1 0 0 = 2) (hB : B.1 0 0 = 2)
    (h : (⟨.node A .solid B .solid, G, .solid⟩ : ClosedCode).Realises Y) : G.1 0 0 ≠ 0 := by
  intro h0
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨p, hp⟩ := (h.isGroup y).exists_isFilled
  have hG : G.1 1 0 = 1 ∨ G.1 1 0 = -1 := by
    have h1 := G.2
    rw [Matrix.det_fin_two, h0, zero_mul, zero_sub, neg_inj] at h1
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ h1)
  -- the map to the infinite dihedral group
  let φ : PantsGroup →* DihedralGroup 0 :=
    (FreeGroup.lift ![DihedralGroup.sr 0, DihedralGroup.sr 1]).comp (MonoidHom.fst _ _)
  have hφ : ∀ x, φ x = FreeGroup.lift ![DihedralGroup.sr 0, DihedralGroup.sr 1] x.1 := fun _ => rfl
  have hmer : ∀ i (C : Gluing), peripheral i C.meridian =
      (boundaryWord i ^ C.1 0 0, .ofAdd (C.1 1 0)) := fun i C => by
    show (boundaryWord i ^ C.meridian.toAdd 0, Multiplicative.ofAdd (C.meridian.toAdd 1)) = _
    rw [C.toAdd_meridian]
    rfl
  have hker : p.ker ≤ φ.ker := by
    rw [hp.ker_eq]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hmer, hφ]
    fin_cases i
    · simp [h0]
    · simp [hA, boundaryWord, sq]
    · simp [hB, boundaryWord, sq]
  let ψ : FundamentalGroup Y y →* DihedralGroup 0 := p.liftOfSurjective hp.surjective ⟨φ, hker⟩
  have hψ : ∀ x, ψ (p x) = φ x := fun x => p.liftOfRightInverse_comp_apply _ _ ⟨φ, hker⟩ x
  have hinf : Infinite (FundamentalGroup Y y) := by
    refine Infinite.of_injective (fun n : ℤ => p (.of 0 * .of 1, 1) ^ n) fun m n hmn => ?_
    have h1 := congrArg ψ hmn
    simpa [hψ, hφ] using h1
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  -- the boundary circle has order two
  have hone : ∀ i C, ![G, A, B] i = C → p (boundaryWord i ^ C.1 0 0, .ofAdd (C.1 1 0)) = 1 := by
    rintro i _ rfl
    rw [← hmer, ← MonoidHom.mem_ker, hp.ker_eq]
    exact Subgroup.subset_normalClosure ⟨i, mem_univ i, rfl⟩
  have hfib : p (1, .ofAdd 1) = 1 := by
    have h1 := hone 0 G rfl
    rw [h0, zpow_zero] at h1
    rcases hG with h2 | h2 <;> rw [h2] at h1
    · exact h1
    · rw [← inv_eq_one, ← map_inv]
      exact h1
  have h1 : p (.of 0, 1) ^ 2 = 1 := by
    have h1 := hone 1 A rfl
    have h2 : ((boundaryWord 1 ^ A.1 0 0, .ofAdd (A.1 1 0)) : PantsGroup) =
        (.of 0, 1) ^ 2 * (1, .ofAdd 1) ^ A.1 1 0 := by
      ext <;> simp [hA, boundaryWord]
    rwa [h2, map_mul, map_pow, map_zpow, hfib, one_zpow, mul_one] at h1
  have h2 := Geometrisation.eq_one_of_isOfFinOrder hor hirr
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h1⟩)
  have h3 : φ (.of 0, 1) = 1 := by rw [← hψ, h2, map_one]
  exact nomatch show DihedralGroup.sr (0 : ZMod 0) = .r 0 by simpa [hφ] using h3

end FurtherProofs.GraphManifold
