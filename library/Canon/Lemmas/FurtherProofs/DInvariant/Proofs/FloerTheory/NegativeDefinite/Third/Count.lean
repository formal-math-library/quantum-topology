import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryExteriorHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryGroupLink
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryInfiniteExterior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgerySplitHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Lattice.MeridianOrder

/-!
# The orders of the three surgeries of a knot

Let `N` and `Y` be the surgeries with coefficients `0 / 1` and `1 / 1` along a tube in a rational
homology sphere `M`.  The orders of their first homology are the sizes, in the infinite first
homology of the exterior, of the multiples of the parallel, of the meridian and of their sum.  A
knot with negative rational framing, where no homomorphism to the integers has values of one sign
on the meridian and the parallel, and with `|H₁(M)| < |H₁(N)|` has `|H₁(N)| = |H₁(M)| + |H₁(Y)|`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.index_eq_index_add`: the sum of the
  indices.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isRationalHomologySphere_and_order_add`:
  the third manifold. -/

open scoped Manifold ContDiff

open AddSubgroup FurtherProofs.DInvariant.AddSubgroup Manifold3
  FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- In an infinite group two elements whose multiples have finite index, that of the second the
greater, with values of opposite signs under the maps to the integers, give indices that add:
that of the second is the first plus that of their sum. -/
theorem index_eq_index_add {G : Type*} [AddCommGroup G] [Infinite G] {m l : G}
    (hm : (zmultiples m).index ≠ 0) (hlt : (zmultiples m).index < (zmultiples l).index)
    (hsign : ∀ π : G →+ ℤ, π l * π m ≤ 0) :
    (zmultiples (m + l)).index ≠ 0 ∧
      (zmultiples l).index = (zmultiples m).index + (zmultiples (m + l)).index := by
  obtain ⟨π, hπ, hfin, hπm⟩ := exists_addMonoidHom_int hm
  have hcard : Nat.card π.ker ≠ 0 := Nat.card_pos.ne'
  have hπl : π l ≠ 0 := fun h => by
    refine Nat.not_lt.2 (Nat.zero_le _) (lt_of_lt_of_eq hlt ?_)
    refine Nat.eq_zero_of_zero_dvd ?_
    have hle : zmultiples l ≤ π.ker := zmultiples_le_of_mem (show π l = 0 from h)
    have h0 : π.ker.index = 0 := by
      rw [index_ker, AddMonoidHom.range_eq_top.2 hπ, card_top, Nat.card_eq_zero_of_infinite]
    exact h0 ▸ index_dvd_of_le hle
  rw [index_zmultiples_of_finite_ker hπ hπm, index_zmultiples_of_finite_ker hπ hπl] at hlt
  have habs : (π m).natAbs < (π l).natAbs := Nat.lt_of_mul_lt_mul_left hlt
  have hs := hsign π
  have hsum : (π l).natAbs = (π m).natAbs + (π (m + l)).natAbs := by
    rw [map_add]
    rcases lt_or_gt_of_ne hπm with hm' | hm' <;> rcases lt_or_gt_of_ne hπl with hl' | hl'
    · exact absurd hs (not_le.2 (mul_pos_of_neg_of_neg hl' hm'))
    · omega
    · omega
    · exact absurd hs (not_le.2 (mul_pos hl' hm'))
  have hπs : π (m + l) ≠ 0 := fun h => by simp [h] at hsum; omega
  rw [index_zmultiples_of_finite_ker hπ hπm, index_zmultiples_of_finite_ker hπ hπl,
    index_zmultiples_of_finite_ker hπ hπs, hsum, mul_add]
  exact ⟨Nat.mul_ne_zero hcard (Int.natAbs_ne_zero.2 hπs), rfl⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The class, in the first homology of the complement of a knot, of the loop on the boundary of
a tube that winds `a` times around the knot and `b` times along it. -/
@[reducible] def torusClass (T : Knot.Tube K) (a b : ℤ) :
    Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) :=
  Additive.ofMul (Abelianization.of
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a b))))

/-- **The third manifold.**  For surgeries with coefficients `0 / 1` and `1 / 1` along a knot of
negative rational framing in a rational homology sphere, the order of the first homology rising
along the first, the second is a rational homology sphere and the orders add. -/
theorem isRationalHomologySphere_and_order_add (hM : IsRationalHomologySphere (𝓡 3) M)
    (hN : IsRationalHomologySphere (𝓡 3) N)
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN)
    (h₁ : IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => 1) oY)
    (hlt : firstHomologyOrder M < firstHomologyOrder N)
    (hsign : ∀ π : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℤ,
      π (torusClass T 0 1) * π (torusClass T 1 0) ≤ 0) :
    IsRationalHomologySphere (𝓡 3) Y ∧
      firstHomologyOrder N = firstHomologyOrder M + firstHomologyOrder Y := by
  have := hM.2.2.2.2.1
  have := hN.2.1
  have := hN.2.2.2.2.1
  have := h₁.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  have := h₁.pathConnectedSpace
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  have hinf : Infinite
      (Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0)))) := by
    let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
      Homeomorph.setCongr (Knot.Tube.coe_complement_knot K)
    have := T.infinite_abelianization_compl_range hM oM 0 (h (T.basePoint 0))
    exact Additive.toMul.infinite_iff.2 ((MulEquiv.abelianizationCongr (MulEquiv.ofBijective
      (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) (T.basePoint 0))
      (FundamentalGroup.map_homeomorph_bijective h _))).toEquiv.infinite_iff.2 this)
  have eM : firstHomologyOrder M = (zmultiples (torusClass T 1 0)).index :=
    T.firstHomologyOrder_eq_index h₁.2.1 (T.torusLoop 0 1 0) fun t => by
      rw [T.coe_torusLoop]
      simp
  have eN : firstHomologyOrder N = (zmultiples (torusClass T 0 1)).index :=
    h₀.firstHomologyOrder_eq_index (T.torusLoop 0 0 1) fun t => T.coe_torusLoop 0 0 1 t
  have eY : firstHomologyOrder Y = (zmultiples (torusClass T 1 1)).index :=
    h₁.firstHomologyOrder_eq_index (T.torusLoop 0 1 1) fun t => T.coe_torusLoop 0 1 1 t
  have hadd : torusClass T 1 1 = torusClass T 1 0 + torusClass T 0 1 := by
    rw [torusClass, T.fromPath_torusLoop 0 1 1, zpow_one, zpow_one, map_mul, ofMul_mul]
  have hM0 : (zmultiples (torusClass T 1 0)).index ≠ 0 := by
    rw [← eM, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hM.2.2.2.2.2⟩
  rw [eM, eN] at hlt
  obtain ⟨hne, hsum⟩ := index_eq_index_add hM0 hlt hsign
  rw [← hadd] at hne hsum
  rw [← eY] at hne
  exact ⟨⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    inferInstance, Nat.finite_of_card_ne_zero hne⟩, by rw [eM, eN, eY, hsum]⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
