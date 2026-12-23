import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.WalkerData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryExteriorHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryGroupLink
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgerySplitHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Lattice.MeridianOrder

/-!
# The orders of the fillings of a knot exterior

The exterior of a knot in a rational homology sphere has first homology of rank one.  A map onto
the integers with finite kernel of `k` elements takes the slope `(p, q)` to some `c(p, q)`, and the
filling along it has first homology of order `k * |c(p, q)|`, infinite where this vanishes.

## Main results

* `FurtherProofs.DInvariant.AddSubgroup.index_zmultiples_eq_natAbs`: the index of the multiples of
  any element.
* `FurtherProofs.DInvariant.FloerTheory.SlopeFillings.exists_slopeOrder`: the order as the size of a
  linear function. -/

open scoped Manifold ContDiff

open Set Manifold3 FurtherProofs.DInvariant.Manifold3 AddSubgroup
  FurtherProofs.DInvariant.AddSubgroup

noncomputable section

namespace FurtherProofs.DInvariant

/-- The index of the multiples of an element, in a group over the integers with finite kernel,
including the elements of the kernel. -/
theorem AddSubgroup.index_zmultiples_eq_natAbs {G : Type*} [AddCommGroup G] {π : G →+ ℤ}
    (hπ : Function.Surjective π) (a : G) :
    (zmultiples a).index = ((Nat.card π.ker : ℤ) * π a).natAbs := by
  rcases eq_or_ne (π a) 0 with h | h
  · rw [h, mul_zero, Int.natAbs_zero, ← Nat.zero_dvd]
    have hk : π.ker.index = 0 := by
      rw [index_ker, AddMonoidHom.range_eq_top.2 hπ,
        Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_zero]
      exact Or.inr inferInstance
    exact hk ▸ index_dvd_of_le (zmultiples_le.2 (AddMonoidHom.mem_ker.2 h))
  · rw [index_zmultiples_of_finite_ker hπ h, Int.natAbs_mul, Int.natAbs_natCast]

end FurtherProofs.DInvariant

namespace FurtherProofs.DInvariant.FloerTheory.SlopeFillings

open FurtherProofs.DInvariant

/-- **The order is linear in the slope.**  For a tube of a knot in a rational homology sphere
there is a linear function of the slopes whose size at `(p, q)` is the order of the first
homology of every filling of coefficient `p / q`; where it is not zero the filling is a rational
homology sphere. -/
theorem exists_slopeOrder {Y : BordismB.ClosedOrientedManifold 3}
    (hY : IsRationalHomologySphere (𝓡 3) Y.carrier) {L : Knot.Link (𝓡 3) Y.carrier 1}
    {T : Knot.Tube L} (hT : T.PreservesOrientation Y.orientation) :
    ∃ d : ℤ × ℤ →+ ℤ, (d (1, 0)).natAbs = firstHomologyOrder Y.carrier ∧
      ∀ (p q : ℤ) (N : BordismB.ClosedOrientedManifold 3),
        IsOrientedDehnSurgery Y.orientation T (fun _ => p) (fun _ => q) N.orientation →
        firstHomologyOrder N.carrier = (d (p, q)).natAbs ∧
          (d (p, q) ≠ 0 → IsRationalHomologySphere (𝓡 3) N.carrier) := by
  have := hY.2.2.2.2.1
  have := hY.2.2.2.2.2
  have : PathConnectedSpace Y.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) _
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  let y := T.basePoint 0
  let G := Additive (Abelianization (FundamentalGroup L.complement y))
  let of : FundamentalGroup L.complement y →* Abelianization (FundamentalGroup L.complement y) :=
    Abelianization.of
  let x : G := Additive.ofMul (of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (T.torusLoop 0 1 0))))
  let z : G := Additive.ofMul (of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (T.torusLoop 0 0 1))))
  have hfill : ∀ (p q : ℤ) (N : BordismB.ClosedOrientedManifold 3),
      IsOrientedDehnSurgery Y.orientation T (fun _ => p) (fun _ => q) N.orientation →
      firstHomologyOrder N.carrier = (zmultiples (p • x + q • z)).index := by
    intro p q N hN
    have := hN.pathConnectedSpace
    rw [hN.firstHomologyOrder_eq_index (T.torusLoop 0 p q) fun t => T.coe_torusLoop 0 p q t,
      T.fromPath_torusLoop 0 p q]
    rw [map_mul, map_zpow, map_zpow, ofMul_mul, ofMul_zpow, ofMul_zpow]
  have h10 := hfill 1 0 Y (isOrientedDehnSurgery_one_zero Y.orientation T hT)
  rw [one_smul, zero_smul, add_zero] at h10
  have hne : firstHomologyOrder Y.carrier ≠ 0 := Nat.card_pos.ne'
  obtain ⟨f, hf⟩ := Knot.Tube.exists_addMonoidHom_rat_ne_zero Y.orientation T
  have : Infinite (Abelianization (FundamentalGroup L.complement y)) := by
    refine not_finite_iff_infinite.1 fun _ => hf (AddMonoidHom.ext fun g => ?_)
    have h := (Abelianization.lift (AddMonoidHom.toMultiplicativeRight f)).isOfFinOrder
      (isOfFinOrder_of_finite (Abelianization.of g.toMul))
    rw [Abelianization.lift_apply_of,
      show AddMonoidHom.toMultiplicativeRight f g.toMul = Multiplicative.ofAdd (f g) from rfl,
      isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero] at h
    obtain ⟨m, hm, hm0⟩ := h
    exact (smul_eq_zero.1 hm0).resolve_left hm.ne'
  have : Infinite G := this
  obtain ⟨π, hπ, -, -⟩ := exists_addMonoidHom_int (a := x) (h10 ▸ hne)
  let d : ℤ × ℤ →+ ℤ := (Nat.card π.ker : ℤ) •
    (π.comp ((zmultiplesHom G x).coprod (zmultiplesHom G z)))
  have hd : ∀ p q : ℤ, d (p, q) = (Nat.card π.ker : ℤ) * π (p • x + q • z) := fun p q => rfl
  refine ⟨d, ?_, fun p q N hN => ?_⟩
  · rw [h10, index_zmultiples_eq_natAbs hπ, hd, one_smul, zero_smul, add_zero]
  · have ho : firstHomologyOrder N.carrier = (d (p, q)).natAbs := by
      rw [hfill p q N hN, index_zmultiples_eq_natAbs hπ, hd]
    refine ⟨ho, fun h0 => ?_⟩
    have := hN.pathConnectedSpace
    exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
      Nat.finite_of_card_ne_zero (α := _) (by
        rw [← Int.natAbs_ne_zero, ← ho] at h0
        exact h0)⟩

end FurtherProofs.DInvariant.FloerTheory.SlopeFillings

end
