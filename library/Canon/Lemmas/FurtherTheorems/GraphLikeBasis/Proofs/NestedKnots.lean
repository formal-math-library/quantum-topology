/-
Fillings with tangles that pair off the strands of a point from outside to inside.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArcComponents
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.KnotVector
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PartialTangles

/-!
# Closed nested tangles

Let a surface have one banded point, of the colour `2 * e`, and let the tangle of a connected
filling pair off its strands from outside to inside.  A tangle of a bordism to a surface without
points which pairs them off in the same way closes it to `e` knots.  With the factor
`(1 - A ^ 2)⁻¹ ^ e` this link differs from an element of the lattice by links in which some knots
are missing.  These are negligible for all continuations back to the first surface in which the
tangles stay in a disc round the point.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_knotVector`
-/

open BordismB hiding cylinder
open Function Manifold Metric Set WRT
open FurtherNotions.PointAction
open FurtherNotions.QuantumAction (cylinder)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- **The vector of a closed nested tangle.**  The tangle of the connected filling `F` and the
tangle `W` pair off the strands of the point from outside to inside.  Some element of the lattice
agrees with `(1 - A ^ 2)⁻¹ ^ e` times the union of the two in all continuations by tangles which
stay in a disc round the point. -/
theorem exists_knotVector [Fact p.Prime] (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [ConnectedSpace S.surface.carrier] [ConnectedSpace T.surface.carrier] (hP : P.count = 1)
    {i : Fin P.count} {e : ℕ} (hi : P.colour i = 2 * e) (hip : P.colour i + 2 ≤ p)
    {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
    {i₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hDC : D.IsGluing C (cylinder S) i₁ i₂) [ConnectedSpace D.toBordismB.carrier]
    {W : Set D.toBordismB.carrier} (hW : IsThrough P (BandedPoints.empty T) D.toBordismB W)
    (hWr : ∀ r : Fin P.strandCount, D.toBordismB.inCollar (halfLineMk 0, P.cable r.rev 0) ∈
      connectedComponentIn W (D.toBordismB.inCollar (halfLineMk 0, P.cable r 0)))
    {d : ℂ → S.surface.carrier} (hd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (hdi : Injective d)
    (hdP : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ d '' ball 0 1)
    (hWd : ∀ w ∈ W, (cylinderDiffeomorph S.surface (i₁ w)).2 ∉ d '' sphere 0 1)
    (F : PointFilling P) [ConnectedSpace F.2.1.toBordismB.carrier]
    (hFr : ∀ r : Fin P.strandCount, F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable r.rev 0) ∈
      connectedComponentIn F.2.2.1 (F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable r 0))) :
    ∃ y : RawSpace p A (BandedPoints.empty T),
      toState p A _ y ∈ PointStateSpace.connectedLattice p A (BandedPoints.empty T) ∧
      ∀ {U : Set C.toBordismB.carrier} (hU : IsThrough (BandedPoints.empty T) P C.toBordismB U),
        (∀ u ∈ U, (cylinderDiffeomorph S.surface (i₂ u)).2 ∉ d '' sphere 0 1) →
        toState p A P (throughMap hp hA hU y) = (1 - (A : ℂ) ^ 2)⁻¹ ^ e •
          toState p A P (throughMap hp hA hU (throughMap hp hA hW (rawMk p A F))) := by
  classical
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hEmpty := F.1.2
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 D
  have hk : P.strandCount = 2 * e := by
    rw [← hi, BandedPoints.strandCount]
    exact Fintype.sum_eq_single i fun i' h => (h (Fin.ext (by omega))).elim
  have hτ : ∀ r : Fin P.strandCount, r.rev ≠ r := fun r h => by
    have := congrArg Fin.val h
    rw [Fin.val_rev] at this
    omega
  have hL := F.2.2.2
  have hWt := isThrough_empty_right.1 hW
  have hiL := injective_centre (P := P) F.2.1.toBordismB.injective_outCollar
  have hiW := injective_centre (P := P) D.toBordismB.injective_inCollar
  have hmL := fun r r' => mem_component_iff (i := r) (i' := r') (t := 0) hL.isRelLink hiL hτ hFr
    (by norm_num)
  have hmW := fun r r' => mem_component_iff (i := r) (i' := r') (t := 0) hWt.isRelLink hiW hτ hWr
    (by norm_num)
  have hcomp := connectedComponentIn_union hX.1 hL hWt hτ hFr hWr
  have hseam : ∀ s, j₁ (F.2.1.toBordismB.outCollar (halfLineMk 0, s)) =
      j₂ (D.toBordismB.inCollar (halfLineMk 0, s)) := fun s => (hX.1.eq_iff _ _).2 ⟨s, rfl, rfl⟩
  have hXc : ConnectedSpace X.toBordismB.carrier := by
    obtain ⟨s⟩ : Nonempty S.surface.carrier := inferInstance
    rw [connectedSpace_iff_univ, ← hX.1.range_union]
    exact (isConnected_range hX.1.continuous_left).union ⟨_, ⟨_, rfl⟩, ⟨_, (hseam s).symm⟩⟩
      (isConnected_range hX.1.continuous_right)
  -- the strands of the first half lie on different knots
  let f : Fin e → Fin P.strandCount := fun r => ⟨r, by omega⟩
  have hmem : ∀ r, j₁ (F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable (f r) 0)) ∈
      j₁ '' F.2.2.1 ∪ j₂ '' W := fun r =>
    Or.inl ⟨_, connectedComponentIn_subset _ _ ((hmL (f r) (f r)).2 (Or.inl rfl)), rfl⟩
  obtain ⟨hJ, hsum⟩ := sum_sublink_mem_connectedLattice (by omega) hA X (hW.isTangle hX) hmem
    fun r s hrs h => by
      have h1 : f s = f r ∨ f s = (f r).rev := by
        rcases (hcomp (f r)).subset h with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
        · exact (hmL _ _).1 (hX.1.injective_left he ▸ hx)
        · exact (hmW _ _).1 (hX.1.injective_right (he.trans (hseam _)) ▸ hy)
      simp only [f, Fin.ext_iff, Fin.val_rev] at h1 hrs
      omega
  refine ⟨∑ J : Finset (Fin e), ((1 - (A : ℂ) ^ 2)⁻¹ ^ e * 2 ^ (e - J.card)) •
    rawMk p A (P := BandedPoints.empty T) ⟨F.1, X, _, hJ J⟩, ?_, fun {U} hU hUd => ?_⟩
  · rw [map_sum]
    simp only [map_smul]
    exact hsum
  rw [map_sum, map_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_smul, map_smul, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one,
      throughMap_rawMk hp hA hW (hJ Finset.univ) hX (by simp)]
  · intro J _ hJne
    obtain ⟨r, hr⟩ : ∃ r, r ∉ J := by
      by_contra h
      push Not at h
      exact hJne (Finset.eq_univ_iff_forall.2 h)
    rw [map_smul, map_smul, toState_throughMap_part_eq_zero hp hodd
      (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm hA hP (i := i) (hi ▸ even_two_mul e) hip
      hd hdi hdP hDC hW hWd hU hUd hX (hJ J) sdiff_subset ?_ (k := f r) ?_, smul_zero]
    · rw [sdiff_sdiff_cancel_left (iUnion₂_subset fun r _ => connectedComponentIn_subset _ _)]
      refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => ?_
      rw [hcomp]
      exact (((isClosed_component hL.isRelLink hiL _).1.isCompact.image hX.1.continuous_left).union
        ((isClosed_component hWt.isRelLink hiW _).1.isCompact.image hX.1.continuous_right)).isClosed
    · rw [← hseam]
      exact fun h => h.2 (mem_iUnion₂.2 ⟨r, hr, mem_connectedComponentIn (hmem r)⟩)
  · exact fun h => (h (Finset.mem_univ _)).elim

end FurtherTheorems.GraphLikeBasis
