/-
The relations of the cabled homology are homogeneous.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# The bidegree of cabled homology

With a class of bidegree `d` of the cable `L(k⁺, k⁻)` in the bidegree
`d + (0, (1 - N)(|k⁺| + |k⁻|))`, braid cobordisms and dotted annuli keep the bidegree, since their
surfaces have Euler characteristic `0` and `-1`.  So the cabled homology has a projection onto
each bidegree, and is the direct sum of its pieces.

## Main results

* `Lasagna.CabledHomology.exists_projection`: the projection.
* `Lasagna.CabledHomology.iSupIndep_gradedPiece_of_homogeneous`: the pieces are independent.
-/

open scoped Manifold DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L} {α : Fin m → ℤ}

/-- The bidegree in the cabled homology of a class of bidegree `q.2` of the cable `q.1`. -/
def cableDegree (N : ℕ) (q : Multiplicity α × (ℤ × ℤ)) : ℤ × ℤ :=
  q.2 + (0, (1 - (N : ℤ)) * ∑ i, ((q.1.1.1 i : ℤ) + q.1.1.2 i))

attribute [local instance] optionOrder

namespace CabledHomology

/-- For every bidegree the cabled homology has a map that fixes the classes of this bidegree and
kills those of the others. -/
theorem exists_projection (A : Theory.{v} R N) (T : Knot.Tube L) (α : Fin m → ℤ) (p : ℤ × ℤ) :
    ∃ π : CabledHomology A T α →ₗ[R] CabledHomology A T α, ∀ k hk d v,
      π (mk k hk d v) = if cableDegree N (⟨k, hk⟩, d) = p then mk k hk d v else 0 := by
  let S := Submodule.span R (cabledRelators A T α)
  let π : CableSum A T α →ₗ[R] CableSum A T α := DirectSum.toModule R _ _ fun q =>
    if cableDegree N q = p then
      DirectSum.lof R (Multiplicity α × (ℤ × ℤ)) (fun q => A.space (cable T q.1.1) q.2) q
    else 0
  have hπ : ∀ q v, π (DirectSum.of
      (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v) =
      if cableDegree N q = p then
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v
      else 0 := fun q v => by
    refine ((congrArg π (DirectSum.lof_eq_of R _ _ _ _).symm).trans
      (DirectSum.toModule_lof R _ _)).trans ?_
    split_ifs
    · exact DirectSum.lof_eq_of R _ _ _ _
    · rfl
  have hpair : ∀ q q' v v', cableDegree N q = cableDegree N q' →
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v -
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q' v' ∈ S →
      π (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q v -
        DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) q' v') ∈
          S := by
    intro q q' v v' he hr
    rw [map_sub, hπ, hπ, ← he]
    split_ifs
    · exact hr
    · simp
  have hS : S ≤ S.comap π := by
    refine Submodule.span_le.2 ?_
    rintro r hr
    have hrS : r ∈ S := Submodule.subset_span hr
    rcases hr with ⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, i, E, x, d, v, -, hE, rfl⟩ |
      ⟨k, i, E, j, x, d, v, -, -, rfl⟩
    · refine hpair _ _ _ _ ?_ hrS
      simp [cableDegree, Surface.degree, hE.eulerCharacteristic_eq]
    · refine hpair _ _ _ _ ?_ hrS
      have hsum : ∑ j, (((k.addPair i).1.1 j : ℤ) + (k.addPair i).1.2 j) =
          ∑ j, ((k.1.1 j : ℤ) + k.1.2 j) + 2 := by
        simp [Multiplicity.addPair, Lasagna.addPair, Finset.sum_add_distrib, Pi.single_apply]
        ring
      refine Prod.ext ?_ ?_
      · simp [cableDegree, Surface.degree, Fintype.sum_option]
      · simp only [cableDegree, Surface.degree, hE.eulerCharacteristic_eq, hsum, Prod.snd_add,
          Fintype.sum_option, Fintype.univ_ofSubsingleton, Finset.sum_singleton, Option.elim_none,
          Option.elim_some]
        ring
    · rw [SetLike.mem_coe, Submodule.mem_comap]
      refine (congrArg (· ∈ S) (hπ (k.addPair i, _) _)).mpr ?_
      split_ifs
      · exact hrS
      · exact S.zero_mem
  refine ⟨S.mapQ S π hS, fun k hk d v =>
    ((S.mapQ_apply S π _).trans (congrArg Submodule.Quotient.mk (hπ (⟨k, hk⟩, d) v))).trans ?_⟩
  split_ifs
  · rfl
  · exact Submodule.Quotient.mk_zero _

/-- The pieces of different bidegrees are independent. -/
theorem iSupIndep_gradedPiece_of_homogeneous (A : Theory.{v} R N) (T : Knot.Tube L)
    (α : Fin m → ℤ) : iSupIndep fun p => gradedPiece A T α p := by
  intro p
  obtain ⟨π, hπ⟩ := exists_projection A T α p
  have hfix : gradedPiece A T α p ≤ LinearMap.eqLocus π LinearMap.id :=
    Submodule.span_le.2 fun y ⟨k, hk, d, v, hd, hy⟩ => by
      subst hy
      exact (hπ k hk d v).trans (if_pos hd)
  have hkill : ⨆ (q) (_ : q ≠ p), gradedPiece A T α q ≤ LinearMap.ker π :=
    iSup₂_le fun q hq => Submodule.span_le.2 fun y ⟨k, hk, d, v, hd, hy⟩ => by
      subst hy
      exact (hπ k hk d v).trans (if_neg fun h => hq (hd.symm.trans h))
  rw [Submodule.disjoint_def]
  intro x hx hx'
  exact (hfix hx).symm.trans (hkill hx')

end CabledHomology

end Lasagna

end
