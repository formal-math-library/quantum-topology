/-
Knots that bound flat discs in the 4-ball are solvable at every level.
-/
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.MirrorReverse
import Canon.Lemmas.Knot.Solvable.Proofs.FlatDisc
import Canon.Lemmas.Knot.Solvable.Proofs.FlatSmoothing
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Topology.SphereCone
import Canon.TopManifold.FlatDisc

/-!
# Topologically slice knots are solvable

A knot of the 3-sphere that bounds a flat disc in the 4-ball, a topological disc with a trivialised
neighbourhood, is `(m/2)`-solvable for every `m`.  No smoothness is asked of the neighbourhood, not
even in the 3-sphere: there a homeomorphism of the 3-sphere makes it a smooth tube of a knot with
the same points, and the cone of this homeomorphism carries the disc along.

## Main results

* `Knot.isSolvable_of_isFlatDiscEmbedding`.
-/

open Metric Set Topology
open scoped Manifold

noncomputable section

namespace Knot

namespace FlatDisc

variable {ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The part of the disc bundle over the boundary of the disc, in the 3-sphere. -/
def rimTube (hν : IsOpenEmbedding ν) (q : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨ν (rim q.1, q.2), mem_sphere_zero_iff_norm.2
    ((norm_apply_eq_one_iff hν _).2 (Circle.norm_coe q.1))⟩

theorem toBall_rimTube (hν : IsOpenEmbedding ν) (q : Circle × ℂ) :
    toBall (rimTube hν q) = ν (rim q.1, q.2) := rfl

theorem toBall_eq_iff (hν : IsOpenEmbedding ν) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w : ℂ} : (∃ z, ν (z, w) = toBall x) ↔ ∃ u, rimTube hν (u, w) = x := by
  constructor
  · rintro ⟨z, h⟩
    have hz : ‖(z : ℂ)‖ = 1 := (norm_apply_eq_one_iff hν (z, w)).1
      (by rw [h]; exact mem_sphere_zero_iff_norm.1 x.2)
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext ?_⟩
    exact congrArg (fun y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1) h
  · rintro ⟨u, rfl⟩
    exact ⟨rim u, rfl⟩

theorem isOpenEmbedding_rimTube (hν : IsOpenEmbedding ν) : IsOpenEmbedding (rimTube hν) := by
  have hr : IsEmbedding rim := IsEmbedding.inclusion sphere_subset_closedBall
  have hc : Continuous (rimTube hν) := Continuous.subtype_mk (continuous_subtype_val.comp
    (hν.continuous.comp (hr.continuous.prodMap continuous_id))) _
  have hb : Continuous toBall := Continuous.subtype_mk continuous_subtype_val _
  refine ⟨IsEmbedding.of_comp hc hb (hν.isEmbedding.comp (hr.prodMap .id)), ?_⟩
  convert hν.isOpen_range.preimage hb using 1
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, hp⟩
    obtain ⟨u, hu⟩ := (toBall_eq_iff hν).1 ⟨p.1, hp⟩
    exact ⟨_, hu⟩

end FlatDisc

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}

/-- The solvability of a knot depends only on its set of points. -/
theorem IsSolvable.of_carrier_eq (h : IsSolvable m K) (hK : K.carrier = K'.carrier) :
    IsSolvable m K' := by
  obtain ⟨σ, ε, hσ⟩ := Link.unorientedEquivalent_of_carrier_eq_sphere K K' hK
  refine IsSolvable.of_concordant ?_ hσ.concordant
  have hi : ∀ i : Fin 1, σ i = i := fun i => Subsingleton.elim _ _
  cases hε : ε 0 with
  | false =>
    convert h
    ext i t
    simp [Link.reorient, Link.reindex, hi, Subsingleton.elim i 0, hε, Link.flip]
  | true =>
    convert h.reverse
    ext i t
    simp [Link.reorient, Link.reindex, Link.reverse, hi, Subsingleton.elim i 0, hε]

/-- **A knot that bounds a flat disc in the 4-ball is solvable at every level.**  The ball is any
4-manifold `B` with a homeomorphism to the closed unit ball. -/
theorem isSolvable_of_isFlatDiscEmbedding {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 4) B]
    (b : B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) → B}
    (he : TopManifold.IsFlatDiscEmbedding e)
    (hK : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ p, p.2 = 0 ∧ (b (e p) : EuclideanSpace ℝ (Fin 4)) = x} = K.carrier)
    (m : ℕ) : IsSolvable m K := by
  let φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun z => ⟨φ z, by simpa using mem_closedBall_zero_iff.1 z.2⟩
      invFun := fun z => ⟨φ.symm z, by simpa using mem_closedBall_zero_iff.1 z.2⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => b (e (ψ q.1, φ q.2))
  have hν : IsOpenEmbedding ν := b.isOpenEmbedding.comp
    (he.isOpenEmbedding.comp (ψ.prodCongr φ.toHomeomorph).isOpenEmbedding)
  have hν0 : ∀ z, ν (z, 0) = b (e (ψ z, 0)) := fun z => by
    show b (e (ψ z, φ 0)) = _
    rw [map_zero]
  have hτ : range (fun u => FlatDisc.rimTube hν (u, 0)) = K.carrier := by
    rw [← hK]
    ext x
    refine (FlatDisc.toBall_eq_iff hν).symm.trans ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨(ψ z, 0), rfl, congrArg Subtype.val ((hν0 z).symm.trans hz)⟩
    · rintro ⟨⟨p, _⟩, rfl, hp⟩
      refine ⟨ψ.symm p, (hν0 _).trans (Subtype.ext ?_)⟩
      rw [ψ.apply_symm_apply]
      exact hp
  obtain ⟨K', T, Θ, s, hK', hs, hs0, hT⟩ :=
    exists_tube_of_isOpenEmbedding K (FlatDisc.isOpenEmbedding_rimTube hν) hτ
  let ν' : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => Homeomorph.SphereCone.coneHomeomorph Θ (ν (q.1, s q.2))
  have hν' : IsOpenEmbedding ν' :=
    (Homeomorph.SphereCone.coneHomeomorph Θ).isOpenEmbedding.comp (hν.comp (.prodMap .id hs))
  refine (FlatDisc.isSolvable hν' (T := T) (fun t w => ?_) m).of_carrier_eq hK'
  rw [hT]
  exact Homeomorph.SphereCone.cone_of_norm_eq_one Θ
    (mem_sphere_zero_iff_norm.1 (FlatDisc.rimTube hν (Circle.exp t, s w)).2)

end Knot
