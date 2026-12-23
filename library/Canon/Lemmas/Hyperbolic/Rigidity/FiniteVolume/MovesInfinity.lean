/-
A lattice of the upper half-space fixes no boundary point.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.CocompactFixesNoPoint
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary

/-!
# A lattice moves every boundary point

If a lattice fixed a boundary point, that point would be the only cusp point and the lattice would
preserve the heights above it, so that low points would be far from the orbit and from the
horoball; without cusps the lattice is cocompact.

## Main results

* `Hyperbolic.HalfSpaceModel.IsCuspSystem.exists_boundaryMap_ne`: every boundary point is moved.
* `Hyperbolic.HalfSpaceModel.IsCuspSystem.exists_boundaryMap_infty_ne`: in particular `∞` is.
-/

open OnePoint Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p0 : HalfSpaceModel n} {R : ℝ}

/-- A lattice fixes no boundary point. -/
theorem IsCuspSystem.exists_boundaryMap_ne (hn : 2 ≤ n) (hΓ : IsTorsionFreeLattice Γ)
    (hc : IsCuspSystem Γ a p0 R) (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ g ∈ Γ, boundaryMap g ξ ≠ ξ := by
  by_contra hall
  push Not at hall
  have hξ : ∀ i, cuspPoint (a i) = ξ := fun i => by
    obtain ⟨g, hg, hg1⟩ := hc.exists_ne_one hn i
    have h : ξ ∈ fixedBoundary g := hall g hg.1
    rw [hc.fixedBoundary_eq_singleton hΓ hg hg1] at h
    exact h.symm
  rcases isEmpty_or_nonempty (Fin k) with _ | ⟨⟨i⟩⟩
  · -- without cusps the lattice is cocompact
    obtain ⟨b, rfl⟩ := exists_cuspPoint_eq ξ
    have hco : ∀ p, ∃ g : Γ, dist p ((MulAut.conj b).toMonoidHom.comp Γ.subtype g (b p0)) ≤ R :=
      fun p => by
      obtain ⟨g, hg, hd⟩ := (hc.cover (b.symm p)).resolve_right fun ⟨i, _⟩ => IsEmpty.false i
      refine ⟨⟨g, hg⟩, ?_⟩
      change dist p (b (g (b.symm (b p0)))) ≤ R
      rw [b.symm_apply_apply, ← b.symm.dist_eq, b.symm_apply_apply]
      exact hd
    have hfin : ∀ M, {g : Γ |
        dist ((MulAut.conj b).toMonoidHom.comp Γ.subtype g (b p0)) (b p0) ≤ M}.Finite := fun M => by
      refine ((hΓ.finite_le p0 M).preimage Subtype.val_injective.injOn).subset
        fun g hg => ⟨g.2, ?_⟩
      have h : dist (b (g.1 (b.symm (b p0)))) (b p0) ≤ M := hg
      rwa [b.symm_apply_apply, b.dist_eq] at h
    obtain ⟨g, hg⟩ := HalfSpaceModel.exists_boundaryMap_infty_ne (by omega) _ _ ⟨R, hco⟩ hfin
    refine hg ?_
    change boundaryMap (b * g.1 * b.symm) ∞ = ∞
    rw [boundaryMap_mul, boundaryMap_mul, ← cuspPoint, hall g g.2, boundaryMap_cuspPoint]
  · -- a single cusp, whose heights all of the lattice preserves
    have hh : ∀ g ∈ Γ, ∀ x, (a i (g x)).height = (a i x).height :=
      fun g hg => hc.height_eq i g ⟨hg, by rw [hξ i]; exact hall g hg⟩
    have h0 := height_pos' (a i p0)
    set t := min (1 / 2) ((a i p0).height * exp (-R) / 2)
    have ht : 0 < t := by positivity
    rcases hc.cover ((a i).symm (mk' 0 t ht)) with ⟨g, hg, hd⟩ | ⟨j, g, hg, hj⟩
    · have h := height_mul_exp_neg_dist_le (a i (g p0)) (mk' 0 t ht)
      rw [hh g hg, height_mk'] at h
      have h2 : exp (-R) ≤ exp (-dist (a i (g p0)) (mk' 0 t ht)) := by
        refine exp_le_exp.2 (neg_le_neg ?_)
        rwa [← (a i).symm.dist_eq, (a i).symm_apply_apply, dist_comm]
      nlinarith [min_le_right (1 / 2) ((a i p0).height * exp (-R) / 2), exp_pos (-R)]
    · obtain rfl : j = i := hc.eq_of_boundaryMap_cuspPoint (Γ.one_mem)
        (by rw [boundaryMap_one, hξ, hξ])
      rw [hh g hg, IsometryEquiv.apply_symm_apply, height_mk'] at hj
      linarith [min_le_left (1 / 2) ((a j p0).height * exp (-R) / 2)]

/-- A lattice moves `∞`. -/
theorem IsCuspSystem.exists_boundaryMap_infty_ne (hn : 2 ≤ n) (hΓ : IsTorsionFreeLattice Γ)
    (hc : IsCuspSystem Γ a p0 R) : ∃ g ∈ Γ, boundaryMap g ∞ ≠ ∞ :=
  hc.exists_boundaryMap_ne hn hΓ ∞

end Hyperbolic.HalfSpaceModel
