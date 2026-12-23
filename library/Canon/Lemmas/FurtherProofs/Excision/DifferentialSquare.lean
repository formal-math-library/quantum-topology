/-
The square of the differential of twisted singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.Entries
import Canon.Lemmas.FurtherProofs.Excision.ReadDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TensorPairing
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitMatrices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitProducts

/-!
# The square of the differential of twisted singular instanton homology

The differential takes an oriented critical point to the sum of the ends of the trajectories of
index one which leave it, with their signs.  There are finitely many of these trajectories, and the
square of the differential is zero.

## Main results

* `FarTopology.Excision.TwistedFloerData.exists_differential_point_eq_sum`: **the differential** of
  an oriented critical point.
* `FarTopology.Excision.TwistedFloerData.differential_comp_differential`: **the square of the
  differential** is zero.
-/

noncomputable section

namespace FurtherProofs.Orbifold.FloerSlice.Symmetry

open SliceDatum (orbit)

/-- **The square of the differential** of the chains of orbits is zero. -/
theorem differential_mul_self {N : FloerSlice} (S : N.Symmetry) :
    S.differential * S.differential = 0 := by
  ext o u
  obtain ⟨x, rfl⟩ := Quot.exists_rep o
  have h1 (t : S.Orbit) : S.differential (orbit S.group x) t * S.differential t u =
      ∑ y with orbit S.group y = t, N.differential x y * S.differential (orbit S.group y) u := by
    rw [S.differential_orbit, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
  calc
    _ = ∑ t, ∑ y with orbit S.group y = t,
        N.differential x y * S.differential (orbit S.group y) u :=
      Matrix.mul_apply.trans (Finset.sum_congr rfl fun t _ => h1 t)
    _ = ∑ y, N.differential x y * S.differential (orbit S.group y) u :=
      Finset.sum_fiberwise _ _ _
    _ = ∑ z with orbit S.group z = u, (N.differential * N.differential) x z := by
      simp only [S.differential_orbit, Finset.mul_sum, Matrix.mul_apply]
      exact Finset.sum_comm
    _ = 0 := by simp [N.differential_mul_self]

end FurtherProofs.Orbifold.FloerSlice.Symmetry

namespace FarTopology.Excision

open InstantonWeb (FrameOneForm)
open FurtherProofs.InstantonKnot (lineSign)
open FurtherProofs.Orbifold

section SignedCounts

variable {α β C C' X : Type*} {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop} {cls : α → C}
  {σ : α → ℤ} {cls' : β → C'} {σ' : β → ℤ}

/-- **The value of a signed count** at a point is the sum of the ends of the configurations, each
with its sign: there are finitely many of them, and each has one end up to the relation. -/
theorem IsCountedBy.exists_countHom_point_eq_sum {N : α → X → β → ℤ → Prop} {target : α → X → C'}
    {ε : α → X → ℤ} {n : C → C' → ℤ} (hN : IsCountedBy cls σ cls' σ' N target ε n)
    (h : IsSignedBy R cls σ) (h' : IsSignedBy R' cls' σ') (p : α) :
    ∃ (s : Finset X) (v : X → SignedQuotient R'), (∀ x, x ∈ s ↔ ∃ q τ, IsUnit τ ∧ N p x q τ) ∧
      (∀ x q τ, IsUnit τ → N p x q τ → τ • SignedQuotient.point R' q = v x) ∧
        countHom R R' N (SignedQuotient.point R p) = ∑ x ∈ s, v x := by
  classical
  obtain ⟨e, he⟩ := h'.exists_equiv
  refine ⟨(hN.finite p).toFinset, fun x => e.symm (Finsupp.single (target p x) (σ p * ε p x)),
    fun x => (hN.finite p).mem_toFinset, fun x q τ hτ hx => ?_,
      e.injective (Finsupp.ext fun t => ?_)⟩
  · obtain ⟨hq, hτ'⟩ := hN.eq hx hτ
    rw [AddEquiv.eq_symm_apply, map_zsmul, he, hq, hτ', Finsupp.smul_single, smul_eq_mul, mul_assoc,
      Int.isUnit_mul_self (h'.isUnit q), mul_one]
  · have h1 : {x | (∃ q τ, IsUnit τ ∧ N p x q τ) ∧ target p x = t} =
        ↑({x ∈ (hN.finite p).toFinset | target p x = t}) := by ext; simp
    rw [hN.countHom_point h h' he, hN.eq_sum, h1, finsum_mem_coe_finset, Finset.mul_sum,
      Finset.sum_filter, map_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [e.apply_symm_apply, Finsupp.single_apply]

end SignedCounts

namespace TwistedFloerData

variable {X X' : TwistedLink} {E : TorusExcision X X'} (hE : E.IsNonIntegralAway)
  (a : TwistedFloerData X (dualClasses E.tori))
include hE

/-- **The differential** of an oriented critical point `p` is the sum of the ends of the
trajectories of index one which leave `p`, with their signs: there are finitely many of these
trajectories, and each has one end with its sign. -/
theorem exists_differential_point_eq_sum (p : a.OrientedPoint) :
    ∃ (s : Finset (Set (ℝ → FrameOneForm a.atlas))) (v : Set (ℝ → FrameOneForm a.atlas) → a.Chain),
      (∀ O, O ∈ s ↔ ∃ q σ, IsUnit σ ∧ IsIncidence p O q σ) ∧
        (∀ O q σ, IsUnit σ → IsIncidence p O q σ → σ • SignedQuotient.point SamePoint q = v O) ∧
          a.differential (SignedQuotient.point SamePoint p) = ∑ O ∈ s, v O := by
  have : Nonempty X.Y := ⟨E.collar 0 ((1, 1), 0)⟩
  obtain ⟨S, ι, _, _, D, hD⟩ := exists_isReadBy hE a a.isConvex p.connection
  have hr := Fin.val_injective.comp (Fintype.equivFin ι).injective
  obtain ⟨cls, σ, hσ⟩ := hD _ hr
  obtain ⟨_, _, h⟩ := hσ.isCountedBy hr
  exact h.exists_countHom_point_eq_sum hσ.isSignedBy hσ.isSignedBy p

/-- **The square of the differential** of twisted singular instanton homology is zero. -/
theorem differential_comp_differential : a.differential.comp a.differential = 0 := by
  have : Nonempty X.Y := ⟨E.collar 0 ((1, 1), 0)⟩
  rcases isEmpty_or_nonempty a.OrientedPoint with h0 | ⟨⟨p⟩⟩
  · have h1 : a.differential = 0 := countHom_eq_zero fun p => isEmptyElim p
    rw [h1, AddMonoidHom.comp_zero]
  obtain ⟨S, ι, _, _, D, hD⟩ := exists_isReadBy hE a a.isConvex p.connection
  have hr := Fin.val_injective.comp (Fintype.equivFin ι).injective
  obtain ⟨cls, σ, hσ⟩ := hD _ hr
  obtain ⟨_, _, h⟩ := hσ.isCountedBy hr
  replace h := h.hasEntries hσ.isSignedBy hσ.isSignedBy
  obtain ⟨e, he⟩ := hσ.isSignedBy.exists_equiv
  let d := OrbitEntries.differentialRight (S := D.symmetry) (S' := D.symmetry)
    (Fin.val ∘ Fintype.equivFin ι) fun s t => if s = t then 1 else 0
  have h1 (s t) : ∑ x, d s x * d x t = 0 := (OrbitEntries.differentialRight_eq_sum d s t).symm.trans
    (TensorPairing.signedSum_signedSum hr (fun i => (D.symmetry i).differential_mul_self)
      (fun i s t => (D.symmetry i).degree_of_differential_ne_zero) _)
  refine AddMonoidHom.ext fun z => e.injective (Finsupp.ext fun t => ?_)
  rw [AddMonoidHom.comp_apply, differential, h.countHom_apply he he]
  simp only [h.countHom_apply he he, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_zero fun s _ => ?_).trans (by simp)
  have h2 := congrArg (e z s * (lineSign * lineSign) * ·) (h1 s t)
  rw [Finset.mul_sum, mul_zero] at h2
  exact (Finset.sum_congr rfl fun x _ => by ring).trans h2

end TwistedFloerData

end FarTopology.Excision
