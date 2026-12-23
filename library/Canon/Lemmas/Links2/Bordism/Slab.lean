/-
The slab between two regular levels: existence and uniqueness.
-/
import Canon.Lemmas.Links2.Bordism.CollarSpeed
import Canon.Lemmas.Links2.Bordism.HalfCollarRegion
import Canon.Lemmas.Links2.Bordism.OrientedPiece
import Canon.Published2.BordismSlab

/-!
# The slab between two regular levels

Let `f` be a smooth function on an oriented manifold and `a < b`.  Given a collar that climbs from
the level `a` and a collar that descends from the level `b`, the compact part `f⁻¹ [a, b]` is a
bordism with these two collars, and only one up to equivalence.

## Main results

* `Published2.BordismSlab.exists_slab`, `Published2.BordismSlab.slab`: the slab with given collars.
* `Published2.BordismSlab.IsSlab.equiv`: two slabs with the same collars are equivalent.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.BordismSlab

open BordismB Bordism Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {A B : ClosedOrientedManifold m} {f : X → ℝ} {a b ε ε' : ℝ}
  {φ : EuclideanHalfSpace 1 × A.carrier → X} {ψ : EuclideanHalfSpace 1 × B.carrier → X}

/-- The level from which a collar climbs is regular. -/
theorem IsClimbingCollar.isRegularValue (hφ : IsClimbingCollar o f a ε φ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) : IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f a := by
  refine isRegularValue_of_collar (φ := φ) hf one_ne_zero fun x hx => ?_
  have h1 : x ∈ φ '' {p | p.1.1 0 < ε} := by
    rw [hφ.image_eq]
    exact ⟨hx.ge, by linarith [hφ.pos, hx.le]⟩
  obtain ⟨p, hp, rfl⟩ := h1
  refine ⟨p, rfl, hφ.contMDiffAt p hp, (eventually_coord_lt hp).mono fun q hq => ?_⟩
  rw [one_mul]
  exact hφ.apply_eq q hq

/-- The height on a descending collar. -/
theorem IsDescendingCollar.apply_eq (hψ : IsDescendingCollar o f b ε ψ)
    {p : EuclideanHalfSpace 1 × B.carrier} (hp : p.1.1 0 < ε) : f (ψ p) = b - p.1.1 0 := by
  have h := IsClimbingCollar.apply_eq hψ p hp
  linarith

/-- The points on a descending collar. -/
theorem IsDescendingCollar.image_eq (hψ : IsDescendingCollar o f b ε ψ) :
    ψ '' {p | p.1.1 0 < ε} = f ⁻¹' Ioc (b - ε) b := by
  rw [IsClimbingCollar.image_eq hψ]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- The level from which a collar descends is regular. -/
theorem IsDescendingCollar.isRegularValue (hψ : IsDescendingCollar o f b ε ψ)
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) : IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f b := by
  refine isRegularValue_of_collar (φ := ψ) hf (neg_ne_zero.2 one_ne_zero)
    fun x hx => ?_
  have h1 : x ∈ ψ '' {p | p.1.1 0 < ε} := by
    rw [hψ.image_eq]
    exact ⟨by linarith [IsClimbingCollar.pos hψ, hx.ge], hx.le⟩
  obtain ⟨p, hp, rfl⟩ := h1
  refine ⟨p, rfl, IsClimbingCollar.contMDiffAt hψ p hp,
    (eventually_coord_lt hp).mono fun q hq => ?_⟩
  rw [hψ.apply_eq hq]
  change b - halfLineCoord q.1 = _
  ring

/-- **The slab with given collars.**  Let `a < b` be levels of a smooth function `f` on an oriented
manifold, such that `f⁻¹ [a, b]` is compact and meets the boundary of the manifold at most in the
two levels.  Then `f⁻¹ [a, b]` is a bordism whose collars near the ends are a given collar that
climbs from the level `a` and a given collar that descends from the level `b`. -/
theorem exists_slab [T2Space X] (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hK : IsCompact (f ⁻¹' Icc a b))
    (hint : ∀ x, f x ∈ Ioo a b → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hφ : IsClimbingCollar o f a ε φ) (hψ : IsDescendingCollar o f b ε' ψ) :
    ∃ P : OrientedPiece o A B, IsSlab f a b P ∧
      ∃ δ : ℝ, 0 < δ ∧ (∀ p, p.1.1 0 < δ → P.incl (P.inCollar p) = φ p) ∧
        ∀ p, p.1.1 0 < δ → P.incl (P.outCollar p) = ψ p := by
  have hε := hφ.pos
  have hε' := IsClimbingCollar.pos hψ
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ ε' ∧ δ ≤ (b - a) / 2 :=
    ⟨min (min ε ε') ((b - a) / 2), lt_min (lt_min hε hε') (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hg : {x | 0 ≤ min (f x - a) (b - f x)} = f ⁻¹' Icc a b := by
    ext x
    simp only [mem_ofPred_eq, le_min_iff, sub_nonneg]
    rfl
  obtain ⟨P, j, hj, hinj, hr, -, hpres, δ', hδ', hin, hout⟩ :=
    exists_bordism_of_collars o (η₁ := φ) (η₂ := ψ) (g := fun x => min (f x - a) (b - f x)) hδ
      ((hf.continuous.sub continuous_const).min (continuous_const.sub hf.continuous))
      (by rwa [hg])
      (fun x hx => hint x ⟨sub_pos.1 (lt_min_iff.1 hx).1, sub_pos.1 (lt_min_iff.1 hx).2⟩)
      (fun p hp => ⟨hφ.contMDiffAt p (hp.trans_le hδ1),
        OrientedPiece.bijective_mfderiv_of_preservesAt (hφ.preservesAt p (hp.trans_le hδ1)),
        hφ.preservesAt p (hp.trans_le hδ1), by
          rw [hφ.apply_eq p (hp.trans_le hδ1), min_eq_left (by linarith)]
          ring⟩)
      (fun p hp => ⟨IsClimbingCollar.contMDiffAt hψ p (hp.trans_le hδ2),
        OrientedPiece.bijective_mfderiv_of_preservesAt
          (IsClimbingCollar.preservesAt hψ p (hp.trans_le hδ2)),
        IsClimbingCollar.preservesAt hψ p (hp.trans_le hδ2), by
          rw [hψ.apply_eq (hp.trans_le hδ2), min_eq_right (by linarith)]
          ring⟩)
      (hφ.injOn.mono fun p hp => lt_of_lt_of_le hp hδ1)
      ((IsClimbingCollar.injOn hψ).mono fun p hp => lt_of_lt_of_le hp hδ2)
      (Set.disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ => by
        have hp' : p.1.1 0 < δ := hp
        have hq' : q.1.1 0 < δ := hq
        have h1 := hφ.apply_eq p (hp'.trans_le hδ1)
        have h2 := hψ.apply_eq (hq'.trans_le hδ2)
        rw [hpx] at h1
        rw [hqx] at h2
        linarith)
      (fun x h0 h1 => by
        obtain ⟨h2, h3⟩ := le_min_iff.1 h0
        rcases min_lt_iff.1 h1 with h4 | h4
        · left
          have h5 : x ∈ φ '' {p | p.1.1 0 < ε} := by
            rw [hφ.image_eq]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨p, hp, rfl⟩ := h5
          rw [hφ.apply_eq p hp] at h4
          exact ⟨p, by simpa using h4, rfl⟩
        · right
          have h5 : x ∈ ψ '' {p | p.1.1 0 < ε'} := by
            rw [hψ.image_eq]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨p, hp, rfl⟩ := h5
          rw [hψ.apply_eq hp] at h4
          exact ⟨p, by simpa using h4, rfl⟩)
  rw [hg] at hr
  refine ⟨OrientedPiece.ofPreserves P j hinj hj hpres, ⟨hab, hφ.isRegularValue hf,
    hψ.isRegularValue hf, hr, ⟨min ε δ', lt_min hε hδ', fun p hp => ?_⟩,
    ⟨min ε' δ', lt_min hε' hδ', fun p hp => ?_⟩⟩, δ', hδ', hin, hout⟩
  · exact (congrArg f (hin p (hp.trans_le (min_le_right _ _)))).trans
      (hφ.apply_eq p (hp.trans_le (min_le_left _ _)))
  · exact (congrArg f (hout p (hp.trans_le (min_le_right _ _)))).trans
      (hψ.apply_eq (hp.trans_le (min_le_left _ _)))

/-- A slab whose collars near the ends are the given ones. -/
noncomputable def slab [T2Space X] (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hint : ∀ x, f x ∈ Ioo a b → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hφ : IsClimbingCollar o f a ε φ) (hψ : IsDescendingCollar o f b ε' ψ) : OrientedPiece o A B :=
  Classical.choose (exists_slab hf hab hK hint hφ hψ)

/-- **The slab is unique.**  Two slabs between the same levels, whose collars agree near the ends,
are equivalent as bordisms. -/
theorem IsSlab.equiv {P Q : OrientedPiece o A B} (hP : IsSlab f a b P) (hQ : IsSlab f a b Q)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      P.incl (P.inCollar p) = Q.incl (Q.inCollar p))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 < ε →
      P.incl (P.outCollar p) = Q.incl (Q.outCollar p)) : P.toBordismB.Equiv Q.toBordismB :=
  P.equiv_of_range_eq Q (hP.range_incl.trans hQ.range_incl.symm) hin hout

end Published2.BordismSlab
