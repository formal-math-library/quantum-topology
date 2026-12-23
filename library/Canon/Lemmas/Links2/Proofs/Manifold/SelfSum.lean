/-
Sums of a three-manifold with itself: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.ConnectedSumConverse
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs
import Canon.Published2.SphereGluing

/-!
# Sums of a three-manifold with itself

`Canon.IsSelfSumBy` presents a manifold as the sum of a three-manifold with itself along two discs,
with the punctured unit balls of the discs matched by reversing the radius.  This is the official
gluing `Published2.SphereGluing.IsGluedBy` for one manifold and one pair of balls, in which two
punctured copies of the whole space are matched by inversion: `Canon.radialShrink` carries the space
onto the unit ball and the inversion to the reversal of the radius.

## Main definitions

* `Published2.Links.SelfSum.selfPair`: two discs as a pair of balls with collars.

## Main results

* `Published2.Links.SelfSum.isSelfSumBy_iff`: the two notions agree.
-/

noncomputable section

open Set Metric Function Filter Topology Module TopologicalSpace
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff

namespace Published2.Links.SelfSum

open Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {P N : BordismB.ClosedOrientedManifold 3} {a b : E → P.carrier}

/-- A disc whose unit ball is stretched to the whole space is still a disc. -/
theorem preserves_comp_radialShrink {o : Manifold.Orientation (𝓡 3) P.carrier}
    (ha : IsOrientedDisc o.toOther a) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a ∘ radialShrink) ∧
      (Manifold.Orientation.euclidean 3).Preserves o (a ∘ radialShrink) := by
  have hs := isLocalDiffeomorph_radialShrink (E := E)
  refine ⟨fun v => (hs v).comp (K := 𝓡 3) (P := P.carrier) (ha.isLocalDiffeomorph _), ?_⟩
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
  exact fun v => PreservesOrientationAt.comp (ha.preservesOrientationAt (radialShrink v))
    (isOrientationPreserving_radialShrink (euclideanOrientation 3) v)
    ((ha.isLocalDiffeomorph _).mdifferentiableAt (by simp)) ((hs v).mdifferentiableAt (by simp))

/-- The radial shrinking takes values in the unit ball. -/
theorem radialShrink_mem (v : E) : radialShrink v ∈ closedBall (0 : E) 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [radialShrink_zero]
    exact mem_closedBall_self zero_le_one
  · rw [mem_closedBall_zero_iff, norm_radialShrink hv]
    exact (shrinkRadius_mem (norm_pos_iff.2 hv)).2.le

/-- Two discs of a manifold with disjoint closed unit balls, as a pair of balls with collars. -/
def selfPair (ha : IsOrientedDisc P.orientation.toOther a)
    (hb : IsOrientedDisc (-P.orientation.toOther) b)
    (h : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) :
    SphereGluing (fun _ : Unit => P) Unit where
  ball _ s u := ⟨(), cond s (a (radialShrink u)) (b (radialShrink u))⟩
  injective_ball := by
    rintro ⟨⟨⟩, s, u⟩ ⟨⟨⟩, t, v⟩ e
    have e' : cond s (a (radialShrink u)) (b (radialShrink u)) =
        cond t (a (radialShrink v)) (b (radialShrink v)) := eq_of_heq (Sigma.mk.inj e).2
    have hne : ∀ u v : E, a (radialShrink u) ≠ b (radialShrink v) := fun u v =>
      disjoint_iff_forall_ne.1 h ⟨_, radialShrink_mem u, rfl⟩ ⟨_, radialShrink_mem v, rfl⟩
    cases s <;> cases t
    · rw [injective_radialShrink (hb.isOpenEmbedding.injective e')]
    · exact absurd e'.symm (hne v u)
    · exact absurd e' (hne u v)
    · rw [injective_radialShrink (ha.isOpenEmbedding.injective e')]
  preserves_ball _ := ⟨(), a ∘ radialShrink, rfl, preserves_comp_radialShrink ha⟩
  reverses_ball _ := ⟨(), b ∘ radialShrink, rfl, preserves_comp_radialShrink
    (o := -P.orientation) hb⟩

/-- The points other than the centres of the two balls. -/
theorem forall_ball_ne_iff (ha : IsOrientedDisc P.orientation.toOther a)
    (hb : IsOrientedDisc (-P.orientation.toOther) b)
    (h : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) (x : P.carrier) :
    (∀ k s, (selfPair ha hb h).ball k s 0 ≠ ⟨(), x⟩) ↔
      x ∈ puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0) := by
  have h1 : ∀ s, (selfPair ha hb h).ball () s 0 = ⟨(), cond s (a 0) (b 0)⟩ := fun s => by
    show (⟨(), cond s (a (radialShrink 0)) (b (radialShrink 0))⟩ : Σ _ : Unit, P.carrier) = _
    rw [radialShrink_zero]
  constructor
  · intro H
    refine ⟨fun e => H () true ?_, fun e => H () false ?_⟩
    · rw [h1, mem_singleton_iff.1 e]
      rfl
    · rw [h1, mem_singleton_iff.1 e]
      rfl
  · rintro ⟨hxa, hxb⟩ ⟨⟩ s e
    rw [h1] at e
    have e' := eq_of_heq (Sigma.mk.inj e).2
    cases s
    · exact hxb e'.symm
    · exact hxa e'.symm

/-- Reversing the radius in the unit balls is inversion after the balls are stretched. -/
theorem exists_reversal_iff (ha : IsOrientedDisc P.orientation.toOther a)
    (hb : IsOrientedDisc (-P.orientation.toOther) b)
    (h : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1)) {p q : P.carrier}
    (hp : p ∈ puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) :
    (∃ u ∈ sphere (0 : E) 1, ∃ t ∈ Ioo (0 : ℝ) 1, (p = a (t • u) ∧ q = b ((1 - t) • u)) ∨
        (q = a (t • u) ∧ p = b ((1 - t) • u))) ↔
      ∃ k s v, (⟨(), p⟩ : Σ _ : Unit, P.carrier) = (selfPair ha hb h).ball k s v ∧
        (⟨(), q⟩ : Σ _ : Unit, P.carrier) = (selfPair ha hb h).ball k (!s) (inversion 0 1 v) := by
  constructor
  · rintro ⟨u, hu, t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨x, -, h1, h2⟩ := exists_radialShrink_eq (mem_sphere_zero_iff_norm.1 hu) ht
      exact ⟨(), true, x, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · obtain ⟨x, -, h1, h2⟩ := exists_radialShrink_eq (mem_sphere_zero_iff_norm.1 hu) ht
      refine ⟨(), false, inversion 0 1 x, by rw [← h2]; rfl, ?_⟩
      rw [EuclideanGeometry.inversion_inversion _ one_ne_zero, ← h1]
      rfl
  · rintro ⟨⟨⟩, s, v, h1, h2⟩
    have hv : v ≠ 0 := fun e => (forall_ball_ne_iff ha hb h p).2 hp () s (by rw [h1, e])
    have h1' : p = cond s (a (radialShrink v)) (b (radialShrink v)) := eq_of_heq (Sigma.mk.inj h1).2
    have h2' : q = cond (!s) (a (radialShrink (inversion 0 1 v)))
      (b (radialShrink (inversion 0 1 v))) := eq_of_heq (Sigma.mk.inj h2).2
    cases s
    · obtain ⟨u, hu, t, ht, e1, e2⟩ := exists_smul_radialShrink (x := inversion 0 1 v)
        ((EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hv)
      rw [EuclideanGeometry.inversion_inversion _ one_ne_zero] at e2
      exact ⟨u, hu, t, ht, .inr ⟨h2'.trans (congrArg a e1), h1'.trans (congrArg b e2)⟩⟩
    · obtain ⟨u, hu, t, ht, e1, e2⟩ := exists_smul_radialShrink hv
      exact ⟨u, hu, t, ht, .inl ⟨h1'.trans (congrArg a e1), h2'.trans (congrArg b e2)⟩⟩

/-- **Sums of a manifold with itself.**  Let `a` and `b` be an orientation preserving and an
orientation reversing disc of the closed oriented manifold `P` with disjoint closed unit balls.  Let
`ψ` be a map to `N` defined off the centres of the discs and `j` a map that extends it to `P`, with
any values at the two centres.  Then `ψ` presents `N` as the sum of `P` with itself along `a` and
`b`, in the sense of `Canon.IsSelfSumBy`, exactly when `j` presents `N` as the result of the
official gluing of `P` along the pair of unit balls. -/
theorem isSelfSumBy_iff (ha : IsOrientedDisc P.orientation.toOther a)
    (hb : IsOrientedDisc (-P.orientation.toOther) b)
    (h : Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1))
    {ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N.carrier}
    {j : P.carrier → N.carrier}
    (hj : ∀ p : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)), j p = ψ p) :
    IsSelfSumBy P.orientation.toOther N.orientation.toOther a b ψ ↔
      (selfPair ha hb h).IsGluedBy N fun p => j p.2 := by
  let U := puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)
  have hval := U.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞)
  have hjψ : j ∘ Subtype.val = ψ := funext hj
  have hcent := forall_ball_ne_iff ha hb h
  constructor
  · intro H
    have hl : ∀ x : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x := fun x =>
      (hval x).of_comp_right (by rw [hjψ]; exact H.isLocalDiffeomorph x)
    refine ⟨fun _ x hx => ?_, fun y => ?_, fun p q hp hq => ?_⟩
    · have hx' := (hcent x).1 hx
      refine ⟨hl ⟨x, hx'⟩, (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_⟩
      exact PreservesOrientationAt.of_comp_right (f := Subtype.val) (x := ⟨x, hx'⟩)
        (P.orientation.toOther.isOrientationPreserving_restrict _ ⟨x, hx'⟩)
        (by rw [hjψ]; exact H.orientation ⟨x, hx'⟩) ((hl ⟨x, hx'⟩).mdifferentiableAt (by simp))
        ((hval ⟨x, hx'⟩).mdifferentiableAt (by simp))
    · obtain ⟨x, rfl⟩ := H.surjective y
      exact ⟨⟨(), x⟩, (hcent x).2 x.2, hj x⟩
    · obtain ⟨⟨⟩, p⟩ := p
      obtain ⟨⟨⟩, q⟩ := q
      have hp' := (hcent p).1 hp
      have hq' := (hcent q).1 hq
      have key := H.eq_iff ⟨p, hp'⟩ ⟨q, hq'⟩
      rw [← hj, ← hj, Subtype.mk.injEq] at key
      refine key.trans (or_congr ?_ (exists_reversal_iff ha hb h hp'))
      simp
  · rintro ⟨hl, hs, he⟩
    have hl' : ∀ x : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x := fun x =>
      (hl () x ((hcent x).2 x.2)).1
    have ho : ∀ x : U, PreservesOrientationAt P.orientation.toOther N.orientation.toOther j x :=
      fun x => (P.orientation.preservesAt_iff_other N.orientation j x).1
        (hl () x ((hcent x).2 x.2)).2
    refine ⟨ha, hb, h, fun x => ?_, fun x => ?_, fun y => ?_, fun p q => ?_⟩
    · rw [← hjψ]
      exact (hval x).comp (g := j) (hg := hl' x)
    · rw [← hjψ]
      exact PreservesOrientationAt.comp (g := j) (f := Subtype.val) (ho x)
        (P.orientation.toOther.isOrientationPreserving_restrict _ x)
        ((hl' x).mdifferentiableAt (by simp)) ((hval x).mdifferentiableAt (by simp))
    · obtain ⟨⟨⟨⟩, x⟩, hx, rfl⟩ := hs y
      exact ⟨⟨x, (hcent x).1 hx⟩, (hj _).symm⟩
    · rw [← hj, ← hj]
      refine (he ⟨(), p⟩ ⟨(), q⟩ ((hcent p).2 p.2) ((hcent q).2 q.2)).trans
        (or_congr ⟨fun e => Subtype.ext (eq_of_heq (Sigma.mk.inj e).2), fun e => by rw [e]⟩
          (exists_reversal_iff ha hb h p.2).symm)

end Published2.Links.SelfSum
