/-
The fundamental group of a closed hyperbolic 3-manifold is word-hyperbolic.
-/
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor

/-!
# Closed hyperbolic 3-manifolds have word-hyperbolic groups

Let `S` be a complete hyperbolic structure on a compact space.

## Main results

* `Hyperbolic.CompleteStructure.exists_dist_orbit_le`: the orbits are cobounded.
* `Hyperbolic.CompleteStructure.finite_dist_orbit_le`: few elements move a point a short way.
* `Hyperbolic.CompleteStructure.isWordHyperbolic_of_mulEquiv`: a group isomorphic to the group
  of `S` is word-hyperbolic.
* `Hyperbolic.CompleteStructure.nonempty_mulEquiv_fundamentalGroup`: the group of `S` is the
  fundamental group.
* `Hyperbolic.CompleteStructure.isWordHyperbolic_fundamentalGroup`: the fundamental group is
  word-hyperbolic.
* `Hyperbolic.CompleteStructure.isQuasiconvex_of_orbit`: a subgroup whose orbit is nearly convex
  is quasiconvex.
-/

open Set Metric Topology

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Only finitely many elements of the group move a point at most a given distance. -/
theorem finite_dist_orbit_le (o : UpperHalfSpace) (r : ℝ) :
    {g : S.Γ | dist o (g.1 o) ≤ r}.Finite := by
  refine ((S.properlyDiscontinuous o |r|).preimage Subtype.val_injective.injOn).subset
    fun g hg => ⟨g.2, g.1 o, ⟨o, mem_closedBall_self (abs_nonneg r), rfl⟩, ?_⟩
  rw [mem_closedBall, dist_comm]
  exact hg.trans (le_abs_self r)

/-- On a compact space every point of hyperbolic space is within a fixed distance of each orbit. -/
theorem exists_dist_orbit_le [CompactSpace X] (o : UpperHalfSpace) :
    ∃ D : ℝ, ∀ p : UpperHalfSpace, ∃ g : S.Γ, dist p (g.1 o) ≤ D := by
  have hcov := S.proj_isQuotientCoveringMap
  have hopen : IsOpenMap S.proj := hcov.isCoveringMap.isLocalHomeomorph.isOpenMap
  obtain ⟨D, hD⟩ := isCompact_univ.elim_directed_cover (fun n : ℕ => S.proj '' ball o n)
    (fun n => hopen _ isOpen_ball)
    (fun x _ => by
      obtain ⟨p, rfl⟩ := hcov.surjective x
      obtain ⟨n, hn⟩ := exists_nat_gt (dist p o)
      exact mem_iUnion.2 ⟨n, p, hn, rfl⟩)
    (Monotone.directed_le fun m n hmn => image_mono (ball_subset_ball (by exact_mod_cast hmn)))
  refine ⟨D, fun p => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hD (mem_univ (S.proj p))
  have h : (Quotient.mk _ p : MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) = Quotient.mk _ q :=
    S.homeomorph.symm.injective hqp.symm
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  refine ⟨g, ?_⟩
  subst hg
  change dist (g.1 q) (g.1 o) ≤ D
  rw [g.1.dist_eq]
  exact (mem_ball.1 hq).le

/-- A group isomorphic to the group of a complete structure on a compact space is
word-hyperbolic. -/
theorem isWordHyperbolic_of_mulEquiv [CompactSpace X] {G : Type*} [Group G] (e : G ≃* S.Γ) :
    Group.IsWordHyperbolic G := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  refine Group.isWordHyperbolic_of_orbit (S.Γ.subtype.comp e.toMonoidHom) (o := o)
    dist_add_dist_le_max (by norm_num)
    (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    (D := D) (fun p => ?_) (fun r => ?_)
  · obtain ⟨g, hg⟩ := hD p
    exact ⟨e.symm g, by simpa using hg⟩
  · exact ((S.finite_dist_orbit_le o r).preimage e.injective.injOn).subset fun g hg => hg

/-- The fundamental group of a space with a complete structure is isomorphic to the group of the
structure. -/
theorem nonempty_mulEquiv_fundamentalGroup (x : X) :
    Nonempty (FundamentalGroup X x ≃* S.Γ) := by
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
  exact ⟨(S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩).trans
    (MulEquiv.inv' S.Γ).symm⟩

include S in
/-- The fundamental group of a closed hyperbolic 3-manifold is word-hyperbolic. -/
theorem isWordHyperbolic_fundamentalGroup [CompactSpace X] (x : X) :
    Group.IsWordHyperbolic (FundamentalGroup X x) :=
  S.isWordHyperbolic_of_mulEquiv (S.nonempty_mulEquiv_fundamentalGroup x).some

/-- A subgroup of a group isomorphic to the group of a complete structure on a compact space is
quasiconvex when the segments between two points of its orbit stay near the orbit. -/
theorem isQuasiconvex_of_orbit [CompactSpace X] {G : Type*} [Group G] (e : G ≃* S.Γ)
    {T : Set G} (hT : T.Finite) (hgen : Subgroup.closure T = ⊤) {H : Subgroup G}
    {o : UpperHalfSpace} {K : ℝ}
    (hH : ∀ a ∈ H, ∀ b ∈ H, ∀ f : ℝ → UpperHalfSpace, f 0 = (e a).1 o →
      f (dist ((e a).1 o) ((e b).1 o)) = (e b).1 o →
      (∀ s ∈ Icc 0 (dist ((e a).1 o) ((e b).1 o)), ∀ t ∈ Icc 0 (dist ((e a).1 o) ((e b).1 o)),
        dist (f s) (f t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist ((e a).1 o) ((e b).1 o)), ∃ h ∈ H, dist (f t) ((e h).1 o) ≤ K) :
    H.IsQuasiconvex T := by
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  refine Subgroup.isQuasiconvex_of_orbit (S.Γ.subtype.comp e.toMonoidHom) (o := o)
    dist_add_dist_le_max (by norm_num)
    (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    (D := D) (fun p => ?_) (fun r => ?_) hT hgen (K := K) hH
  · obtain ⟨g, hg⟩ := hD p
    exact ⟨e.symm g, by simpa using hg⟩
  · exact ((S.finite_dist_orbit_le o r).preimage e.injective.injOn).subset fun g hg => hg

end Hyperbolic.CompleteStructure
