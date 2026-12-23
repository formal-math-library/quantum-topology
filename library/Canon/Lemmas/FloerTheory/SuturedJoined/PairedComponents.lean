/-
Diagrams in which each circle shares its component with another circle.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.CappedGroup
import Canon.Lemmas.FloerTheory.SuturedJoined.CappedClasses
import Canon.Lemmas.FloerTheory.SuturedJoined.ComponentHomotopy
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Two or more circles in each component that has one

Let every lower circle of a balanced diagram share its component with another one.  Then the loops
of each factor of the symmetric product commute up to homotopy, so corners from one generator to
another and back that bound a function of compact support bound a disc.  Hence generators joined
on a capping are joined on the diagram.

## Main results

* `FarFloer.Sutured.nonempty_whitneyClass_of_paired`: the class of a domain.
* `FarFloer.Sutured.isLinkedCapping_of_paired`: every capping keeps the linked generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Sutured
  SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- **A domain without outer part bounds a disc** when every lower circle shares its component
with another one. -/
theorem nonempty_whitneyClass_of_paired
    (hpair : ∀ k, ∃ l, l ≠ k ∧ D.lower l 1 ∈ connectedComponent (D.lower k 1))
    {x y : D.Generator} {n : D.Surface → ℤ}
    (hn : ∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ,
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ u,
        n w = n u)
    {K₀ : Set D.Surface} (hK₀ : IsCompact K₀) (hnK : ∀ u ∉ K₀, n u = 0)
    {a₀ a₁ b₀ b₁ : Fin D.size → ℝ}
    (hax : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₀ k))) = (x : D.SymProduct))
    (hay : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₁ k))) = (y : D.SymProduct))
    (hby : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₀ k))) = (y : D.SymProduct))
    (hbx : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₁ k))) = (x : D.SymProduct))
    (hjA : ∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
      HasJump n (D.lower k) θ (crossCount θ (a₀ k) (a₁ k)))
    (hjB : ∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
      HasJump n (D.upper k) θ (crossCount θ (b₀ k) (b₁ k))) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  set T := (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) with hT
  have hTo : IsOpen Tᶜ := (((D.isCompact_iUnion_range ha).union
    (D.isCompact_iUnion_range hb)).isClosed).isOpen_compl
  set g : Fin D.size ⊕ Fin D.size → Circle → D.Surface := Sum.elim D.lower D.upper
  have hfin := finite_curves_inter ha hb D.crosses
  have hg : IsArrangement g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (k | k)
      exacts [ha.injective k, hb.injective k]
    · rintro (k | k)
      exacts [ha.contMDiff k, hb.contMDiff k]
    · rintro (k | k)
      exacts [ha.velocity_ne_zero k, hb.velocity_ne_zero k]
    · rintro (i | i) (j | j) hij <;> simp only [g, Sum.elim_inl, Sum.elim_inr]
      · have h : range (D.lower i) ∩ range (D.lower j) = ∅ :=
          (ha.disjoint fun h => hij (congrArg Sum.inl h)).inter_eq
        rw [h]
        exact finite_empty
      · exact hfin.subset (inter_subset_inter (subset_iUnion (fun k => range (D.lower k)) i)
          (subset_iUnion (fun k => range (D.upper k)) j))
      · exact hfin.subset (inter_comm _ _ ▸ inter_subset_inter
          (subset_iUnion (fun k => range (D.lower k)) j)
          (subset_iUnion (fun k => range (D.upper k)) i))
      · have h : range (D.upper i) ∩ range (D.upper j) = ∅ :=
          (hb.disjoint fun h => hij (congrArg Sum.inr h)).inter_eq
        rw [h]
        exact finite_empty
  -- the arcs along the circles
  set P := fun k => curvePath (D.lower k) (ha.continuous k) (a₀ k) (a₁ k)
  set Q := fun k => curvePath (D.upper k) (hb.continuous k) (b₁ k) (b₀ k)
  have hmem : ∀ k θ, D.lower k (Circle.exp θ) ∈ connectedComponent (D.lower k 1) := fun k θ =>
    (isPreconnected_range (ha.continuous k)).subset_connectedComponent (mem_range_self 1)
      (mem_range_self _)
  have hpair' : ∀ k, ∃ l ≠ k,
      D.lower l (Circle.exp (a₀ l)) ∈ connectedComponent (D.lower k (Circle.exp (a₀ k))) := by
    intro k
    obtain ⟨l, hl, hc⟩ := hpair k
    refine ⟨l, hl, ?_⟩
    rw [← connectedComponent_eq (hmem k _), connectedComponent_eq hc]
    exact hmem l _
  have hsum : ∀ (G : Type) [AddCommGroup G] (Θ : ∀ ⦃p q : D.Surface⦄, Path p q → G),
      IsPathInvariant Θ → ∑ k, Θ (P k) = ∑ k, Θ (Q k) := fun G _ Θ hΘ => by
    have h := hg.sum_curvePath_eq_zero hΘ (f := n) (fun p hp => ?_)
      (hK₀.of_isClosed_subset isClosed_closure
        (closure_minimal (fun p hp => by_contra fun h => hp.2 (hnK p h)) hK₀.isClosed))
      (s := Sum.elim a₀ b₀) (t := Sum.elim a₁ b₁) ?_
    · have hQ : ∀ k, Θ (Q k) = -Θ (curvePath (D.upper k) (hb.continuous k) (b₀ k) (b₁ k)) :=
        fun k => by
          rw [curvePath_eq_primitive _ hΘ, curvePath_eq_primitive _ hΘ, neg_sub]
      rw [Fintype.sum_sum_type] at h
      simp only [hQ, Finset.sum_neg_distrib, P]
      exact eq_neg_of_add_eq_zero_left h
    · have hpT : p ∈ Tᶜ := fun hpT => hp <| by
        rcases hpT with hpT | hpT <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hpT
        exacts [mem_iUnion.2 ⟨Sum.inl i, hi⟩, mem_iUnion.2 ⟨Sum.inr i, hi⟩]
      filter_upwards [hTo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpT)] with z hz
      exact hn p hpT z hz
    · rintro (k | k) θ hθ - -
      · exact hjA k θ fun j => hθ (Sum.inr j) Sum.inr_ne_inl
      · exact hjB k θ fun j => hθ (Sum.inl j) Sum.inl_ne_inr
  obtain ⟨H⟩ := (PathHomotopy.homotopic_of_paired P Q hpair' (hax.trans hbx.symm)
    (hay.trans hby.symm) hsum).symm
  let pa := (PathHomotopy.tuplePath P).cast hax.symm hay.symm
  let pb := (PathHomotopy.tuplePath Q).cast hbx.symm hby.symm
  obtain ⟨u, hu, -, -⟩ := exists_isWhitneyDisk_of_homotopic
    (Tα := torus (range ∘ D.lower)) (Tβ := torus (range ∘ D.upper))
    (pa := pa) (pb := pb) (fun t => ⟨fun k => P k t, fun k => mem_range_self _, rfl⟩)
    (fun t => ⟨fun k => Q k t, fun k => mem_range_self _, rfl⟩)
    (H.pathCast hax.symm hay.symm)
  exact ⟨Quot.mk _ ⟨u, hu⟩⟩

/-- **Every capping keeps the linked generators** when every lower circle shares its component
with another one. -/
theorem isLinkedCapping_of_paired [Nonempty D.Surface]
    (hpair : ∀ k, ∃ l, l ≠ k ∧ D.lower l 1 ∈ connectedComponent (D.lower k 1))
    {K : Set D.Surface} (C : D.Capping K) : IsLinkedCapping C := by
  rintro x y ⟨φ⟩
  obtain ⟨n, a₀, a₁, b₀, b₁, hnc, hK, hn, hax, hay, hby, hbx, hA, hB⟩ :=
    exists_jumps_of_capped_class C φ
  exact nonempty_whitneyClass_of_paired hpair hnc hK hn hax hay hby hbx hA hB

end FarFloer.Sutured

end
