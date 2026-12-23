/-
Functions that are domains of classes between two generators.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex

/-!
# Domains between generators

A function on the surface of a diagram is a domain between two generators when some class of discs
has it.  Such domains add up along a chain of generators, and a domain and its start determine
the end.

## Main definitions

* `FurtherProofs.TautFoliation.HasDomain D x y f`: some class from `x` to `y` has the domain `f`.
* `FurtherProofs.TautFoliation.baseRegion`: the region of a basepoint.

## Main results

* `FurtherProofs.TautFoliation.HasDomain.eq_of_eqOn`: the end is determined.
* `FurtherProofs.TautFoliation.HasDomain.eqOn_of_nonneg`: on an admissible diagram a domain that
  vanishes off the regions of the basepoints is the only one without negative coefficient.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Some class of discs from `x` to `y` has the domain `f`. -/
def HasDomain (D : PointedDiagram) (x y : D.Generator) (f : D.Surface → ℤ) : Prop :=
  ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f

/-- The region of a basepoint. -/
def baseRegion (D : PointedDiagram) (i : Fin D.k) : Set D.Surface :=
  connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i)

variable {D : PointedDiagram}

/-- A basepoint lies in its region. -/
theorem w_mem_baseRegion (i : Fin D.k) : D.w i ∈ baseRegion D i :=
  mem_connectedComponentIn (D.w_notMem i)

/-- The regions of two basepoints are disjoint. -/
theorem eq_of_mem_baseRegion {i j : Fin D.k} {p : D.Surface} (hi : p ∈ baseRegion D i)
    (hj : p ∈ baseRegion D j) : i = j := by
  have hs : ∀ m, baseRegion D m ⊆ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) :=
    fun m => isPreconnected_connectedComponentIn.subset_connectedComponentIn (w_mem_baseRegion m)
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_left))
  have hp := connectedComponentIn_subset _ _ (hs i hi)
  refine (D.lower_component p hp).unique ?_ ?_
  · rw [← connectedComponentIn_eq (hs i hi)]
    exact mem_connectedComponentIn fun h => D.w_notMem i (.inl h)
  · rw [← connectedComponentIn_eq (hs j hj)]
    exact mem_connectedComponentIn fun h => D.w_notMem j (.inl h)

/-- The characteristic function of the region of a basepoint is constant on the regions. -/
theorem isRegionConstant_indicator (i : Fin D.k) :
    (Cells.cellPair D).IsRegionConstant ((baseRegion D i).indicator 1) := fun p hp q hq => by
  classical
  have h : q ∈ baseRegion D i ↔ p ∈ baseRegion D i :=
    ⟨fun h => ((connectedComponentIn_eq h).trans (connectedComponentIn_eq hq).symm).superset
      (mem_connectedComponentIn hp), fun h => (connectedComponentIn_eq h).superset hq⟩
  rw [indicator_apply, indicator_apply]
  exact if_congr h rfl rfl

open Classical in
/-- The characteristic function of the regions of some basepoints. -/
theorem sum_indicator_baseRegion (B : Finset (Fin D.k)) {i : Fin D.k} {p : D.Surface}
    (hp : p ∈ baseRegion D i) :
    (∑ j ∈ B, (baseRegion D j).indicator 1 : D.Surface → ℤ) p = if i ∈ B then 1 else 0 := by
  have h : ∀ j, (baseRegion D j).indicator (1 : D.Surface → ℤ) p = if i = j then 1 else 0 :=
    fun j => by
      rw [indicator_apply]
      exact if_congr ⟨eq_of_mem_baseRegion hp, fun h => h ▸ hp⟩ rfl rfl
  simp [Finset.sum_apply, h]

namespace HasDomain

variable {x y z : D.Generator} {f g : D.Surface → ℤ}

/-- Domains add up. -/
theorem trans (h : HasDomain D x y f) (h' : HasDomain D y z g) : HasDomain D x z (f + g) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨_, isDomain_juxtapose x.2 y.2 z.2 hφ hψ⟩

/-- The inverse class has the opposite domain. -/
theorem symm (h : HasDomain D x y f) : HasDomain D y x (-f) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 y.2 φ
  exact ⟨ψ, hψ f hφ⟩

/-- Zero is a domain from a generator to itself. -/
theorem refl (x : D.Generator) : HasDomain D x x 0 := by
  obtain ⟨f, hf⟩ := exists_isDomain ((WhitneyPath.classEquiv x.2 x.2).symm
    (Path.Homotopic.Quotient.refl _) :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
  have h : HasDomain D x x f := ⟨_, hf⟩
  exact add_neg_cancel f ▸ h.trans h.symm

/-- A domain is constant on the regions. -/
theorem isRegionConstant (h : HasDomain D x y f) : (Cells.cellPair D).IsRegionConstant f :=
  Cells.CurvePair.isRegionConstant_of_isDomain h.choose_spec

/-- The values on the region of a basepoint. -/
theorem apply_eq (h : HasDomain D x y f) {i : Fin D.k} {p : D.Surface} (hp : p ∈ baseRegion D i) :
    f p = f (D.w i) :=
  h.isRegionConstant _ (D.w_notMem i) p hp

/-- **The start and the domain determine the end.** -/
theorem eq_of_eqOn (h : HasDomain D x y f) (h' : HasDomain D x z g)
    (hfg : EqOn f g (offCurves (range ∘ D.lower) (range ∘ D.upper))) : y = z := by
  obtain ⟨φ, hφ⟩ := h.symm.trans h'
  refine Cells.eq_of_dartValue_eq_zero hφ (funext fun e => ?_)
  have := hfg ((Cells.cellPair D).cornerPoint_mem_off e)
  simp [Cells.CurvePair.dartValue, this]

/-- On an admissible diagram a domain that vanishes off the regions of the basepoints is the only
one with its values at the basepoints and without negative coefficient. -/
theorem eqOn_of_nonneg (hadm : D.IsAdmissible) (h : HasDomain D x y f) (h' : HasDomain D x y g)
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)
    (hg : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), (∀ i, p ∉ baseRegion D i) → g p = 0)
    (hfg : ∀ i, f (D.w i) = g (D.w i)) :
    EqOn f g (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  have hP := D.isPeriodicDomain_sub hψ hφ fun i => (hfg i).symm
  have hoff : (univ : Set D.Surface) \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := (compl_eq_univ_sdiff _).symm
  intro p hp
  refine sub_eq_zero.1 (hadm _ hP (fun q hq => ?_) p (hoff ▸ hp))
  by_cases hq' : ∀ i, q ∉ baseRegion D i
  · simpa [hg q (hoff ▸ hq) hq'] using hf q (hoff ▸ hq)
  · obtain ⟨i, hi⟩ := not_forall_not.1 hq'
    have := hP.1 (D.w i) (hoff ▸ D.w_notMem i) q (hoff ▸ hi)
    rw [this, hP.2.1 _ (mem_range_self i)]

end HasDomain

end FurtherProofs.TautFoliation

end
