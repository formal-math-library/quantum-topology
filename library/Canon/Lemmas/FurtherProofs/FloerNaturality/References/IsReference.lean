/-
References for diagrams with one basepoint.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.ReferenceFamily

/-!
# References for diagrams with one basepoint

Finitely many systems of attaching circles on one pointed surface have a common reference that is
equivalent to a given system.  It joins every multi-diagram made of some of these systems and keeps
it admissible.  A second reference, for the systems and the first one, joins after it.

## Main definitions

* `FurtherProofs.FloerNaturality.IsReference`: the references.

## Main results

* `FurtherProofs.FloerNaturality.exists_isReference`: references exist.
* `FurtherProofs.FloerNaturality.IsReference.isFurtherFamily`: they join multi-diagrams.
* `FurtherProofs.FloerNaturality.IsReference.isAdmissible`: and keep them admissible.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily
  isDiagramFamily_of_isAttachingFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The family `a` of attaching circles at `z` is a *reference* for the families `c j`: it crosses
them, passes through no crossing of two of them and has tips in their complement. -/
structure IsReference {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {ι : Type*} (z : S) (c : ι → Fin d → Circle → S) (a : Fin d → Circle → S) : Prop where
  isAttachingFamily : IsAttachingFamily a z
  crosses : ∀ j, CurveFamily.Crosses (c j) a
  disjoint_crossings : ∀ i j, CurveFamily.Crosses (c i) (c j) →
    Disjoint (circleSet (c i) ∩ circleSet (c j)) (circleSet a)
  hasTips : HasTips {z} (⋃ j, circleSet (c j)) a

/-- In a diagram with one basepoint the basepoints are this point. -/
theorem range_w_eq_singleton {k : ℕ} (hk : k = 1) {S : Type*} (w : Fin k → S) (m : Fin k) :
    range w = {w m} := by
  subst hk
  exact eq_singleton_iff_unique_mem.2
    ⟨mem_range_self m, by rintro _ ⟨k, rfl⟩; rw [Subsingleton.elim k m]⟩

/-- **References exist**, equivalent to a given family. -/
theorem exists_isReference {D : PointedDiagram} (hk : D.k = 1) (m : Fin D.k) {ι : Type*} [Finite ι]
    {c : ι → Fin D.d → Circle → D.Surface} (hc : ∀ j, IsAttachingFamily (c j) (D.w m))
    {a₀ : Fin D.d → Circle → D.Surface} (ha₀ : IsAttachingFamily a₀ (D.w m)) :
    ∃ a, IsReference (D.w m) c a ∧ AreEquivalentFamilies (D.w m) a₀ a := by
  have hw := range_w_eq_singleton hk D.w m
  have hc' := fun j => isDiagramFamily_of_isAttachingFamily hk (hc j)
  obtain ⟨a, ha, hia, hca, hX, hta⟩ := exists_reference hc'
    (isDiagramFamily_of_isAttachingFamily hk ha₀) (finite_singleton (D.w m)) hw.subset
    (disjoint_singleton_left.2 ha₀.2.2.2) (finite_crossings hc')
  refine ⟨a, ⟨isAttachingFamily_of_isDiagramFamily hk ha m, hca, fun i j h => hX.mono_left ?_,
    hw ▸ hta⟩, .single (Or.inl hia)⟩
  exact fun x hx => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, hx⟩⟩⟩

variable {n : ℕ} {M : MultiDiagram n} {ι : Type*} {c : ι → Fin M.d → Circle → M.Surface}
  {a b : Fin M.d → Circle → M.Surface}

/-- The families of a multi-diagram with a further family. -/
theorem exists_addFamily_curve_eq {h : M.IsFurtherFamily b} (hM : ∀ i, ∃ j, M.curve i = c j)
    (i : Fin (n + 1)) : ∃ j : Option ι, (M.addFamily h).curve i = j.elim b c := by
  cases i using Fin.lastCases with
  | last => exact ⟨none, by simp⟩
  | cast i =>
    obtain ⟨j, hj⟩ := hM i
    exact ⟨some j, by simpa using hj⟩

namespace IsReference

variable (hk : M.k = 1) {m : Fin M.k} (h : IsReference (M.w m) c a) (hM : ∀ i, ∃ j, M.curve i = c j)

include hk h hM

/-- **A reference joins the multi-diagrams** made of the given families. -/
theorem isFurtherFamily : M.IsFurtherFamily a := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have ha := h.isAttachingFamily
  refine ⟨ha.1, ha.2.1, fun k => Subsingleton.elim m k ▸ ha.2.2.2, fun p hp =>
    ⟨m, ha.2.2.1.subset_connectedComponentIn hp subset_rfl ha.2.2.2,
      fun _ _ => Subsingleton.elim _ _⟩, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨l, hl⟩ := hM i
    exact hl ▸ h.crosses l
  · obtain ⟨l, hl⟩ := hM i
    obtain ⟨l', hl'⟩ := hM j
    have hcr : CurveFamily.Crosses (c l) (c l') := hl ▸ hl' ▸ M.transverse i j hij
    rw [hl, hl']
    exact (h.disjoint_crossings l l' hcr).inter_eq

/-- **It keeps them admissible.** -/
theorem isAdmissible (hadm : M.IsAdmissible) :
    (M.addFamily (h.isFurtherFamily hk hM)).IsAdmissible :=
  ((range_w_eq_singleton hk M.w m ▸ h.hasTips).mono (iUnion_subset fun i => by
    obtain ⟨j, hj⟩ := hM i
    rw [hj]
    exact subset_iUnion (fun j => circleSet (c j)) j)).isAdmissible hadm

end IsReference

end FurtherProofs.FloerNaturality
