/-
Identifications of orbifolds and of the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Identifications of orbifolds and of the manifolds over them

A partial diffeomorphism of the manifolds over two orbifolds lies over a map of the orbifolds.  If
other lifts of this map identify two bundles at the regular points, then the partial diffeomorphism
does so.  If the partial diffeomorphism identifies them and the points which are not regular are
alone in their fibres, then the map of the orbifolds does so.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isIdentificationOn_cover`
* `FurtherProofs.Orbifold.MetricBundle.isIdentification_of_cover`
* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_cover`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {j : OpenPartialHomeomorph X' X} {φ : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- **Partial diffeomorphisms of the manifolds** identify the bundles at the regular points if other
lifts of the map of the orbifolds do so. -/
theorem MetricBundle.isIdentificationOn_cover [I.Boundaryless] [I'.Boundaryless]
    (hφ : ContMDiffOn I' I ∞ φ φ.source) (hφ' : ContMDiffOn I I' ∞ φ.symm φ.target)
    (hj : ∀ y ∈ φ.source, proj (φ y) = j (proj y))
    (h : ∀ y ∈ φ.source, ∃ e, OrbifoldSpace.IsLift j (proj y) e ∧
      F'.cover.IsIdentificationOn F.cover e isOpen_regular) :
    F'.cover.IsIdentificationOn F.cover φ isOpen_regular := by
  refine .of_forall_exists dense_regular fun y hy => ?_
  obtain ⟨e, he, h1⟩ := h y hy
  have h2 := lift_mem_source y
  have h3 := move_base y
  set m := move (base y)
  have h4 : m.symm y = lift (proj y) := by rw [← h3, m.left_inv h2, h3]
  have hy' : y ∈ m.target := h3 ▸ m.map_source h2
  have h5 : IsMove I (proj : Cover I X → X) (e.symm.trans (m.trans φ)) :=
    ⟨(hφ.comp' (contMDiffOn_move _)).comp' he.contMDiffOn_symm,
      he.contMDiffOn.comp' ((contMDiffOn_move_symm _).comp' hφ'), fun {w} hw => by
        have h6 := he.proj_apply (e.map_target hw.1)
        rw [e.right_inv hw.1] at h6
        exact (hj _ hw.2.2).trans ((congrArg j (proj_move _ hw.2.1)).trans h6.symm)⟩
  have hze : m.symm y ∈ e.source := by
    rw [h4]
    exact he.lift_mem_source
  refine ⟨m.symm.trans (e.trans (e.symm.trans (m.trans φ))),
    ((F'.isIdentificationOn_move _).symm fun z => move_mem_regular_iff _).trans
      (h1.trans (F.isIdentificationOn_of_isMove h5) fun z hz => he.mem_regular_iff hz)
        fun z hz => ?_, ⟨hy', hze, e.map_source hze, ?_⟩, ?_⟩
  · rw [← move_mem_regular_iff (base y) (m.map_target hz), m.right_inv hz]
  · show e.symm (e (m.symm y)) ∈ (m.trans φ).source
    rw [e.left_inv hze]
    refine ⟨m.map_target hy', ?_⟩
    show m (m.symm y) ∈ φ.source
    rwa [m.right_inv hy']
  · filter_upwards [m.open_target.mem_nhds hy', (m.continuousAt_symm hy').eventually_mem
      (e.open_source.mem_nhds hze)] with z hz hze
    show φ z = φ (m (e.symm (e (m.symm z))))
    rw [e.left_inv hze, m.right_inv hz]

variable (hX' : IsSharp I' X') (hX : IsSharp I X)
  (h1 : ∀ u : Cover I X, u ∉ regular → ∀ z, proj z = proj u → z = u)
  (hj : ∀ y ∈ φ.source, proj y ∈ j.source ∧ proj (φ y) = j (proj y))
include hX' hX h1 hj

/-- Lifts at the chosen points, from a partial diffeomorphism of the manifolds. -/
private theorem exists_isLift (F : MetricBundle T V) (hφ : ContMDiffOn I' I ∞ φ φ.source)
    (hφ' : ContMDiffOn I I' ∞ φ.symm φ.target) {x : X'} (hx : lift x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph (Cover I X) (Cover I X),
      F.cover.IsIdentification F.cover ψ ∧ IsLift j x (φ.trans ψ) := by
  have h2 : proj (φ (lift x)) = j x := by rw [(hj _ hx).2, proj_lift]
  by_cases hr : φ (lift x) ∈ regular
  · have h3 := lift_mem_source (φ (lift x))
    have h4 := move_base (φ (lift x))
    have h5 := F.isIdentification_move (base (φ (lift x)))
    rw [h2] at h3 h4
    set b := (move (base (φ (lift x)))).restrOpen regular isOpen_regular
    have h6 : lift (j x) ∈ b.source := ⟨h3, by
      rw [← h2]
      exact lift_mem_regular_iff.2 hr⟩
    have h7 : b (lift (j x)) = φ (lift x) := h4
    have h8 : φ (lift x) ∈ b.target := h7 ▸ b.map_source h6
    refine ⟨b.symm, h5.symm, hX'.isLift hX (h5.symm.contMDiffOn.comp' hφ)
      (hφ'.comp' h5.symm.contMDiffOn_symm) ⟨hx, h8⟩ ?_
        fun u hu => ⟨(hj u hu.1).1, ?_⟩⟩
    · show b.symm (φ (lift x)) = _
      rw [← h7, b.left_inv h6]
    · refine Eq.trans ?_ (hj u hu.1).2
      exact (proj_move _ (b.map_target hu.2).1).symm.trans (congrArg proj (b.right_inv hu.2))
  · refine ⟨.refl _, F.cover.isIdentification_refl, ?_⟩
    rw [OpenPartialHomeomorph.trans_refl]
    exact hX'.isLift hX hφ hφ' hx (h1 _ hr _ (by rw [proj_lift, h2])).symm hj

variable (hl : ∀ x ∈ j.source, lift x ∈ φ.source)
include hl

/-- **Partial diffeomorphisms of the manifolds which identify the bundles** lie over maps of the
orbifolds which do so. -/
theorem MetricBundle.isIdentification_of_cover (h : F'.cover.IsIdentification F.cover φ) :
    F'.IsIdentification F j := fun x hx => by
  obtain ⟨ψ, hψ, h2⟩ :=
    exists_isLift hX' hX h1 hj F h.contMDiffOn h.contMDiffOn_symm (hl x hx)
  exact ⟨_, .of_cover h2 (h.trans hψ)⟩

/-- **Partial diffeomorphisms of the manifolds which keep the orientation** lie over maps of the
orbifolds which do so. -/
theorem MetricFrame.isPositive_of_cover (h : T'.cover.IsPositive T.cover φ) :
    T'.IsPositive T j := fun x hx => by
  obtain ⟨ψ, hψ, h2⟩ := exists_isLift hX' hX h1 hj (MetricBundle.trivial T ℝ) h.contMDiffOn
    h.contMDiffOn_symm (hl x hx)
  exact ⟨_, h2, h.trans hψ.isPositive⟩

end FurtherProofs.Orbifold
