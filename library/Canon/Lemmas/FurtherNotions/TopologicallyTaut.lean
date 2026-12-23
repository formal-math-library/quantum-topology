/-
Tautness of foliations of codimension one: one closed transversal through all the leaves.
-/
import Canon.Lemmas.Topology.Pseudogroup.Transversal

/-!
# One closed transversal through all the leaves

A foliation of codimension one is taut when some closed curve transverse to the leaves meets each
of them.  `Topology.Pseudogroup.IsTopologicallyTaut` asks for such a curve leaf by leaf.  On a
compact connected space the two conditions agree, with no assumption on transverse orientations.
For a foliation with a transverse orientation a closed transversal crosses all the leaves in the
same direction, so that the one curve can be taken to cross them in the positive direction.

## Main results

* `FurtherNotions.isTopologicallyTaut_iff_exists_forall`: on a compact connected space every leaf
  meets a closed transversal if and only if one closed transversal meets every leaf.
* `FurtherNotions.increasing_or_decreasing_of_isClosedTransversal`: a closed transversal of a
  transversely oriented foliation crosses the leaves in one direction.
* `FurtherNotions.isTopologicallyTaut_iff_exists_increasing`: for a transversely oriented foliation of
  a compact connected space, tautness is one positively transverse closed curve through all leaves.
-/

namespace FurtherNotions

open Set Filter Topology.Pseudogroup
open scoped _root_.Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {F : CodimensionFoliation n 1 M}

/-- On a compact connected space, every leaf of a foliation of codimension one meets a closed
transversal if and only if one closed transversal meets every leaf.  The foliation need not have
a transverse orientation. -/
theorem isTopologicallyTaut_iff_exists_forall [CompactSpace M] [ConnectedSpace M] :
    IsTopologicallyTaut F ↔ ∃ γ, IsClosedTransversal F γ ∧ ∀ x, ∃ t, γ t ∈ leaf F x :=
  ⟨exists_transversal_all_leaves, fun ⟨γ, hγ, h⟩ x => ⟨γ, hγ, h x⟩⟩

/-- The direction in which a curve crosses the plaques of a chart is kept by a change of chart
that keeps the transverse direction. -/
theorem eventually_lt_of_preservesTransverseDirection
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (h : PreservesTransverseDirection φ ψ) {γ : ℝ → M} (hγ : Continuous γ) {t : ℝ}
    (hφ : γ t ∈ φ.source) (hψ : γ t ∈ ψ.source) :
    ∃ δ > 0, ∀ a ∈ Ioo (t - δ) (t + δ), ∀ b ∈ Ioo (t - δ) (t + δ),
      (φ (γ a)).2 0 < (φ (γ b)).2 0 → (ψ (γ a)).2 0 < (ψ (γ b)).2 0 := by
  obtain ⟨U, hU, h⟩ := h (φ (γ t)) ⟨φ.map_source hφ, by
    show φ.symm (φ (γ t)) ∈ ψ.source
    rwa [φ.left_inv hφ]⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
    ((hγ.continuousAt.eventually (φ.open_source.mem_nhds hφ)).and
      (((φ.continuousAt hφ).comp hγ.continuousAt).eventually hU))
  have hb' : ∀ a ∈ Ioo (t - δ) (t + δ), γ a ∈ φ.source ∧ φ (γ a) ∈ U := fun a ha =>
    hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2])
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  have := h _ (hb' a ha).2 _ (hb' b hb).2 hab
  simpa only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv (hb' a ha).1,
    φ.left_inv (hb' b hb).1] using this

/-- Let `S` be a set of charts that covers the space and gives a transverse orientation.  Along a
closed transversal the transverse coordinate is locally increasing in all charts of `S`, or it is
locally decreasing in all of them: the curve crosses the leaves in one direction. -/
theorem increasing_or_decreasing_of_isClosedTransversal
    {S : Set (OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))}
    (hS : S ⊆ F.charts) (hcov : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ)
    {γ : ℝ → M} (hγ : IsClosedTransversal F γ) :
    (∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
        StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))) ∨
      ∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
        StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
  have shrink : ∀ {t d e : ℝ}, d ≤ e → Ioo (t - d) (t + d) ⊆ Ioo (t - e) (t + e) := fun h =>
    Ioo_subset_Ioo (by linarith) (by linarith)
  -- the parameters at which the curve goes up, and those at which it goes down
  let P : Set ℝ := {t | ∃ φ ∈ S, γ t ∈ φ.source ∧ ∃ δ > 0,
    StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))}
  let Q : Set ℝ := {t | ∃ φ ∈ S, γ t ∈ φ.source ∧ ∃ δ > 0,
    StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))}
  have hP : ∀ t ∈ P, ∀ ψ ∈ S, γ t ∈ ψ.source → ∃ δ > 0,
      StrictMonoOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
    rintro t ⟨φ, hφ, ht, δ, hδ, hm⟩ ψ hψ htψ
    obtain ⟨ε, hε, h⟩ :=
      eventually_lt_of_preservesTransverseDirection (hdir φ hφ ψ hψ) hγ.1 ht htψ
    exact ⟨min δ ε, lt_min hδ hε, fun a ha b hb hab =>
      h a (shrink (min_le_right _ _) ha) b (shrink (min_le_right _ _) hb)
        (hm (shrink (min_le_left _ _) ha) (shrink (min_le_left _ _) hb) hab)⟩
  have hQ : ∀ t ∈ Q, ∀ ψ ∈ S, γ t ∈ ψ.source → ∃ δ > 0,
      StrictAntiOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ)) := by
    rintro t ⟨φ, hφ, ht, δ, hδ, hm⟩ ψ hψ htψ
    obtain ⟨ε, hε, h⟩ :=
      eventually_lt_of_preservesTransverseDirection (hdir φ hφ ψ hψ) hγ.1 ht htψ
    exact ⟨min δ ε, lt_min hδ hε, fun a ha b hb hab =>
      h b (shrink (min_le_right _ _) hb) a (shrink (min_le_right _ _) ha)
        (hm (shrink (min_le_left _ _) ha) (shrink (min_le_left _ _) hb) hab)⟩
  have inner : ∀ {t δ : ℝ}, 0 < δ → ∀ᶠ s in 𝓝 t, ∃ ε > 0,
      Ioo (s - ε) (s + ε) ⊆ Ioo (t - δ) (t + δ) := fun {t δ} hδ => by
    filter_upwards [Ioo_mem_nhds (show t - δ / 2 < t by linarith)
      (show t < t + δ / 2 by linarith)] with s hs
    exact ⟨δ / 2, half_pos hδ, Ioo_subset_Ioo (by linarith [hs.1]) (by linarith [hs.2])⟩
  have hPo : IsOpen P := isOpen_iff_eventually.2 fun t ⟨φ, hφ, ht, δ, hδ, hm⟩ => by
    filter_upwards [hγ.1.continuousAt.eventually (φ.open_source.mem_nhds ht), inner hδ]
      with s hs ⟨ε, hε, hsub⟩
    exact ⟨φ, hφ, hs, ε, hε, hm.mono hsub⟩
  have hQo : IsOpen Q := isOpen_iff_eventually.2 fun t ⟨φ, hφ, ht, δ, hδ, hm⟩ => by
    filter_upwards [hγ.1.continuousAt.eventually (φ.open_source.mem_nhds ht), inner hδ]
      with s hs ⟨ε, hε, hsub⟩
    exact ⟨φ, hφ, hs, ε, hε, hm.mono hsub⟩
  have hPQ : ∀ t, t ∈ P ∨ t ∈ Q := fun t => by
    obtain ⟨φ, hφ, ht⟩ := hcov (γ t)
    obtain ⟨δ, hδ, hm | hm⟩ := hγ.2.2 t φ (hS hφ) ht
    · exact Or.inl ⟨φ, hφ, ht, δ, hδ, hm⟩
    · exact Or.inr ⟨φ, hφ, ht, δ, hδ, hm⟩
  have hdisj : ∀ t, t ∈ P → t ∉ Q := fun t htP htQ => by
    obtain ⟨φ, hφ, ht⟩ := hcov (γ t)
    obtain ⟨δ, hδ, hm⟩ := hP t htP φ hφ ht
    obtain ⟨ε, hε, ha⟩ := hQ t htQ φ hφ ht
    have hlt : t < t + min δ ε / 2 := by linarith [lt_min hδ hε]
    have h0 : ∀ d, min δ ε ≤ d → t ∈ Ioo (t - d) (t + d) ∧
        t + min δ ε / 2 ∈ Ioo (t - d) (t + d) := fun d hd => by
      have := lt_min hδ hε
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    exact lt_asymm (hm (h0 δ (min_le_left _ _)).1 (h0 δ (min_le_left _ _)).2 hlt)
      (ha (h0 ε (min_le_right _ _)).1 (h0 ε (min_le_right _ _)).2 hlt)
  by_cases h : (0 : ℝ) ∈ P
  · refine Or.inl fun t => hP t ?_
    by_contra ht
    obtain ⟨s, -, hsP, hsQ⟩ := isPreconnected_univ P Q hPo hQo (fun t _ => hPQ t)
      ⟨0, mem_univ _, h⟩ ⟨t, mem_univ _, (hPQ t).resolve_left ht⟩
    exact hdisj s hsP hsQ
  · refine Or.inr fun t => hQ t ((hPQ t).resolve_left fun ht => ?_)
    obtain ⟨s, -, hsP, hsQ⟩ := isPreconnected_univ P Q hPo hQo (fun t _ => hPQ t)
      ⟨t, mem_univ _, ht⟩ ⟨0, mem_univ _, (hPQ 0).resolve_left h⟩
    exact hdisj s hsP hsQ

/-- Let `S` be a set of charts that gives a transverse orientation to a foliation of codimension
one of a compact connected space.  The foliation is taut if and only if one closed curve crosses
every leaf, and crosses the leaves in the positive direction everywhere. -/
theorem isTopologicallyTaut_iff_exists_increasing [CompactSpace M] [ConnectedSpace M]
    {S : Set (OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))}
    (hS : S ⊆ F.charts) (hcov : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hdir : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) :
    IsTopologicallyTaut F ↔ ∃ γ, IsClosedTransversal F γ ∧
      (∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
        StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))) ∧
      ∀ x, ∃ t, γ t ∈ leaf F x := by
  refine isTopologicallyTaut_iff_exists_forall.trans
    ⟨fun ⟨γ, hγ, hl⟩ => ?_, fun ⟨γ, hγ, _, hl⟩ => ⟨γ, hγ, hl⟩⟩
  obtain h | h := increasing_or_decreasing_of_isClosedTransversal hS hcov hdir hγ
  · exact ⟨γ, hγ, h, hl⟩
  · refine ⟨fun s => γ (-1 * s + 0), hγ.comp_affine (Or.inr rfl) 0, fun t φ hφ ht => ?_,
      fun x => ?_⟩
    · obtain ⟨δ, hδ, hm⟩ := h _ φ hφ ht
      exact ⟨δ, hδ, fun a ha b hb hab => hm ⟨by linarith [hb.2], by linarith [hb.1]⟩
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)⟩
    · obtain ⟨t, ht⟩ := hl x
      exact ⟨-t, by simpa using ht⟩

end FurtherNotions
