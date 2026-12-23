/-
The multiplicities of a twisted curve near the puncture.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.EastInfinity

/-!
# The domain of a twisted curve at the puncture

The twist does not act near the puncture, so that there the multiplicity of a twisted curve at a
point is the number of its preimages, that is of the chords that pass the point.

## Main results

* `BorderedFloer.Isotopy.EastInfinity.domain_eq_chordCount_of_isSimpleCurve`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.EastInfinity

open BorderedFloer.EastInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {V : Set H.Surface} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- **The domain at the puncture**: the number of chords passing the point. -/
theorem domain_eq_chordCount_of_isSimpleCurve (hc : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {n : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioc (-(2 * π)) 0) (hoff : ∀ p, t ≠ H.angle p) :
    n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = chordCount H.1 ρs t := by
  obtain ⟨B, hB, hnB⟩ := Adjunction.exists_countable_ncard hc hJ hn
  obtain ⟨ε, hε, hnear⟩ := exists_ncard_preimage_near hc hV fun s hs => (hJ.2 s hs).2
  set P : ℝ → H.Surface := fun a => H.endChart.symm ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    with hP
  obtain ⟨hpc, hoffc⟩ := DomainFiniteness.sector_spec H.1 (A := {t}) isPreconnected_singleton
    (singleton_subset_iff.2 ⟨ht.1.le, ht.2⟩) fun p h => hoff p (mem_singleton_iff.1 h).symm
  have hmem : ∀ a ∈ Ioo (0 : ℝ) 1, P a ∈ DomainFiniteness.sector H.1 {t} := fun a ha =>
    ⟨(a, t), ⟨ha, rfl⟩, rfl⟩
  have htgt : ∀ c ∈ Ioo (0 : ℝ) 1,
      (c : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := fun c hc => by
    rw [H.endChart_spec.2.2.1]
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hc.1, hc.2]
  have hinj : InjOn P (Ioo 0 (min ε 1)) := fun a ha b hb h =>
    Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _)
      (H.endChart.symm.injOn (htgt a ⟨ha.1, (lt_min_iff.1 ha.2).2⟩)
        (htgt b ⟨hb.1, (lt_min_iff.1 hb.2).2⟩) h))
  obtain ⟨a, ha, haB⟩ : ∃ a ∈ Ioo (0 : ℝ) (min ε 1), P a ∉ B := by
    by_contra! hall
    exact (lt_min hε one_pos).not_ge (Cardinal.Real.Ioo_countable_iff.1
      (MapsTo.countable_of_injOn (fun a ha => hall a ha) hinj hB))
  have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, (lt_min_iff.1 ha.2).2⟩
  have hsupp : P a ∉ H.twist.support := fun h =>
    disjoint_left.1 H.twist.disjoint_support h (H.endChart.map_target (htgt a ha1))
  show n (P s) = _
  rw [← Adjunction.domain_eq_of_mem hc hn (hoffc (hmem s hs))
      (hpc.subset_connectedComponentIn (hmem s hs) hoffc (hmem a ha1)),
    hnB _ fun h => h.elim (fun h => h.elim (hoffc (hmem a ha1)) hsupp) haB,
    ← hnear a ⟨ha.1, (lt_min_iff.1 ha.2).1⟩ t ht]

end BorderedFloer.Isotopy.EastInfinity
