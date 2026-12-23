import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleDiagram.Fibres
import Canon.Lemmas.Skein.TangleDiagram.VerticalArcs
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.Curve

/-!
# Vertical tangles over embedded arcs

An embedded arc contains no simple closed curve.  So the tangle which stands vertically over an
embedded arc of a surface has a diagram without crossings and without loops.

## Main results

* `Published2.EmbeddedArc.not_subset_range`: an embedded arc contains no simple closed curve.
* `Published2.EmbeddedArc.isSimpleClosedCurve_range`: periodic curves as simple closed curves.
* `Published2.EmbeddedArc.isInDiagramPosition_arcTangle`: the diagram of a vertical arc.
-/

open Set Skein Topology
open scoped Manifold ContDiff

namespace Published2.EmbeddedArc

/-- An embedded arc contains no simple closed curve. -/
theorem not_subset_range {X : Type*} [TopologicalSpace X] {γ : unitInterval → X}
    (hγ : IsEmbedding γ) {C : Set X} (hC : Surface.IsSimpleClosedCurve C) : ¬ C ⊆ range γ := by
  obtain ⟨f, hf, rfl⟩ := hC
  intro h
  let g : Circle → ℝ := fun z => (hγ.toHomeomorph.symm ⟨f z, h (mem_range_self z)⟩ : unitInterval)
  refine Circle.not_injective_of_continuous_real (f := g)
    (continuous_subtype_val.comp (hγ.toHomeomorph.symm.continuous.comp
      (hf.continuous.subtype_mk _))) fun z w e => hf.injective ?_
  exact congrArg Subtype.val (hγ.toHomeomorph.symm.injective (Subtype.ext e))

/-- A closed curve of period one which takes no value twice in a period is a simple closed
curve. -/
theorem isSimpleClosedCurve_range {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hc : Continuous γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) :
    Surface.IsSimpleClosedCurve (range γ) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  have hinj : Function.Injective hp.lift := by
    intro x y h
    obtain ⟨s, hs, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm.subset (mem_univ x)
    obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm.subset (mem_univ y)
    rw [zero_add] at hs ht
    exact congrArg _ (hi hs ht h)
  have h := Surface.isSimpleClosedCurve_range_of_injective
    ⟨hp.lift ∘ e.symm, (hc.quotient_lift _).comp e.symm.continuous⟩ (hinj.comp e.symm.injective)
  have hr : range (hp.lift ∘ e.symm) = range γ := by
    rw [e.symm.surjective.range_comp, ← QuotientAddGroup.mk_surjective.range_comp hp.lift]
    rfl
  exact hr ▸ h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {L : Type*}

/-- A vertical tangle over an embedded arc stands in diagram position, and its diagram has no
crossing and contains no curve which bounds a disc. -/
theorem isInDiagramPosition_arcTangle {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => verticalBand γ η r)
    (hc : ContinuousOn γ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0)
    (hi : InjOn γ (Icc 0 1)) (ε₀ ε₁ : L) :
    (arcTangle h ε₀ ε₁).IsInDiagramPosition ∧ (arcTangle h ε₀ ε₁).doublePoints = ∅ ∧
      ∀ C ⊆ Prod.fst '' (arcTangle h ε₀ ε₁).1.1, ¬ Surface.BoundsDisk C := by
  have hne : ∀ {j j' : Fin 1} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      γ t = γ t' → (j, t) = (j', t') := fun ht ht' e =>
    Prod.ext (Subsingleton.elim _ _) (hi ht ht' e)
  have hp := isDiagramPosition_verticalArcs (γ := fun _ => γ) (η := fun _ => η) (r := fun _ => r)
    (fun i : Fin 0 => i.elim0) h (fun _ => hd)
    (finite_empty.subset fun z ⟨j, j', t, ht, t', ht', hn, hz, hz'⟩ =>
      hn (hne ht ht' (hz.trans hz'.symm)))
    fun j j' t ht t' ht' hn e => absurd (hne ht ht' e) hn
  refine ⟨⟨0, 1, _, _, _, hp, rfl⟩, ?_, fun C hC hb => ?_⟩
  · rw [hp.doublePoints_eq rfl]
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨i | j, i' | j', t, ht, t', ht', hn, hz, hz'⟩
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · exact hn (congrArg (fun q : Fin 1 × ℝ => ((Sum.inr q.1 : Fin 0 ⊕ Fin 1), q.2))
        (hne ht ht' (hz.trans hz'.symm)))
  · let g : unitInterval → S := fun t => γ t
    have hg : IsEmbedding g := ((continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
      fun s t e => Subtype.ext (hi s.2 t.2 e)).isEmbedding
    refine not_subset_range hg hb.isSimpleClosedCurve fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := hC hx
    rw [arcTangle_bands] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨⟨q.1, hq.1⟩, rfl⟩

end Published2.EmbeddedArc
