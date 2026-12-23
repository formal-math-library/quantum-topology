/-
Elementary facts about Kirby diagrams.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Elementary facts about Kirby diagrams

* `HandleCalculus.KirbyDiagram.ofUndotted`: a framed link as a diagram without dots.
* `HandleCalculus.KirbyDiagram.sphereLinkingNumber_eq_zero_of_mem_dotted`: two dotted circles
  have linking number zero.
* `HandleCalculus.KirbyDiagram.isIsotopic_refl`, `HandleCalculus.KirbyDiagram.IsIsotopic.symm`,
  `HandleCalculus.KirbyDiagram.IsIsotopic.trans`: isotopy of diagrams is an equivalence relation.
* `HandleCalculus.KirbyDiagram.presents_of_isDottedPresentation`: a diagram in standard position
  presents what `Kirby.IsDottedPresentation` says.
* `HandleCalculus.KirbyDiagram.Presents.compactSpace`,
  `HandleCalculus.KirbyDiagram.Presents.nonempty`:
  presented manifolds are compact and not empty.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace HandleCalculus.KirbyDiagram

/-- A framed link as a diagram without dots. -/
def ofUndotted {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : KirbyDiagram where
  numComponents := n
  link := L
  dotted := ∅
  framing_dotted _ h := h.elim
  exists_discs := ⟨fun _ _ => ⟨EuclideanSpace.single 0 1, by simp⟩,
    fun _ h => h.elim, fun _ h => h.elim⟩

/-- Two dotted circles of a diagram have linking number zero: each bounds a disc that the other
does not meet. -/
theorem sphereLinkingNumber_eq_zero_of_mem_dotted (D : KirbyDiagram)
    {i j : Fin D.numComponents} (hi : i ∈ D.dotted) (hj : j ∈ D.dotted) :
    D.link.toLink.sphereLinkingNumber i j = 0 := by
  obtain ⟨Δ, hΔ, hdis⟩ := D.exists_discs
  by_cases hij : i = j
  · rw [hij, Knot.Link.sphereLinkingNumber_self]
  obtain ⟨hs, -, -, hb⟩ := hΔ j hj
  refine D.link.toLink.sphereLinkingNumber_eq_zero_of_disc i j hs hb fun w hw ⟨t, ht⟩ => ?_
  have h1 : D.link.toLink i t ∈ Δ i '' closedBall 0 1 :=
    ⟨Complex.exp (t * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I],
      (hΔ i hi).2.2.2 t⟩
  exact Set.disjoint_left.1 (hdis i hi j hj hij) h1 ⟨w, hw, ht.symm⟩

/-- Isotopy of diagrams is reflexive. -/
theorem isIsotopic_refl (D : KirbyDiagram) : D.IsIsotopic D :=
  ⟨Equiv.refl _, fun _ => false,
    Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl, fun _ => Iff.rfl⟩

/-- Isotopy of diagrams is symmetric. -/
theorem IsIsotopic.symm {D D' : KirbyDiagram} (h : D.IsIsotopic D') : D'.IsIsotopic D := by
  obtain ⟨e, ε, hi, hf, hd⟩ := h
  refine ⟨e.symm, fun j => ε (e.symm j), ?_, fun j => ?_, fun j => ?_⟩
  · refine (((hi.symm.sublink e.symm.toEmbedding).reorient fun j => ε (e.symm j))).trans
      (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => ?_))
    simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding,
      Knot.Link.flip_flip, Equiv.apply_symm_apply]
  · rw [hf, e.apply_symm_apply]
  · rw [hd, e.apply_symm_apply]

/-- Isotopy of diagrams is transitive. -/
theorem IsIsotopic.trans {D D' D'' : KirbyDiagram} (h : D.IsIsotopic D')
    (h' : D'.IsIsotopic D'') : D.IsIsotopic D'' := by
  obtain ⟨e, ε, hi, hf, hd⟩ := h
  obtain ⟨e', ε', hi', hf', hd'⟩ := h'
  refine ⟨e'.trans e, fun j => xor (ε (e' j)) (ε' j), ?_, fun j => (hf' j).trans (hf (e' j)),
    fun j => (hd' j).trans (hd (e' j))⟩
  refine ((Knot.Link.IsotopicB.of_eq ?_).trans ((hi.sublink e'.toEmbedding).reorient ε')).trans hi'
  refine Knot.Link.ext fun j t => ?_
  simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding,
    Equiv.trans_apply]
  cases ε (e' j) <;> cases ε' j <;> simp [Knot.Link.flip]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}

/-- A diagram in standard position presents what its dotted framed link presents. -/
theorem presents_of_isDottedPresentation {D : KirbyDiagram}
    (h : Kirby.IsDottedPresentation D.link D.dotted W o) : D.Presents W o :=
  ⟨D, isIsotopic_refl D, h⟩

/-- Isotopic diagrams present the same manifolds. -/
theorem Presents.of_isIsotopic {D D' : KirbyDiagram} (h : D'.Presents W o)
    (hi : D.IsIsotopic D') : D.Presents W o := by
  obtain ⟨D'', h1, h2⟩ := h
  exact ⟨D'', hi.trans h1, h2⟩

/-- A presented manifold is compact. -/
theorem Presents.compactSpace {D : KirbyDiagram} (h : D.Presents W o) : CompactSpace W := by
  obtain ⟨_, -, h⟩ := h
  exact h.compactSpace

/-- A presented manifold is not empty. -/
theorem Presents.nonempty {D : KirbyDiagram} (h : D.Presents W o) : Nonempty W := by
  obtain ⟨_, -, h⟩ := h
  exact h.nonempty

end HandleCalculus.KirbyDiagram

end
