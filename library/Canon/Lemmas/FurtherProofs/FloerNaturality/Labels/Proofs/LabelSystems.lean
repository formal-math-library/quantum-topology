/-
The generators with a label as sets for families of lower and upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangedLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TriangleLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies

/-!
# Generators with one label

The two families of a pair may change places when the label changes its sign.  So triangles with a
torsion corner keep labels on either side of the corner.  For lower and upper families of a
multi-diagram the generators with one label are a setting for the changes of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.labelGenerators`: the generators of a pair with a label.
* `FurtherProofs.FloerNaturality.chernTuples`: all tuples with a label on one surface.

## Main results

* `FurtherProofs.FloerNaturality.HasLabel.swap`: the other order of the families.
* `FurtherProofs.FloerNaturality.isClassClosed_labelGenerators`,
  `FurtherProofs.FloerNaturality.mem_labelGenerators_iff_upper`,
  `FurtherProofs.FloerNaturality.mem_labelGenerators_iff_lower`: discs and triangles.
* `FurtherProofs.FloerNaturality.labelGenerators_zero`: the label of torsion generators.
-/

open Set Filter Function Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {z : S} {κ κ' : H1 S} {x : SymmetricProductSpace S d}

section Pair

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
include ha hb hab

/-- **The label for the other order** of the families. -/
theorem HasLabel.swap [CompactSpace S] (h : HasLabel κ a b z x) : HasLabel (-κ) b a z x := by
  intro φ μ f q hbc hμ hf hq
  have hf' : IsDomain (range ∘ a) (range ∘ b) (Duality.classEquiv φ) f := fun w hw n =>
    (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hf w (fun h => hw h.symm) n)
  obtain ⟨p, q', hp, hq'⟩ := exists_hasTurns ha hb hf'
  obtain rfl := hq'.unique hb ha (Duality.crosses_symm hab) hq
  have e₁ := h _ μ f p ha.continuous ((Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') hb ha (Duality.crosses_symm hab) φ
      μ).2 hμ) hf' hp
  have e₂ := LinearMap.congr_fun
    (hp.circleSum_add_eq_zero ha hb hab (fun w hw => hf'.eventually_eq ha hb hw) hq') κ
  rw [LinearMap.add_apply, LinearMap.zero_apply] at e₂
  rw [map_neg, e₁]
  exact eq_neg_of_add_eq_zero_left e₂

/-- The label for both orders of the families. -/
theorem hasLabel_swap_iff [CompactSpace S] : HasLabel (-κ) b a z x ↔ HasLabel κ a b z x :=
  ⟨fun h => neg_neg κ ▸ h.swap hb ha (Duality.crosses_symm hab), fun h => h.swap ha hb hab⟩

/-- **The label is read on the common windings** of the two families. -/
theorem HasLabel.congr [CompactSpace S] (hae : ∀ k, Topology.IsEmbedding (a k))
    (hbe : ∀ k, Topology.IsEmbedding (b k))
    (hκ : ∀ L ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)), L κ = L κ')
    (h : HasLabel κ a b z x) : HasLabel κ' a b z x := by
  intro φ μ f p hac hμ hf hp
  obtain ⟨p', q, hp', hq⟩ := exists_hasTurns ha hb hf
  obtain rfl := hp'.unique ha hb hab hp
  refine (h φ μ f p' hac hμ hf hp).trans (hκ _ ⟨circleSum_mem_windingSpan hae p', ?_⟩)
  rw [eq_neg_of_add_eq_zero_left
    (hp.circleSum_add_eq_zero ha hb hab (fun w hw => hf.eventually_eq ha hb hw) hq)]
  exact neg_mem (circleSum_mem_windingSpan hbe q)

omit ha hb hab in
/-- Torsion generators have the label zero. -/
theorem _root_.FloerAnalysis.IsTorsionGenerator.hasLabel
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} (hza : ∀ k, z ∉ range (a k))
    (hzb : ∀ k, z ∉ range (b k)) (h : IsTorsionGenerator (range ∘ a) (range ∘ b) z x) :
    HasLabel 0 a b z x := fun φ μ f p hac hμ hf _ => by
  rw [map_zero, h φ μ (f z) hμ ((hf z (FloerTheory.mem_offCurves_of_notMem hza hzb) _).2 rfl),
    sub_self]

omit hab in
/-- The label zero is that of torsion generators. -/
theorem HasLabel.isTorsionGenerator {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (hza : ∀ k, z ∉ range (a k)) (hzb : ∀ k, z ∉ range (b k)) (h : HasLabel 0 a b z x) :
    IsTorsionGenerator (range ∘ a) (range ∘ b) z x := fun φ μ n hμ hn => by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha hb hf
  have := h φ μ f p ha.continuous hμ hf hp
  rw [map_zero, ← (hf z (FloerTheory.mem_offCurves_of_notMem hza hzb) n).1 hn] at this
  exact sub_eq_zero.1 this

end Pair

section Multi

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} {κ κ' : H1 D.Surface}

variable (D m κ) in
/-- The generators of a pair with the label `κ`. -/
abbrev labelGenerators (i j : Fin N) : Set (D.Generator i j) :=
  {x | HasLabel κ (D.curve i) (D.curve j) (D.w m) x.1}

/-- **Discs keep labels.** -/
theorem isClassClosed_labelGenerators (hij : i ≠ j) :
    IsClassClosed (D.pair i j hij) (labelGenerators D m κ i j) := fun x y ⟨φ⟩ => by
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  obtain ⟨ψ, -⟩ := exists_inverse_class hi hj (D.transverse i j hij) x.2 y.2 φ
  exact ⟨fun h => h.of_class hi hj (D.transverse i j hij) x.2 y.2 φ,
    fun h => h.of_class hi hj (D.transverse i j hij) y.2 x.2 ψ⟩

/-- The label of the other order of the families. -/
theorem swapGenerator_mem_labelGenerators_iff (hij : i ≠ j) {x : D.Generator i j} :
    swapGenerator x ∈ labelGenerators D m (-κ) j i ↔ x ∈ labelGenerators D m κ i j :=
  have := D.isOfType.compactSpace
  hasLabel_swap_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.transverse i j hij)

/-- Torsion generators have the label zero. -/
theorem labelGenerators_zero : labelGenerators D m 0 i j = torsionGenerators D m i j :=
  have hi := D.w_notMem_circle' m i
  have hj := D.w_notMem_circle' m j
  have ci := D.isCurveFamily_curve i
  have cj := D.isCurveFamily_curve j
  Set.ext fun _ => ⟨fun h => h.isTorsionGenerator ci cj hi hj, fun h => h.hasLabel hi hj⟩

/-- **Labels are read on the common windings** of the two families. -/
theorem labelGenerators_congr (hij : i ≠ j)
    (h : ∀ L ∈ familySpan D i ⊓ familySpan D j, L κ = L κ') :
    labelGenerators D m κ i j = labelGenerators D m κ' i j :=
  have := D.isOfType.compactSpace
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  have ei := fun k => (D.curve_isSmoothEmbedding i k).isEmbedding
  have ej := fun k => (D.curve_isSmoothEmbedding j k).isEmbedding
  Set.ext fun _ => ⟨.congr hi hj (D.transverse i j hij) ei ej h,
    .congr hi hj (D.transverse i j hij) ei ej fun L hL => (h L hL).symm⟩

section Triangle

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
include hij hjl hil

section Upper

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  (hy : y ∈ torsionGenerators D m j l) (ψ : D.TriClass x y v)
include hy ψ

/-- The label of the last corner when the upper circles change. -/
theorem mem_labelGenerators_output
    (h : familySpan D i ⊓ familySpan D l ≤ familySpan D j)
    (hx : x ∈ labelGenerators D m κ i j) : v ∈ labelGenerators D m κ i l :=
  HasLabel.output D.isOfType (by have := D.d_add_one; have := D.d_pos; have := m.pos; omega)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding)
    (D.w_notMem_circle' m i) (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hy ψ hx h

/-- The label of the first corner when the upper circles change. -/
theorem mem_labelGenerators_first
    (h : familySpan D i ⊓ familySpan D j ≤ familySpan D l)
    (hv : v ∈ labelGenerators D m κ i l) : x ∈ labelGenerators D m κ i j :=
  HasLabel.first D.isOfType (by have := D.d_add_one; have := D.d_pos; have := m.pos; omega)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding)
    (D.w_notMem_circle' m i) (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hy ψ hv h

/-- **Triangles of a change of the upper circles** keep labels. -/
theorem mem_labelGenerators_iff_upper (h : familySpan D j = familySpan D l) :
    x ∈ labelGenerators D m κ i j ↔ v ∈ labelGenerators D m κ i l :=
  ⟨mem_labelGenerators_output hij hjl hil hy ψ (inf_le_right.trans h.ge),
    mem_labelGenerators_first hij hjl hil hy ψ (inf_le_right.trans h.le)⟩

end Upper

section Lower

variable {y : D.Generator i j} {x : D.Generator j l} {v : D.Generator i l}
  (hy : y ∈ torsionGenerators D m i j) (ψ : D.TriClass y x v)
include hy ψ

/-- The label of the last corner when the lower circles change. -/
theorem mem_labelGenerators_output_lower
    (h : familySpan D i ⊓ familySpan D l ≤ familySpan D j)
    (hx : x ∈ labelGenerators D m κ j l) : v ∈ labelGenerators D m κ i l :=
  (swapGenerator_mem_labelGenerators_iff hil).1 <|
    mem_labelGenerators_first hil.symm hij hjl.symm hy (rotateClass ψ)
      (inf_comm (familySpan D l) _ ▸ h) ((swapGenerator_mem_labelGenerators_iff hjl).2 hx)

/-- The label of the second corner when the lower circles change. -/
theorem mem_labelGenerators_second
    (h : familySpan D j ⊓ familySpan D l ≤ familySpan D i)
    (hv : v ∈ labelGenerators D m κ i l) : x ∈ labelGenerators D m κ j l :=
  (swapGenerator_mem_labelGenerators_iff hjl).1 <|
    mem_labelGenerators_output hil.symm hij hjl.symm hy (rotateClass ψ)
      (inf_comm (familySpan D l) _ ▸ h) ((swapGenerator_mem_labelGenerators_iff hil).2 hv)

/-- **Triangles of a change of the lower circles** keep labels. -/
theorem mem_labelGenerators_iff_lower (h : familySpan D i = familySpan D j) :
    x ∈ labelGenerators D m κ j l ↔ v ∈ labelGenerators D m κ i l :=
  ⟨mem_labelGenerators_output_lower hij hjl hil hy ψ (inf_le_left.trans h.le),
    mem_labelGenerators_second hij hjl hil hy ψ (inf_le_left.trans h.ge)⟩

end Lower

end Triangle

end Multi

variable {E : PointedDiagram}

/-- **The tuples of points with the label `κ`** for each two families of circles. -/
def chernTuples (m : Fin E.k) (κ : H1 E.Surface) : TupleSystem E :=
  fun a b => {x | HasLabel κ a b (E.w m) x}

/-- The generators with a label of some families. -/
theorem AreFamilies.gens_chernTuples {N : ℕ} {c : Fin N → CircleFamily E} (h : AreFamilies E c)
    (m : Fin E.k) (κ : H1 E.Surface) : h.gens (chernTuples m κ) = labelGenerators h.multi m κ :=
  rfl

end FurtherProofs.FloerNaturality
