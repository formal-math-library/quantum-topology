/-
The colourings of cycle steps.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix

/-!
# The colourings of cycle steps

A step round a cycle, with a decoration on its membrane, is a slab foam.  As for steps round convex
polygons a colouring is given by colourings of the two webs and the pigments of the membrane, and
the latter follow from the former.

* `GlFoam.IsCycleStep.slab`: the slab foam.
* `GlFoam.IsCycleStep.isPigmentStep`, `GlFoam.IsCycleStep.exists_colouring`: its colourings.
* `GlFoam.IsCycleStep.colourMatrix_eq`, `GlFoam.IsCycleStep.colourMatrix_eq_zero`: its colour
  matrix.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} (W : SlabFoam Γ Γ') {N : ℕ} (c : Colouring N W.toFoam)

/-- The pigments on a segment of the bottom web are those at any side over it in the plane. -/
theorem bottomPigments_eq {e : Fin Γ.numEdges} {s : Fin W.numTriangles × Fin 3}
    (h₀ : tail W.vertex s = (Γ.head e, 0)) (h₁ : head W.vertex s = (Γ.tail e, 0)) :
    W.bottomPigments c e = c.pigments s.1 := by
  obtain ⟨e', rfl⟩ :=
    (exists_bottomSide W).choose_spec.2.1 s (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  obtain ⟨a, b, -⟩ := W.bottomSide_spec e'
  obtain rfl : e' = e := Γ.eq_of_ends (by
    rw [(Prod.mk.inj (a.symm.trans h₀)).1, (Prod.mk.inj (b.symm.trans h₁)).1])
  rfl

/-- The pigments on a segment of the top web are those at any side over it in the plane. -/
theorem topPigments_eq {e : Fin Γ'.numEdges} {s : Fin W.numTriangles × Fin 3}
    (h₀ : tail W.vertex s = (Γ'.tail e, 1)) (h₁ : head W.vertex s = (Γ'.head e, 1)) :
    W.topPigments c e = c.pigments s.1 := by
  obtain ⟨e', rfl⟩ :=
    W.exists_topSide.choose_spec.2.1 s (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  obtain ⟨a, b, -⟩ := W.topSide_spec e'
  obtain rfl : e' = e := Γ'.eq_of_ends (by
    rw [(Prod.mk.inj (a.symm.trans h₀)).1, (Prod.mk.inj (b.symm.trans h₁)).1])
  rfl

end SlabFoam

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {left : Bool}

namespace IsCycleStep

variable {N : ℕ} (h : IsCycleStep Γ Γ' m P left) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

/-- The slab foam from `Γ` to a web with a flow `m` more round the cycle `P`: walls over both and
between them a membrane of thickness `m` with the decoration `D`. -/
noncomputable def slab : SlabFoam Γ Γ' where
  toFoam := h.foam
  decoration := (h.foam.facetDecoration h.thickness_membraneFacet D).decoration
  mem_slab := polygon_mem_slab
  lower_collar := polygon_lower_collar
  upper_collar := polygon_upper_collar
  boundary_mem_planes := boundary_of_edgeShape h.flowStep.edgeShape
  rightHand := h.rightHand

/-- The membrane has as many pigments as it is thick. -/
theorem card_membrane (c : Colouring N h.foam) : (c.1 h.membraneFacet).card = m :=
  (c.2.1 _).trans h.thickness_membraneFacet

/-- The first web reads the pigments of the walls below. -/
theorem bottomPigments_slab (c : Colouring N h.foam) (e : Fin Γ.numEdges) :
    (h.slab D).bottomPigments c e = c.pigments (polygonLower Γ Γ' n (e, 0)) := by
  refine (h.slab D).bottomPigments_eq c (s := (polygonLower Γ Γ' n (e, 0), 0)) ?_ ?_
  · show tail (polygonVertex Γ Γ' P h.centre) _ = _
    simp [tail, polygonVertex_lower, collarFan]
  · show head (polygonVertex Γ Γ' P h.centre) _ = _
    simp [head, polygonVertex_lower, collarFan]

/-- The second web reads the pigments of the walls above. -/
theorem topPigments_slab (c : Colouring N h.foam) (e : Fin Γ'.numEdges) :
    (h.slab D).topPigments c e = c.pigments (polygonUpper Γ Γ' n (e, 0)) := by
  refine (h.slab D).topPigments_eq c (s := (polygonUpper Γ Γ' n (e, 0), 0)) ?_ ?_
  · show tail (polygonVertex Γ Γ' P h.centre) _ = _
    simp [tail, polygonVertex_upper, collarFan]
  · show head (polygonVertex Γ Γ' P h.centre) _ = _
    simp [head, polygonVertex_upper, collarFan]

/-- The pigments of the triangles are those of the two webs and of the membrane. -/
theorem pigments_eq (c : Colouring N h.foam) :
    c.pigments = polygonPigments ((h.slab D).bottomPigments c) ((h.slab D).topPigments c)
      (c.1 h.membraneFacet) n := by
  rw [funext (h.bottomPigments_slab D c), funext (h.topPigments_slab D c)]
  exact eq_polygonPigments h.flowStep.isFanTriangulation c.pigments
    fun t u htu => congrArg c.1 (Quot.sound htu)

/-- The two colourings differ by the pigments of the membrane round the cycle. -/
theorem isPigmentStep (c : Colouring N h.foam) :
    IsPigmentStep ((h.slab D).bottomPigments c) ((h.slab D).topPigments c)
      (c.1 h.membraneFacet) P := by
  refine isPigmentStep_of_balance _ _ _ h.flowStep.isFanTriangulation fun t p q h₀ h₁ i => ?_
  rw [← h.pigments_eq D c]
  refine c.pigmentBalance_eq_zero (s := (t, 0)) (fun hb => ?_) i
  have ht : (tail (polygonVertex Γ Γ' P h.centre) (t, 0)).2 = 1 / 2 := by
    show (polygonVertex Γ Γ' P h.centre t 0).2 = _
    rw [h₀]
  rcases (h.slab D).boundary_mem_planes (t, 0) hb with ⟨e, -⟩ | ⟨e, -⟩ <;>
    · have := ht.symm.trans e
      norm_num at this

/-- Colourings of the two webs that differ by `m` pigments round the cycle are induced. -/
theorem exists_colouring {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hS : S.card = m) (hstep : IsPigmentStep γ γ' S P) :
    ∃ c : Colouring N h.foam, (h.slab D).bottomPigments c = γ ∧
      (h.slab D).topPigments c = γ' ∧ c.1 h.membraneFacet = S := by
  obtain ⟨c, hc⟩ := exists_colouring_of_balance (F := h.foam) (polygonPigments γ γ' S n)
    (card_polygonPigments hγ hγ' hS)
    fun s hs i => pigmentBalance_polygon γ γ' S h.flowStep.isFanTriangulation hγ hγ' hstep i s hs
  refine ⟨c, funext fun e => ?_, funext fun e => ?_,
    (congrFun hc (polygonMembrane Γ Γ' 0)).trans (polygonPigments_membrane γ γ' S 0)⟩
  · rw [bottomPigments_slab, hc, polygonPigments_lower]
  · rw [topPigments_slab, hc, polygonPigments_upper]

include h in
/-- The pigments of the membrane are determined by those of the two webs. -/
theorem step_unique {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S S' : Finset (Fin N)}
    (hS : IsPigmentStep γ γ' S P) (hS' : IsPigmentStep γ γ' S' P) : S = S' := by
  ext i
  have e := (hS i (P 0) (P (0 + 1))).symm.trans (hS' i (P 0) (P (0 + 1)))
  rw [polygonTurns_side h.injective h.three_le] at e
  by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b] at e ⊢

/-- The colourings of the two webs determine that of the step. -/
theorem colouring_ext {c c' : Colouring N h.foam}
    (hb : (h.slab D).bottomPigments c = (h.slab D).bottomPigments c')
    (ht : (h.slab D).topPigments c = (h.slab D).topPigments c') : c = c' := by
  have hS : c.1 h.membraneFacet = c'.1 h.membraneFacet :=
    h.step_unique (h.isPigmentStep D c) (hb ▸ ht ▸ h.isPigmentStep D c')
  have hp : c.pigments = c'.pigments := by
    rw [h.pigments_eq D c, h.pigments_eq D c', hb, ht, hS]
  refine Subtype.ext (funext fun f => ?_)
  induction f using Quot.inductionOn with
  | h t => exact congrFun hp t

/-- The numerator of a coloured step is its decoration at the pigments of the membrane. -/
theorem numerator_slab (c : Colouring N h.foam) :
    (h.slab D).numerator c =
      MvPolynomial.rename ((c.1 h.membraneFacet).orderEmbOfFin (h.card_membrane c)) D.1 :=
  h.foam.numerator_facetDecoration h.thickness_membraneFacet D c

/-- Colourings of the two webs that no colouring of the step induces are not connected. -/
theorem colourMatrix_eq_zero {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hno : ∀ c : Colouring N h.foam, (h.slab D).bottomPigments c = γ →
      (h.slab D).topPigments c ≠ γ') :
    SlabFoam.colourMatrix N (h.slab D) γ γ' = 0 := by
  unfold SlabFoam.colourMatrix
  refine Finset.sum_eq_zero fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact absurd hc.2 (hno c hc.1)

/-- The colour matrix has one term at the ends of a coloured step: the decoration at the pigments
of the membrane times the weight. -/
theorem colourMatrix_eq (c : Colouring N h.foam) :
    SlabFoam.colourMatrix N (h.slab D) ((h.slab D).bottomPigments c)
        ((h.slab D).topPigments c) =
      algebraMap (MvPolynomial (Fin N) ℤ) _
          (MvPolynomial.rename ((c.1 h.membraneFacet).orderEmbOfFin (h.card_membrane c)) D.1) *
        SlabFoam.transferWeight (h.slab D) c := by
  refine Eq.trans ?_ (congrArg (algebraMap (MvPolynomial (Fin N) ℤ) _ · *
    SlabFoam.transferWeight (h.slab D) c) (h.numerator_slab D c))
  refine Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) c ?_ ?_
  · intro c' hc' hne
    obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc'
    exact absurd (h.colouring_ext D hb ht) hne
  · intro hc
    exact absurd ((@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, rfl, rfl⟩) hc

end IsCycleStep

end GlFoam
