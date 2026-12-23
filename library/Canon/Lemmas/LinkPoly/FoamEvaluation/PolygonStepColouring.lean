/-
The colourings of polygon step foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments

/-!
# The colourings of polygon step foams

A colouring of a polygon step is given by the colourings of the two webs and the pigments of the
membrane.  The latter are determined by the two webs, so the colour matrix has at most one term in
each place: the decoration at the pigments of the membrane times the weight of the step.

* `GlFoam.IsPolygonStep.isPigmentStep`, `GlFoam.IsPolygonStep.exists_colouring`: the colourings.
* `GlFoam.IsPolygonStep.colouring_ext`: the two webs determine the colouring.
* `GlFoam.IsPolygonStep.colourMatrix_eq`, `GlFoam.IsPolygonStep.colourMatrix_eq_zero`: the colour
  matrix.
* `GlFoam.IsPolygonStep.degree_polygonStep`: the degree.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {σ : ℝ}

/-- A polygon on different points runs once along each of its sides. -/
theorem polygonTurns_side (hP : Function.Injective P) (hn : 3 ≤ n) (j : Fin n) :
    polygonTurns P (P j) (P (j + 1)) = 1 := by
  unfold polygonTurns
  have hne : ∀ k, ¬ (P k = P (j + 1) ∧ P (k + 1) = P j) := fun k ⟨a, b⟩ => by
    rw [hP a] at b
    exact (fin_succ_ne hn j).2 (hP b)
  rw [Finset.sum_eq_single j (fun k _ hk => ?_) (by simp), if_pos ⟨rfl, rfl⟩, if_neg (hne j),
    sub_zero]
  rw [if_neg fun e => hk (hP e.1), if_neg (hne k), sub_zero]

omit [NeZero n] in
/-- Pigments on the two webs and the membrane, as many as these are thick, are as many on every
triangle as it is thick. -/
theorem card_polygonPigments {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hS : S.card = m) (t : Fin (polygonSize Γ Γ' n)) :
    (polygonPigments γ γ' S n t).card = polygonLabel Γ Γ' n m t := by
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonPigments_lower, polygonLabel_lower, hγ.1]
  · rw [polygonPigments_upper, polygonLabel_upper, hγ'.1]
  · rw [polygonPigments_membrane, polygonLabel_membrane, hS]

namespace IsPolygonStep

variable {N : ℕ} (h : IsPolygonStep Γ Γ' m P C) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

/-- The membrane has as many pigments as it is thick. -/
theorem card_membrane (c : Colouring N h.foam) : (c.1 h.membraneFacet).card = m :=
  (c.2.1 _).trans h.thickness_membraneFacet

/-- The first web reads the pigments of the walls below. -/
theorem bottomPigments_polygonStep (c : Colouring N h.foam) (e : Fin Γ.numEdges) :
    (FoamBetween.polygonStep h D).bottomPigments c e =
      c.pigments (polygonLower Γ Γ' n (e, 0)) := by
  set W := FoamBetween.polygonStep h D
  have h₀ : tail W.vertex (polygonLower Γ Γ' n (e, 0), 0) = (Γ.head e, 0) := by
    show tail (polygonVertex Γ Γ' P C) _ = _
    simp [tail, polygonVertex_lower, collarFan]
  have h₁ : head W.vertex (polygonLower Γ Γ' n (e, 0), 0) = (Γ.tail e, 0) := by
    show head (polygonVertex Γ Γ' P C) _ = _
    simp [head, polygonVertex_lower, collarFan]
  obtain ⟨e', he'⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1
    (polygonLower Γ Γ' n (e, 0), 0) (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  have hb : W.bottomSide e' = (polygonLower Γ Γ' n (e, 0), 0) := he'.symm
  obtain rfl : e' = e := Γ.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.bottomSide_spec e'
    rw [hb] at b₀ b₁
    rw [(Prod.mk.inj (b₀.symm.trans h₀)).1, (Prod.mk.inj (b₁.symm.trans h₁)).1])
  show c.pigments (W.bottomSide e').1 = _
  rw [hb]

/-- The second web reads the pigments of the walls above. -/
theorem topPigments_polygonStep (c : Colouring N h.foam) (e : Fin Γ'.numEdges) :
    (FoamBetween.polygonStep h D).topPigments c e =
      c.pigments (polygonUpper Γ Γ' n (e, 0)) := by
  set W := FoamBetween.polygonStep h D
  have h₀ : tail W.vertex (polygonUpper Γ Γ' n (e, 0), 0) = (Γ'.tail e, 1) := by
    show tail (polygonVertex Γ Γ' P C) _ = _
    simp [tail, polygonVertex_upper, collarFan]
  have h₁ : head W.vertex (polygonUpper Γ Γ' n (e, 0), 0) = (Γ'.head e, 1) := by
    show head (polygonVertex Γ Γ' P C) _ = _
    simp [head, polygonVertex_upper, collarFan]
  obtain ⟨e', he'⟩ := W.exists_topSide.choose_spec.2.1
    (polygonUpper Γ Γ' n (e, 0), 0) (congrArg Prod.snd h₀) (congrArg Prod.snd h₁)
  have hb : W.topSide e' = (polygonUpper Γ Γ' n (e, 0), 0) := he'.symm
  obtain rfl : e' = e := Γ'.eq_of_ends (by
    obtain ⟨b₀, b₁, -⟩ := W.topSide_spec e'
    rw [hb] at b₀ b₁
    rw [(Prod.mk.inj (b₀.symm.trans h₀)).1, (Prod.mk.inj (b₁.symm.trans h₁)).1])
  show c.pigments (W.topSide e').1 = _
  rw [hb]

/-- The pigments of the triangles are those of the two webs and of the membrane. -/
theorem pigments_eq (c : Colouring N h.foam) :
    c.pigments = polygonPigments ((FoamBetween.polygonStep h D).bottomPigments c)
      ((FoamBetween.polygonStep h D).topPigments c) (c.1 h.membraneFacet) n := by
  rw [funext (h.bottomPigments_polygonStep D c), funext (h.topPigments_polygonStep D c)]
  exact eq_polygonPigments h.toFlowStep.isFanTriangulation c.pigments
    fun t u htu => congrArg c.1 (Quot.sound htu)

/-- The two colourings differ by the pigments of the membrane round the polygon. -/
theorem isPigmentStep (c : Colouring N h.foam) :
    IsPigmentStep ((FoamBetween.polygonStep h D).bottomPigments c)
      ((FoamBetween.polygonStep h D).topPigments c) (c.1 h.membraneFacet) P := by
  refine isPigmentStep_of_balance _ _ _ h.toFlowStep.isFanTriangulation fun t p q h₀ h₁ i => ?_
  rw [← h.pigments_eq D c]
  refine c.pigmentBalance_eq_zero (s := (t, 0)) (fun hb => ?_) i
  have ht : (tail (polygonVertex Γ Γ' P C) (t, 0)).2 = 1 / 2 := by
    show (polygonVertex Γ Γ' P C t 0).2 = _
    rw [h₀]
  rcases (FoamBetween.polygonStep h D).boundary_mem_planes (t, 0) hb with ⟨e, -⟩ | ⟨e, -⟩ <;>
    · have := ht.symm.trans e
      norm_num at this

/-- Colourings of the two webs that differ by `m` pigments round the polygon are induced. -/
theorem exists_colouring {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S : Finset (Fin N)} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hS : S.card = m) (hstep : IsPigmentStep γ γ' S P) :
    ∃ c : Colouring N h.foam, (FoamBetween.polygonStep h D).bottomPigments c = γ ∧
      (FoamBetween.polygonStep h D).topPigments c = γ' ∧ c.1 h.membraneFacet = S := by
  obtain ⟨c, hc⟩ := exists_colouring_of_balance (F := h.foam) (polygonPigments γ γ' S n)
    (card_polygonPigments hγ hγ' hS)
    fun s hs i => pigmentBalance_polygon γ γ' S h.toFlowStep.isFanTriangulation hγ hγ' hstep i s hs
  refine ⟨c, funext fun e => ?_, funext fun e => ?_,
    (congrFun hc (polygonMembrane Γ Γ' 0)).trans (polygonPigments_membrane γ γ' S 0)⟩
  · rw [bottomPigments_polygonStep, hc, polygonPigments_lower]
  · rw [topPigments_polygonStep, hc, polygonPigments_upper]

include h in
/-- The pigments of the membrane are determined by those of the two webs. -/
theorem step_unique {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S S' : Finset (Fin N)}
    (hS : IsPigmentStep γ γ' S P) (hS' : IsPigmentStep γ γ' S' P) : S = S' := by
  ext i
  have e := (hS i (P 0) (P (0 + 1))).symm.trans (hS' i (P 0) (P (0 + 1)))
  rw [polygonTurns_side h.toFlowStep.injective h.toFlowStep.three_le] at e
  by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b] at e ⊢

/-- The colourings of the two webs determine that of the step. -/
theorem colouring_ext {c c' : Colouring N h.foam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c =
      (FoamBetween.polygonStep h D).bottomPigments c')
    (ht : (FoamBetween.polygonStep h D).topPigments c =
      (FoamBetween.polygonStep h D).topPigments c') : c = c' := by
  have hS : c.1 h.membraneFacet = c'.1 h.membraneFacet :=
    h.step_unique (h.isPigmentStep D c) (hb ▸ ht ▸ h.isPigmentStep D c')
  have hp : c.pigments = c'.pigments := by
    rw [h.pigments_eq D c, h.pigments_eq D c', hb, ht, hS]
  refine Subtype.ext (funext fun f => ?_)
  induction f using Quot.inductionOn with
  | h t => exact congrFun hp t

/-- The numerator of a coloured step is its decoration at the pigments of the membrane. -/
theorem numerator_polygonStep (c : Colouring N h.foam) :
    (FoamBetween.polygonStep h D).numerator c =
      MvPolynomial.rename ((c.1 h.membraneFacet).orderEmbOfFin (h.card_membrane c)) D.1 :=
  h.foam.numerator_facetDecoration h.thickness_membraneFacet D c

/-- Colourings of the two webs that no colouring of the step induces are not connected. -/
theorem colourMatrix_eq_zero {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hno : ∀ c : Colouring N h.foam, (FoamBetween.polygonStep h D).bottomPigments c = γ →
      (FoamBetween.polygonStep h D).topPigments c ≠ γ') :
    FoamBetween.colourMatrix N (FoamBetween.polygonStep h D) γ γ' = 0 := by
  unfold FoamBetween.colourMatrix
  refine Finset.sum_eq_zero fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact absurd hc.2 (hno c hc.1)

/-- The colour matrix has one term at the ends of a coloured step: the decoration at the pigments
of the membrane times the weight. -/
theorem colourMatrix_eq (c : Colouring N h.foam) :
    FoamBetween.colourMatrix N (FoamBetween.polygonStep h D)
        ((FoamBetween.polygonStep h D).bottomPigments c)
        ((FoamBetween.polygonStep h D).topPigments c) =
      algebraMap (MvPolynomial (Fin N) ℤ) _
          (MvPolynomial.rename ((c.1 h.membraneFacet).orderEmbOfFin (h.card_membrane c)) D.1) *
        FoamBetween.transferWeight (FoamBetween.polygonStep h D) c := by
  refine Eq.trans ?_ (congrArg (algebraMap (MvPolynomial (Fin N) ℤ) _ · *
    FoamBetween.transferWeight (FoamBetween.polygonStep h D) c) (h.numerator_polygonStep D c))
  refine Finset.sum_eq_single (M := FractionRing (MvPolynomial (Fin N) ℤ)) c ?_ ?_
  · intro c' hc' hne
    obtain ⟨-, hb, ht⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc'
    exact absurd (h.colouring_ext D hb ht) hne
  · intro hc
    exact absurd ((@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, rfl, rfl⟩) hc

/-- A step with a homogeneous decoration is homogeneous. -/
theorem isHomogeneous_polygonStep {d : ℕ} (hD : D.1.IsHomogeneous d) :
    (FoamBetween.polygonStep h D).toDecoratedFoam.IsHomogeneous :=
  h.foam.isHomogeneous_facetDecoration h.thickness_membraneFacet D hD

/-- The degree of a step is that of the bare foam plus twice that of the decoration. -/
theorem degree_polygonStep :
    (FoamBetween.polygonStep h D).toDecoratedFoam.degree N =
      h.foam.degree N + 2 * (D.1.totalDegree : ℤ) := by
  show h.foam.degree N + ∑ᶠ f, 2 * (((h.foam.facetDecoration h.thickness_membraneFacet D).decoration
    f).1.totalDegree : ℤ) = _
  rw [← Foam.sum_totalDegree_facetDecoration h.foam h.thickness_membraneFacet D,
    Nat.cast_finsum, mul_finsum]

end IsPolygonStep

end GlFoam
