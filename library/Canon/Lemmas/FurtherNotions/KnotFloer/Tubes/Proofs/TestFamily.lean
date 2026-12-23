/-
A third family of circles by which two families with one span are compared.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Realisation
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.SystemChain
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RealisedPointed
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TorusSum

/-!
# A test family for two families of circles

Two families of circles with the same winding functionals, of which the second winds as the first
does for some maps to the circle, are compared by a third family.  It is dual to the first one, so
its torus meets that of the first in one point, and the signs of the points where it meets the torus
of the second add up to the sign of that point.

## Main results

* `FurtherNotions.KnotFloer.isAdmissible_and_isTorsionAt`: a diagram with non-singular intersection
  numbers is admissible, and its generators have torsion.
* `FurtherNotions.KnotFloer.exists_testFamily`: the third family.
-/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity
  FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.GenusDetection FloerTheory.GradingAgreement
  FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

/-- An integral matrix is unimodular of determinant one when every index has the row or the column
of the identity matrix, the columns for the indices without such a row. -/
theorem det_eq_one_of_rows_or_columns {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (p : Fin n → Prop)
    (hrow : ∀ i j, p i → A i j = if i = j then 1 else 0)
    (hcol : ∀ i j, ¬ p j → A i j = if i = j then 1 else 0) : A.det = 1 := by
  classical
  have h : A.BlockTriangular fun i => if p i then (1 : Fin 2) else 0 := fun i j hij => by
    by_cases hi : p i
    · have hj : ¬ p j := fun hj => by simp [hi, hj] at hij
      exact (hrow i j hi).trans (if_neg (by rintro rfl; exact hj hi))
    · by_cases hj : p j <;> simp [hi, hj] at hij
  rw [h.det_fintype]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [show A.toSquareBlock (fun i => if p i then (1 : Fin 2) else 0) k = 1 from ?_, Matrix.det_one]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
  simp only [Subtype.mk.injEq]
  by_cases h₁ : p i
  · exact hrow i j h₁
  · refine hcol i j fun h₂ => ?_
    rw [if_neg h₁] at hi
    rw [if_pos h₂] at hj
    exact absurd (hi.trans hj.symm) (by decide)

/-- **Non-singular intersection numbers** make a diagram with one basepoint admissible, and give
its generators torsion. -/
theorem isAdmissible_and_isTorsionAt {D : PointedDiagram} (hk : D.k = 1)
    (h : (intersectionMatrix D.lower D.upper).det ≠ 0) :
    D.IsAdmissible ∧ ∀ x, IsTorsionAt D x := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let i : Fin D.k := ⟨0, by omega⟩
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := by
    have := D.d_add_one
    rw [show D.d = D.genus by omega]
    exact D.isOfType
  obtain ⟨Y, _, _, _, _, _, _, o, A, hA, hq⟩ := exists_realisation hS
    (isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower D) i)
    (isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper D) i)
    (fun i j s t e => crossingSign_eq_lineSign (D.crosses i j s t e) ▸ Units.ne_zero _)
    (ε := 1) (.inl rfl)
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hP : D.IsDiagramOf o := isDiagramOf_of_isRealisedBy hk i hA
  refine ⟨hP.isAdmissible_of_isRationalHomologySphere hk (hq.2 h), fun x => ?_⟩
  obtain ⟨M, hM⟩ := D.exists_grading_of_periodic_null i fun f hf =>
    hP.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere (hq.2 h)) hf
  rintro m ⟨φ, μ, l, hμ, hl, rfl⟩
  have := hM x x φ μ (l i) hμ (hl i)
  rw [maslovDifference, Fintype.sum_subsingleton _ i]
  omega

/-- **Generators are joined** when the circles of a diagram with one basepoint span. -/
theorem exists_hasDegreeDifference_of_isSpanned {D : PointedDiagram} (hk : D.k = 1)
    (h : D.IsSpanned) (x y : D.Generator) : ∃ n, D.HasDegreeDifference x y n := by
  let i : Fin D.k := ⟨0, by omega⟩
  obtain ⟨φ⟩ := PointedDiagram.nonempty_whitneyClass_of_isSpanned h x y
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := D.w i)
    (fun k h => D.w_notMem i (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => D.w_notMem i (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  exact ⟨_, hasDegreeDifference_of_class hk i φ hμ hn⟩

/-- **The change of the intersection numbers.**  Let two systems have one span, and let some map to
the circle, for each circle that differs, wind along that circle alone, and along the second system
as along the first.  Then both have the same determinant of intersection numbers with every
system. -/
theorem det_intersectionMatrix_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {b b' v : Fin d → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) (hb' : IsAttachingFamily b' z) (hv : IsAttachingFamily v z)
    (hbv : IsTransversePair b v) (hbv' : IsTransversePair b' v)
    (hspan : windingSpan (range (range ∘ b')) ≤ windingSpan (range (range ∘ b)))
    (hu : ∀ i, b' i = b i ∨ ∃ u : C(S, Circle),
      (∀ j, Circle.degree (u.comp ⟨b' j, (hb'.1 j).isEmbedding.continuous⟩) =
        Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)) ∧
      ∀ j, Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) ≠ 0 ↔ j = i) :
    (intersectionMatrix b' v).det = (intersectionMatrix b v).det := by
  classical
  -- the new functionals as combinations of the old ones
  have hA : ∀ i, ∃ q : Fin d → ℤ, (b' i = b i → q = Pi.single i 1) ∧ ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨b' i, (hb'.1 i).isEmbedding.continuous⟩) =
        ∑ k, q k * Circle.degree (u.comp ⟨b k, (hb.1 k).isEmbedding.continuous⟩) := fun i => by
    by_cases hi : b' i = b i
    · refine ⟨Pi.single i 1, fun _ => rfl, fun u => ?_⟩
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same, one_mul]
      simp only [hi]
    · obtain ⟨q, hq⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
        (a := fun k => ⟨b' k, (hb'.1 k).isEmbedding.continuous⟩)
        (b := fun k => ⟨b k, (hb.1 k).isEmbedding.continuous⟩) (fun k => (hb'.1 k).isEmbedding)
        (fun k => (hb.1 k).isEmbedding) hspan (Pi.single i 1)
      refine ⟨-q, fun h => absurd h hi, fun u => ?_⟩
      have := hq u
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same, one_mul] at this
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith
  choose A hA₁ hA₂ using hA
  have hdet : (Matrix.of A).det = 1 := by
    refine det_eq_one_of_rows_or_columns (fun i => b' i = b i) (fun i j hi => ?_) fun i j hj => ?_
    · rw [Matrix.of_apply, hA₁ i hi, Pi.single_apply]
      simp only [eq_comm]
    · obtain ⟨u, hu₁, hu₂⟩ := (hu j).resolve_left hj
      have e := hu₁ i
      rw [hA₂ i u, Finset.sum_eq_single j (fun k _ hk => by
        rw [not_not.1 fun h => hk ((hu₂ k).1 h), mul_zero]) (by simp)] at e
      have hj0 := (hu₂ j).2 rfl
      rw [Matrix.of_apply]
      split_ifs with hij
      · subst hij
        exact mul_right_cancel₀ hj0 (e.trans (one_mul _).symm)
      · rw [not_not.1 fun h => hij ((hu₂ i).1 h)] at e
        exact (mul_eq_zero.1 e).resolve_right hj0
  -- the new intersection numbers as combinations of the old ones
  choose w hw using fun j => exists_isDualMap (hv.1 j)
  have hdeg : ∀ {c : Fin d → Circle → S} (hc : IsAttachingFamily c z), IsTransversePair c v →
      ∀ i j, intersectionMatrix c v i j =
        -Circle.degree ((w j).comp ⟨c i, (hc.1 i).isEmbedding.continuous⟩) := fun hc hcv i j => by
    rw [degree_eq_algebraicIntersection (hv.1 j) (hc.1 i) (isTransversePair_comm hcv j i) (hw j),
      intersectionMatrix_apply, ← algebraicIntersection_swap]
  have hmul : intersectionMatrix b' v = Matrix.of A * intersectionMatrix b v := by
    ext i j
    rw [hdeg hb' hbv', hA₂ i, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdeg hb hbv, Matrix.of_apply, mul_neg]
  rw [hmul, Matrix.det_mul, hdet, one_mul]

/-- **A test family.**  Let two families of circles have one span, and let some map to the circle,
for each circle that differs, wind along that circle alone, and along the second family as along the
first.  Then there is a third family with admissible diagrams, torsion at all generators, and one
generator with the first family.  The generators with the second family are joined by classes of
discs, and their signs add up to that of the one. -/
theorem exists_testFamily {E : PointedDiagram} {b b' : Fin E.d → Circle → E.Surface}
    (hk : E.k = 1) (hb : IsDiagramFamily E b) (hb' : IsDiagramFamily E b')
    (hspan : windingSpan (range (range ∘ b)) = windingSpan (range (range ∘ b')))
    (hu : ∀ i, b' i = b i ∨ ∃ u : C(E.Surface, Circle),
      (∀ j, Circle.degree (u.comp ⟨b' j, (hb'.isSmoothEmbedding j).isEmbedding.continuous⟩) =
        Circle.degree (u.comp ⟨b j, (hb.isSmoothEmbedding j).isEmbedding.continuous⟩)) ∧
      ∀ j, Circle.degree (u.comp ⟨b j, (hb.isSmoothEmbedding j).isEmbedding.continuous⟩) ≠ 0 ↔
        j = i) :
    ∃ (v : Fin E.d → Circle → E.Surface) (hv : IsDiagramFamily E v)
      (hx : CurveFamily.Crosses b v) (hx' : CurveFamily.Crosses b' v),
      (withCircles hb hv hx).IsAdmissible ∧ (withCircles hb' hv hx').IsAdmissible ∧
      (∀ x, IsTorsionAt (withCircles hb hv hx) x) ∧
      (∀ x, IsTorsionAt (withCircles hb' hv hx') x) ∧
      (∀ x y : (withCircles hb' hv hx').Generator,
        ∃ n, (withCircles hb' hv hx').HasDegreeDifference x y n) ∧
      ∃ x₀ : (withCircles hb hv hx).Generator, (∀ x, x = x₀) ∧
        ∑ᶠ x : (withCircles hb' hv hx').Generator, (torusSign b' v x.1 : ℤ) =
          torusSign b v x₀.1 := by
  let m : Fin E.k := ⟨0, by omega⟩
  have hS : _root_.Surface.IsOfType E.Surface E.d 0 0 := by
    have := E.d_add_one
    rw [show E.d = E.genus by omega]
    exact E.isOfType
  have ha := isAttachingFamily_of_isDiagramFamily hk hb m
  have ha' := isAttachingFamily_of_isDiagramFamily hk hb' m
  obtain ⟨v₀, hv₀, hdual₀⟩ := exists_dual_system hS ha
  obtain ⟨v, hv, htr, -, hdual, -⟩ := exists_generalPosition (K := Unit) (L := Unit) hv₀ (E.w m)
    (F := fun _ => b') (fun _ => hb'.isSmoothEmbedding) (P := ∅) finite_empty (x := fun _ => b)
    (fun _ => hb.isSmoothEmbedding) fun _ => hdual₀.symm
  have hbv : IsDualPair b v := (hdual ()).symm
  have hbv' : IsTransversePair b' v := htr ()
  have hvE : IsDiagramFamily E v := isDiagramFamily_of_isAttachingFamily hk hv
  have hx := hbv.transverse.crosses
  have hx' := hbv'.crosses
  have hdet := det_intersectionMatrix_eq ha ha' hv hbv.transverse hbv' hspan.ge hu
  obtain ⟨x₀, hx₀, hone⟩ := hbv.exists_point
  let X₀ : (withCircles hb hvE hx).Generator := ⟨x₀, hx₀⟩
  have hX₀ : ∀ x, x = X₀ := fun x => Subtype.ext (hone x.1 x.2)
  have hsum : (intersectionMatrix b v).det = torusSign b v x₀ := by
    rw [← finsum_torusSign ha.isCurveFamily hv.isCurveFamily hx]
    exact finsum_eq_single _ X₀ fun x hne => absurd (hX₀ x) hne
  have h0 : (intersectionMatrix b v).det ≠ 0 := hsum ▸ (torusSign b v x₀).ne_zero
  obtain ⟨h₁, h₂⟩ := isAdmissible_and_isTorsionAt (D := withCircles hb hvE hx) hk h0
  obtain ⟨h₃, h₄⟩ := isAdmissible_and_isTorsionAt (D := withCircles hb' hvE hx') hk
    (hdet.trans_ne h0)
  refine ⟨v, hvE, hx, hx', h₁, h₃, h₂, h₄, exists_hasDegreeDifference_of_isSpanned hk fun γ => ?_,
    X₀, hX₀, ?_⟩
  · obtain ⟨n, l, hnl⟩ := hbv.exists_degree_eq_sum hS ha hv γ
    have hγ : degree γ = ∑ k, n k • degree ⟨b k, (ha.1 k).isEmbedding.continuous⟩ +
        ∑ k, l k • degree ⟨v k, (hv.1 k).isEmbedding.continuous⟩ := LinearMap.ext fun c => by
      obtain ⟨u, rfl⟩ := cls_surjective c
      simp [degree_cls, hnl u]
    rw [hγ]
    refine add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    · exact windingSpan_mono subset_union_left
        (hspan.le (degree_mem_windingSpan (ha.1 k).isEmbedding ⟨k, rfl⟩))
    · exact degree_mem_windingSpan (hv.1 k).isEmbedding (Or.inr ⟨k, rfl⟩)
  · exact (finsum_torusSign ha'.isCurveFamily hv.isCurveFamily hx').trans (hdet.trans hsum)

end FurtherNotions.KnotFloer

end
