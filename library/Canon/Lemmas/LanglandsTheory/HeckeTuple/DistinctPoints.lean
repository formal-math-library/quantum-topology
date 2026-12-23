import Canon.LanglandsStatement.LocalSystemPoints
import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures

/-!
# Tuples of distinct points in different clusters

A point lies off the graph of another exactly when their graphs in `X × S` are disjoint, and
exactly when their formal neighbourhoods have no common point.  Hence the tuples of an operation
of Hecke actions are the families of points whose graphs are disjoint across clusters, and at a
colour they are the families with `IsClusterDisjoint`.

On the line, rational points form a tuple exactly when points of different clusters have different
coordinates; in particular `0` and `1` do with two clusters, and equal points never do.

## Main results

* `LanglandsTheory.HeckeTuples.liesOffGraphs_iff_disjoint_range`,
  `liesOffGraphs_iff_forall_isEmpty`: disjoint graphs and disjoint neighbourhoods.
* `LanglandsTheory.HeckeTuples.exists_tuple_iff_disjoint_range`: the tuples of an operation.
* `LanglandsTheory.HeckeTuples.exists_colourTuple_iff`, `colourTupleEquiv`: the tuples of a colour.
* `LanglandsTheory.HeckeTuples.isClusterDisjoint_iff_forall_isEmpty`: disjoint neighbourhoods.
* `LanglandsTheory.HeckeTuples.exists_colourTuple_rational_iff`, `exists_colourTuple_line_iff`,
  `exists_twoPoints_tuple`,
  `not_exists_colourTuple_of_eq`: rational points of the line, two distinct and two equal points.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.RepresentationPointsFixtures

noncomputable section

namespace LanglandsTheory.HeckeTuples

/-- A point lies off the graph of another exactly when, after every change of test scheme to a
non-empty one, no point lies in the neighbourhoods of both. -/
theorem liesOffGraphs_iff_forall_isEmpty {S X : Scheme.{u}} {p q : S ⟶ X} :
    LiesOffGraphs (fun _ : PUnit.{v + 1} => p) (𝟙 S) q ↔
      ∀ (T : Scheme.{u}) (a : T ⟶ S) (z : T ⟶ X),
        LiesInGraphs (fun _ : PUnit.{v + 1} => a ≫ p) (𝟙 T) z →
        LiesInGraphs (fun _ : PUnit.{v + 1} => a ≫ q) (𝟙 T) z → IsEmpty T := by
  refine ⟨fun h T a z hp hq => ⟨fun t => ?_⟩, fun h t i e => ?_⟩
  · obtain ⟨i, hi⟩ := hp t
    obtain ⟨j, hj⟩ := hq t
    refine h.restrict a t i ?_
    simp only [Category.id_comp] at hi hj ⊢
    exact hj.symm.trans hi
  · simp only [Category.id_comp] at e
    refine (h (Spec (S.residueField t)) (S.fromSpecResidueField t) (S.fromSpecResidueField t ≫ p)
      (fun _ => ⟨i, by rw [Category.id_comp]⟩)
      (fun _ => ⟨i, by rw [Category.id_comp, e]⟩)).false
      (Classical.arbitrary (PrimeSpectrum (S.residueField t)))

/-- A point lies off the graph of another exactly when the two graphs in `X × S` are disjoint. -/
theorem liesOffGraphs_iff_disjoint_range {B : Scheme.{u}} {X S : Over B} (p q : S ⟶ X) :
    LiesOffGraphs (fun _ : PUnit.{v + 1} => p.left) (𝟙 S.left) q.left ↔
      Disjoint
        (Set.range (pullback.lift p.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom))
        (Set.range
          (pullback.lift q.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom)) := by
  set γ : S.left ⟶ pullback X.hom S.hom := pullback.lift p.left (𝟙 S.left) (by simp)
  set δ : S.left ⟶ pullback X.hom S.hom := pullback.lift q.left (𝟙 S.left) (by simp)
  refine ⟨fun h => ?_, fun h t i e => ?_⟩
  · rw [Set.disjoint_left]
    rintro z ⟨t, rfl⟩ ⟨t', ht'⟩
    obtain rfl : t' = t := by
      have := congrArg (fun z => pullback.snd X.hom S.hom z) ht'
      simpa [γ, δ, ← Scheme.Hom.comp_apply, pullback.lift_snd] using this
    refine h t' PUnit.unit ?_
    have key : S.left.fromSpecResidueField t' ≫ δ = S.left.fromSpecResidueField t' ≫ γ :=
      fromSpecResidueField_comp_eq_of_sections (π := pullback.snd X.hom S.hom)
        (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ht'
    simpa [γ, δ, pullback.lift_fst] using congrArg (· ≫ pullback.fst X.hom S.hom) key
  · simp only [Category.id_comp] at e
    have key : S.left.fromSpecResidueField t ≫ δ = S.left.fromSpecResidueField t ≫ γ :=
      pullback.hom_ext (by simpa [γ, δ, pullback.lift_fst] using e)
        (by simp [γ, δ, pullback.lift_snd])
    refine Set.disjoint_left.1 h (show γ t ∈ Set.range γ from ⟨t, rfl⟩) ⟨t, ?_⟩
    obtain ⟨z⟩ : Nonempty (Spec (S.left.residueField t)) := inferInstance
    have h' := congrArg (fun φ => φ z) key
    have hz : S.left.fromSpecResidueField t z = t := by simp
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz] at h'
    exact h'

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A point that lies off the graph of another is different from it, over a non-zero algebra. -/
theorem ne_of_liesOffGraphs {R : CommAlgCat.{u} k} [Nontrivial R] {p q : testScheme R ⟶ X}
    (h : LiesOffGraphs (fun _ : PUnit.{v + 1} => p.left) (𝟙 _) q.left) : p ≠ q := by
  rintro rfl
  exact h (Classical.arbitrary (PrimeSpectrum R)) PUnit.unit (by simp)

/-- A family of points is a tuple of an operation exactly when points whose labels lie in
different clusters have disjoint graphs in `X × S`. -/
theorem exists_tuple_iff_disjoint_range (p : HeckeOperationWithAlgebra k)
    (x : Fin (outputSlot p.1).labels → (testScheme p.2 ⟶ X)) :
    (∃ y : HeckeTuple X p, y.1 = x) ↔ ∀ i j, ¬ (outputSlot p.1).SameCluster i j →
      Disjoint
        (Set.range (pullback.lift (x i).left (𝟙 _)
            ((Over.w (x i)).trans (Category.id_comp _).symm) :
          (testScheme p.2).left ⟶ pullback X.hom (testScheme p.2).hom))
        (Set.range (pullback.lift (x j).left (𝟙 _)
            ((Over.w (x j)).trans (Category.id_comp _).symm) :
          (testScheme p.2).left ⟶ pullback X.hom (testScheme p.2).hom)) :=
  ⟨fun ⟨y, hy⟩ i j h => (liesOffGraphs_iff_disjoint_range _ _).1 (by
      subst hy; exact y.2 i j h),
    fun h => ⟨⟨x, fun i j hij => (liesOffGraphs_iff_disjoint_range _ _).2 (h i j hij)⟩, rfl⟩⟩

/-- One colour of the factorisation part, no scalar and a module without labels. -/
abbrev colourObj (c : FactorisationColour.{u + 1}) : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 1, fun _ => c⟩
  scalars := MarkedFin.of 0
  size := 0

/-- The identity operation with one colour as its output. -/
abbrev colourOperation (c : FactorisationColour.{u + 1}) : HeckeOperation.{u} :=
  ⟨colourObj c, colourObj c, 𝟙 _, (0 : Fin 2)⟩

/-- The tuples at a colour are the families of points with disjoint clusters. -/
def colourTupleEquiv (c : FactorisationColour.{u + 1}) (R : CommAlgCat.{u} k) :
    HeckeTuple X (colourOperation.{u} c, R) ≃
      {x : c.Label → (testScheme R ⟶ X) // IsClusterDisjoint X c x} where
  toFun y := ⟨y.1, y.2⟩
  invFun x := ⟨x.1, x.2⟩

/-- A family of points is a tuple at a colour exactly when its clusters are disjoint. -/
theorem exists_colourTuple_iff (c : FactorisationColour.{u + 1}) {R : CommAlgCat.{u} k}
    (x : c.Label → (testScheme R ⟶ X)) :
    (∃ y : HeckeTuple X (colourOperation.{u} c, R), y.1 = x) ↔ IsClusterDisjoint X c x :=
  ⟨fun ⟨y, hy⟩ => hy ▸ (colourTupleEquiv X c R y).2,
    fun h => ⟨(colourTupleEquiv X c R).symm ⟨x, h⟩, rfl⟩⟩

/-- The clusters of a family of points are disjoint exactly when, after every change of test scheme
to a non-empty one, no point lies in the neighbourhoods of points of two different clusters. -/
theorem isClusterDisjoint_iff_forall_isEmpty (c : FactorisationColour.{w}) {R : CommAlgCat.{u} k}
    (x : c.Label → (testScheme R ⟶ X)) :
    IsClusterDisjoint X c x ↔ ∀ i j, ¬ c.cluster i j →
      ∀ (T : Scheme.{u}) (a : T ⟶ (testScheme R).left) (z : T ⟶ X.left),
        LiesInGraphs (fun _ : PUnit.{1} => a ≫ (x i).left) (𝟙 T) z →
        LiesInGraphs (fun _ : PUnit.{1} => a ≫ (x j).left) (𝟙 T) z → IsEmpty T :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    liesOffGraphs_iff_forall_isEmpty

/-- Rational points of a scheme form a tuple at a colour exactly when points of different clusters
are different. -/
theorem exists_colourTuple_rational_iff (c : FactorisationColour.{u + 1})
    (x : c.Label → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    (∃ y : HeckeTuple X (colourOperation.{u} c, CommAlgCat.of k k), y.1 = x) ↔
      ∀ i j, ¬ c.cluster i j → x i ≠ x j := by
  rw [exists_colourTuple_iff]
  refine ⟨fun h i j hij => ne_of_liesOffGraphs X (h i j hij),
    fun h i j hij t _ e => h i j hij (Over.OverMorphism.ext ?_)⟩
  have := isIso_residue (k := k) t
  exact (by simpa [cancel_epi] using e.symm : (x i).left = (x j).left)

/-- Rational points of the line form a tuple at a colour exactly when points of different clusters
have different coordinates. -/
theorem exists_colourTuple_line_iff (c : FactorisationColour.{u + 1}) (v : c.Label → k) :
    (∃ y : HeckeTuple (line k) (colourOperation.{u} c, CommAlgCat.of k k),
      y.1 = fun i => linePoint (v i)) ↔ ∀ i j, ¬ c.cluster i j → v i ≠ v j :=
  (exists_colourTuple_rational_iff (line k) c fun i => linePoint (v i)).trans
    (forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => not_congr
      ⟨fun e => linePoint_left_injective (congrArg (fun f => f.left) e), congrArg linePoint⟩)

/-- The points `0` and `1` of the line form a tuple with two clusters. -/
theorem exists_twoPoints_tuple :
    ∃ y : HeckeTuple (line k) (colourOperation.{u} apart.{u}, CommAlgCat.of k k),
      y.1 (0 : Fin 2) = linePoint 0 ∧ y.1 (1 : Fin 2) = linePoint 1 ∧
        y.1 (0 : Fin 2) ≠ y.1 (1 : Fin 2) := by
  obtain ⟨y, hy⟩ := (exists_colourTuple_line_iff apart.{u} (![(0 : k), 1] : Fin 2 → k)).2 (by
    have key : ∀ i j : Fin 2, i ≠ j → (![(0 : k), 1] : Fin 2 → k) i ≠ ![0, 1] j := by
      simp [Fin.forall_fin_two]
    exact key)
  refine ⟨y, congrFun hy (0 : Fin 2), congrFun hy (1 : Fin 2), ?_⟩
  exact ne_of_liesOffGraphs _ (y.2 (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one)

/-- Two equal points in different clusters form no tuple over a non-zero algebra. -/
theorem not_exists_colourTuple_of_eq (c : FactorisationColour.{u + 1}) {R : CommAlgCat.{u} k}
    [Nontrivial R] {x : c.Label → (testScheme R ⟶ X)} {i j : c.Label} (hij : ¬ c.cluster i j)
    (h : x i = x j) : ¬ ∃ y : HeckeTuple X (colourOperation.{u} c, R), y.1 = x :=
  fun hy => ne_of_liesOffGraphs X ((exists_colourTuple_iff X c x).1 hy i j hij) h

/-- Points of different clusters stay different after every map to a non-zero algebra. -/
theorem map_ne {p p' : HeckeOperationWithAlgebra k} [Nontrivial p'.2] (f : p ⟶ p')
    (y : HeckeTuple X p) {i j : Fin (outputSlot p'.1).labels}
    (h : ¬ (outputSlot p'.1).SameCluster i j) :
    (HeckeTuple.map X f y).1 i ≠ (HeckeTuple.map X f y).1 j :=
  ne_of_liesOffGraphs X ((HeckeTuple.map X f y).2 i j h)

end LanglandsTheory.HeckeTuples
