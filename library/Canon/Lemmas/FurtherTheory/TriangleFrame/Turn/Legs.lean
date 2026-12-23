/-
The web of the two legs of a turn is a product.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.ArcIsotopy
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.QuantumTrace.SLn.TriangleMap.Basic

/-!
# The two legs of a turn

Two disjoint arcs of a triangle, one that ends on the side `b` and one that begins there, form a web
when the end of the first is higher than the beginning of the second.  Its class is the product of
the classes of the two arcs.

## Main results

* `FurtherTheory.TriangleFrame.isArcs`: arcs between sides are arcs of the surface.
* `FurtherTheory.TriangleFrame.isSeparated`: the legs form a web.
* `FurtherTheory.TriangleFrame.exists_mk_eq_mul`: its class is a product.
-/

open scoped Manifold ContDiff
open Set Module Surface Skein Skein.RiseArcs

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E : Type*} {τ : IdealTriangulation D F E}
  {f : F} {g : EuclideanSpace ℝ (Fin 2) → D} {h : D → EuclideanSpace ℝ (Fin 2)} {n : ℕ}

/-- The ends of an arc lie on its sides. -/
theorem IsSideArc.side_end {k l : Fin 3} {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSideArc k l P) (e : Bool) :
    planeToTriangle (P (endTime e)) ((bif e then l else k) + 2) = 0 := by
  cases e
  exacts [hP.tail, hP.head]

/-- Arcs between sides of the triangle give arcs of the surface. -/
theorem isArcs (hg : IsFaceChart o τ f g h) {m : ℕ} {k l : Fin m → Fin 3}
    {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ∀ j, IsSideArc (k j) (l j) (P j)) :
    IsArcs I fun j t => g (P j t) where
  contMDiffOn j := hg.contMDiffOn.comp (hP j).smooth.contMDiffOn (hP j).mem
  velocity_ne_zero j t ht e := by
    have h1 := ((hg.contMDiffOn _ ((hP j).mem ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
    have h2 := h1.comp t ((hP j).hasDerivWithinAt ht).hasFDerivWithinAt.hasMFDerivWithinAt
      (hP j).mem
    have h3 := (h2.mfderivWithin (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt).symm.trans e
    refine (hP j).regular t ht (hg.injective_mfderivWithin ((hP j).mem ht) ?_)
    have h4 := congrArg (fun L : ℝ →L[ℝ] V => L 1) h3
    refine Eq.trans (congrArg _ (one_smul ℝ _).symm) (h4.trans (map_zero _).symm)
  injOn j := hg.injOn.comp (hP j).injOn (hP j).mem
  mem_boundary_iff j t ht := by
    refine (hg.mem_boundary_iff ((hP j).mem ht)).trans ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
    · by_contra hne
      rw [not_or] at hne
      exact ((hP j).interior t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
        (i + 2)).ne' hi
    · rintro (rfl | rfl)
      exacts [⟨_, (hP j).tail⟩, ⟨_, (hP j).head⟩]

/-- An arc between two sides is a simple arc of the surface. -/
theorem IsSideArc.isSimpleArc [FiniteDimensional ℝ V] {k l : Fin 3}
    {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : IsSideArc k l P) (hg : IsFaceChart o τ f g h)
    {γ : Fin 1 → ℝ → D} (hγ : IsArcs I γ) (e : γ 0 = fun t => g (P t)) {θ : Fin 1 → ℝ → ℝ}
    {above : Fin 1 → Fin 1 → Prop} (h : IsSeparated I γ θ above) (s : Fin 1 → Bool → Fin n) :
    (riseWeb hγ h s).IsSimpleArc (τ.edgeSet (τ.side f k)) (τ.edgeSet (τ.side f l))
      (s 0 false) (s 0 true) := by
  have hs : s = fun _ e => bif e then s 0 true else s 0 false := by
    funext i e
    obtain rfl := Subsingleton.elim i 0
    cases e <;> rfl
  have hc : (fun j => verticalCurve I (γ j) (θ j)) = fun _ => verticalCurve I (γ 0) (θ 0) := by
    funext i
    rw [Subsingleton.elim i 0]
  refine ⟨verticalCurve I (γ 0) (θ 0), hc ▸ isWebParam hγ h.isApart, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc]
    rfl
  · rw [← hc]
    rfl
  · rw [← hc, ← hs]
    rfl
  · show γ 0 0 ∈ _
    rw [e]
    exact (hg.mem_edgeSet_iff (hP.mem ⟨le_rfl, zero_le_one⟩)).2 hP.tail
  · show γ 0 1 ∈ _
    rw [e]
    exact (hg.mem_edgeSet_iff (hP.mem ⟨zero_le_one, le_rfl⟩)).2 hP.head
  · exact hγ.injOn 0
  · exact fun r _ => ⟨1, one_pos, rfl⟩

variable {b : Fin 3} {P : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)} {η : Fin 2 → ℝ → ℝ}

/-- The sides of the ends of the legs. -/
def legSide (b : Fin 3) (p : Fin 2 × Bool) : Fin 3 :=
  bif p.2 then ![b, b + 1] p.1 else ![b + 2, b] p.1

/-- Only the end of the first leg and the beginning of the second lie on the same side. -/
theorem eq_of_legSide_eq (b : Fin 3) {p q : Fin 2 × Bool} (hpq : p ≠ q)
    (e : legSide b p = legSide b q) :
    p = (0, true) ∧ q = (1, false) ∨ p = (1, false) ∧ q = (0, true) := by
  revert b p q
  decide

/-- The two legs of a turn: one ends on the side `b`, and the other begins there. -/
structure IsLegs (b : Fin 3) (P : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The legs are arcs between the sides. -/
  isSideArc : ∀ j, IsSideArc (legSide b (j, false)) (legSide b (j, true)) (P j)
  /-- They are disjoint. -/
  ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, P 0 t ≠ P 1 t'

namespace IsLegs

variable (hP : IsLegs b P) (hg : IsFaceChart o τ f g h)
include hP hg

/-- Ends of the legs on the same component of the boundary lie on the same side. -/
theorem legSide_eq {p q : Fin 2 × Bool}
    (e : connectedComponentIn (I.boundary D) (g (P p.1 (endTime p.2))) =
      connectedComponentIn (I.boundary D) (g (P q.1 (endTime q.2)))) :
    legSide b p = legSide b q := by
  have h1 : ∀ p : Fin 2 × Bool, planeToTriangle (P p.1 (endTime p.2)) (legSide b p + 2) = 0 := by
    rintro ⟨j, _ | _⟩
    exacts [(hP.isSideArc j).tail, (hP.isSideArc j).head]
  exact hg.side_eq ((hP.isSideArc _).mem (endTime_mem _)) ((hP.isSideArc _).mem (endTime_mem _))
    (h1 p) (h1 q) e

/-- **The legs form a web** if the end of the first is higher than the beginning of the second. -/
theorem isSeparated (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hlt : η 1 0 < η 0 1) :
    IsSeparated I (fun j t => g (P j t)) η fun _ _ => False where
  contDiffOn := hη
  above_or_above j j' hne t ht t' ht' e := by
    have e' := hg.injOn ((hP.isSideArc j).mem ht) ((hP.isSideArc j').mem ht') e
    fin_cases j <;> fin_cases j'
    exacts [absurd rfl hne, absurd e' (hP.ne t ht t' ht'), absurd e'.symm (hP.ne t' ht' t ht),
      absurd rfl hne]
  lt_of_above _ _ h := h.elim
  end_ne p q hpq e := by
    rcases eq_of_legSide_eq b hpq (hP.legSide_eq hg e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hlt.ne', hlt.ne]

/-- **The class of the web of the legs is a product** of the classes of simple arcs. -/
theorem exists_mk_eq_mul [FiniteDimensional ℝ V] {R : Type*} [CommRing R] (v : Rˣ)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hlt : η 1 0 < η 0 1) (s : Fin 2 → Bool → Fin n) :
    ∃ U W : FramedWeb I D n,
      U.IsSimpleArc (τ.edgeSet (τ.side f (b + 2))) (τ.edgeSet (τ.side f b)) (s 0 false) (s 0 true) ∧
      W.IsSimpleArc (τ.edgeSet (τ.side f b)) (τ.edgeSet (τ.side f (b + 1))) (s 1 false) (s 1 true) ∧
      StatedSLnSkein.mk o R v (riseWeb (isArcs hg hP.isSideArc) (hP.isSeparated hg hη hlt) s) =
        StatedSLnSkein.mk o R v U * StatedSLnSkein.mk o R v W := by
  have h' := hP.isSeparated hg (η := fun j _ => ![1, -1] j) (fun _ => contDiffOn_const)
    (by norm_num)
  refine ⟨_, _, (hP.isSideArc 0).isSimpleArc hg _ rfl _ _,
    (hP.isSideArc 1).isSimpleArc hg _ rfl _ _,
    (StatedSLnSkein.mk_eq_of_isotopic (isotopic_riseWeb (isArcs hg hP.isSideArc) _ h'
      (fun p q e => ?_) s)).trans (mk_riseWeb_eq_mul o R v _ h' s 0 fun j hj t _ t' _ => ?_)⟩
  · by_cases hpq : p = q
    · rw [hpq]
      simp
    · rcases eq_of_legSide_eq b hpq (hP.legSide_eq hg e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_false hlt.not_gt (by norm_num)
      · exact iff_of_true hlt (by norm_num)
  · obtain rfl : j = 1 := by
      revert j
      decide
    norm_num

end IsLegs

end FurtherTheory.TriangleFrame
