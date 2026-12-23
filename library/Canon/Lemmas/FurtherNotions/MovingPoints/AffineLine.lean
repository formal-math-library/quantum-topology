import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.DerivedGeometry.SchemePoints
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Idempotents

/-!
# Graphs of points of the affine line

A point of the affine line over an algebra is an element of the algebra.  The point `b` lies in the
union of the graphs of the points `a i` exactly when the product of the `b - a i` is nilpotent: the
union of the graphs is the zero set of the polynomial with the roots `a i`.

## Main definitions and results

* `ClassicalLanglands.linePoint r`: the point with coordinate `r`, with
  `ClassicalLanglands.bijective_linePoint`.
* `ClassicalLanglands.liesInGraphs_linePoint`: the points in the graphs.
* `ClassicalLanglands.prod_sub_eq_zero_iff`: for disjoint points these are the points that are
  locally one of them.
-/

universe u v

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

/-- Maps to an affine scheme from the residue field of a point of an affine scheme are equal when
the functions that they pull back agree at the point. -/
theorem fromSpecResidueField_comp_map_eq_iff {S R : CommRingCat.{u}} (t : PrimeSpectrum R)
    (f g : S ⟶ R) :
    (Spec R).fromSpecResidueField t ≫ Spec.map f = (Spec R).fromSpecResidueField t ≫ Spec.map g ↔
      ∀ s, f.hom s - g.hom s ∈ t.asIdeal := by
  have h : (Spec R).fromSpecResidueField t = Spec.map (Scheme.Spec.residueFieldIso R t).inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField)) :=
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R t).symm
  rw [h, Category.assoc, Category.assoc, cancel_epi, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  refine ⟨fun e s => ?_, fun e => ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero]
    exact congrArg (fun φ => φ.hom s) e
  · ext s
    have := e s
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero] at this
    exact this

variable {k : Type u} [CommRing k]

/-- The affine line over `k`. -/
abbrev affineLine (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Polynomial k)))

/-- The point of the affine line with coordinate `r`. -/
def linePoint {R : CommAlgCat.{u} k} (r : R) :
    (algSpec (CommRingCat.of k)).obj (op R) ⟶ affineLine k :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (X := Polynomial k) (Y := R) (Polynomial.aeval r)).op

variable {R : CommAlgCat.{u} k}

/-- Every point of the affine line has exactly one coordinate. -/
theorem bijective_linePoint : Function.Bijective (linePoint (R := R)) := by
  have hF := algSpec.fullyFaithful (R := CommRingCat.of k)
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' := congrArg (fun f => f.unop.hom (Polynomial.X : Polynomial k)) (hF.map_injective h)
    simpa using h'
  · obtain ⟨f, rfl⟩ := hF.map_surjective x
    refine ⟨f.unop.hom (Polynomial.X : Polynomial k), congrArg (algSpec (CommRingCat.of k)).map
      (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))))⟩

/-- Points of the affine line are equal at a point of the test scheme when their difference
vanishes there. -/
theorem fromSpecResidueField_linePoint_eq_iff (t : PrimeSpectrum R) (a b : R) :
    (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ (linePoint b).left =
      (Spec (CommRingCat.of R)).fromSpecResidueField t ≫ (linePoint a).left ↔
      b - a ∈ t.asIdeal := by
  refine (fromSpecResidueField_comp_map_eq_iff (R := CommRingCat.of R) t
    (CommRingCat.ofHom (Polynomial.aeval (R := k) b).toRingHom)
    (CommRingCat.ofHom (Polynomial.aeval (R := k) a).toRingHom)).trans ⟨fun h => ?_, fun h p => ?_⟩
  · simpa using h (Polynomial.X : Polynomial k)
  · refine t.asIdeal.mem_of_dvd ?_ h
    have := Polynomial.sub_dvd_eval_sub b a (Polynomial.map (algebraMap k R) p)
    rwa [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at this

/-- **A point lies in the graphs of others exactly when the product of the differences is
nilpotent.** -/
theorem liesInGraphs_linePoint {ι : Type v} [Fintype ι] (a : ι → R) (b : R) :
    LiesInGraphs (fun i => (linePoint (a i)).left) (𝟙 _) (linePoint b).left ↔
      IsNilpotent (∏ i, (b - a i)) := by
  rw [nilpotent_iff_mem_prime]
  constructor
  · intro h J hJ
    obtain ⟨i, hi⟩ := h (⟨J, hJ⟩ : PrimeSpectrum R)
    rw [Category.id_comp] at hi
    exact hJ.prod_mem_iff.2 ⟨i, Finset.mem_univ i,
      (fromSpecResidueField_linePoint_eq_iff ⟨J, hJ⟩ (a i) b).1 hi⟩
  · intro h (t : PrimeSpectrum R)
    obtain ⟨i, -, hi⟩ := t.isPrime.prod_mem_iff.1 (h t.asIdeal t.isPrime)
    refine ⟨i, ?_⟩
    rw [Category.id_comp]
    exact (fromSpecResidueField_linePoint_eq_iff t (a i) b).2 hi

/-- For elements `a i` whose differences are units, the zeros of `∏ (b - a i)` are the elements that
are locally one of the `a i`. -/
theorem prod_sub_eq_zero_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {a : ι → R}
    (ha : Pairwise fun i j => IsUnit (a i - a j)) (b : R) :
    ∏ i, (b - a i) = 0 ↔ ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ b = ∑ i, e i * a i := by
  classical
  constructor
  · intro h
    have hI : Pairwise fun i j => IsCoprime (b - a i) (b - a j) := fun i j hij => by
      obtain ⟨u, hu⟩ := ha hij
      refine ⟨-↑u⁻¹, ↑u⁻¹, ?_⟩
      rw [← u.inv_mul, hu]
      ring
    let f : R →+* ∀ i, R ⧸ Ideal.span {b - a i} := RingHom.pi fun i => Ideal.Quotient.mk _
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
      have := (Submodule.mem_iInf fun i => Ideal.span {b - a i}).2
        fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hx i)
      rwa [Ideal.iInf_span_singleton fun i j hij => hI hij, h, Ideal.span_singleton_eq_bot.2 rfl,
        Ideal.mem_bot] at this
    choose e he using fun i => Ideal.pi_mkQ_surjective
      (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).2 (hI hij))
      (Pi.single (M := fun i => R ⧸ Ideal.span {b - a i}) i 1)
    have hc : CompleteOrthogonalIdempotents e := by
      refine (CompleteOrthogonalIdempotents.map_injective_iff f hf).1 ?_
      rw [show f ∘ e = (Pi.single · 1) from funext he]
      exact .single _
    refine ⟨e, hc, ?_⟩
    rw [← one_mul b, ← hc.complete, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => sub_eq_zero.1 (hf ?_)
    have hb : f (b - a i) i = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← mul_sub, map_mul, map_zero, show f (e i) = _ from he i, ← Pi.single_mul_left, hb,
      mul_zero, Pi.single_zero]
  · rintro ⟨e, he, rfl⟩
    rw [← one_mul (∏ i, _), ← he.complete, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, mul_sub, Finset.mul_sum,
      Finset.sum_eq_single j (fun i _ hij => by rw [← mul_assoc, he.ortho hij.symm, zero_mul])
        (fun h => (h (Finset.mem_univ j)).elim), ← mul_assoc, (he.idem j).eq, sub_self, zero_mul]

end ClassicalLanglands

end
