import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Canon.Lemmas.LanglandsSpectral.SL.TupleColimits

/-!
# Tuples of points with disjoint graphs descend to finitely generated subalgebras

Finitely many points of a separated scheme of finite presentation over an algebra come from one
finitely generated subalgebra, and two of them whose graphs are disjoint already have disjoint
graphs over a larger one: a closed set of primes has no prime above it once it does so over the
algebra.

## Main results

* `LanglandsTheory.PointsDescend.exists_finset_liesOffGraphs`
* `LanglandsTheory.PointsDescend.exists_fg_points`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement

namespace LanglandsTheory.PointsDescend

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A : CommAlgCat.{u} k}

/-- A finitely generated subalgebra as an object. -/
abbrev subAlg (S : Subalgebra k A) : CommAlgCat.{u} k :=
  CommAlgCat.of k S

/-- The inclusion of a subalgebra. -/
abbrev subVal (S : Subalgebra k A) : subAlg S ⟶ A :=
  CommAlgCat.ofHom S.val

/-- An inclusion of subalgebras. -/
abbrev subIncl {S S' : Subalgebra k A} (h : S ≤ S') : subAlg S ⟶ subAlg S' :=
  CommAlgCat.ofHom (Subalgebra.inclusion h)

omit [IsSeparated X.hom] in
/-- A point over a subalgebra and a larger one. -/
theorem testHom_subVal {S S' : Subalgebra k A} (h : S ≤ S') (a : testScheme (subAlg S) ⟶ X) :
    testHom (subVal S') ≫ testHom (subIncl h) ≫ a = testHom (subVal S) ≫ a := by
  rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
  rfl

/-- **Disjointness of graphs descends** to every subalgebra containing finitely many given
elements. -/
theorem exists_finset_liesOffGraphs {S : Subalgebra k A} (a b : testScheme (subAlg S) ⟶ X)
    (h : LiesOffGraphs (fun _ : PUnit.{1} => (testHom (subVal S) ≫ a).left) (𝟙 _)
      (testHom (subVal S) ≫ b).left) :
    ∃ s : Finset A, ∀ (S' : Subalgebra k A) (hS : S ≤ S'), ↑s ⊆ (S' : Set A) →
      LiesOffGraphs (fun _ : PUnit.{1} => (testHom (subIncl hS) ≫ a).left) (𝟙 _)
        (testHom (subIncl hS) ≫ b).left := by
  classical
  let T : Scheme.{u} := Spec (CommRingCat.of S)
  let a' : T ⟶ X.left := a.left
  let b' : T ⟶ X.left := b.left
  have hab : b' ≫ X.hom = a' ≫ X.hom := (Over.w b).trans (Over.w a).symm
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (LanglandsSpectral.isClosed_setOf_fromSpecResidueField_eq X.hom hab)
  have htop : I.map (S.val : S →ₐ[k] A) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    let t : Spec (CommRingCat.of A) := ⟨P, hP.isPrime⟩
    let φ : Spec (CommRingCat.of A) ⟶ T := Spec.map (CommRingCat.ofHom S.val.toRingHom)
    have hmem : φ t ∈ PrimeSpectrum.zeroLocus (I : Set S) :=
      fun r hr => hle (Ideal.mem_map_of_mem _ hr)
    rw [← hI] at hmem
    exact h t PUnit.unit (((LanglandsSpectral.fromSpecResidueField_comp_eq_iff X.hom hab φ t).2
      hmem).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  obtain ⟨m, c, g, hrel⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 htop)
  choose r hr hre using fun i => (g i).2
  refine ⟨Finset.univ.image c, fun S' hS hs t _ he => ?_⟩
  let φ : Spec (CommRingCat.of S') ⟶ T :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hS).toRingHom)
  have he' := (LanglandsSpectral.fromSpecResidueField_comp_eq_iff X.hom hab φ t).1
    (he.trans (congrArg (_ ≫ ·) (Category.id_comp _)))
  have hz : φ t ∈ PrimeSpectrum.zeroLocus (I : Set S) := hI ▸ he'
  let t' : PrimeSpectrum S' := t
  refine t'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have hone : (1 : S') = ∑ i, (⟨c i, hs (Finset.mem_image_of_mem c (Finset.mem_univ i))⟩ : S') *
      Subalgebra.inclusion hS (r i) := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one]
    refine hrel.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul, ← hre i]
    rfl
  rw [hone]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (hz (hr i))

variable [LocallyOfFinitePresentation X.hom]

/-- **Finitely many points descend, with the disjointness of their graphs.** -/
theorem exists_fg_points {ι : Type*} [Finite ι] (y : ι → (testScheme A ⟶ X)) :
    ∃ (S : Subalgebra k A) (x : ι → (testScheme (subAlg S) ⟶ X)),
      S.FG ∧ (∀ i, y i = testHom (subVal S) ≫ x i) ∧
        ∀ i j, LiesOffGraphs (fun _ : PUnit.{1} => (y i).left) (𝟙 _) (y j).left →
          LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left := by
  classical
  have := Fintype.ofFinite ι
  choose T b hb using fun i =>
    LanglandsSpectral.exists_stage_point X (ReducedPoints.isColimitCocone A) (y i)
  obtain ⟨S₀, hS₀⟩ := Finite.exists_le T
  have hle : ∀ i, (T i).1 ≤ S₀.1 := fun i => hS₀ i
  let x₀ := fun i => testHom (subIncl (hle i)) ≫ b i
  have hx₀ : ∀ i, y i = testHom (subVal S₀.1) ≫ x₀ i := fun i =>
    (hb i).symm.trans (testHom_subVal (hle i) (b i)).symm
  choose s hs using fun p : {p : ι × ι //
      LiesOffGraphs (fun _ : PUnit.{1} => (y p.1).left) (𝟙 _) (y p.2).left} =>
    exists_finset_liesOffGraphs (x₀ p.1.1) (x₀ p.1.2) (by rw [← hx₀, ← hx₀]; exact p.2)
  let s' : Finset A := Finset.univ.biUnion s
  have hS : S₀.1 ≤ S₀.1 ⊔ Algebra.adjoin k (s' : Set A) := le_sup_left
  refine ⟨S₀.1 ⊔ Algebra.adjoin k (s' : Set A), fun i => testHom (subIncl hS) ≫ x₀ i,
    S₀.2.sup (Subalgebra.fg_adjoin_finset s'), fun i => ?_, fun i j h => ?_⟩
  · rw [testHom_subVal hS, hx₀]
  · exact hs ⟨(i, j), h⟩ _ hS fun a ha => le_sup_right (a := S₀.1)
      (Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ha⟩))

end LanglandsTheory.PointsDescend
