import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.LanglandsStatement.Satake.IntersectionCohomology

/-!
# The opposite Borel subgroup

A Borel subgroup with a maximal torus has an opposite one with the same torus: its positive roots
are the negatives, so a cocharacter is dominant for it when its negative is dominant for the
first.  What is defined by the torus alone (the points `t^l`, their arc orbits, cells and charts)
is the same for both.

## Main results

* `LanglandsSatake.exists_oppositeBorel`: the opposite Borel subgroup.
* `LanglandsSatake.schubertCell_eq_of_torus_eq`, `LanglandsSatake.exists_cellOpen_eq_of_torus_eq`:
  cells and charts depend on the torus alone.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra RootPairing
open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The opposite Borel subgroup** with the same torus: its positive roots are the negatives, so
their sum is the negative and its dominant cocharacters are the negatives of the dominant ones;
the points `t^l` and their orbits are the same. -/
theorem exists_oppositeBorel [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) (P : BorelTorus k H X) :
    ∃ P' : BorelTorus k H X, P'.torus = P.torus ∧
      (∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) ∧
      P'.twoRho = -P.twoRho ∧ (∀ l, P'.IsDominant l ↔ P.IsDominant (-l)) ∧
      P'.loopPoint = P.loopPoint ∧ P'.grassmannianPoint = P.grassmannianPoint ∧
      P'.arcOrbit = P.arcOrbit := by
  obtain ⟨ι, hfin, R, -, hred, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective
    fun ξ hξ ↦ IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus hG hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  let := R.indexNeg
  obtain ⟨b', hb'⟩ := exists_base_isPos_iff (P := R) (S := {i | ¬b.IsPos i})
    (fun i hi j hj m hm hpos => by
      have := b.height_add hm
      simp only [Set.mem_ofPred_eq, Base.isPos_iff] at hi hj hpos
      omega)
    (fun i => by
      change ¬b.IsPos i ↔ ¬¬b.IsPos (-i)
      rw [not_not]
      exact (Base.IsPos.neg_iff_not b i).symm)
  refine ⟨F.toBorelTorus P.isMaximalTorus b', rfl, ?_⟩
  have hneg : ∀ i, R.root (-i) = -R.root i := fun i => by simp
  have hroots : ∀ α, α ∈ (F.toBorelTorus P.isMaximalTorus b').positiveRoots ↔
      -α ∈ P.positiveRoots := fun α => by
    rw [F.positiveRoots_eq hb, (show RootDecomposition
      (F.toBorelTorus P.isMaximalTorus b').torus R from F).positiveRoots_eq (b := b') rfl]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨-i, (Base.IsPos.neg_iff_not b i).2 ((hb' i).1 hi), hneg i⟩
    · rintro ⟨i, hi, hα⟩
      refine ⟨-i, (hb' _).2 fun h => (Base.IsPos.neg_iff_not b i).1 h hi, ?_⟩
      rw [hneg, hα, neg_neg]
  refine ⟨hroots, ?_, fun l => ?_, rfl, rfl, rfl⟩
  · have himage : (F.toBorelTorus P.isMaximalTorus b').positiveRoots =
        (fun α => -α) '' P.positiveRoots := by
      ext α
      rw [Set.mem_image, hroots]
      exact ⟨fun h => ⟨_, h, neg_neg α⟩, fun ⟨β, h, e⟩ => by rwa [← e, neg_neg]⟩
    rw [BorelTorus.twoRho, BorelTorus.twoRho, himage,
      finsum_mem_image neg_injective.injOn, finsum_mem_neg_distrib _ P.finite_positiveRoots]
  simp only [BorelTorus.IsDominant, hroots, AddMonoidHom.neg_apply]
  refine ⟨fun h α hα => ?_, fun h α hα => ?_⟩
  · have := h (-α) (by rwa [neg_neg])
    rwa [map_neg] at this
  · have := h (-α) hα
    rwa [map_neg, neg_neg] at this

variable {P P' : BorelTorus k H X}

/-- The loop `t^l` depends on the torus alone. -/
theorem loopPoint_eq_of_torus_eq (h : P'.torus = P.torus) (l : X →+ ℤ) :
    P'.loopPoint l = P.loopPoint l := by
  simp only [BorelTorus.loopPoint, BorelTorus.cocharacterHom, h]

/-- The point `t^l` depends on the torus alone. -/
theorem grassmannianPoint_eq_of_torus_eq (h : P'.torus = P.torus) (l : X →+ ℤ) :
    P'.grassmannianPoint l = P.grassmannianPoint l := by
  simp only [BorelTorus.grassmannianPoint, loopPoint_eq_of_torus_eq h]

/-- The orbit of `t^l` depends on the torus alone. -/
theorem arcOrbit_eq_of_torus_eq (h : P'.torus = P.torus) (l : X →+ ℤ) :
    P'.arcOrbit l = P.arcOrbit l := by
  simp only [BorelTorus.arcOrbit, loopPoint_eq_of_torus_eq h]

variable (ρ : MatrixRealisation k H)

/-- The Schubert variety of `l` depends on the torus alone. -/
theorem schubertVariety_eq_of_torus_eq (h : P'.torus = P.torus) (N : ℕ) (l : X →+ ℤ) :
    ρ.schubertVariety P' N l = ρ.schubertVariety P N l := by
  simp only [schubertVariety, schubertPoints, arcOrbit_eq_of_torus_eq h]

/-- The Schubert cell of `l` depends on the torus alone. -/
theorem schubertCell_eq_of_torus_eq (h : P'.torus = P.torus) (N : ℕ) (l : X →+ ℤ) :
    ρ.schubertCell P' N l = ρ.schubertCell P N l := by
  simp only [schubertCell, schubertVariety_eq_of_torus_eq ρ h, arcOrbit_eq_of_torus_eq h]

/-- Being `IC_l` depends on the torus alone. -/
theorem isIntersectionCohomology_iff_of_torus_eq [CharZero k] (h : P'.torus = P.torus) {N : ℕ}
    {l : X →+ ℤ}
    (M : SheafOfModules.{u} (DerivedGeometry.differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    ρ.IsIntersectionCohomology P' N l M ↔ ρ.IsIntersectionCohomology P N l M := by
  simp only [IsIntersectionCohomology, schubertCell_eq_of_torus_eq ρ h,
    loopPoint_eq_of_torus_eq h]

/-- Weight frames for the torus are ones for every Borel subgroup with it, with the same
charts. -/
theorem exists_cellOpen_eq_of_torus_eq (h : P'.torus = P.torus)
    (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) :
    ∃ F' : ∀ j, FDComod.WeightFrame P'.torus (ρ.coeff j),
      ∀ ν N, cellOpen F' ν N = cellOpen F ν N := by
  cases P
  cases P'
  cases h
  exact ⟨F, fun _ _ => rfl⟩

end LanglandsSatake
