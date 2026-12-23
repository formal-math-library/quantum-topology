/-
The class of an object through a projective resolution, as a map.
-/
import Canon.Lemmas.FurtherNotions.Proofs.WebsterClass.Resolution

/-!
# The class map of `𝒱^λ`

The class of an object of `𝒱^λ` in the completed tensor product is found as in the source: a complex
in `C↑` of graded projective modules represents the object, each term has a class in the
Grothendieck group of its block, this group maps to the tensor product by Theorem 4.38, and the
images are added up with alternating signs. The relation `FoamCat.Webster.IsClass`, which compares
Euler characteristics, holds for this class and for no other element.

## Main results

* `FurtherNotions.WebsterClass.classOf`: the class of an object.
* `FurtherNotions.WebsterClass.isClass_iff_eq_classOf`: the relation `IsClass` holds for it alone.
* `FurtherNotions.WebsterClass.classOf_eq_complexClass`: it does not depend on the resolution.
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FurtherNotions.WebsterClass

open KLR KLR.CupCap FoamCat.Webster QuantumGroup FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w) {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {D : ℕ} [NeZero D]

/-- The map of Theorem 4.38 from the Grothendieck group of the graded projective modules of a block
to the completed tensor product: a shift of the degrees up by `a / D` goes to the multiplication by
`q^(-a/D)` and the projective module `T^λ e(t)` to the vector of the triple `t`. -/
theorem exists_isClassMap (hD : D ∣ C.index.natAbs) (ν : Multiset I) :
    ∃ κ : KTheory.GradedK0 (grading C Q D (labels C w r) ν) →+ Completion col r,
      IsClassMap col r (C.index.natAbs / D) κ :=
  have : NeZero (C.index.natAbs / D) := ⟨fun h => Int.natAbs_ne_zero.2 (C.index_ne_zero hC)
    (by rw [← Nat.div_mul_cancel hD, h, zero_mul])⟩
  (existsUnique_classMap (Nat.mul_div_cancel' hD)).exists

variable (r) in
/-- The coefficients of the values of the linear forms at an element of the completed module. -/
def coeffMap : Completion col r →+ (Module.Dual QSeries (Completion col r) × ℤ → ℤ) :=
  AddMonoidHom.pi fun p => (coeffHom p.2).comp p.1.toAddMonoidHom

variable (r) in
/-- The topology of the completed module in which a sum converges to an element when in each
coefficient of each linear form it does. -/
abbrev coeffTopology : TopologicalSpace (Completion col r) :=
  .induced (coeffMap col r) inferInstance

/-- The class of a complex of graded projective modules: the sum of the classes `[P^i]` of its terms
with the signs `(-1) ^ i`. -/
def complexClass (hD : D ∣ C.index.natAbs) {P : ∀ ν, Cplx C Q D (labels C w r) ν}
    (hP : ∀ ν, IsProjectiveCplx (P ν)) : Completion col r :=
  letI := coeffTopology col r
  ∑' p : Multiset I × ℤ,
    (p.2.negOnePow : ℤ) • (exists_isClassMap col hD p.1).choose (termClass (hP p.1) p.2)

/-- The class of an object of `𝒱^λ` in the completed tensor product: that of a complex in `C↑` of
graded projective modules which represents it. -/
def classOf (hD : D ∣ C.index.natAbs) (X : Cat C Q D (labels C w r)) : Completion col r :=
  complexClass col hD (exists_projectiveResolution hC X).choose_spec.1

variable {col}

/-- The relation `IsClass` holds for the class of any projective resolution and for no other
element. -/
theorem isClass_iff_eq_complexClass (hD : D ∣ C.index.natAbs) {X : Cat C Q D (labels C w r)}
    {P : ∀ ν, Cplx C Q D (labels C w r) ν} (hP : ∀ ν, IsProjectiveCplx (P ν))
    (e : ∀ ν, (scaledQuasiIso C Q D (labels C w r) ν).Q.obj (P ν) ≅ X ν) {x : Completion col r} :
    IsClass Q D col X x ↔ x = complexClass col hD hP := by
  have hm : D * (C.index.natAbs / D) = C.index.natAbs := Nat.mul_div_cancel' hD
  have : NeZero (C.index.natAbs / D) := ⟨fun h => Int.natAbs_ne_zero.2 (C.index_ne_zero hC)
    (by rw [← hm, h, mul_zero])⟩
  let t := coeffTopology col r
  let y : Multiset I × ℤ → Completion col r := fun p =>
    (p.2.negOnePow : ℤ) • (exists_isClassMap col hD p.1).choose (termClass (hP p.1) p.2)
  have hind : Topology.IsInducing (coeffMap col r) := ⟨rfl⟩
  have hsum : ∀ x, IsClass Q D col X x ↔ HasSum y x := fun x => by
    rw [isClass_iff_hasSum hm (fun ν => (exists_isClassMap col hD ν).choose_spec) hP e,
      ← hind.hasSum_iff, Pi.hasSum, Prod.forall]
    refine forall_congr' fun φ => forall_congr' fun j => iff_of_eq (congrArg₂ (HasSum · ·)
      (funext fun p => ?_) rfl)
    exact ((congrArg (coeffHom j) (map_zsmul φ _ _)).trans (map_zsmul (coeffHom j) _ _)).symm
  have : T2Space (Completion col r) := by
    have : Module.Free QSeries (Completion col r) := inferInstanceAs (Module.Free QSeries
      (QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V))
    refine .of_injective_continuous (f := coeffMap col r) (fun x x' h => ?_) hind.continuous
    let b := Module.Free.chooseBasis QSeries (Completion col r)
    exact b.ext_elem fun i => qSeries_ext fun j => congrFun h (b.coord i, j)
  obtain ⟨z, hz, -⟩ := existsUnique_isClass (col := col) hD X
  rw [hsum, show complexClass col hD hP = z from ((hsum z).1 hz).tsum_eq]
  exact ⟨fun h => h.unique ((hsum z).1 hz), fun h => h ▸ (hsum z).1 hz⟩

/-- **The relation `IsClass` is the class of the source.** -/
theorem isClass_iff_eq_classOf (hD : D ∣ C.index.natAbs) {X : Cat C Q D (labels C w r)}
    {x : Completion col r} : IsClass Q D col X x ↔ x = classOf col hD X :=
  isClass_iff_eq_complexClass hD _ fun ν =>
    ((exists_projectiveResolution hC X).choose_spec.2 ν).some

/-- The class does not depend on the projective resolution. -/
theorem classOf_eq_complexClass (hD : D ∣ C.index.natAbs) {X : Cat C Q D (labels C w r)}
    {P : ∀ ν, Cplx C Q D (labels C w r) ν} (hP : ∀ ν, IsProjectiveCplx (P ν))
    (e : ∀ ν, (scaledQuasiIso C Q D (labels C w r) ν).Q.obj (P ν) ≅ X ν) :
    classOf col hD X = complexClass col hD hP :=
  (isClass_iff_eq_complexClass hD hP e).1 ((isClass_iff_eq_classOf hD).2 rfl)

end FurtherNotions.WebsterClass

end
