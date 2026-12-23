import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.TransformEquivalence
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryInduced
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometrySquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformEquivalence

/-!
# Integral transforms from a perfect stack to an affine one

Let `Y` be a prestack with affine diagonal over a commutative ring, `v : s ⟶ Y` a map from an
affine one and `f : Z ⟶ Y` a map whose fibre products with affine schemes are perfect stacks.  If
`Z` is perfect, integral transforms for `f` and `v` are equivalences: pushforward to `Z` is
conservative, so sheaves pulled back from `Z` detect zero.  This holds for the fibre product of `v`
with any map with perfect fibres in place of `Z`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.14.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_of_isPerfectQC`: the equivalence.
* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_right`,
  `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_fst_comp`: fibre products as sources.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {Z Y s : Prestack k} (hY : HasAffineDiagonal Y.proj)
  {o : s.points _⦋0⦌} (ho : IsStronglyInitial o) (f : Z ⟶ Y) (v : s ⟶ Y)

include hY ho in
/-- The fibre product with a map from an affine to a prestack with affine diagonal is affine over
the other factor. -/
theorem isAffineMorphism_fst_of_isStronglyInitial :
    IsAffineMorphism (Hom.points (fibreProduct.fst f v)) :=
  have := animatedAlgebras.quasicategory k
  (isAffineMorphism_proj_of_isStronglyInitial hY ho v).of_isPullback_over
    (pathReplacement.leftFibrations_points v) Y.property
    (by rw [Hom.points_proj f]; exact Z.property) (isPullback_points_toPathReplacement f v)

include hY ho in
/-- Sheaves pulled back from a perfect first factor detect zero objects on the fibre product with an
affine second factor, also after tensor products with the values of a monoidal functor. -/
theorem isZero_of_subsingleton_exterior
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) (hZ : IsPerfectQC Z) {N : Type*}
    [Category N] [MonoidalCategory N]
    (H : N ⥤ Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct f v))))
    [H.Monoidal] (W : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct f v))))
    (hW : ∀ (m : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq Z))) (n : N),
      (∃ d, Nonempty (ExactPairing m d)) →
        Subsingleton ((colourMap (C := qcMonoidal hq Z) (D := qcMonoidal hq (fibreProduct f v))
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f v))).obj m ⊗ H.obj n ⟶ W)) :
    Limits.IsZero W := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  obtain ⟨G, adj, -, hcons⟩ := exists_qcPushforward_affine hq D hD hnat hp (fibreProduct.fst f v)
    (fibreProduct.leftFibrations_fst f v) (isAffineMorphism_fst_of_isStronglyInitial hY ho f v)
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq (preservesColimitsInEachVariable_qc
    hq isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) hZ.compact
  have := (underlyingQCat (qcMonoidal hq (fibreProduct f v))).property
  obtain ⟨r, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours (C := qcMonoidal hq Z)
    (D := qcMonoidal hq (fibreProduct f v))
    (isSymMonFunctor_qcPullback hq (fibreProduct.fst f v)) adj
  exact isZero_of_isZero_rightAdjoint_of_isConservative
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f v)) adj hcons
    (qc_stable_cocomplete hq _).1.exists_zero a W (hmdet _ fun i =>
      ((((ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso H)).homFromEquiv).symm.trans
        (a.homEquiv _ _)).subsingleton_congr.1 (hW (m i) (𝟙_ _) (hm i)))

include hY ho in
/-- **Integral transforms from a perfect stack to an affine one are equivalences.** -/
theorem isEquivalence_of_isPerfectQC (hZ : IsPerfectQC Z)
    (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f)) {Φ}
    (hΦ : IsKernelTransform f v Φ) : InfinityCat.IsEquivalence Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hs := fun {U V : Prestack k} (e : U ⟶ V) => isSymmetricMonoidalFunctor_qcPullback hq e
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hp := fun {U : Prestack k} (hU : IsPerfectQC U) =>
    isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1
  obtain ⟨Gf, adjf, hGf, hpff⟩ := exists_qcPushforward_of_perfect_fibres hq f hf
  obtain ⟨Gc, adjc, hGc, hpf⟩ := exists_qcPushforward_toPathReplacement hq f hf v
  exact isEquivalence_of_projectionFormulas (A := qcMonoidal hq Y) (B := qcMonoidal hq Z)
    (C := qcMonoidal hq (pathReplacement v)) (E := qcMonoidal hq (fibreProduct f v))
    (hs f) (hs (pathReplacement.proj v)) (hs (fibreProduct.fst f v))
    (hs (fibreProduct.toPathReplacement f v)) (hm f) (hm _) (hm _) (hm _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_proj])
    (hp hZ) (hp ((PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence
      (pathReplacement.isWeakEquivalence_fibre_incl v)).1 (isPerfectQC_of_isStronglyInitial ho)))
    (hp (isPerfectQC_fibreProduct_of_affine hY ho f v hZ)) (qc_stable_cocomplete hq _).1
    hZ.compact.1 hZ.compact.2 (preservesSmallColimits_qcPullback_of_commRing _)
    (preservesSmallColimits_qcPullback_of_commRing _) adjf hGf hpff adjc hGc hpf
    (fun {_} adjg {_} adjp h x => isIso_exchangeMap_entryColours_qc hq f v adjf adjc
      (isExchangeEquivalence_proj hq f hf v adjf adjc) adjg adjp h x)
    (isZero_of_subsingleton_exterior hY ho f v hq hZ (colourMap _)) hΦ

variable (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))

include ho hf in
/-- The fibre product of a map with perfect fibres and a map from an affine is perfect. -/
theorem isPerfectQC_fibreProduct_right : IsPerfectQC (fibreProduct f v) :=
  (isPerfectQC_fibreProduct_comm f v).2 (isPerfectQC_fibreProduct_of_isStronglyInitial f hf v ho)

include hY ho hf in
/-- The map to the base from the fibre product of a map with perfect fibres and a map from an affine
has perfect fibres. -/
theorem isPerfectQC_fibreProduct_fst_comp (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y) :
    IsPerfectQC (fibreProduct a (fibreProduct.fst f v ≫ f)) := by
  rw [isPerfectQC_fibreProduct_comm, ← isPerfectQC_fibreProduct_fst_iff,
    isPerfectQC_fibreProduct_comm, isPerfectQC_fibreProduct_fst_iff]
  exact isPerfectQC_fibreProduct_of_affine hY ho _ v
    ((isPerfectQC_fibreProduct_comm _ _).1 (hf A a))

end FurtherTheorems.PerfectTransforms
