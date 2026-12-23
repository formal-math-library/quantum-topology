import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.SourceAndBase
import Canon.Models.FurtherNotions.PerfectStack.Equivalence
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryAffine

/-!
# Induced maps of fibre products along perfect morphisms

Let `f : X ⟶ Y` and `f₂ : X₂ ⟶ Y₂` be maps of prestacks over a commutative ring whose fibre
products with affine schemes are perfect stacks, and let `u : X ⟶ X₂` and `w : Y ⟶ Y₂` commute with
them.  The induced map from the fibre product of `f` with `g : X' ⟶ Y` to that of `f₂` with `g ≫ w`
has the same property: over an affine scheme it is affine over a fibre product of `f`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.

## Main results

* `FurtherTheorems.PerfectTransforms.isPerfectQC_of_isAffineMorphism`: affine over perfect.
* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_of_comp`: cancellation.
* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_fibreProductMap`: the induced map.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k]

/-- **A prestack that is affine over a perfect stack is perfect.** -/
theorem isPerfectQC_of_isAffineMorphism {W A : Prestack k} (j : W ⟶ A)
    (hj : SSet.leftFibrations (Hom.points j)) (haff : IsAffineMorphism (Hom.points j))
    (hA : IsPerfectQC A) : IsPerfectQC W := by
  have := animatedAlgebras.quasicategory k
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hW : HasAffineDiagonal W.proj := by
    rw [← Hom.points_proj j]
    exact (hasAffineDiagonal_iff (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hj
      A.property)).2 (isAffineMorphism_diagonal_comp hj A.property
        (isAffineMorphism_diagonal_of_affine (animatedAlgebras.hasPushouts k) A.property hj haff)
        ((hasAffineDiagonal_iff A.property).1 hA.1))
  refine isPerfectQC_iff.2 ⟨hW, ?_⟩
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  obtain ⟨G, adj, hG, hcons⟩ := exists_qcPushforward_affine hq D hD hnat hp j hj haff
  refine qc_perfect_of_projections hq (preservesColimitsInEachVariable_qc hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) j j hA.compact
    hA.compact adj hG ?_
  intro ι κ m n _ hn hmdet hndet Z hZ
  have := (underlyingQCat (qcMonoidal hq W)).property
  obtain ⟨r, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours (C := qcMonoidal hq A)
    (D := qcMonoidal hq W) (isSymMonFunctor_qcPullback hq j) adj
  refine isZero_of_isZero_rightAdjoint_of_isConservative
    (isSymmetricMonoidalFunctor_qcPullback hq j) adj hcons
    (qc_stable_cocomplete hq W).1.exists_zero a Z (hndet _ fun i => ?_)
  obtain ⟨d, ⟨_⟩⟩ := hn i
  have hd : Limits.IsZero (r.obj Z ⊗ d) := hmdet _ fun l =>
    ((((Functor.Monoidal.μIso (homotopyColours (C := qcMonoidal hq A) (D := qcMonoidal hq W)
      (F := qcPullback j) (isSymMonFunctor_qcPullback hq j)) (m l) (n i)).homFromEquiv).trans
      (a.homEquiv _ _)).trans (tensorRightHomEquiv (m l) (n i) d (r.obj Z))).subsingleton_congr.1
      (hZ l i)
  exact (((λ_ (n i)).homFromEquiv.symm).trans
    (tensorRightHomEquiv _ (n i) d (r.obj Z))).subsingleton_congr.2
      ⟨fun f g => hd.eq_of_tgt f g⟩

/-- The fibre product of a composite is one with a projection. -/
theorem isPerfectQC_fibreProduct_fst_iff {A B C D : Prestack k} (a : A ⟶ B) (b : B ⟶ C)
    (t : D ⟶ C) : IsPerfectQC (fibreProduct (fibreProduct.fst b t) a) ↔
      IsPerfectQC (fibreProduct (a ≫ b) t) :=
  (PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_left
    (fibreProduct.leftFibrations_fst b t) (fibreProduct.isPullback_fst_mapLeft a b t).flip
    (fibreProduct.mapLeft_fst a rfl))).symm

/-- The fibre product with a composite is one of a projection. -/
theorem isPerfectQC_fibreProduct_snd_iff {A B C D : Prestack k} (a : A ⟶ C) (b : B ⟶ C)
    (t : D ⟶ B) : IsPerfectQC (fibreProduct (fibreProduct.snd a b) t) ↔
      IsPerfectQC (fibreProduct a (t ≫ b)) :=
  (PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_lift_left
    (fibreProduct.leftFibrations_snd a b) (fibreProduct.isPullback_mapRight_snd a b t)
    (fibreProduct.mapRight_snd t rfl))).symm

/-- Exchanging the factors of a fibre product keeps its perfection. -/
theorem isPerfectQC_fibreProduct_comm {A B C : Prestack k} (a : A ⟶ C) (b : B ⟶ C) :
    IsPerfectQC (fibreProduct a b) ↔ IsPerfectQC (fibreProduct b a) := by
  have h := isPerfectQC_fibreProduct_fst_iff (pathReplacement.incl b) (pathReplacement.proj b) a
  rw [pathReplacement.incl_proj, PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence
    (isPointwiseEquivalence_of_rlp (IsPointwiseEquivalence.rlp_monomorphisms_fst
      (pathReplacement.isWeakEquivalence_fibre_incl b)
      (fibreProduct.fst (pathReplacement.proj b) a)))] at h
  rw [← h, show pathReplacement.proj b = fibreProduct.fst (𝟙 C) b from rfl,
    isPerfectQC_fibreProduct_fst_iff, Category.comp_id]

/-- The fibre product with a map from an affine to a prestack with affine diagonal is perfect if
the other factor is. -/
theorem isPerfectQC_fibreProduct_of_affine {E F V : Prestack k} (hE : HasAffineDiagonal E.proj)
    {o : V.points _⦋0⦌} (ho : IsStronglyInitial o) (q : F ⟶ E) (s : V ⟶ E) (hF : IsPerfectQC F) :
    IsPerfectQC (fibreProduct q s) :=
  have := animatedAlgebras.quasicategory k
  isPerfectQC_of_isAffineMorphism (fibreProduct.fst q s) (fibreProduct.leftFibrations_fst q s)
    ((isAffineMorphism_proj_of_isStronglyInitial hE ho s).of_isPullback_over
      (pathReplacement.leftFibrations_points s) E.property
      (by rw [Hom.points_proj q]; exact F.property) (isPullback_points_toPathReplacement q s)) hF

/-- **Cancellation of maps with perfect fibres.** -/
theorem isPerfectQC_fibreProduct_of_comp {P Q U : Prestack k} (d : P ⟶ Q) (π : Q ⟶ U)
    (hdπ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ U), IsPerfectQC (fibreProduct a (d ≫ π)))
    (hπ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ U), IsPerfectQC (fibreProduct a π))
    (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ Q) : IsPerfectQC (fibreProduct t d) := by
  have hE : IsPerfectQC (fibreProduct π (t ≫ π)) := (isPerfectQC_fibreProduct_comm _ _).1 (hπ A _)
  have hF : IsPerfectQC (fibreProduct (fibreProduct.fst π (t ≫ π)) d) := by
    rw [isPerfectQC_fibreProduct_fst_iff, isPerfectQC_fibreProduct_comm]
    exact hdπ A _
  let s : Spec A ⟶ fibreProduct π (t ≫ π) := fibreProduct.lift t (𝟙 _) (Category.id_comp _).symm
  have key := isPerfectQC_fibreProduct_of_affine hE.1
    (AffineOpenPoints.isStronglyInitial_identityPoint A)
    (fibreProduct.fst (fibreProduct.fst π (t ≫ π)) d) s hF
  rwa [isPerfectQC_fibreProduct_fst_iff, fibreProduct.lift_fst] at key

/-- The second projection of a fibre product has perfect fibres if the first factor has. -/
theorem isPerfectQC_fibreProduct_snd {X X' Y : Prestack k} {f : X ⟶ Y}
    (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
    (g : X' ⟶ Y) (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ X') :
    IsPerfectQC (fibreProduct a (fibreProduct.snd f g)) := by
  rw [isPerfectQC_fibreProduct_comm, isPerfectQC_fibreProduct_snd_iff,
    isPerfectQC_fibreProduct_comm]
  exact hf A _

variable {X X' Y X₂ Y₂ : Prestack k} {f : X ⟶ Y} {f₂ : X₂ ⟶ Y₂}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hf₂ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y₂), IsPerfectQC (fibreProduct a f₂))
  (g : X' ⟶ Y) (u : X ⟶ X₂) (w : Y ⟶ Y₂) (h : u ≫ f₂ = f ≫ w)

include hf hf₂

/-- **The induced map of fibre products has perfect fibres.** -/
theorem isPerfectQC_fibreProduct_fibreProductMap (A : (animatedAlgebras k) _⦋0⦌)
    (t : Spec A ⟶ fibreProduct f₂ (g ≫ w)) :
    IsPerfectQC (fibreProduct t (fibreProductMap u (𝟙 X') w h (Category.id_comp _))) :=
  isPerfectQC_fibreProduct_of_comp _ (fibreProduct.snd f₂ (g ≫ w))
    (by rw [fibreProductMap_snd, Category.comp_id]; exact isPerfectQC_fibreProduct_snd hf g)
    (isPerfectQC_fibreProduct_snd hf₂ (g ≫ w)) A t

end FurtherTheorems.PerfectTransforms
