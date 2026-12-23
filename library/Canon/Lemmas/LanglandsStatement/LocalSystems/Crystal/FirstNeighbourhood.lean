import Canon.Lemmas.ClassicalLanglands.IdealSheafComap
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.CloseMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.FirstOrderPoints

/-!
# Points of the first neighbourhood of the diagonal in an affine chart

In an affine open chart a pair of points comes from the first neighbourhood of the diagonal
exactly when all products of two differences of the algebra maps vanish.

## Main results

* `DeRhamCrystal.IsFirstOrderClose.exists_firstOver`: first order close points form a point.
* `DeRhamCrystal.isFirstOrderClose_of_firstOver`: the converse.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {S T : Type u} [CommRing S] [Algebra k S] [CommRing T]
  [Algebra k T] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X) {f g : S →ₐ[k] T}

/-- First order close points of a chart form a point of the first neighbourhood. -/
theorem IsFirstOrderClose.exists_firstOver (h : IsFirstOrderClose f g) :
    ∃ c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X,
      c ≫ firstFst X = algHomEquivSpec g ≫ j ∧ c ≫ firstSnd X = algHomEquivSpec f ≫ j := by
  let I : Ideal T := Ideal.span (Set.range fun b => g b - f b)
  have hI : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact h a b
  have : IsAffine ((Spec (.of T)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of T)))
  refine Scheme.diagonalNeighbourhood.exists_firstOver_point (X := X)
    (algHomEquivSpec (Ideal.Quotient.mkₐ k I))
    (Scheme.diagonalNeighbourhood.ker_SpecMap_sq_eq_bot
      (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom) ?_) ?_
  · simpa using hI
  · rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext fun b =>
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨b, rfl⟩))

/-- **A point of the first neighbourhood in a chart is a pair of first order close points.** -/
theorem isFirstOrderClose_of_firstOver [Mono j.left]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X)
    (hg : c ≫ firstFst X = algHomEquivSpec g ≫ j)
    (hf : c ≫ firstSnd X = algHomEquivSpec f ≫ j) : IsFirstOrderClose f g := by
  let γ : Spec (.of T) ⟶ pullback X.hom X.hom :=
    c.left ≫ Scheme.diagonalNeighbourhood.ι X.hom 1
  let K := (pullback.diagonal X.hom).ker
  let J := K.comap γ
  have hK : K ^ 2 ≤ γ.ker :=
    (Scheme.diagonalNeighbourhood.exists_comp_ι_eq_iff X.hom 1 γ).1 ⟨c.left, rfl⟩
  have hJ : J ^ 2 = ⊥ := by
    rw [← Scheme.IdealSheafData.comap_pow, eq_bot_iff,
      ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
    exact hK
  obtain ⟨l, hl⟩ : ∃ l, l ≫ pullback.diagonal X.hom = J.subschemeι ≫ γ := by
    refine ⟨IsClosedImmersion.lift (pullback.diagonal X.hom) (J.subschemeι ≫ γ) ?_,
      IsClosedImmersion.lift_fac _ _ _⟩
    rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap K γ
  have hdiff : J.subschemeι ≫ Spec.map (CommRingCat.ofHom g.toRingHom) =
      J.subschemeι ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
    let j₀ : Spec (.of S) ⟶ X.left := j.left
    have : Mono j₀ := inferInstanceAs (Mono j.left)
    rw [← cancel_mono j₀, Category.assoc, Category.assoc]
    have hg' : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ j₀ =
        γ ≫ pullback.fst X.hom X.hom :=
      (congrArg Over.Hom.left hg).symm.trans (Category.assoc _ _ _).symm
    have hf' : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j₀ =
        γ ≫ pullback.snd X.hom X.hom :=
      (congrArg Over.Hom.left hf).symm.trans (Category.assoc _ _ _).symm
    rw [hg', hf', ← Category.assoc, ← Category.assoc, ← hl, Category.assoc, Category.assoc,
      pullback.diagonal_fst, pullback.diagonal_snd]
  let e := (Scheme.ΓSpecIso (.of T)).inv
  have hmem : ∀ b, e (g b - f b) ∈ J.ideal ⟨⊤, isAffineOpen_top _⟩ := fun b => by
    have h := congrArg (fun m => (m.appTop).hom ((Scheme.ΓSpecIso (.of S)).inv b)) hdiff
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    have hnat : ∀ φ : S →ₐ[k] T, (Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop.hom
        ((Scheme.ΓSpecIso (.of S)).inv b) = e (φ b) := fun φ =>
      (congrArg (fun m => m.hom b)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))).symm
    erw [hnat, hnat] at h
    rw [← J.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker, map_sub, map_sub]
    exact sub_eq_zero.2 h
  intro a b
  have h2 : e (g a - f a) * e (g b - f b) ∈ (J ^ 2).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_two]
    exact Ideal.mul_mem_mul (hmem a) (hmem b)
  rw [hJ, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot, ← map_mul] at h2
  exact (map_eq_zero_iff _ (Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv.injective).1 h2

end DeRhamCrystal
