import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullbackClause
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologyExists

/-!
# The vacuum coefficient of a torus

For a torus `Bun_{N,ρ(ω)}` is a point, so pullback of crystals to it from the point is an
equivalence.  Hence the coefficient exists without six operations, presentations by affine spaces
or shriek images, and it is pullback to the trivial bundle.  All lines on a point being trivial,
the determinant line has a constant square root without the theorem on its square root.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.nonempty_stackLineIso_of_isEquivalence`: lines on a point are isomorphic.
* `LanglandsTheory.langlandsForTori_vacuumData`: the data of the coefficient exist.
* `LanglandsTheory.langlandsForTori_coefficient`: the coefficient exists and is pullback to the
  point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra SSet DerivedGeometry InfinityCat

namespace LanglandsTheory

open LanglandsStatement

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj in
/-- Along an equivalence of quasicategories every object has a strongly final object over it. -/
theorem exists_isStronglyFinal_overObjects_of_isEquivalence {C D : SSet.QCat.{u}} {F : C ⟶ D}
    (h : InfinityCat.IsEquivalence F.hom) (d : D.obj _⦋0⦌) :
    ∃ v : (overObjects F.hom d) _⦋0⦌, IsStronglyFinal v := by
  obtain ⟨-, -, g, ⟨a, a₀, a₁, ha⟩, b, b₀, b₁, hb⟩ := h
  let G : D ⟶ C := ObjectProperty.homMk g
  obtain ⟨⟨a', ha₁, ha₂⟩⟩ := TwoCells.isIso_twoCell (f := 𝟙 C) (g := F ≫ G) a a₀ a₁ ha
  obtain ⟨⟨b', hb₁, hb₂⟩⟩ := TwoCells.isIso_twoCell (f := G ≫ F) (g := 𝟙 D) b b₀ b₁ hb
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit
    ⟨TwoCells.twoCell a a₀ a₁, a', ha₁, ha₂⟩ ⟨TwoCells.twoCell b b₀ b₁, b', hb₁, hb₂⟩
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory F G).2
    ⟨⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩
  exact adj.exists_isStronglyFinal_overObjects d

/-- On a prestack equivalent to the point over a field any two lines are isomorphic. -/
theorem nonempty_stackLineIso_of_isEquivalence {k : Type u} [Field k] {Z : ClassicalPrestack k}
    [Z.p.IsEquivalence] (M M' : StackLine Z) : Nonempty (StackLine.Iso M M') := by
  let K := CommAlgCat.of k k
  let a₀ := Z.p.objPreimage K
  let i := Z.p.objObjPreimageIso K
  have hu : ∀ (R : CommAlgCat.{u} k) (f g : Z.p.obj a₀ ⟶ R), f = g := fun R f g =>
    (cancel_epi i.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  let m : ∀ a, a₀ ⟶ a := fun a =>
    Z.p.preimage (i.hom ≫ CommAlgCat.ofHom (Algebra.ofId k (Z.p.obj a)))
  have hm : ∀ {a b : Z.obj} (φ : a ⟶ b), m a ≫ φ = m b := fun φ =>
    Z.p.map_injective (hu _ _ _)
  have hgen : ∀ N : StackLine Z, ∃ g : ∀ a, N.module a,
      (∀ a, Function.Bijective (LinearMap.toSpanSingleton (Z.p.obj a) (N.module a) (g a))) ∧
        ∀ {a b : Z.obj} (φ : a ⟶ b), N.map φ (g a) = g b := by
    intro N
    have : IsLocalRing (Z.p.obj a₀) :=
      (CommAlgCat.algEquivOfIso i).symm.toRingEquiv.isLocalRing
    obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
      (Module.free_of_flat_of_isLocalRing (R := Z.p.obj a₀) (P := N.module a₀))
    refine ⟨fun a => N.map (m a) (e.symm 1), fun a => ?_, fun φ => ?_⟩
    · refine Module.Invertible.bijective_of_surjective ?_
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← N.span_range_map (m a), Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨(Z.p.map (m a)).hom (e x), ?_⟩
      rw [LinearMap.toSpanSingleton_apply, ← N.map_smul, ← _root_.map_smul, smul_eq_mul, mul_one,
        e.symm_apply_apply]
    · rw [← N.map_comp, hm]
  obtain ⟨g, hg, hgm⟩ := hgen M
  obtain ⟨g', hg', hgm'⟩ := hgen M'
  refine ⟨⟨fun a => (LinearEquiv.ofBijective _ (hg a)).symm ≪≫ₗ LinearEquiv.ofBijective _ (hg' a),
    fun {a b} φ x => ?_⟩⟩
  obtain ⟨r, rfl⟩ := (hg a).2 x
  have h : ∀ (c : Z.obj) (r : Z.p.obj c), ((LinearEquiv.ofBijective _ (hg c)).symm ≪≫ₗ
      LinearEquiv.ofBijective _ (hg' c)) (r • g c) = r • g' c := fun c r => by
    rw [LinearEquiv.trans_apply, ← LinearMap.toSpanSingleton_apply (Z.p.obj c),
      LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply]
  simp only [LinearMap.toSpanSingleton_apply]
  rw [h a, M.map_smul, hgm, h b, M'.map_smul, hgm']

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.Pinning k H Λ)

include hθ in
/-- For a torus the data from which the vacuum coefficient is formed exist. -/
theorem langlandsForTori_vacuumData [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hT : Function.Injective P.torus) :
    ∃ (L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (F : SchemeTorsor
          ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k))) X)
        (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
          (ClassicalPrestack.affineLine k).toBasedCategory)
        (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
        (d : ℤ),
      IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χN ∧
        IsExponentialCrystal e ∧
        (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
          (F := F)).IsSmoothOfDimension d ∧
        ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
          Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
            (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))) := by
  obtain ⟨L, hL⟩ := exists_isDetLine H X
  obtain ⟨F, hF⟩ := exists_isRhoTorsor P.toBorelTorus hθ
  obtain ⟨χ, hχ⟩ := exists_isExtensionCharacter hG P θ hθω F hF
  obtain ⟨d, hd⟩ := exists_isSmoothOfDimension_bunFixedTorus hG P.toBorelTorus X F
  obtain ⟨e, he⟩ := exists_isExponentialCrystal (k := k)
  have := isEquivalence_bunUnipotentStack (P := P.toBorelTorus) (C := X) (F := F) hT
  exact ⟨L, F, χ, e, d, hL, hF, hχ, he, hd, ModuleCat.of k k, inferInstance,
    nonempty_stackLineIso_of_isEquivalence _ _⟩

/-- For a torus the coefficient exists for all data, and every one is pullback to the point. -/
theorem langlandsForTori_coefficient (hT : Function.Injective P.torus)
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {A : SSet.{u + 1}}
    (Q : A ⟶ Prestack.QCoh (bunUnipotentStack P.toBorelTorus X F).deRham)
    (χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) {d : ℤ}
    (hd : (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
      (F := F)).IsSmoothOfDimension d) :
    let x := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (X := bunUnipotentStack P.toBorelTorus X F) (Y := ClassicalPrestack.affineLine k) χ)).app _ e
    (∃ c, IsTwistedCohomology Q x (2 * d) c) ∧
      ∀ c, IsTwistedCohomology Q x (2 * d) c → IsPullbackToPoint Q c := by
  intro x
  have := quasicategory_dgAlgebra k
  have := isEquivalence_bunUnipotentStack (P := P.toBorelTorus) (C := X) (F := F) hT
  have hN : SSet.trivialFibrations (bunUnipotentStack P.toBorelTorus X F).deRham.proj :=
    ClassicalPrestack.trivialFibrations_deRham_proj _ fun R => by
      obtain ⟨a, ha⟩ := exists_point_of_injective hT R
      exact ⟨a, ha⟩
  have hπ := Prestack.isEquivalence_underlyingPullback_toPoint _ hN
  have := hπ.1
  have := hπ.2.1
  exact ⟨exists_isTwistedCohomology (Prestack.isSymmetricMonoidal_qcohProj
      (isCoCartesianFamily_moduleFamilyProj k) _) (Prestack.isStableCategory_qcoh _)
      (exists_isStronglyFinal_overObjects_of_isEquivalence
        (C := ⟨_, hπ.1⟩) (D := ⟨_, hπ.2.1⟩) (F := ObjectProperty.homMk _) hπ) Q x (2 * d),
    fun _ hc => isPullbackToPoint_of_injective_torus hT he hd hc⟩

end LanglandsTheory

end
