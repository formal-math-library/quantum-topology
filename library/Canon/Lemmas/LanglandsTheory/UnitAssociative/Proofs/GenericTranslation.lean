import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem
import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.CoordinateChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.GenericPoint
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRuns
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Translation points at a point of a field as images of ones over a curve

A point of the curve with values in a field that comes from no rational point comes injectively
from a point over a domain of dimension at most one, where after shrinking there is a coordinate
and the translation points of given cocharacters have free roots.  Translation points and chains
map to those at any coordinate over the field, and a morphism of chains out of a translation point
to a chain with roots over a local algebra in which units are squares lifts to roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_genericTranslation`: the translation point over a curve.
* `LanglandsTheory.UnitAssociative.exists_freeRoots_away`: free roots on a basic open.
* `LanglandsTheory.UnitAssociative.exists_rootedHom_of_not_isSplit`: maps of chains lift to free
  roots of chains without split runs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsTheory.Translations (stepsOperation translationPoint translationChain translationHom
  isHecke_outputPart offNode IsCoordinate)
open LanglandsTheory.Hecke (outputPart RootedFibre forgetObj)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitAssociative

/-- **Shrinking a point over an affine domain to a basic open** keeps an injection into a field. -/
theorem exists_away_hom {k : Type u} [Field k] {O A : CommAlgCat.{u} k} [IsDomain O]
    [Algebra.FiniteType k O] (hdim : ringKrullDim O ≤ 1) (hA : IsField A) {φ : O ⟶ A}
    (hφ : Function.Injective φ.hom) {g : O} (hg : g ≠ 0) :
    ∃ (R : CommAlgCat.{u} k) (ι : O ⟶ R) (φ' : R ⟶ A), IsDomain R ∧ Algebra.FiniteType k R ∧
      ringKrullDim R ≤ 1 ∧ IsUnit (ι.hom g) ∧ Function.Injective φ'.hom ∧ ι ≫ φ' = φ := by
  let _ : Field A := hA.toField
  have hle : Submonoid.powers g ≤ nonZeroDivisors O :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have hu : IsUnit (φ.hom g) := isUnit_iff_ne_zero.2 fun h => hg (hφ (h.trans (map_zero _).symm))
  refine ⟨CommAlgCat.of k (Localization.Away g),
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k O _),
    CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom g (S := Localization.Away g) (f := φ.hom) hu),
    IsLocalization.isDomain_localization hle,
    (inferInstance : Algebra.FiniteType k O).trans
      (inferInstance : Algebra.FiniteType O (Localization.Away g)),
    (ringKrullDim_away (k := k) O hg).le.trans hdim, IsLocalization.Away.algebraMap_isUnit g,
    ?_, ?_⟩
  · refine (IsLocalization.lift_injective_iff _).2 fun a b => ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg φ.hom (IsLocalization.injective _ hle h)
    · exact congrArg _ (hφ h)
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => IsLocalization.Away.lift_eq g hu a)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **A map of chains lifts to free roots of chains without split runs**, into roots over a local
algebra in which units are squares. -/
theorem exists_rootedHom_of_not_isSplit {A B : RootedChainPoint.{u, u + 1} k H X}
    (f : ChainPoint.Hom A.chain B.chain)
    (hfree : ∀ D, Nonempty (A.root D ≃ₗ[A.chain.algebra] A.chain.algebra))
    (hns : ∀ D₁ D₂ D₃ : RootSet A.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    [IsLocalRing B.chain.algebra] (hsq : ∀ c : B.chain.algebra, IsUnit c → IsSquare c)
    (hpush : ∀ {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.chain.RunDet D →ₛₗ[f.map.hom.toRingHom] B.chain.RunDet E,
        Submodule.span B.chain.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a) :
    ∃ φ : A ⟶ B, RootedChainPoint.Hom.chain φ = f := by
  have key : ∀ {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ r : A.root D →ₛₗ[f.map.hom.toRingHom] B.root E,
        Submodule.span B.chain.algebra (Set.range r) = ⊤ ∧
          ChainPoint.IsRootSquare f h (A.isRoot D) (B.isRoot E) r := fun {D E} h => by
    have := B.invertible E
    obtain ⟨e⟩ := hfree D
    obtain ⟨e'⟩ : Nonempty (B.root E ≃ₗ[B.chain.algebra] B.chain.algebra) :=
      Module.Invertible.free_iff_linearEquiv.1 inferInstance
    obtain ⟨c, r, hcu, hr, hr'⟩ := exists_scaled_rootMap f h e e' (hpush h)
    obtain ⟨d, rfl⟩ := hsq c hcu
    exact ⟨d • r, span_range_smul hr (isUnit_of_mul_isUnit_left hcu),
      isRootSquare_smul f h _ _ r hr'⟩
  choose r hr hr' using @key
  exact ⟨{ chain := f
           root := fun h => r h
           span_root := fun h => hr h
           root_square := fun h => hr' h
           root_mul := fun _ _ _ h _ _ _ => absurd h (hns _ _ _) }, rfl⟩

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **Free roots on a basic open of a domain**: for a chain over a domain there is an element that
is not zero such that after every morphism that makes it invertible and reaches every run of a
chain without split runs, this chain has free roots. -/
theorem exists_freeRoots_away (hH : HopfAlgebra.IsReductive k H)
    (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) [IsDomain A.algebra] :
    ∃ g : A.algebra, g ≠ 0 ∧ ∀ {B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
      (f : ChainPoint.Hom A B), IsUnit (f.map.hom g) →
      (∀ E : RootSet B.operation, ∃ D, RootSet.IsComap f.operation D E) →
      (∀ E₁ E₂ E₃ : RootSet B.operation, ¬ RootSet.IsSplit E₁ E₂ E₃) →
        ∃ W : RootedChainPoint.{u, u + 1} k H X, W.chain = B ∧
          ∀ D, Nonempty (W.root D ≃ₗ[W.chain.algebra] W.chain.algebra) := by
  have := Hecke.finite_rootSet A.operation
  let _ := Fintype.ofFinite (RootSet A.operation)
  have := invertible_runDet_chainPoint hH A
  choose e ψ hψ using fun D : RootSet A.operation =>
    exists_dual_apply_notMem (R := A.algebra) (M := A.RunDet D) ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨∏ D, ψ D (e D), Finset.prod_ne_zero_iff.2 fun D _ h => hψ D (Ideal.mem_bot.2 h),
    fun {B} f hu hsurj hns => ?_⟩
  rw [map_prod] at hu
  choose D hD using hsurj
  choose pm hpm hpm' using fun E : RootSet B.operation => exists_runPushMap hH f (hD E)
  have := invertible_runDet_chainPoint hH B
  have hb : ∀ E, Function.Bijective
      (LinearMap.toSpanSingleton B.algebra _ (pm E (e (D E)))) := fun E =>
    Module.Invertible.bijective_of_surjective fun z => Submodule.mem_span_singleton.1
      ((LanglandsStatement.span_singleton_eq_top (pm E).toAddMonoidHom (pm E).map_smulₛₗ (hpm E)
        (e (D E)) (ψ (D E)) (IsUnit.prod_iff.1 hu (D E) (Finset.mem_univ _))).symm ▸
          Submodule.mem_top (x := z))
  exact ⟨UnitSection.freeRooted B (fun E => (LinearEquiv.ofBijective _ (hb E)).symm.toLinearMap)
    (fun E => (LinearEquiv.ofBijective _ (hb E)).symm.bijective) hns, rfl,
    fun _ => ⟨LinearEquiv.refl _ _⟩⟩

/-- **Translation points at a point that comes from no rational point come from ones with roots
over one curve**, for finitely many cocharacters at once: the morphisms from the translation
points and chains there to those at any coordinate over the field are compatible with composing
the steps, and morphisms of chains out of the translation points lift to roots. -/
theorem exists_genericTranslation (hH : HopfAlgebra.IsReductive k H) {A : CommAlgCat.{u} k}
    (hA : IsField A) {x : testScheme A ⟶ X}
    (hx : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
      x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x₀) (p : ℕ) {ι : Type*} [Finite ι]
    (ν : ι → (Λ →+ ℤ)) :
    ∃ (R : CommAlgCat.{u} k) (xR : testScheme R ⟶ X)
      (ϖ : discRing ((offNode (isHecke_outputPart p)).disc fun _ => xR).tuple)
      (vR : (PuncturedDiscData.functionsFunctor.obj
        ((offNode (isHecke_outputPart p)).disc fun _ => xR) : Type u)ˣ) (φ : R ⟶ A)
      (w : ι → RootedFibre k H X (outputPart (stepsOperation.{u} p)))
      (hw : ∀ i, forgetObj (w i) = translationPoint P vR (ν i)),
      IsDomain R ∧ Algebra.FiniteType k R ∧ ringKrullDim R ≤ 1 ∧ Function.Injective φ.hom ∧
      x = testHom φ ≫ xR ∧
      (∀ i, pointDiscIdeal ((offNode (isHecke_outputPart p)).disc fun _ => xR).tuple i =
        Ideal.span {ϖ}) ∧
      vR.val = (toPuncturedAt ((offNode (isHecke_outputPart p)).disc fun _ => xR).tuple
        ((offNode (isHecke_outputPart p)).disc fun _ => xR).puncturedLabels).hom ϖ ∧
      (∀ v : (PuncturedDiscData.functionsFunctor.obj
          ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ, IsCoordinate v →
        ∃ (g : ∀ c, ChainPoint.Hom (translationPoint P vR c).1 (translationPoint P v c).1)
          (g' : ∀ l, ChainPoint.Hom (translationChain P vR l).1 (translationChain P v l).1),
          (∀ c, (g c).operation = 𝟙 (outputPart (stepsOperation p)) ∧ (g c).map = φ) ∧
          (∀ l, (g' l).operation = 𝟙 (stepsOperation p) ∧ (g' l).map = φ) ∧
          ∀ l c, ∀ hl : ∑ a, l a = c, ChainPoint.Hom.comp (translationHom P vR l hl) (g c) =
            ChainPoint.Hom.comp (g' l) (translationHom P v l hl)) ∧
      ∀ i, ∀ (Z : RootedChainPoint.{u, u + 1} k H X) [IsLocalRing Z.chain.algebra],
        (∀ c : Z.chain.algebra, IsUnit c → IsSquare c) →
        ∀ f : (translationPoint P vR (ν i)).1 ⟶ Z.chain,
          ∃ φy : (w i).1 ⟶ Z, eqToHom (congrArg Subtype.val (hw i)).symm ≫
            (RootedChainPoint.Hom.chain φy :) = f := by
  obtain ⟨O, y, φ₀, hO, hOft, hOdim, hφ₀, hxy⟩ := exists_point_of_not_constant hA x hx
  obtain ⟨g, hg, hcoord⟩ :=
    Translations.exists_coordinateUnit (isHecke_outputPart p) y (⊥ : Ideal O)
  obtain ⟨R₁, ι₁, φ₁, hR₁, hft₁, hdim₁, hu₁, hφ₁, hι₁⟩ :=
    exists_away_hom hOdim hA hφ₀ fun h => hg (Ideal.mem_bot.2 h)
  obtain ⟨ϖ₁, v₁, hgen₁, hv₁⟩ := hcoord R₁ ι₁ (testHom ι₁ ≫ y) rfl hu₁
  let C₁ : ι → ChainPoint.{u, u + 1} X (hopfGroup k H) := fun i => (translationPoint P v₁ (ν i)).1
  have : Subsingleton (Fin (outputPart (stepsOperation.{u} p)).src.index.card) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hns : ∀ D₁ D₂ D₃ : RootSet (outputPart (stepsOperation.{u} p)),
      ¬ RootSet.IsSplit D₁ D₂ D₃ := fun D₁ D₂ _ h => by
    obtain ⟨a, ha⟩ := D₁.nonempty
    obtain ⟨b, hb⟩ := D₂.nonempty
    exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim b a ▸ hb)
  let _ := Fintype.ofFinite ι
  choose gs hgs₀ hgs using fun i =>
    have : IsDomain (C₁ i).algebra := hR₁
    exists_freeRoots_away hH (C₁ i)
  obtain ⟨R, ι₂, φ, hR, hft, hdim, hu₂, hφ, hι₂⟩ := exists_away_hom (g := ∏ i, gs i) hdim₁
    hA hφ₁ (Finset.prod_ne_zero_iff.2 fun i _ => hgs₀ i)
  let xR : testScheme R ⟶ X := testHom (ι₁ ≫ ι₂) ≫ y
  obtain ⟨ϖ, v, hgen, hv⟩ := hcoord R (ι₁ ≫ ι₂) xR rfl (hu₁.map ι₂.hom)
  have h₁₂ : xR = testHom ι₂ ≫ testHom ι₁ ≫ y := by
    simp only [xR, PuncturedDiscData.testHom_comp, Category.assoc]
  obtain ⟨f, -, hf, -, -⟩ := Translations.exists_translationHoms P ι₂ h₁₂
    ⟨ϖ₁, hgen₁, hv₁⟩ ⟨ϖ, hgen, hv⟩
  have hunit : ∀ i, IsUnit ((f (ν i)).map.hom (gs i)) := fun i => by
    rw [(hf (ν i)).2]
    rw [map_prod] at hu₂
    exact IsUnit.prod_iff.1 hu₂ i (Finset.mem_univ _)
  have hid : ∀ g : outputPart (stepsOperation.{u} p) ⟶ outputPart (stepsOperation.{u} p),
      g = 𝟙 _ → ∀ E, ∃ D, RootSet.IsComap g D E := fun g h E => by
    subst h
    exact ⟨E, RootSet.isComap_id_iff.2 rfl⟩
  choose W hW hfree using fun i => hgs i (f (ν i)) (hunit i)
    (hid (f (ν i)).operation (hf (ν i)).1) hns
  let w : ι → RootedFibre k H X (outputPart (stepsOperation.{u} p)) := fun i =>
    ⟨W i, (congrArg ChainPoint.operation (hW i)).trans (translationPoint P v (ν i)).2⟩
  have hxR : x = testHom φ ≫ xR := by
    rw [hxy, ← hι₁, ← hι₂]
    simp only [xR, PuncturedDiscData.testHom_comp, Category.assoc]
  have hw : ∀ i, forgetObj (w i) = translationPoint P v (ν i) := fun i => Subtype.ext (hW i)
  refine ⟨R, xR, ϖ, v, φ, w, hw, hR, hft, hdim, hφ, hxR, hgen, hv,
    fun v' hv' => Translations.exists_translationHoms P φ hxR ⟨ϖ, hgen, hv⟩ hv', ?_⟩
  intro i Z _ hsq g'
  let e : (W i).chain ⟶ (translationPoint P v (ν i)).1 := eqToHom (hW i)
  obtain ⟨φy, hφy⟩ := exists_rootedHom_of_not_isSplit (A := (w i).1) (B := Z)
    (ChainPoint.Hom.comp e g') (hfree i)
    (fun D₁ D₂ _ h => by
      have : Subsingleton (Fin (W i).chain.operation.src.index.card) := by
        rw [hW i]; exact inferInstanceAs (Subsingleton (Fin 1))
      obtain ⟨a, ha⟩ := D₁.nonempty
      obtain ⟨b, hb⟩ := D₂.nonempty
      exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim b a ▸ hb))
    hsq fun h => exists_runPushMap hH _ h
  refine ⟨φy, (congrArg (_ ≫ ·) hφy).trans ?_⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g')
    ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.id_comp g'))

end LanglandsTheory.UnitAssociative

end
