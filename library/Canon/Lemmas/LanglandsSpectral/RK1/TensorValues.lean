import Canon.Lemmas.ClassicalLanglands.ConstantPicardMap
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Values of tensor maps at a rational point

The value at a rational point of a tensor product of line bundles on `X_R` is, over the identity
of `R`, the tensor product of the values.

See more: Milne, *Jacobian varieties*, Section 1.

## Main results

* `LanglandsSpectral.RK1.exists_vertical_evaluationAt_tensor`: tensor products;
* `LanglandsSpectral.RK1.exists_vertical_evaluationAt_unit`: tensor products with the trivial
  bundle.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open LanglandsStatement LanglandsStatement.RankOne AlgebraicGeometry.LineBundleTensor

noncomputable section

namespace LanglandsSpectral.RK1

variable {k : CommRingCat.{u}} {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X)

/-- Isomorphic line bundles over one algebra are joined by a morphism over the identity. -/
theorem exists_vertical_of_iso {R : CommAlgCat.{u} k} (a b : (classifyingGmPoints k).obj ⟨R⟩)
    (e : a.of.obj ≅ b.of.obj) :
    ∃ f : ((⟨R, a⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints k)) : (classifyingGm k).obj) ⟶
        (⟨R, b⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints k)),
      (classifyingGm k).p.map f = 𝟙 R :=
  ⟨(Pseudofunctor.Grothendieck.fibreInclusion (classifyingGmPoints k) R).map
    (⟨ObjectProperty.isoMk _ e⟩ : a ⟶ b), rfl⟩

/-- Isomorphic line bundles on the spectrum are joined by a morphism over the identity. -/
theorem exists_vertical_of_modules {R : CommAlgCat.{u} k} (a b : (classifyingGmPoints k).obj ⟨R⟩)
    {M N : ((algSpec k).obj (op R)).left.Modules} (e : M ≅ N) (hM : a.of.obj = M)
    (hN : b.of.obj = N) :
    ∃ f : ((⟨R, a⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints k)) : (classifyingGm k).obj) ⟶
        (⟨R, b⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints k)),
      (classifyingGm k).p.map f = 𝟙 R := by
  subst hM hN
  exact exists_vertical_of_iso a b e

/-- **The value at `x` of a tensor product is the tensor product of the values.** -/
theorem exists_vertical_evaluationAt_tensor (a b c : (picardPrestack X).obj)
    (ha : (picardPrestack X).p.obj a = (picardPrestack X).p.obj c)
    (hb : (picardPrestack X).p.obj b = (picardPrestack X).p.obj c)
    (e : bundleAt c ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom ha).op).left).obj (bundleAt a))
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom hb).op).left).obj (bundleAt b)))
    (y : (classifyingGm k).obj)
    (h : ((evaluationAt x).obj b : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base =
      ((evaluationAt x).obj a : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base)
    (hy : (y : Pseudofunctor.Grothendieck (classifyingGmPoints k)) =
      ⟨((evaluationAt x).obj a : Pseudofunctor.Grothendieck (classifyingGmPoints k)).base,
        tensorFiber ((evaluationAt x).obj a : Pseudofunctor.Grothendieck
            (classifyingGmPoints k)).fiber
          (((classifyingGmPoints k).map (eqToHom h).toLoc).toFunctor.obj
            ((evaluationAt x).obj b :
              Pseudofunctor.Grothendieck (classifyingGmPoints k)).fiber)⟩) :
    ∃ (hc : (classifyingGm k).p.obj ((evaluationAt x).obj c) = (classifyingGm k).p.obj y)
      (f : (evaluationAt x).obj c ⟶ y), (classifyingGm k).p.map f = eqToHom hc := by
  obtain ⟨R', L⟩ := a
  obtain ⟨R, M⟩ := b
  obtain ⟨T, N⟩ := c
  change R' = T at ha
  change R = T at hb
  subst ha hb
  subst hy
  let σ := (sectionAlong x ((algSpec k).obj (op R))).left
  have hiso := (Scheme.Modules.IsInvertible.isVectorBundle L.of.property).isIso_tensorPullback σ
    (Scheme.Modules.IsInvertible.isVectorBundle M.of.property)
  let T' := (X ⊗ (algSpec k).obj (op R)).left
  have hid : (X ◁ (algSpec k).map (𝟙 R).op).left = 𝟙 T' := by simp [T']
  have hid' : ((algSpec k).map (𝟙 R).op).left = 𝟙 ((algSpec k).obj (op R)).left := by simp
  let e₁ : bundleAt (⟨R, N⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ≅
      Scheme.Modules.tensorObj L.of.obj M.of.obj :=
    e ≪≫ Scheme.Modules.tensorMapIso
      ((Scheme.Modules.pullbackCongr hid).app _ ≪≫ (Scheme.Modules.pullbackId T').app _)
      ((Scheme.Modules.pullbackCongr hid).app _ ≪≫ (Scheme.Modules.pullbackId T').app _)
  obtain ⟨f, hf⟩ := exists_vertical_of_modules
    ((evaluationAt x).obj (⟨R, N⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
    (tensorFiber ((evaluationAt x).obj (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
      (((classifyingGmPoints k).map (𝟙 R : R ⟶ R).toLoc).toFunctor.obj
        ((evaluationAt x).obj (⟨R, M⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber))
    ((Scheme.Modules.pullback σ).mapIso e₁ ≪≫
      @asIso _ _ _ _ _ hiso ≪≫
      Scheme.Modules.tensorMapIso (Iso.refl _) (((Scheme.Modules.pullbackId _).app _).symm ≪≫
        (Scheme.Modules.pullbackCongr hid'.symm).app _)) rfl rfl
  exact ⟨rfl, f, hf⟩

/-- The trivial line bundle, over every algebra. -/
def trivialPicardPoint (X : Over (Spec k)) :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory where
  toFunctor := ConstantPicardMap.pushedFunctor (picardPoints X) (isGroupoid_picardPoints X)
    (ConstantPicardMap.trivialPoint X)
  w := ConstantPicardMap.pushedFunctor_base (picardPoints X) (isGroupoid_picardPoints X)
    (ConstantPicardMap.trivialPoint X)

/-- **Tensoring with the trivial bundle keeps the value at `x`.** -/
theorem exists_vertical_evaluationAt_unit (a c : (picardPrestack X).obj)
    (R : CommAlgCat.{u} k)
    (ha : (picardPrestack X).p.obj a = (picardPrestack X).p.obj c)
    (hR : (picardPrestack X).p.obj ((trivialPicardPoint X).obj R) = (picardPrestack X).p.obj c)
    (e : bundleAt c ≅ Scheme.Modules.tensorObj
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom ha).op).left).obj (bundleAt a))
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map (eqToHom hR).op).left).obj
        (bundleAt ((trivialPicardPoint X).obj R)))) :
    ∃ (h : (classifyingGm k).p.obj ((evaluationAt x).obj c) =
        (classifyingGm k).p.obj ((evaluationAt x).obj a))
      (f : (evaluationAt x).obj c ⟶ (evaluationAt x).obj a),
      (classifyingGm k).p.map f = eqToHom h := by
  obtain ⟨T', L⟩ := a
  obtain ⟨T, N⟩ := c
  change T' = T at ha
  change R = T at hR
  subst ha hR
  let T'' := (X ⊗ (algSpec k).obj (op R)).left
  have hid : (X ◁ (algSpec k).map (𝟙 R).op).left = 𝟙 T'' := by simp [T'']
  let e₁ : N.of.obj ≅ L.of.obj :=
    e ≪≫ Scheme.Modules.tensorMapIso
      ((Scheme.Modules.pullbackCongr hid).app _ ≪≫ (Scheme.Modules.pullbackId T'').app _)
      ((Scheme.Modules.pullbackCongr hid).app _ ≪≫ (Scheme.Modules.pullbackId T'').app _ ≪≫
        Scheme.Modules.pullbackUnitIso _) ≪≫
      Scheme.Modules.tensorSwap _ _ ≪≫ Scheme.Modules.tensorUnitIso _
  obtain ⟨f, hf⟩ := exists_vertical_of_modules
    ((evaluationAt x).obj (⟨R, N⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
    ((evaluationAt x).obj (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints X))).fiber
    ((Scheme.Modules.pullback (sectionAlong x ((algSpec k).obj (op R))).left).mapIso e₁) rfl rfl
  exact ⟨rfl, f, hf⟩

end LanglandsSpectral.RK1

end
