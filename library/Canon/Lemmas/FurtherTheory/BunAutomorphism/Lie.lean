/-
The Lie algebra structure on the infinitesimal automorphisms of a bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.InfinitesimalAut
import Canon.Lemmas.FurtherTheory.BunAutomorphism.Commutator
import Canon.Lemmas.StatementNotions.AdjointBracket

/-!
# Scalars and bracket on infinitesimal automorphisms of a bundle

An automorphism of a family of torsors that is compatible, along a map to a trivial deformation of
`E` over `k[ε]`, with the translation by a section `s` of `ad E` is the translation by `1 + a s`,
for `a` the pullback of `ε`. Hence rescaling `ε` rescales `s`, and the commutator of such
automorphisms, for two parameters `a` and `b`, is the one of `⁅s, s'⁆` at the parameter `a b`.

## Main results

* `ClassicalLanglands.FurtherTheory.translateBySection_comp_of_smul`: rescaling.
* `ClassicalLanglands.FurtherTheory.commutator_eq_lift_bracket`: the commutator.
* `ClassicalLanglands.FurtherTheory.existsUnique_lift`,
  `ClassicalLanglands.FurtherTheory.exists_trivialFamily`: the lifts exist.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open WithConv HopfAlgebra
open scoped MonObj

namespace ClassicalLanglands.FurtherTheory

section Bundle

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- An automorphism over the base, compatible along a map of families with a translation, is the
translation by the pulled back point. -/
theorem hom_eq_translate {a b : Bun X G} (φ : a ⟶ b) (α : a ⟶ a) (hα : α.base = 𝟙 _)
    (γ : b.torsor.tot ⟶ G) (h : α.map.hom ≫ φ.map.hom = φ.map.hom ≫ b.torsor.translate γ) :
    α.map.hom = a.torsor.translate (φ.map.hom ≫ γ) := by
  refine φ.map.isPullback.hom_ext ?_ ?_
  · rw [h, SchemeTorsor.translate, SchemeTorsor.translate, Category.assoc, φ.map.act_hom,
      comp_lift_assoc, comp_lift_assoc]
    simp
  · rw [SchemeTorsor.translate_proj, α.map.isPullback.w, hα, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]

/-- An equivariant translation followed by another: the points multiply in the reversed order. -/
theorem translate_comp_translate_covariant {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor G Y) (γ γ' : P.tot ⟶ G)
    (h : P.act ≫ P.translate γ' = lift (fst _ _ ≫ P.translate γ') (snd _ _) ≫ P.act) :
    P.translate γ ≫ P.translate γ' = P.translate (γ' * γ) := by
  rw [P.translate_comp_translate]
  have h' := congrArg (lift (𝟙 P.tot) γ ≫ ·) ((P.act_translate_iff γ').1 h)
  simp only [lift_fst_assoc, Category.id_comp, MonObj.comp_mul, GrpObj.comp_inv, lift_snd] at h'
  rw [← Category.assoc, ← SchemeTorsor.translate] at h'
  conv_rhs => rw [h', inv_mul_cancel_right]

/-- Automorphisms over the base multiply as the points of their translations. -/
theorem mul_hom_eq_translate {a : Bun X G} (α β : Aut a)
    {γ δ : a.torsor.tot ⟶ G} (hγ : α.hom.map.hom = a.torsor.translate γ)
    (hδ : β.hom.map.hom = a.torsor.translate δ) :
    (α * β).hom.map.hom = a.torsor.translate (γ * δ) := by
  show (β.hom ≫ α.hom).map.hom = _
  rw [Bun.comp_hom, hγ, hδ]
  have := α.hom.map.act_hom
  rw [hγ] at this
  exact translate_comp_translate_covariant a.torsor δ γ this

variable {E : SchemeTorsor G X}

/-- Over every base with a map to `Spec k[ε]` the pullback of a trivial deformation is the product
with `E`, compatibly with the retraction. -/
theorem exists_trivialFamily (S : Over (Spec (CommRingCat.of k))) :
    ∃ (a : Bun X G) (_ : a.base = S) (ψ : a ⟶ Bun.ofTorsor E),
      ∀ (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
        (β : a.base ⟶ squareZeroBase k k),
        ∃! φ : a ⟶ t.obj, Bun.toBase.IsHomLift β φ ∧ φ ≫ t.retraction = ψ := by
  let a : Bun X G := ⟨S, E.pullback (fst X S)⟩
  let ψ : a ⟶ Bun.ofTorsor E :=
    { base := Over.homMk S.hom (Category.comp_id _)
      map := (SchemeTorsor.MapOver.ofPullback E _).lift
        (SchemeTorsor.MapOver.ofPullback E (fst X S)) _ (whiskerLeft_fst _ _) }
  refine ⟨a, rfl, ψ, fun t β ↦ ?_⟩
  have := t.retraction_isStronglyCartesian
  have : Bun.toBase.IsHomLift (β ≫ squareZeroToPoint k k) ψ := by
    have hb : β ≫ squareZeroToPoint k k = ψ.base := eq_of_pointBase _ _
    rw [hb]
    exact IsHomLift.map Bun.toBase ψ
  exact Functor.IsStronglyCartesian.universal_property Bun.toBase (squareZeroToPoint k k)
    t.retraction (R' := a.base) β _ rfl ψ

/-- An automorphism of a trivial deformation lifts uniquely along every map of families to it. -/
theorem existsUnique_lift {a b : Bun X G} (φ : a ⟶ b) (σ : Aut b) (hσ : σ.hom.base = 𝟙 _) :
    ∃! α : Aut a, α.hom.base = 𝟙 _ ∧ α.hom ≫ φ = φ ≫ σ.hom := by
  have hφ : Bun.toBase.IsStronglyCartesian φ.base φ :=
    have : Bun.toBase.IsHomLift φ.base φ := IsHomLift.map Bun.toBase φ
    inferInstance
  have key : ∀ τ : b ⟶ b, τ.base = 𝟙 _ → ∃! χ : a ⟶ a, χ.base = 𝟙 _ ∧ χ ≫ φ = φ ≫ τ := by
    intro τ hτ
    have hb : Bun.toBase.map (φ ≫ τ) = φ.base := by
      show φ.base ≫ τ.base = φ.base
      rw [hτ, Category.comp_id]
    have : Bun.toBase.IsHomLift φ.base (φ ≫ τ) := hb ▸ IsHomLift.map Bun.toBase (φ ≫ τ)
    obtain ⟨χ, ⟨hχ, hχc⟩, huniq⟩ := Functor.IsStronglyCartesian.universal_property Bun.toBase
      φ.base φ (𝟙 a.base) φ.base (Category.id_comp _).symm (φ ≫ τ)
    have hχb : χ.base = 𝟙 _ := by
      have := IsHomLift.fac' Bun.toBase (𝟙 a.base) χ
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl] at this
      exact this
    refine ⟨χ, ⟨hχb, hχc⟩, fun χ' hχ' ↦ huniq χ' ⟨?_, hχ'.2⟩⟩
    have h' : Bun.toBase.map χ' = 𝟙 a.base := hχ'.1
    exact h' ▸ IsHomLift.map Bun.toBase χ'
  have hσ' : σ.inv.base = 𝟙 _ := by
    have h := congrArg Bun.Hom.base σ.inv_hom_id
    rw [Bun.comp_base, hσ, Category.comp_id] at h
    exact h
  obtain ⟨χ, ⟨hχb, hχ⟩, huniq⟩ := key σ.hom hσ
  obtain ⟨χ', ⟨hχb', hχ'⟩, -⟩ := key σ.inv hσ'
  obtain ⟨χ₀, -, hι⟩ := key (𝟙 b) rfl
  have hid : ∀ {x : a ⟶ a}, x.base = 𝟙 _ → x ≫ φ = φ → x = 𝟙 a := fun hx hx' ↦
    (hι _ ⟨hx, hx'.trans (Category.comp_id φ).symm⟩).trans
      (hι _ ⟨rfl, (Category.id_comp φ).trans (Category.comp_id φ).symm⟩).symm
  refine ⟨⟨χ, χ', hid ?_ ?_, hid ?_ ?_⟩, ⟨hχb, hχ⟩,
    fun α hα ↦ Iso.ext (huniq α.hom hα)⟩
  · rw [Bun.comp_base, hχb, hχb', Category.comp_id]
  · rw [Category.assoc, hχ', ← Category.assoc, hχ, Category.assoc,
      show σ.hom ≫ σ.inv = 𝟙 b from Iso.hom_inv_id σ, Category.comp_id]
  · rw [Bun.comp_base, hχb, hχb', Category.comp_id]
  · rw [Category.assoc, hχ, ← Category.assoc, hχ', Category.assoc,
      show σ.inv ≫ σ.hom = 𝟙 b from Iso.inv_hom_id σ, Category.comp_id]

end Bundle

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- The form on the functions of the group of a section, pulled back along a map to the torsor. -/
def pulledForm {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (s : Γ(E.adjointBundle, ⊤)) : WithConv (H →ₗ[k] globalFunctions T) :=
  toConv ((SchemeTorsor.functionsMap g).toLinearMap ∘ₗ sectionForm (E.sectionFunction s))

/-- The linear form of the point `1 + ε s`. -/
theorem toLinearMap_infinitesimalPointHom {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (ε : globalFunctions T) (hε : ε * ε = 0) (s : Γ(E.adjointBundle, ⊤)) :
    toConv (SchemeTorsor.infinitesimalPointHom g ε hε s).toLinearMap =
      1 + scale ε (pulledForm g s) := by
  refine ofConv_injective (LinearMap.ext fun x ↦ ?_)
  exact congrArg (algebraMap k _ (Coalgebra.counit x) + ε * ·)
    (LinearMap.congr_fun (sectionForm_rTensor (SchemeTorsor.functionsMap g).toLinearMap
      (E.sectionFunction s)) x)

/-- The translation of a section as a point on the global functions. -/
theorem infinitesimalTranslation_eq_point {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (ε : globalFunctions T) (hε : ε * ε = 0) (s : Γ(E.adjointBundle, ⊤)) :
    SchemeTorsor.infinitesimalTranslation g ε hε s =
      globalPointsEquiv T (toConv (SchemeTorsor.infinitesimalPointHom g ε hε s)) :=
  rfl

/-- Translations are natural in the family of points. -/
theorem comp_infinitesimalTranslation {T T' : Over (Spec (CommRingCat.of k))} (f : T' ⟶ T)
    (g : T ⟶ E.tot) (ε : globalFunctions T) (hε : ε * ε = 0) (s : Γ(E.adjointBundle, ⊤)) :
    f ≫ SchemeTorsor.infinitesimalTranslation g ε hε s =
      SchemeTorsor.infinitesimalTranslation (f ≫ g) (globalMap f ε)
        (by rw [← map_mul, hε, map_zero]) s := by
  rw [infinitesimalTranslation_eq_point, infinitesimalTranslation_eq_point, comp_globalPointsEquiv]
  refine congrArg _ (congrArg toConv (AlgHom.toLinearMap_injective (toConv_injective ?_)))
  rw [toLinearMap_infinitesimalPointHom]
  refine ofConv_injective (LinearMap.ext fun x ↦ ?_)
  have hg : ∀ a, globalMap f (SchemeTorsor.functionsMap g a) =
      SchemeTorsor.functionsMap (f ≫ g) a := fun a ↦ by
    rw [← globalMap_totalFunctions, ← globalMap_totalFunctions, globalMap_comp]
  have := congrArg (fun F ↦ globalMap f (F.ofConv x)) (toLinearMap_infinitesimalPointHom g ε hε s)
  refine this.trans ?_
  simp [scale, pulledForm, hg]

/-- The parameter that a map of families to a deformation over the dual numbers gives. -/
def parameter {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (β : a.base ⟶ squareZeroBase k k) : globalFunctions a.torsor.tot :=
  globalMap (a.torsor.proj ≫ snd X a.base) (epsilonFunction β)

omit [Algebra.FiniteType k H] in
/-- A parameter has square zero. -/
theorem parameter_mul_self {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (β : a.base ⟶ squareZeroBase k k) : parameter β * parameter β = 0 := by
  rw [parameter, ← map_mul, epsilonFunction_mul_self, map_zero]

omit [Algebra.FiniteType k H] in
/-- The parameter of a map of families over `β` is the pullback of `ε`. -/
theorem globalMap_dualNumberFunction
    {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))
    (β : a.base ⟶ squareZeroBase k k) (φ : a ⟶ t.obj) (hφ : Bun.toBase.IsHomLift β φ) :
    globalMap φ.map.hom (Bun.dualNumberFunction t.toDeformation) = parameter β := by
  show globalMap φ.map.hom (epsilonFunction (Bun.toDualNumbers t.toDeformation)) = _
  rw [globalMap_epsilonFunction, parameter, globalMap_epsilonFunction]
  congr 1
  have := t.isHomLift
  have h : β = φ.base ≫ eqToHom (IsHomLift.codomain_eq Bun.toBase (squareZeroPoint k k) t.incl) :=
    (IsHomLift.fac Bun.toBase β φ).trans (Category.id_comp _)
  rw [Bun.toDualNumbers, ← Category.assoc, φ.map.isPullback.w, Category.assoc,
    whiskerLeft_snd_assoc, Category.assoc]
  exact congrArg (fun f ↦ a.torsor.proj ≫ snd X a.base ≫ f) h.symm

/-- The points `1 + a s₁` and `1 + b s₂` commute up to the point `1 + a b s₃`. -/
theorem point_mul_point {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    {a b c : globalFunctions T} (ha : a * a = 0) (hb : b * b = 0) (hc : c * c = 0) (hab : c = a * b)
    (s₁ s₂ s₃ : Γ(E.adjointBundle, ⊤))
    (hs : E.sectionFunction s₃ = ⁅E.sectionFunction s₁, E.sectionFunction s₂⁆) :
    SchemeTorsor.infinitesimalTranslation g a ha s₁ *
        SchemeTorsor.infinitesimalTranslation g b hb s₂ =
      SchemeTorsor.infinitesimalTranslation g c hc s₃ *
        SchemeTorsor.infinitesimalTranslation g b hb s₂ *
          SchemeTorsor.infinitesimalTranslation g a ha s₁ := by
  subst hab
  simp only [infinitesimalTranslation_eq_point, ← map_mul]
  refine congrArg _ (ofConv_injective (AlgHom.toLinearMap_injective (toConv_injective ?_)))
  have hform : pulledForm g s₃ = pulledForm g s₁ * pulledForm g s₂ -
      pulledForm g s₂ * pulledForm g s₁ := by
    have h := congrArg (fun V : H →ₗ[k] totalSections X.hom E.proj.left ⊤ ↦
        toConv ((SchemeTorsor.functionsMap g).toLinearMap ∘ₗ V))
      (StatementNotions.pointwiseForm_lie (E.sectionFunction s₁) (E.sectionFunction s₂))
    rw [← hs] at h
    simp only [LinearMap.comp_sub, toConv_sub] at h
    refine h.trans (congrArg₂ (· - ·) ?_ ?_) <;>
      exact congrArg toConv (LinearMap.algHom_comp_convMul_distrib
        (SchemeTorsor.functionsMap g) (toConv _) (toConv _))
  simp only [AlgHom.toLinearMap_convMul, toLinearMap_infinitesimalPointHom, hform]
  exact one_add_mul_one_add ha hb _ _

variable (t : TrivialDeformation (M := k) Bun.toBase (Bun.ofTorsor E))

/-- An automorphism compatible with the translation by `s` along `φ` is the translation by
`1 + a s`, for `a` the parameter of `φ`. -/
theorem lift_eq_infinitesimalTranslation
    {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (β : a.base ⟶ squareZeroBase k k) (φ : a ⟶ t.obj) (hφ : Bun.toBase.IsHomLift β φ)
    (ψ : a ⟶ Bun.ofTorsor E) (hψ : φ ≫ t.retraction = ψ) (s : Γ(E.adjointBundle, ⊤))
    (α : a ⟶ a) (hα : α.base = 𝟙 _)
    (h : α.map.hom ≫ φ.map.hom = φ.map.hom ≫ Bun.translateBySection t s) :
    α.map.hom = a.torsor.translate (SchemeTorsor.infinitesimalTranslation
      (ψ.map.hom ≫ Bun.pointProjection E) (parameter β) (parameter_mul_self β) s) := by
  rw [hom_eq_translate φ α hα _ h, comp_infinitesimalTranslation]
  subst hψ
  simp only [globalMap_dualNumberFunction t β φ hφ, Bun.comp_hom, Category.assoc]
  rfl

/-- The commutator of the automorphisms that two sections give at two parameters is the one of
their bracket at the product of the parameters. -/
theorem commutator_eq_lift_bracket
    {a : Bun X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (β₁ β₂ β₃ : a.base ⟶ squareZeroBase k k)
    (hβ : epsilonFunction β₃ = epsilonFunction β₁ * epsilonFunction β₂)
    (φ₁ φ₂ φ₃ : a ⟶ t.obj) (hφ₁ : Bun.toBase.IsHomLift β₁ φ₁)
    (hφ₂ : Bun.toBase.IsHomLift β₂ φ₂) (hφ₃ : Bun.toBase.IsHomLift β₃ φ₃)
    (hr₁ : φ₁ ≫ t.retraction = φ₃ ≫ t.retraction) (hr₂ : φ₂ ≫ t.retraction = φ₃ ≫ t.retraction)
    (s₁ s₂ s₃ : Γ(E.adjointBundle, ⊤))
    (hs : E.sectionFunction s₃ = ⁅E.sectionFunction s₁, E.sectionFunction s₂⁆)
    (α₁ α₂ α₃ : Aut a) (hb₁ : α₁.hom.base = 𝟙 _) (hb₂ : α₂.hom.base = 𝟙 _)
    (hb₃ : α₃.hom.base = 𝟙 _)
    (h₁ : α₁.hom.map.hom ≫ φ₁.map.hom = φ₁.map.hom ≫ Bun.translateBySection t s₁)
    (h₂ : α₂.hom.map.hom ≫ φ₂.map.hom = φ₂.map.hom ≫ Bun.translateBySection t s₂)
    (h₃ : α₃.hom.map.hom ≫ φ₃.map.hom = φ₃.map.hom ≫ Bun.translateBySection t s₃) :
    α₁ * α₂ * α₁⁻¹ * α₂⁻¹ = α₃ := by
  set g := (φ₃ ≫ t.retraction).map.hom ≫ Bun.pointProjection E
  have e₁ := lift_eq_infinitesimalTranslation t β₁ φ₁ hφ₁ _ hr₁ s₁ α₁.hom hb₁ h₁
  have e₂ := lift_eq_infinitesimalTranslation t β₂ φ₂ hφ₂ _ hr₂ s₂ α₂.hom hb₂ h₂
  have e₃ := lift_eq_infinitesimalTranslation t β₃ φ₃ hφ₃ _ rfl s₃ α₃.hom hb₃ h₃
  have hmul : α₁ * α₂ = α₃ * α₂ * α₁ := by
    refine Iso.ext (Bun.Hom.ext' ?_ ?_)
    · show (α₂.hom ≫ α₁.hom).base = (α₁.hom ≫ (α₂.hom ≫ α₃.hom)).base
      simp only [Bun.comp_base, hb₁, hb₂, hb₃, Category.comp_id]
    · rw [mul_hom_eq_translate α₁ α₂ e₁ e₂,
        mul_hom_eq_translate (α₃ * α₂) α₁ (mul_hom_eq_translate α₃ α₂ e₃ e₂) e₁]
      refine congrArg _ (point_mul_point g _ _ _ ?_ s₁ s₂ s₃ hs)
      rw [parameter, parameter, parameter, hβ, map_mul]
  rw [hmul]
  group

omit [HopfAlgebra k H] [Algebra.FiniteType k H] in
/-- Composing with `ε ↦ c ε` multiplies the function `ε` by `c`. -/
theorem epsilonFunction_comp_squareZeroMap {Z : Over (Spec (CommRingCat.of k))}
    (τ : Z ⟶ squareZeroBase k k) (c : k) :
    epsilonFunction (τ ≫ squareZeroMap k (c • LinearMap.id (R := k) (M := k))) =
      c • epsilonFunction τ := by
  rw [← globalMap_epsilonFunction τ, show epsilonFunction τ = globalMap τ
    (epsilonFunction (𝟙 (squareZeroBase k k))) by rw [globalMap_epsilonFunction, Category.comp_id],
    ← map_smul]
  congr 1
  have h := congrArg (fun f ↦ f.hom (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (TrivSqZeroExt.map (c • LinearMap.id (R := k) (M := k))).toRingHom))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  · show toSpecSections _ (TrivSqZeroExt.map _ (TrivSqZeroExt.inr 1)) = _
    rw [show TrivSqZeroExt.map (c • LinearMap.id (R := k) (M := k)) (TrivSqZeroExt.inr 1) =
      c • (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) by ext <;> simp, map_smul]
    refine congrArg (c • ·) ?_
    exact (overMap_id _).symm

/-- The point `1 + (c ε) s` is the point `1 + ε (c s)`. -/
theorem infinitesimalTranslation_eq_of_smul {T : Over (Spec (CommRingCat.of k))} {c : k}
    {g g' : T ⟶ E.tot} (hg : g' = g) {ε ε' : globalFunctions T} (h : ε' = c • ε)
    (hε : ε * ε = 0) (hε' : ε' * ε' = 0) {s s' : Γ(E.adjointBundle, ⊤)}
    (hs : E.sectionFunction s' = c • E.sectionFunction s) :
    SchemeTorsor.infinitesimalTranslation g ε hε s' =
      SchemeTorsor.infinitesimalTranslation g' ε' hε' s := by
  subst hg h
  rw [infinitesimalTranslation_eq_point, infinitesimalTranslation_eq_point]
  refine congrArg _ (congrArg toConv (AlgHom.toLinearMap_injective (toConv_injective ?_)))
  rw [toLinearMap_infinitesimalPointHom, toLinearMap_infinitesimalPointHom]
  refine congrArg (1 + ·) (ofConv_injective (LinearMap.ext fun x ↦ ?_))
  have hsx : sectionForm (E.sectionFunction s') x = c • sectionForm (E.sectionFunction s) x := by
    rw [hs]
    exact LinearMap.congr_fun (map_smul sectionForm c (E.sectionFunction s)) x
  simp [scale, pulledForm, hsx]

/-- Rescaling `ε` by `c` rescales the section by `c`. -/
theorem translateBySection_comp_of_smul (c : k) (φ : t.obj ⟶ t.obj)
    (hφ : Bun.toBase.IsHomLift (squareZeroMap k (c • LinearMap.id (R := k) (M := k))) φ)
    (hr : φ ≫ t.retraction = t.retraction) (s s' : Γ(E.adjointBundle, ⊤))
    (hs : E.sectionFunction s' = c • E.sectionFunction s) :
    Bun.translateBySection t s' ≫ φ.map.hom = φ.map.hom ≫ Bun.translateBySection t s := by
  have hhom : ∀ γ : t.obj.torsor.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
      t.obj.torsor.translate (φ.map.hom ≫ γ) ≫ φ.map.hom =
        φ.map.hom ≫ t.obj.torsor.translate γ := fun γ ↦ by
    rw [SchemeTorsor.translate, SchemeTorsor.translate, Category.assoc, φ.map.act_hom,
      comp_lift_assoc, comp_lift_assoc]
    simp
  have := t.isHomLift
  have hb : t.obj.base = squareZeroBase k k :=
    IsHomLift.codomain_eq Bun.toBase (squareZeroPoint k k) t.incl
  let β : t.obj.base ⟶ squareZeroBase k k :=
    eqToHom hb ≫ squareZeroMap k (c • LinearMap.id (R := k) (M := k))
  have hlift : Bun.toBase.IsHomLift β φ :=
    IsHomLift.of_fac' Bun.toBase β φ rfl hb (by
      rw [IsHomLift.fac' Bun.toBase (squareZeroMap k (c • LinearMap.id (R := k) (M := k))) φ]
      exact ((Category.id_comp _).trans (Category.assoc _ _ _)).symm)
  have hε : globalMap φ.map.hom (Bun.dualNumberFunction t.toDeformation) =
      c • Bun.dualNumberFunction t.toDeformation := by
    rw [globalMap_dualNumberFunction t β φ hlift, parameter, globalMap_epsilonFunction]
    show epsilonFunction _ = c • epsilonFunction (Bun.toDualNumbers t.toDeformation)
    rw [← epsilonFunction_comp_squareZeroMap, show (t.obj.torsor.proj ≫ snd X t.obj.base) ≫ β =
      (t.obj.torsor.proj ≫ snd X t.obj.base ≫ eqToHom hb) ≫
        squareZeroMap k (c • LinearMap.id (R := k) (M := k)) by simp [β]]
    rfl
  refine Eq.trans ?_ (hhom _)
  refine congrArg (· ≫ φ.map.hom) (congrArg t.obj.torsor.translate ?_)
  refine Eq.trans ?_ (comp_infinitesimalTranslation _ _ _ _ s).symm
  exact infinitesimalTranslation_eq_of_smul ((Category.assoc _ _ _).symm.trans
    (congrArg (fun f : t.obj ⟶ Bun.ofTorsor E ↦ f.map.hom ≫ Bun.pointProjection E) hr)) hε _ _ hs

end ClassicalLanglands.FurtherTheory

end
