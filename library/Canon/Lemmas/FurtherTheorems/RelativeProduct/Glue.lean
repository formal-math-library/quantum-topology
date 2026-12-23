import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.FurtherTheorems.RelativeProduct.FreeOn

/-!
# Gluing algebras and monoidal functors

Let `E` be a symmetric fusion category over `ℂ` and `F : E × E ⥤ P` a monoidal functor that is
linear in each variable.  The gluing algebra of `E` for `F` is the algebra `⨁ᵢ F (i*, i)`, the sum
being over the simple objects `i` of `E`.

* `FurtherTheorems.RelativeProduct.IsGlue F A`: the algebra `A` is isomorphic to it.
* `FurtherTheorems.RelativeProduct.IsGlue.map`: monoidal functors preserve gluing algebras.
* `FurtherTheorems.RelativeProduct.IsGlue.exists_generator`: a gluing algebra of free modules is
  generated freely by the gluing algebra of the generators.
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃ w'

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.CanonicalAlgebra
open CategoryTheory.Functor.LaxMonoidal

namespace FurtherTheorems.RelativeProduct

section Map

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear k P]
  {P' : Type u₃} [Category.{v₃} P'] [MonoidalCategory P'] [Preadditive P'] [MonoidalPreadditive P']
  [Linear k P']
  {E : B × B ⥤ P} [E.Monoidal] {E' : B × B ⥤ P'} [E'.Monoidal]
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')] [HasBiproduct (summand E' X X')]
  (hE : IsBilinear E k) (hE' : IsBilinear E' k) (h : CenterInduction.IsSplitSemisimple k X)
  (G : P' ⥤ P) [G.LaxMonoidal]

include hE hE'

/-- A monoidal transformation `E ⟶ E' ⋙ G` induces a morphism of canonical algebras. -/
theorem exists_coendObj_hom (t : E ⟶ E' ⋙ G) [NatTrans.IsMonoidal t] :
    ∃ f : coendObj E X X' ⟶ G.obj (coendObj E' X X'),
      one E X' h ≫ f = ε G ≫ G.map (one E' X' h) ∧
      mul E X' h ≫ f = (f ⊗ₘ f) ≫ μ G _ _ ≫ G.map (mul E' X' h) ∧
      ∀ i, inj E X X' i ≫ f = t.app (X' i, X i) ≫ G.map (inj E' X X' i) := by
  let φ (Z Z' : B) [ExactPairing Z Z'] : E.obj (Z', Z) ⟶ G.obj (coendObj E' X X') :=
    t.app (Z', Z) ≫ G.map (iota E' X' h Z Z')
  have hφ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') :
      emap E a b ≫ t.app (x', y') = t.app (x, y) ≫ G.map (emap E' a b) :=
    t.naturality (Prod.mkHom a b)
  obtain ⟨f, hf⟩ : ∃ f : coendObj E X X' ⟶ G.obj (coendObj E' X X'),
      ∀ (Z Z' : B) [ExactPairing Z Z'], iota E X' h Z Z' ≫ f =
        t.app (Z', Z) ≫ G.map (iota E' X' h Z Z') :=
    ⟨_, fun Z Z' _ => map_iota_desc X' (𝟭 P) hE h φ (fun Z Z' W W' _ _ g => by
      change emap E _ _ ≫ t.app (Z', Z) ≫ G.map _ = emap E _ _ ≫ t.app (W', W) ≫ G.map _
      rw [reassoc_of% hφ, reassoc_of% hφ, ← G.map_comp, ← G.map_comp, iota_dinatural X' hE' h])
      Z Z'⟩
  refine ⟨f, ?_, ?_, fun i => ?_⟩
  · have h1 : ε E ≫ t.app (𝟙_ B, 𝟙_ B) = ε G ≫ G.map (ε E') := NatTrans.IsMonoidal.unit
    rw [one, Category.assoc, hf, reassoc_of% h1, ← G.map_comp]
    rfl
  · refine tensorHom_hom_ext X' fun a b => ?_
    have h1 : μ E (X' a, X a) (X' b, X b) ≫ t.app ((X' a, X a) ⊗ (X' b, X b)) =
        (t.app (X' a, X a) ⊗ₘ t.app (X' b, X b)) ≫ μ G _ _ ≫
          G.map (μ E' (X' a, X a) (X' b, X b)) := NatTrans.IsMonoidal.tensor _ _
    rw [← iota_family X' hE h, ← iota_family X' hE h, ← Category.assoc,
      iota_tensorHom_iota_mul X' hE h, mulIota, Category.assoc, Category.assoc, hf,
      reassoc_of% hφ, tensorHom_comp_tensorHom_assoc, hf, hf, ← tensorHom_comp_tensorHom_assoc,
      μ_natural_assoc, ← G.map_comp (_ ⊗ₘ _), iota_tensorHom_iota_mul X' hE' h, mulIota,
      G.map_comp (μ E' _ _), ← G.map_comp (emap E' _ _)]
    exact (reassoc_of% h1) _
  · rw [← iota_family X' hE h, hf, iota_family X' hE' h]

end Map

section Generator

variable {B : Type u₁} [Category.{v₁} B] {P : Type u₂} [Category.{v₂} P] [Preadditive P]
  {P' : Type u₃} [Category.{v₃} P'] [Preadditive P'] {E : B × B ⥤ P} {E' : B × B ⥤ P'}
  {ι : Type w'} [Fintype ι] {X : ι → B} (X' : ι → B)
  [HasBiproduct (summand E X X')] [HasBiproduct (summand E' X X')]

/-- A morphism between the images of two canonical algebras is an isomorphism when it restricts to
isomorphisms of the summands. -/
theorem isIso_of_inj {Q : Type u} [Category.{v} Q] [Preadditive Q] (H : P ⥤ Q) [H.Additive]
    (G : P' ⥤ Q) [G.Additive] (x : ∀ i, H.obj (E.obj (X' i, X i)) ⟶ G.obj (E'.obj (X' i, X i)))
    (hx : ∀ i, IsIso (x i)) (f : H.obj (coendObj E X X') ⟶ G.obj (coendObj E' X X'))
    (hf : ∀ i, H.map (inj E X X' i) ≫ f = x i ≫ G.map (inj E' X X' i)) : IsIso f := by
  obtain ⟨g, hg⟩ : ∃ g : G.obj (coendObj E' X X') ⟶ H.obj (coendObj E X X'),
      ∀ i, G.map (inj E' X X' i) ≫ g = inv (x i) ≫ H.map (inj E X X' i) :=
    ⟨_, map_inj_desc X' G fun i => inv (x i) ≫ H.map (inj E X X' i)⟩
  refine ⟨g, map_coendObj_hom_ext X' H fun i => ?_, map_coendObj_hom_ext X' G fun i => ?_⟩
  · rw [reassoc_of% (hf i), hg, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% (hg i), hf, IsIso.inv_hom_id_assoc, Category.comp_id]

variable [MonoidalCategory P] [MonoidalPreadditive P] [BraidedCategory P] {A : P} [MonObj A]
  {E' : B × B ⥤ LocalMod A} [HasBiproduct (summand E' X X')]

/-- A morphism from a canonical algebra to a sum of free modules that takes every summand to a free
generator is a free generator. -/
theorem isIso_coendObj_act (x : ∀ i, E.obj (X' i, X i) ⟶ (E'.obj (X' i, X i)).X)
    (hx : ∀ i, IsIso (x i ▷ A ≫ (E'.obj (X' i, X i)).act))
    (f : coendObj E X X' ⟶ (coendObj E' X X').X)
    (hf : ∀ i, inj E X X' i ≫ f = x i ≫ (inj E' X X' i).1) :
    IsIso (f ▷ A ≫ (coendObj E' X X').act) := by
  refine isIso_of_inj X' (tensorRight A) (LocalMod.forget A)
    (fun i => x i ▷ A ≫ (E'.obj (X' i, X i)).act) hx _ fun i => ?_
  change inj E X X' i ▷ A ≫ f ▷ A ≫ (coendObj E' X X').act =
    (x i ▷ A ≫ (E'.obj (X' i, X i)).act) ≫ (inj E' X X' i).1
  rw [← comp_whiskerRight_assoc, hf, comp_whiskerRight, Category.assoc, Category.assoc,
    (inj E' X X' i).2]

end Generator


section Glue

open scoped MonObj

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P] [Preadditive P] [MonoidalPreadditive P]
  [Linear ℂ P] [HasFiniteBiproducts P]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- The algebra `A` is the gluing algebra `⨁ᵢ F (i*, i)` of the symmetric fusion category `E` for
the functor `F`, up to an isomorphism of algebras. -/
def IsGlue (F : E × E ⥤ P) [F.Monoidal] (A : P) [MonObj A] : Prop :=
  ∃ f : coendObj F (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) ⟶ A, IsIso f ∧
    one F _ (isSplitSemisimple_out ℂ inferInstance) ≫ f = η[A] ∧
    mul F _ (isSplitSemisimple_out ℂ inferInstance) ≫ f = (f ⊗ₘ f) ≫ μ[A]

namespace IsGlue

open scoped Obj

variable {F : E × E ⥤ P} [F.Monoidal] {A : P} [MonObj A]

/-- A monoidal transformation of the functors induces a morphism of the gluing algebras. -/
theorem exists_isMonHom {P' : Type u₃} [Category.{v₃} P'] [MonoidalCategory P'] [Preadditive P']
    [MonoidalPreadditive P'] [Linear ℂ P'] [HasFiniteBiproducts P'] {F' : E × E ⥤ P'} [F'.Monoidal]
    {B : P'} [MonObj B] (h : IsGlue F A) (h' : IsGlue F' B) (G : P' ⥤ P) [G.LaxMonoidal]
    (u : F ⟶ F' ⋙ G) [NatTrans.IsMonoidal u] (hF : IsBilinear F ℂ) (hF' : IsBilinear F' ℂ) :
    ∃ (i : coendObj F (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) ⟶ A)
      (i' : coendObj F' (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) ⟶ B)
      (q : coendObj F (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) ⟶
        G.obj (coendObj F' (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ)))
      (f : A ⟶ G.obj B), IsIso i ∧ IsIso i' ∧ IsMonHom f ∧ i ≫ f = q ≫ G.map i' ∧
        ∀ c, inj F (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) c ≫ q = u.app _ ≫
          G.map (inj F' (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ) c) := by
  obtain ⟨i, _, h1, h2⟩ := h
  obtain ⟨i', _, h3, h4⟩ := h'
  obtain ⟨q, h5, h6, h7⟩ := exists_coendObj_hom (fun c : SimpleClass E => (c.out)ᘁ) hF hF'
    (isSplitSemisimple_out ℂ inferInstance) G u
  refine ⟨i, i', q, inv i ≫ q ≫ G.map i', inferInstance, inferInstance, ⟨?_, ?_⟩,
    IsIso.hom_inv_id_assoc _ _, h7⟩
  · rw [← h1, Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% h5, ← G.map_comp, h3]
    rfl
  · have h8 : μ[A] ≫ inv i = (inv i ⊗ₘ inv i) ≫
        mul F _ (isSplitSemisimple_out ℂ inferInstance) := by
      rw [← cancel_mono i, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, h2,
        tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, id_tensorHom_id, Category.id_comp]
    rw [reassoc_of% h8, reassoc_of% h6, ← G.map_comp, h4, G.map_comp, ← μ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc]
    rfl

/-- Monoidal functors preserve gluing algebras. -/
theorem map {P' : Type u₃} [Category.{v₃} P'] [MonoidalCategory P'] [Preadditive P']
    [MonoidalPreadditive P'] [Linear ℂ P'] [HasFiniteBiproducts P'] (h : IsGlue F A) (G : P ⥤ P')
    [G.Monoidal] [G.Additive] {F' : E × E ⥤ P'} [F'.Monoidal] (e : F' ≅ F ⋙ G)
    [NatTrans.IsMonoidal e.hom] (hF : IsBilinear F ℂ) (hF' : IsBilinear F' ℂ) :
    IsGlue F' (G.obj A) := by
  obtain ⟨f, _, h1, h2⟩ := h
  obtain ⟨g, h3, h4, h5⟩ := exists_coendObj_hom (fun c : SimpleClass E => (c.out)ᘁ) hF' hF
    (isSplitSemisimple_out ℂ inferInstance) G e.hom
  have hg : IsIso g := isIso_of_inj (fun c : SimpleClass E => (c.out)ᘁ) (𝟭 P') G
    (fun i => e.hom.app _) inferInstance g h5
  refine ⟨g ≫ G.map f, inferInstance, ?_, ?_⟩
  · rw [reassoc_of% h3, ← G.map_comp, h1]
    rfl
  · rw [reassoc_of% h4, ← G.map_comp, h2, G.map_comp, ← μ_natural_assoc,
      tensorHom_comp_tensorHom_assoc]
    rfl

section Generator

variable [BraidedCategory P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [MonoidalLinear ℂ P]

attribute [local instance] underlyingMonObj

/-- A gluing algebra of free modules is generated freely by the gluing algebra of the generators. -/
theorem exists_generator {A₁ : P} [MonObj A₁] [IsCommMonObj A₁] (h : IsGlue F A)
    {F' : E × E ⥤ LocalMod A₁} [F'.Monoidal] [HasFiniteBiproducts (LocalMod A₁)] {B : LocalMod A₁}
    [MonObj B] (h' : IsGlue F' B) (hF : IsBilinear F ℂ) (hF' : IsBilinear F' ℂ)
    (hFF' : IsFreeOn F A₁ F') :
    ∃ f : A ⟶ B.X, IsMonHom f ∧ IsIso (f ▷ A₁ ≫ B.act) := by
  obtain ⟨u, _, hu⟩ := hFF'
  obtain ⟨i, i', q, f, _, _, hf, h1, h2⟩ := h.exists_isMonHom h' (LocalMod.forget A₁) u hF hF'
  have hq := isIso_coendObj_act (fun c : SimpleClass E => (c.out)ᘁ) (fun i => u.app _)
    (fun i => hu _) q h2
  have h3 : f = inv i ≫ q ≫ i'.1 := ((IsIso.eq_inv_comp i).2 h1)
  exact ⟨f, hf, h3 ▸ isIso_comp_act (inv i) (isIso_comp_hom_act hq i')⟩

end Generator

end IsGlue

end Glue

/-- The gluing algebra of two full embeddings of `E` for a Deligne product. -/
theorem isGlue_of_isGluingAlgebra {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
    [RightRigidCategory E] [IsFusion ℂ E] {M : Type u₃} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N] {P : Type u₂}
    [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [MonoidalPreadditive P]
    [HasFiniteBiproducts P] [IsFusion ℂ P]
    (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
    (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful] (T : M × N ⥤ P)
    [T.Monoidal] (hT : IsDeligneProduct ℂ T) {A : P} [MonObj A]
    (hA : Published3.IsGluingAlgebra (ι.prod κ ⋙ T) A) : IsGlue (ι.prod κ ⋙ T) A := by
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  obtain ⟨i, hi⟩ := exists_glue_iso ι κ T hA
  exact ⟨i.hom, i.isIso_hom, hi.one_hom, hi.mul_hom⟩

/-- A tensor product of two linear functors is linear in each variable. -/
theorem isBilinear_prod_tensor {k : Type w} [Ring k] {B : Type u₁} [Category.{v₁} B]
    [Preadditive B] [Linear k B] {P : Type u₂} [Category.{v₂} P] [Preadditive P] [Linear k P]
    [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] (F : B ⥤ P) [F.Additive]
    [F.Linear k] (G : B ⥤ P) [G.Additive] [G.Linear k] : IsBilinear (F.prod G ⋙ tensor P) k where
  map_add_left a a' b := by simp [MonoidalCategory.tensorHom_def]
  map_add_right a b b' := by simp [MonoidalCategory.tensorHom_def]
  map_smul_left c a b := by simp [MonoidalCategory.tensorHom_def]
  map_smul_right c a b := by simp [MonoidalCategory.tensorHom_def]

end FurtherTheorems.RelativeProduct
