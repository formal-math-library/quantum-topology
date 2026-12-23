/-
Bilinear monoidal functors of pairs extend to a Deligne product.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.GeneratingFunctor
import Canon.TensorCat.Deligne

/-!
# Monoidal functors out of a Deligne product

Let `T : C × D ⥤ P` be a monoidal functor that exhibits `P` as the Deligne product of `C` and `D`.
A monoidal functor `G : C × D ⥤ E` that is bilinear on morphisms, to a category with finite direct
sums, extends to a linear monoidal functor from `P`, and the extension is unique up to a unique
isomorphism that is compatible with `G`: the functor `T` generates `P`, and `G` is linear over it.

## Main results

* `FurtherTheory.RTDefect.bijective_isoWhiskerLeft`: isomorphisms between linear functors.
* `FurtherTheory.RTDefect.exists_monoidal_extension`: existence.
* `FurtherTheory.RTDefect.exists_unique_extension_iso`: uniqueness.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct TensorCat

universe w v u₁ u₂ u₃ u₄

namespace FurtherTheory.RTDefect

/-- A functor of pairs is bilinear: on the morphisms between two pairs it is a linear map of their
tensors. -/
def IsBilinear (k : Type w) [Field k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] (G : C × D ⥤ E) : Prop :=
  ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (G.obj (X, Y) ⟶ G.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = G.map (Prod.mkHom f g)

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {E : Type u₄} [Category.{v} E] [Preadditive E] {T : C × D ⥤ P}

/-- A property of morphisms between pairs that is stable under sums holds if it holds for those
that come from morphisms of the two factors. -/
theorem pair_hom_induction (h : IsDeligneProduct k T) {x y : C × D}
    {motive : (T.obj x ⟶ T.obj y) → Prop} (zero : motive 0) (map : ∀ f, motive (T.map f))
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ)) (φ : T.obj x ⟶ T.obj y) : motive φ := by
  obtain ⟨e, he⟩ := h.exists_homEquiv x.1 y.1 x.2 y.2
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul f g => exact he f g ▸ map (Prod.mkHom f g)
  | add t t' ht ht' => exact (map_add e t t').symm ▸ add _ _ ht ht'

/-- The pairs generate a Deligne product. -/
theorem _root_.TensorCat.IsDeligneProduct.generates (h : IsDeligneProduct k T) : Generates k T where
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb⟩ := h.exists_biproduct Z
    exact ⟨n, fun i => (X i, Y i), b, hb⟩
  span_map _ _ := Submodule.eq_top_iff'.2 <| pair_hom_induction h (Submodule.zero_mem _)
    (fun f => Submodule.subset_span ⟨f, rfl⟩) fun _ _ => Submodule.add_mem _

/-- A bilinear functor of pairs is linear over that of a Deligne product. -/
theorem IsBilinear.isLinearOver [Linear k E] {G : C × D ⥤ E} (hG : IsBilinear k G)
    (h : IsDeligneProduct k T) : IsLinearOver k T G := fun x y => by
  obtain ⟨e, he⟩ := h.exists_homEquiv x.1 y.1 x.2 y.2
  obtain ⟨g, hg⟩ := hG x.1 y.1 x.2 y.2
  refine ⟨g ∘ₗ e.symm.toLinearMap, fun f => Eq.trans (congrArg g ?_) (hg f.1 f.2)⟩
  exact e.symm_apply_eq.2 (he f.1 f.2).symm

/-- An isomorphism between the restrictions of two linear functors to the pairs extends in exactly
one way. -/
theorem bijective_isoWhiskerLeft [Linear k E] (h : IsDeligneProduct k T) (F G : P ⥤ E) [F.Additive]
    [F.Linear k] [G.Additive] [G.Linear k] :
    Function.Bijective fun φ : F ≅ G => Functor.isoWhiskerLeft T φ := by
  refine ⟨fun φ ψ hφ => ?_, fun τ => ?_⟩
  · ext Z
    refine h.generates.hom_ext_one fun x s => ?_
    rw [φ.hom.naturality, ψ.hom.naturality]
    exact congrArg (· ≫ _) (NatTrans.congr_app (congrArg Iso.hom hφ) x)
  · obtain ⟨φ, hφ⟩ := h.generates.exists_iso F G τ
    exact ⟨φ, Iso.ext (NatTrans.ext (funext hφ))⟩

variable [MonoidalCategory E] [MonoidalPreadditive E]

/-- A morphism from the tensor product of two values of an additive functor is determined by its
restrictions to pairs. -/
theorem hom_ext_two {F : P ⥤ E} [F.Additive] (h : IsDeligneProduct k T) {Z W : P} {V : E}
    {f g : F.obj Z ⊗ F.obj W ⟶ V} (hfg : ∀ a b (s : T.obj a ⟶ Z) (t : T.obj b ⟶ W),
      (F.map s ⊗ₘ F.map t) ≫ f = (F.map s ⊗ₘ F.map t) ≫ g) : f = g :=
  h.generates.hom_ext_two hfg

variable [Linear k E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P] [T.Monoidal]
  {G : C × D ⥤ E} [G.Monoidal]

/-- **The universal property of the Deligne product for monoidal functors**: a bilinear monoidal
functor of pairs extends to a linear monoidal functor. -/
theorem exists_monoidal_extension [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLinear k E]
    [HasFiniteBiproducts E] (h : IsDeligneProduct k T) (hG : IsBilinear k G) :
    ∃ (F : P ⥤ E) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (e : T ⋙ F ≅ G),
      NatTrans.IsMonoidal e.hom :=
  have := h.hasFiniteBiproducts
  h.generates.exists_monoidal_extension (hG.isLinearOver h)

/-- **The extension is unique up to a unique isomorphism** that is compatible with the functor of
pairs, and this isomorphism is monoidal. -/
theorem exists_unique_extension_iso (h : IsDeligneProduct k T) {F F' : P ⥤ E} [F.Monoidal]
    [F.Additive] [F.Linear k] [F'.Monoidal] [F'.Additive] [F'.Linear k] (e : T ⋙ F ≅ G)
    [NatTrans.IsMonoidal e.hom] (e' : T ⋙ F' ≅ G) [NatTrans.IsMonoidal e'.hom] :
    ∃ φ : F ≅ F', NatTrans.IsMonoidal φ.hom ∧
      (∀ x, φ.hom.app (T.obj x) ≫ e'.hom.app x = e.hom.app x) ∧
      ∀ ψ : F ⟶ F', (∀ x, ψ.app (T.obj x) ≫ e'.hom.app x = e.hom.app x) → ψ = φ.hom :=
  h.generates.exists_unique_extension_iso e e'

end FurtherTheory.RTDefect
