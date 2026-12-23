/-
The functor on local modules given by an algebra map is a quotient of the one of a braided functor.
-/
import Canon.Lemmas.TensorCat.ModuleCatAlgebra
import Canon.Lemmas.TensorCat.WittGroup.LocalFactor
import Canon.Published.LocalModule.Map
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Local modules and an algebra map to the unit object

Let `Φ : P ⥤ M` be a braided functor and `E` a separable commutative algebra of `P`. Two functors
start from the local modules over `E`.

* `Published.LocalModule.map Φ E` sends a local module `X` to `Φ X`, a local module over `Φ E`.
* `TensorCat.LocalMod.evalFunctor Φ e` depends also on an algebra map `e : Φ E ⟶ 𝟙`. It sends `X`
  to an object of `M`, or of its Karoubi envelope, on which `Φ E` does not act.

The second is the first followed by the extension of scalars along `e`, and the braided structures
correspond: `Published.Links.EvalFunctor.evalFunctorBraided_quotient`. The underlying objects agree
exactly when `e` is an isomorphism. They differ for the algebra `ℚ × ℚ` and its first projection:
`Published.Links.EvalFunctor.exists_isEmpty_iso`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj
open TensorCat TensorCat.LocalMod
open scoped Obj

universe v v₂ u u₂

namespace Published.Links.EvalFunctor

attribute [local instance] Karoubi.monoidalCategory Karoubi.braidedCategory
  Karoubi.toKaroubiBraided

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
  (Φ : P ⥤ M) [Φ.Braided] {E : P} [MonObj E] (e : Φ.obj E ⟶ 𝟙_ M)

section Projection

variable (hE : IsSeparableAlgebra E) (X : LocalMod E)

/-- For a local module `X` over a separable algebra `E` and an algebra map `e : Φ E ⟶ 𝟙`, the
idempotent of `Φ X` that projects onto the part on which `Φ E` acts through `e`. -/
noncomputable def proj : Φ.obj X.X ⟶ Φ.obj X.X :=
  Φ.map (sec hE X) ≫ FreeMod.evalAt Φ e X.X

/-- A morphism out of `Φ X` that sees the action of `Φ E` through `e` factors through the
projection. -/
theorem proj_comp {Z : M} {f : Φ.obj X.X ⟶ Z}
    (hf : (Functor.LaxMonoidal.μ Φ X.X E ≫ Φ.map X.act) ≫ f =
      (Φ.obj X.X ◁ e ≫ (ρ_ (Φ.obj X.X)).hom) ≫ f) : proj Φ e hE X ≫ f = f := by
  simp only [proj, FreeMod.evalAt, Category.assoc] at hf ⊢
  rw [← hf, Functor.Monoidal.δ_μ_assoc, ← Φ.map_comp_assoc, sec_act, Φ.map_id, Category.id_comp]

variable (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)

include he₂

/-- After the projection `Φ E` acts through `e`. -/
theorem act_proj : (Functor.LaxMonoidal.μ Φ X.X E ≫ Φ.map X.act) ≫ proj Φ e hE X =
    (Φ.obj X.X ◁ e ≫ (ρ_ (Φ.obj X.X)).hom) ≫ proj Φ e hE X := by
  rw [proj, Category.assoc, ← Φ.map_comp_assoc, act_sec, Φ.map_comp_assoc,
    FreeMod.map_act_evalAt Φ e he₂, FreeMod.map_whiskerRight_evalAt_assoc, FreeMod.μ_evalAt_assoc,
    Category.assoc]

/-- The projection is idempotent. -/
theorem proj_proj : proj Φ e hE X ≫ proj Φ e hE X = proj Φ e hE X :=
  proj_comp Φ e hE X (act_proj Φ e hE X he₂)

/-- The projection is the identity exactly when `Φ E` acts through `e`. -/
theorem proj_eq_id_iff : proj Φ e hE X = 𝟙 (Φ.obj X.X) ↔
    Functor.LaxMonoidal.μ Φ X.X E ≫ Φ.map X.act = Φ.obj X.X ◁ e ≫ (ρ_ (Φ.obj X.X)).hom := by
  constructor
  · intro h
    simpa only [h, Category.comp_id] using act_proj Φ e hE X he₂
  · intro h
    rw [← Category.comp_id (proj Φ e hE X)]
    exact proj_comp Φ e hE X (congrArg (· ≫ 𝟙 _) h)

end Projection

variable (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)
  (hE : IsSeparableAlgebra E)

/-- The projection of `Φ X` onto the part on which `Φ E` acts through `e`, natural in the local
module `X`. -/
noncomputable def quotient : LocalModule.map Φ E ⋙ LocalMod.forget (Φ.obj E) ⋙ toKaroubi M ⟶
    evalFunctor Φ e he₁ he₂ hE where
  app X := ⟨proj Φ e hE X, (Category.id_comp _).trans (proj_proj Φ e hE X he₂)⟩
  naturality X Y f := by
    let g : (FreeMod.of X.X : FreeMod E) ⟶ FreeMod.of Y.X := ⟨f.1 ≫ sec hE Y⟩
    have hg : idem hE X ≫ g = g := FreeMod.hom_ext (comp_sec hE f.1 f.2)
    exact Karoubi.Hom.ext ((Φ.map_comp_assoc f.1 (sec hE Y) (FreeMod.evalAt Φ e Y.X)).symm.trans
      ((congrArg (FreeMod.lift Φ e he₁ he₂).map hg).symm.trans
        ((FreeMod.lift Φ e he₁ he₂).map_comp (idem hE X) g)))

/-- The projection at a local module `X` is the coequalizer of the action of `Φ E` on `Φ X` and of
`e`. -/
theorem isColimit_quotient (X : LocalMod E) :
    ∃ w : (toKaroubi M).map ((LocalModule.map Φ E).obj X).act ≫ (quotient Φ e he₁ he₂ hE).app X =
        (toKaroubi M).map (Φ.obj X.X ◁ e ≫ (ρ_ (Φ.obj X.X)).hom) ≫
          (quotient Φ e he₁ he₂ hE).app X,
      Nonempty (IsColimit (Cofork.ofπ ((quotient Φ e he₁ he₂ hE).app X) w)) := by
  refine ⟨Karoubi.Hom.ext (act_proj Φ e hE X he₂), ⟨Cofork.IsColimit.mk' _ fun s => ?_⟩⟩
  have hs : proj Φ e hE X ≫ s.π.f = s.π.f :=
    proj_comp Φ e hE X (congrArg Karoubi.Hom.f s.condition)
  exact ⟨⟨s.π.f, (congrArg (_ ≫ ·) (Karoubi.comp_p s.π)).trans hs⟩, Karoubi.Hom.ext hs,
    fun {m} hm => Karoubi.Hom.ext ((Karoubi.p_comp m).symm.trans (congrArg Karoubi.Hom.f hm))⟩

/-- The projection is invertible at a local module exactly when it is the identity. -/
theorem isIso_quotient_app_iff (X : LocalMod E) :
    IsIso ((quotient Φ e he₁ he₂ hE).app X) ↔ proj Φ e hE X = 𝟙 (Φ.obj X.X) := by
  let q := (quotient Φ e he₁ he₂ hE).app X
  refine ⟨fun h => ?_, fun h => ⟨⟨⟨𝟙 (Φ.obj X.X), ?_⟩, Karoubi.Hom.ext ?_, Karoubi.Hom.ext ?_⟩⟩⟩
  · have : Mono (proj Φ e hE X) :=
      (SplitMono.mk (inv q).f (congrArg Karoubi.Hom.f (IsIso.hom_inv_id q))).mono
    rw [← cancel_mono (proj Φ e hE X), proj_proj Φ e hE X he₂, Category.id_comp]
  · exact (congrArg (· ≫ 𝟙 (Φ.obj X.X) ≫ 𝟙 (Φ.obj X.X)) h).trans (by simp)
  · exact (congrArg (· ≫ 𝟙 (Φ.obj X.X)) h).trans (Category.comp_id _)
  · exact Category.id_comp _

/-- The projection is invertible exactly when `e` is. -/
theorem isIso_quotient_iff [IsCommMonObj E] : IsIso (quotient Φ e he₁ he₂ hE) ↔ IsIso e := by
  have h : η[Φ.obj E] ≫ e = 𝟙 (𝟙_ M) := (Category.assoc _ _ _).trans he₁
  constructor
  · intro hq
    have h₁ : μ[Φ.obj E] = Φ.obj E ◁ e ≫ (ρ_ (Φ.obj E)).hom :=
      (proj_eq_id_iff Φ e hE (LocalMod.unit E) he₂).1
        ((isIso_quotient_app_iff Φ e he₁ he₂ hE (LocalMod.unit E)).1 inferInstance)
    refine ⟨η[Φ.obj E], ?_, h⟩
    have h₂ := MonObj.one_mul (Φ.obj E)
    rw [h₁, ← whisker_exchange_assoc, rightUnitor_naturality, ← unitors_equal,
      leftUnitor_naturality_assoc] at h₂
    rw [← cancel_epi (λ_ (Φ.obj E)).hom, h₂, Category.comp_id]
  · intro he
    have h₁ : e ≫ η[Φ.obj E] = 𝟙 (Φ.obj E) := by
      rw [← cancel_mono e, Category.assoc, h, Category.comp_id, Category.id_comp]
    have (X : LocalMod E) : IsIso ((quotient Φ e he₁ he₂ hE).app X) := by
      rw [isIso_quotient_app_iff, proj_eq_id_iff Φ e hE X he₂]
      have h₂ : Φ.obj X.X ◁ η[Φ.obj E] ≫ Functor.LaxMonoidal.μ Φ X.X E ≫ Φ.map X.act =
        (ρ_ (Φ.obj X.X)).hom := ((LocalModule.map Φ E).obj X).act_one
      rw [← h₂, ← whiskerLeft_comp_assoc, h₁, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact NatIso.isIso_of_isIso_app _

section Monoidal

variable [IsCommMonObj E]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers M] [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection is compatible with the monoidal structures. -/
theorem isMonoidal_quotient :
    letI := LocalModule.mapBraided Φ hE
    letI := evalFunctorBraided Φ e he₁ he₂ hE
    (quotient Φ e he₁ he₂ hE).IsMonoidal := by
  let _ := LocalModule.mapBraided Φ hE
  let _ := evalFunctorBraided Φ e he₁ he₂ hE
  let K := FreeMod.lift Φ e he₁ he₂
  constructor
  · apply Karoubi.Hom.ext
    have h : (𝟙 (𝟙_ M) ≫ η[Φ.obj E]) ≫ LocalModule.unitHom (LocalModule.map Φ E) =
        Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] := by
      rw [Category.id_comp, LocalModule.one_unitHom]
      rfl
    exact (congrArg (· ≫ proj Φ e hE (𝟙_ (LocalMod E))) h).trans ((Category.assoc _ _ _).trans
      (congrArg (Functor.LaxMonoidal.ε Φ ≫ ·) (Φ.map_comp_assoc _ _ _).symm))
  · intro X Y
    apply Karoubi.Hom.ext
    let g : (FreeMod.of (X.X ⊗ Y.X) : FreeMod E) ⟶ FreeMod.of (X ⊗ Y).X :=
      ⟨tensorπ X Y ≫ sec hE (X ⊗ Y)⟩
    have h : (𝟙 _ ≫ tensorπ ((LocalModule.map Φ E).obj X) ((LocalModule.map Φ E).obj Y)) ≫
        ((LocalModule.isLaxLift_map Φ hE).tensorIso X Y).hom.1 =
        Functor.LaxMonoidal.μ Φ X.X Y.X ≫ Φ.map (tensorπ X Y) := by
      rw [Category.id_comp, (LocalModule.isLaxLift_map Φ hE).tensorπ_tensorIso X Y]
      rfl
    have hi : (idem hE X ⊗ₘ idem hE Y) ≫ g = g := Karoubi.p_comp (toProjModTensorIso hE X Y).hom
    have hμ : (proj Φ e hE X ⊗ₘ proj Φ e hE Y) ≫ Functor.LaxMonoidal.μ Φ X.X Y.X ≫ K.map g =
        Functor.LaxMonoidal.μ Φ X.X Y.X ≫ K.map g := by
      let _ := FreeMod.liftMonoidal Φ e he₁ he₂
      have h := Functor.LaxMonoidal.μ_natural_assoc K (idem hE X) (idem hE Y) (K.map g)
      rw [← K.map_comp, hi] at h
      exact h
    refine (congrArg (· ≫ proj Φ e hE (X ⊗ Y)) h).trans ((Category.assoc _ _ _).trans
      ((congrArg (Functor.LaxMonoidal.μ Φ X.X Y.X ≫ ·) (Φ.map_comp_assoc _ _ _).symm).trans ?_))
    exact hμ.symm.trans (congrArg ((proj Φ e hE X ⊗ₘ proj Φ e hE Y) ≫ ·)
      (hμ.symm.trans (Category.assoc _ _ _).symm))

/-- **The functor given by an algebra map is the functor on local modules followed by extension of
scalars.** For an algebra map `e : Φ E ⟶ 𝟙` the functor `TensorCat.LocalMod.evalFunctor`, with the
structure `TensorCat.LocalMod.evalFunctorBraided`, is the quotient of `Published.LocalModule.map`,
with the structure `Published.LocalModule.mapBraided`, on which `Φ E` acts through `e`: a monoidal
transformation exhibits its value at a local module `X` as the coequalizer of the action of `Φ E` on
`Φ X` and of `e`. The transformation is an isomorphism exactly when `e` is one. -/
theorem evalFunctorBraided_quotient :
    letI := LocalModule.mapBraided Φ hE
    letI := evalFunctorBraided Φ e he₁ he₂ hE
    ∃ q : LocalModule.map Φ E ⋙ LocalMod.forget (Φ.obj E) ⋙ toKaroubi M ⟶
        evalFunctor Φ e he₁ he₂ hE,
      q.IsMonoidal ∧ (IsIso q ↔ IsIso e) ∧ ∀ X : LocalMod E,
        ∃ w : (toKaroubi M).map ((LocalModule.map Φ E).obj X).act ≫ q.app X =
            (toKaroubi M).map (Φ.obj X.X ◁ e ≫ (ρ_ (Φ.obj X.X)).hom) ≫ q.app X,
          Nonempty (IsColimit (Cofork.ofπ (q.app X) w)) :=
  ⟨quotient Φ e he₁ he₂ hE, isMonoidal_quotient Φ e he₁ he₂ hE, isIso_quotient_iff Φ e he₁ he₂ hE,
    isColimit_quotient Φ e he₁ he₂ hE⟩

end Monoidal

section Example

open scoped TensorProduct

open ModuleCatAlgebra

/-- The algebra `ℚ × ℚ` in the category of vector spaces over `ℚ`. -/
noncomputable local instance : MonObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- The algebra `ℚ × ℚ` is separable. -/
theorem isSeparableAlgebra_rat_prod_rat : IsSeparableAlgebra (ModuleCat.of ℚ (ℚ × ℚ)) := by
  let c : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := (1, 0) ⊗ₜ (1, 0) + (0, 1) ⊗ₜ (0, 1)
  have hc (b : ℚ × ℚ) : c * (1 ⊗ₜ b) = (b ⊗ₜ 1) * c := by
    have h₁ : (b.1, (0 : ℚ)) = b.1 • (1, 0) := by simp
    have h₂ : ((0 : ℚ), b.2) = b.2 • (0, 1) := by simp
    simp only [c, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul,
      _root_.mul_one, Prod.mul_def, zero_mul, mul_zero, h₁, h₂, TensorProduct.smul_tmul]
  have h₁ : LinearMap.mul' ℚ (ℚ × ℚ) c = 1 := by simp [c]
  refine ⟨ModuleCat.ofHom (mulLeftTmulOne c), ?_, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine (ofHom_comp_mul_apply (mulLeftTmulOne c) a).trans ?_
    rw [mulLeftTmulOne_apply, mul'_tmul_one_mul, h₁, _root_.mul_one]
    rfl
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    refine (whiskerLeft_ofHom_mul_apply _ a b).trans (Eq.trans ?_ (mul_comp_ofHom_apply _ a b).symm)
    rw [mulLeftTmulOne_apply, mulLeftTmulOne_apply, ← _root_.mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    refine (whiskerRight_ofHom_mul_apply _ a b).trans
      (Eq.trans ?_ (mul_comp_ofHom_apply _ a b).symm)
    rw [mulLeftTmulOne_apply, mulLeftTmulOne_apply, _root_.mul_assoc, hc, ← _root_.mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one]

/-- The functor given by an algebra map `e : E ⟶ 𝟙` is in general not isomorphic to the functor
`Published.LocalModule.map` with the actions forgotten: for the identity functor of the vector
spaces over `ℚ` and the first projection of `ℚ × ℚ` it is not. -/
theorem exists_isEmpty_iso : ∃ (E : ModuleCat.{0} ℚ) (_ : MonObj E) (_ : IsCommMonObj E)
    (hE : IsSeparableAlgebra E) (e : (𝟭 (ModuleCat ℚ)).obj E ⟶ 𝟙_ (ModuleCat ℚ))
    (he₁ : Functor.LaxMonoidal.ε (𝟭 (ModuleCat ℚ)) ≫ (𝟭 (ModuleCat ℚ)).map η[E] ≫ e =
      𝟙 (𝟙_ (ModuleCat ℚ)))
    (he₂ : Functor.LaxMonoidal.μ (𝟭 (ModuleCat ℚ)) E E ≫ (𝟭 (ModuleCat ℚ)).map μ[E] ≫ e =
      (e ⊗ₘ e) ≫ (λ_ (𝟙_ (ModuleCat ℚ))).hom),
    IsEmpty (LocalModule.map (𝟭 (ModuleCat ℚ)) E ⋙ LocalMod.forget _ ⋙ toKaroubi (ModuleCat ℚ) ≅
      evalFunctor (𝟭 (ModuleCat ℚ)) e he₁ he₂ hE) := by
  let E := ModuleCat.of ℚ (ℚ × ℚ)
  let e : (𝟭 (ModuleCat ℚ)).obj E ⟶ 𝟙_ (ModuleCat ℚ) := ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ)
  have hE : IsSeparableAlgebra E := isSeparableAlgebra_rat_prod_rat
  have hc : IsCommMonObj E := ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)⟩
  have he₂ : Functor.LaxMonoidal.μ (𝟭 (ModuleCat ℚ)) E E ≫ (𝟭 (ModuleCat ℚ)).map μ[E] ≫ e =
      (e ⊗ₘ e) ≫ (λ_ (𝟙_ (ModuleCat ℚ))).hom :=
    ModuleCat.hom_ext (TensorProduct.ext' fun a b => rfl)
  refine ⟨E, inferInstance, hc, hE, e, ModuleCat.hom_ext (LinearMap.ext_ring rfl), he₂,
    ⟨fun i => ?_⟩⟩
  let a : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (i.hom.app (LocalMod.unit E)).f.hom
  let b : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (i.inv.app (LocalMod.unit E)).f.hom
  have hab : b ∘ₗ a = LinearMap.id :=
    congrArg (fun f => f.f.hom) (i.hom_inv_id_app (LocalMod.unit E))
  have ha : (proj (𝟭 (ModuleCat ℚ)) e hE (LocalMod.unit E)).hom ∘ₗ a = a :=
    congrArg ModuleCat.Hom.hom (Karoubi.comp_p (i.hom.app (LocalMod.unit E)))
  have hs : Function.Surjective a :=
    LinearMap.injective_iff_surjective.1 (Function.LeftInverse.injective (LinearMap.congr_fun hab))
  have hp : proj (𝟭 (ModuleCat ℚ)) e hE (LocalMod.unit E) = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext (hs.forall.2 (LinearMap.congr_fun ha)))
  have h : (1 : ℚ × ℚ) * (0, 1) = (0 : ℚ) • (1 : ℚ × ℚ) :=
    congrArg (fun f => f.hom ((1 : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)))
      ((proj_eq_id_iff (𝟭 (ModuleCat ℚ)) e hE (LocalMod.unit E) he₂).1 hp)
  simp at h

end Example

end Published.Links.EvalFunctor
