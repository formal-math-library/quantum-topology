import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Set-valued functors of vector spaces that are linear

A functor from modules to types that takes products to products is linear: a natural operation
on it with a unit is the addition, and a functor that is an extension of `Hom(B, -)` by
`Hom(A, -)` is corepresented by `A × B`.

## Main definitions

* `LanglandsSpectral.PreservesPairs`: an element over a product is the pair of its images.

## Main results

* `LanglandsSpectral.exists_natural_equiv_hom_of_extension`: extensions are corepresented.
* `LanglandsSpectral.eq_add_of_natural_of_unit`: a natural operation with a unit is the addition.
* `LanglandsSpectral.exists_natural_tensor_equiv_hom_dual`: `M ⊗ V` is `Hom(M^*, V)`.
-/

universe w u

open CategoryTheory TensorProduct

noncomputable section

namespace LanglandsSpectral

variable {K : Type u} [CommRing K]

/-- An element of `F (V × W)` is the pair of its images in `F V` and `F W`. -/
def PreservesPairs (F : ModuleCat.{u} K ⥤ Type w) : Prop :=
  ∀ V W : ModuleCat.{u} K, Function.Bijective fun z =>
    (F.map (X := ModuleCat.of K (V × W)) (ModuleCat.ofHom (LinearMap.fst K V W)) z,
      F.map (X := ModuleCat.of K (V × W)) (ModuleCat.ofHom (LinearMap.snd K V W)) z)

/-- **Extensions of corepresented functors are corepresented.** If a functor that preserves pairs
maps onto `Hom(B, -)` and the elements over zero are the injective image of `Hom(A, -)`,
naturally, it is `Hom(A × B, -)`. -/
theorem exists_natural_equiv_hom_of_extension {F : ModuleCat.{u} K ⥤ Type w}
    (hF : PreservesPairs F) {A B : ModuleCat.{u} K} (ι : ∀ V, (A ⟶ V) → F.obj V)
    (p : ∀ V, F.obj V → (B ⟶ V))
    (hι : ∀ {V W} (f : V ⟶ W) (a : A ⟶ V), F.map f (ι V a) = ι W (a ≫ f))
    (hp : ∀ {V W} (f : V ⟶ W) (x : F.obj V), p W (F.map f x) = p V x ≫ f)
    (hpι : ∀ V a, p V (ι V a) = 0) (hker : ∀ V x, p V x = 0 → ∃ a, ι V a = x)
    (hinj : ∀ V, Function.Injective (ι V)) (hsurj : ∀ V, Function.Surjective (p V)) :
    ∃ φ : ∀ V, (ModuleCat.of K (A × B) ⟶ V) ≃ F.obj V,
      ∀ {V W} (f : V ⟶ W) (a), F.map f (φ V a) = φ W (a ≫ f) := by
  classical
  obtain ⟨e, he⟩ := hsurj B (𝟙 B)
  let P (V : ModuleCat.{u} K) := ModuleCat.of K (V × V)
  let fstV (V : ModuleCat.{u} K) : P V ⟶ V := ModuleCat.ofHom (LinearMap.fst K V V)
  let sndV (V : ModuleCat.{u} K) : P V ⟶ V := ModuleCat.ofHom (LinearMap.snd K V V)
  let add (V : ModuleCat.{u} K) : P V ⟶ V := fstV V + sndV V
  let sub (V : ModuleCat.{u} K) : P V ⟶ V := fstV V - sndV V
  let pair (V : ModuleCat.{u} K) (x y : F.obj V) : F.obj (P V) :=
    ((hF V V).2 (x, y)).choose
  have hpair : ∀ V x y, F.map (fstV V) (pair V x y) = x ∧ F.map (sndV V) (pair V x y) = y :=
    fun V x y => Prod.mk.inj ((hF V V).2 (x, y)).choose_spec
  have hext : ∀ V (z z' : F.obj (P V)), F.map (fstV V) z = F.map (fstV V) z' →
      F.map (sndV V) z = F.map (sndV V) z' → z = z' := fun V z z' h h' =>
    (hF V V).1 (Prod.ext h h')
  -- the image of a section of `p` and a point over zero
  let φ (V : ModuleCat.{u} K) (a : A ⟶ V) (b : B ⟶ V) : F.obj V :=
    F.map (add V) (pair V (ι V a) (F.map b e))
  have hpφ : ∀ V a b, p V (φ V a b) = b := fun V a b => by
    simp only [φ, add]
    rw [hp, Preadditive.comp_add, ← hp, ← hp, (hpair _ _ _).1, (hpair _ _ _).2, hpι, hp, he,
      Category.id_comp, zero_add]
  have hnat : ∀ {V W} (f : V ⟶ W) a b, F.map f (φ V a b) = φ W (a ≫ f) (b ≫ f) := by
    intro V W f a b
    let g : P V ⟶ P W := ModuleCat.ofHom (f.hom.prodMap f.hom)
    have h₁ : g ≫ fstV W = fstV V ≫ f := rfl
    have h₂ : g ≫ sndV W = sndV V ≫ f := rfl
    have h : F.map g (pair V (ι V a) (F.map b e)) = pair W (ι W (a ≫ f)) (F.map (b ≫ f) e) := by
      refine hext W _ _ ?_ ?_
      · rw [← Functor.map_comp_apply, h₁, Functor.map_comp_apply, (hpair _ _ _).1,
          (hpair _ _ _).1, hι]
      · rw [← Functor.map_comp_apply, h₂, Functor.map_comp_apply, (hpair _ _ _).2,
          (hpair _ _ _).2, Functor.map_comp_apply]
    simp only [φ]
    rw [← h, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    congr 1
    simp only [add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  -- undoing the sum by the shear `(x, y) ↦ (x + y, y)`
  have hshear : ∀ V a b, F.map (sub V) (pair V (φ V a b) (F.map b e)) = ι V a := by
    intro V a b
    let g : P V ⟶ P V := ModuleCat.ofHom ((LinearMap.fst K V V + LinearMap.snd K V V).prod
      (LinearMap.snd K V V))
    have h : F.map g (pair V (ι V a) (F.map b e)) = pair V (φ V a b) (F.map b e) := by
      refine hext V _ _ ?_ ?_
      · rw [← Functor.map_comp_apply, (hpair _ _ _).1]
        rfl
      · rw [← Functor.map_comp_apply, (hpair _ _ _).2]
        exact (hpair V (ι V a) (F.map b e)).2
    rw [← h, ← Functor.map_comp_apply]
    refine (congrArg (fun m => F.map m (pair V (ι V a) (F.map b e))) ?_).trans (hpair _ _ _).1
    exact ModuleCat.hom_ext (LinearMap.ext fun z : V × V => add_sub_cancel_right z.1 z.2)
  have hsurjφ : ∀ V x, ∃ a b, φ V a b = x := by
    intro V x
    let y := F.map (p V x) e
    have h0 : p V (F.map (sub V) (pair V x y)) = 0 := by
      simp only [sub]
      rw [hp, Preadditive.comp_sub, ← hp, ← hp, (hpair _ _ _).1, (hpair _ _ _).2, hp, he,
        Category.id_comp, sub_self]
    obtain ⟨a, ha⟩ := hker V _ h0
    refine ⟨a, p V x, ?_⟩
    let g : P V ⟶ P V := ModuleCat.ofHom ((LinearMap.fst K V V - LinearMap.snd K V V).prod
      (LinearMap.snd K V V))
    have h : F.map g (pair V x y) = pair V (ι V a) y := by
      refine hext V _ _ ?_ ?_
      · rw [← Functor.map_comp_apply, (hpair _ _ _).1, ha]
        rfl
      · rw [← Functor.map_comp_apply, (hpair _ _ _).2]
        exact (hpair V x y).2
    simp only [φ]
    rw [← h, ← Functor.map_comp_apply]
    refine (congrArg (fun m => F.map m (pair V x y)) ?_).trans (hpair _ _ _).1
    exact ModuleCat.hom_ext (LinearMap.ext fun z : V × V => sub_add_cancel z.1 z.2)
  let split (V : ModuleCat.{u} K) (m : ModuleCat.of K (A × B) ⟶ V) : F.obj V :=
    φ V (ModuleCat.ofHom (m.hom ∘ₗ LinearMap.inl K A B))
      (ModuleCat.ofHom (m.hom ∘ₗ LinearMap.inr K A B))
  have hbij : ∀ V, Function.Bijective (split V) := by
    intro V
    refine ⟨fun m m' h => ?_, fun x => ?_⟩
    · have hb := congrArg (p V) h
      simp only [split, hpφ] at hb
      have ha := hshear V (ModuleCat.ofHom (m.hom ∘ₗ LinearMap.inl K A B))
        (ModuleCat.ofHom (m.hom ∘ₗ LinearMap.inr K A B))
      rw [show φ V _ _ = split V m from rfl, h] at ha
      simp only [split, hb, hshear] at ha
      exact ModuleCat.hom_ext (LinearMap.prod_ext (congrArg ModuleCat.Hom.hom (hinj V ha).symm)
        (congrArg ModuleCat.Hom.hom hb))
    · obtain ⟨a, b, hab⟩ := hsurjφ V x
      refine ⟨ModuleCat.ofHom (a.hom.coprod b.hom), ?_⟩
      rw [← hab]
      simp only [split, ModuleCat.hom_ofHom, LinearMap.coprod_inl, LinearMap.coprod_inr]
      rfl
  exact ⟨fun V => Equiv.ofBijective _ (hbij V), fun f a => hnat f _ _⟩

/-- **A natural operation with a unit is the addition.** -/
theorem eq_add_of_natural_of_unit (M : ModuleCat.{u} K)
    (m : ∀ V : ModuleCat.{u} K, M ⊗[K] V → M ⊗[K] V → M ⊗[K] V)
    (hnat : ∀ (V W : ModuleCat.{u} K) (f : V ⟶ W) (x y : M ⊗[K] V),
      f.hom.lTensor M (m V x y) = m W (f.hom.lTensor M x) (f.hom.lTensor M y))
    (hl : ∀ V y, m V 0 y = y) (hr : ∀ V x, m V x 0 = x) (V : ModuleCat.{u} K) (x y : M ⊗[K] V) :
    m V x y = x + y := by
  let P := ModuleCat.of K (V × V)
  let z : M ⊗[K] (V × V) := m P ((LinearMap.inl K V V).lTensor M x)
    ((LinearMap.inr K V V).lTensor M y)
  have comp : ∀ (W : ModuleCat.{u} K) (g : V × V →ₗ[K] W), g.lTensor M z =
      m W ((g ∘ₗ LinearMap.inl K V V).lTensor M x) ((g ∘ₗ LinearMap.inr K V V).lTensor M y) :=
    fun W g => (hnat P W (ModuleCat.ofHom g) _ _).trans (by
      rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]; rfl)
  have h₁ : (LinearMap.fst K V V).lTensor M z = x := by
    rw [comp V, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, LinearMap.lTensor_id,
      LinearMap.lTensor_zero, LinearMap.id_apply, LinearMap.zero_apply, hr]
  have h₂ : (LinearMap.snd K V V).lTensor M z = y := by
    rw [comp V, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, LinearMap.lTensor_id,
      LinearMap.lTensor_zero, LinearMap.id_apply, LinearMap.zero_apply, hl]
  have hz : (LinearMap.fst K V V + LinearMap.snd K V V).lTensor M z = x + y := by
    rw [LinearMap.lTensor_add, LinearMap.add_apply, h₁, h₂]
  rw [← hz, comp V, LinearMap.add_comp, LinearMap.add_comp, LinearMap.fst_comp_inl,
    LinearMap.fst_comp_inr, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, zero_add, add_zero,
    LinearMap.lTensor_id]
  rfl

/-- **Tensoring with a finite-dimensional space is mapping out of its dual.** -/
theorem exists_natural_tensor_equiv_hom_dual (hK : IsField K) (M : ModuleCat.{u} K)
    [Module.Finite K M] :
    ∃ φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃+ (ModuleCat.of K (Module.Dual K M) ⟶ V),
      ∀ (V W : ModuleCat.{u} K) (f : V ⟶ W) (t : M ⊗[K] V),
        φ W (f.hom.lTensor M t) = φ V t ≫ f := by
  have : Module.Free K M := by
    let := hK.toField
    exact Module.Free.of_divisionRing K M
  let e (V : ModuleCat.{u} K) : M ⊗[K] V ≃ₗ[K] (Module.Dual K M →ₗ[K] V) :=
    TensorProduct.congr (Module.evalEquiv K M) (LinearEquiv.refl K V) ≪≫ₗ
      dualTensorHomEquiv K (Module.Dual K M) V
  refine ⟨fun V => (e V).toAddEquiv.trans
    (ModuleCat.homAddEquiv (M := ModuleCat.of K (Module.Dual K M)) (N := V)).symm,
      fun V W f t => ?_⟩
  refine ModuleCat.hom_ext ?_
  show e W (f.hom.lTensor M t) = f.hom ∘ₗ e V t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.comp_add]
  | tmul a b =>
    ext g
    simp [e]

end LanglandsSpectral

end
