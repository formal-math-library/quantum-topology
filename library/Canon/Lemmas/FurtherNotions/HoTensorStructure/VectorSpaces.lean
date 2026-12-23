/-
Symmetric monoidal structures on functors from symmetric monoidal Segal spaces to vector spaces.
-/
import Canon.FurtherNotions.HoTensorStructure
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Symmetric monoidal structures on functors to vector spaces

Let `V` be a functor from the homotopy category of a symmetric monoidal Segal space to vector spaces
that sends the unit to a line and is full on the morphisms out of the unit.  It is symmetric
monoidal as soon as it sends tensor products to tensor products naturally: every vector is the image
of a morphism out of the unit, and there the coherence laws hold by themselves.

## Main results

* `FurtherNotions.exists_hoTensorStructure_of_full`: the symmetric monoidal structure.
* `FurtherNotions.exists_smul_eq`: it is unique up to a scalar.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory HigherCat SegalDiagram
open scoped TensorProduct

noncomputable section

namespace FurtherNotions

namespace UnitMorphism

variable {P : SegalGamma ⥤ Cat.{v', u'}} (p : gammaLevel P 0) {m l : ℕ}

/-! ### Morphisms out of the unit -/

/-- The image over `⟨m⟩` of an object over `⟨0⟩`. -/
abbrev unitOver (m : ℕ) : gammaLevel P m :=
  (gammaPr P (SegalGamma.unitHom (m : SegalGamma))).obj p

/-- The maps of `Γ` keep the images of an object over `⟨0⟩`. -/
theorem unitOver_eq (f : @Quiver.Hom SegalGamma _ m l) :
    unitOver p l = (gammaPr P f).obj (unitOver p m) :=
  Functor.congr_obj (pr_comp _ f (SegalGamma.hom_zero_ext _ _)) p

/-- The image of a morphism out of the unit, as a morphism out of the unit. -/
def push {W : gammaLevel P m} (f : @Quiver.Hom SegalGamma _ m l) (φ : unitOver p m ⟶ W) :
    unitOver p l ⟶ (gammaPr P f).obj W :=
  eqToHom (unitOver_eq p f) ≫ (gammaPr P f).map φ

/-- Images of images are images. -/
theorem push_comp {W : gammaLevel P m} {n : ℕ} (f : @Quiver.Hom SegalGamma _ m l)
    (a : @Quiver.Hom SegalGamma _ l n) {c : @Quiver.Hom SegalGamma _ m n}
    (h : f ≫ a = c) (φ : unitOver p m ⟶ W) :
    push p c φ ≫ eqToHom (Functor.congr_obj (pr_comp f a h) W) = push p a (push p f φ) := by
  have e := Functor.congr_hom (pr_comp (P := P) f a h) φ
  simp only [push, Functor.map_comp, eqToHom_map, e, Functor.comp_map]
  simp

/-- Every family of morphisms out of the unit comes from one over `⟨m⟩`. -/
theorem exists_push (hP : SegalDiagram P) {W : gammaLevel P m}
    (x : ∀ i, unitOver p 1 ⟶ (gammaPr P (SegalGamma.segalMorphism m i)).obj W) :
    ∃ φ : unitOver p m ⟶ W, ∀ i, push p (SegalGamma.segalMorphism m i) φ = x i := by
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := unitOver p m) (W' := W)
    fun i => eqToHom (unitOver_eq p _).symm ≫ x i
  exact ⟨φ, fun i => by simp [push, hφ i]⟩

/-! ### Vectors -/

section Point

variable {p} {k : Type v} [Field k] {V : gammaLevel P 1 ⥤ ModuleCat.{v} k}
  (e : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver p 1)) {W : gammaLevel P m}

/-- The vector that a morphism out of the unit over `⟨m⟩` gives along a map from `⟨m⟩` to `⟨1⟩`. -/
def point (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (φ : unitOver p m ⟶ W) :
    V.obj ((gammaPr P a).obj W) :=
  (V.map (push p a φ)).hom (e.hom.hom (1 : k))

/-- The vector of a morphism out of the unit is the image of that of the unit. -/
theorem point_eq_map (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (φ : unitOver p m ⟶ W) :
    point e a φ = (V.map ((gammaPr P a).map φ)).hom (point e a (𝟙 (unitOver p m))) := by
  simp [point, push]

/-- The vectors along a composite are those of the image. -/
theorem map_eqToHom_point (f : @Quiver.Hom SegalGamma _ m l)
    (d : @Quiver.Hom SegalGamma _ l (1 : ℕ)) {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : f ≫ d = a) (φ : unitOver p m ⟶ W) :
    (V.map (eqToHom (Functor.congr_obj (pr_comp f d h) W))).hom (point e a φ) =
      point e d (push p f φ) := by
  rw [point, point, ← push_comp p f d h, V.map_comp]
  rfl

variable (τ : (gammaPr P (SegalGamma.segalMorphism 2 0) ⋙ V).prod'
      (gammaPr P (SegalGamma.segalMorphism 2 1) ⋙ V) ⋙ tensor (ModuleCat.{v} k) ≅
    gammaPr P (SegalGamma.ofFun ![1, 1]) ⋙ V)

/-- The product of the vector of the unit with itself is this vector. -/
def IsIdempotentUnit : Prop :=
  (τ.hom.app (unitOver p 2)).hom (point e (SegalGamma.segalMorphism 2 0) (𝟙 _) ⊗ₜ[k]
    point e (SegalGamma.segalMorphism 2 1) (𝟙 _)) = point e (SegalGamma.ofFun ![1, 1]) (𝟙 _)

variable {e τ} (he : IsIdempotentUnit e τ)
include he

/-- Products of the vectors of a morphism are vectors of this morphism. -/
theorem hom_point {S : gammaLevel P 2} (φ : unitOver p 2 ⟶ S) :
    (τ.hom.app S).hom (point e (SegalGamma.segalMorphism 2 0) φ ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) φ) = point e (SegalGamma.ofFun ![1, 1]) φ := by
  have h := congrArg (fun f => f.hom (point e (SegalGamma.segalMorphism 2 0) (𝟙 _) ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) (𝟙 _))) (τ.hom.naturality φ)
  rw [point_eq_map e (SegalGamma.segalMorphism 2 0) φ,
    point_eq_map e (SegalGamma.segalMorphism 2 1) φ, point_eq_map e (SegalGamma.ofFun ![1, 1]) φ,
    ← he]
  exact h

/-- Products along a map from `⟨m⟩` to `⟨2⟩`. -/
theorem map_hom_point (f : @Quiver.Hom SegalGamma _ m (2 : ℕ))
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
    (φ : unitOver p m ⟶ W) :
    (V.map (eqToHom (Functor.congr_obj (pr_comp f _ hc) W).symm)).hom
      ((τ.hom.app ((gammaPr P f).obj W)).hom
        ((V.map (eqToHom (Functor.congr_obj (pr_comp f _ ha) W))).hom (point e a φ) ⊗ₜ[k]
          (V.map (eqToHom (Functor.congr_obj (pr_comp f _ hb) W))).hom (point e b φ))) =
      point e c φ := by
  rw [map_eqToHom_point e f _ ha, map_eqToHom_point e f _ hb, hom_point he,
    ← map_eqToHom_point e f _ hc]
  exact (V.mapIso (eqToIso (Functor.congr_obj (pr_comp f _ hc) W))).toLinearEquiv.symm_apply_apply _

omit he

/-- Every family of vectors comes from a morphism out of the unit. -/
theorem exists_point (hP : SegalDiagram P)
    (hV : ∀ X, Function.Surjective fun f : unitOver p 1 ⟶ X => V.map f)
    (x : ∀ i, V.obj ((gammaPr P (SegalGamma.segalMorphism m i)).obj W)) :
    ∃ φ : unitOver p m ⟶ W, ∀ i, point e (SegalGamma.segalMorphism m i) φ = x i := by
  choose f hf using fun i => hV _ (e.inv ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (x i)))
  obtain ⟨φ, hφ⟩ := exists_push p hP f
  refine ⟨φ, fun i => ?_⟩
  rw [point, hφ]
  refine (congrArg (fun g => g.hom (e.hom.hom (1 : k))) (hf i)).trans ?_
  exact (congrArg (LinearMap.toSpanSingleton k _ (x i))
    (e.toLinearEquiv.symm_apply_apply (1 : k))).trans (one_smul k _)

/-- The isomorphism with the value of the unit, at all objects over `⟨0⟩`. -/
def unitNatIso (hP : SegalDiagram P) (e : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver p 1)) :
    (Functor.const (gammaLevel P 0)).obj (𝟙_ (ModuleCat.{v} k)) ≅
      gammaPr P (SegalGamma.unitHom ((1 : ℕ) : SegalGamma)) ⋙ V :=
  NatIso.ofComponents (fun q => e ≪≫ V.mapIso ((gammaPr P _).mapIso (hP.zeroIso p q)))
    fun {q q'} f => by
      have h : (hP.zeroIso p q').hom = (hP.zeroIso p q).hom ≫ f := hP.zero_hom_ext _ _
      simp [h]

/-- The vector of the unit, at the image of an object over `⟨m⟩`. -/
theorem unitNatIso_point (hP : SegalDiagram P) (g : @Quiver.Hom SegalGamma _ m (0 : ℕ))
    (φ : unitOver p m ⟶ W) :
    (V.map (eqToHom (Functor.congr_obj (pr_comp g _ rfl) W).symm)).hom
      (((unitNatIso hP e).hom.app ((gammaPr P g).obj W)).hom (1 : k)) =
        point e (g ≫ SegalGamma.unitHom (1 : ℕ)) φ := by
  have h₀ : p = unitOver p 0 := by
    have h : SegalGamma.unitHom ((0 : ℕ) : SegalGamma) = 𝟙 _ := SegalGamma.hom_zero_ext _ _
    rw [unitOver, gammaPr, h, P.map_id]
    rfl
  have h₁ : (hP.zeroIso p ((gammaPr P g).obj W)).hom = eqToHom h₀ ≫ push p g φ :=
    hP.zero_hom_ext _ _
  have h₂ : (gammaPr P (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))).map
      (hP.zeroIso p ((gammaPr P g).obj W)).hom = push p _ (push p g φ) := by
    simp [h₁, push, eqToHom_map]
  have h₃ : push p (SegalGamma.unitHom ((1 : ℕ) : SegalGamma)) (push p g φ) ≫
      eqToHom (Functor.congr_obj (pr_comp g _ rfl) W).symm = push p (g ≫ _) φ := by
    rw [← push_comp p g _ rfl]
    simp
  rw [point, ← h₃, ← h₂, V.map_comp]
  rfl

/-- The vector along the identity. -/
theorem point_id {X : gammaLevel P 1} (φ : unitOver p 1 ⟶ X) {x : V.obj X}
    (hx : (V.map φ).hom (e.hom.hom (1 : k)) = x)
    (h : X = (gammaPr P (@CategoryStruct.id SegalGamma _ (1 : ℕ))).obj X) :
    (V.map (eqToHom h)).hom x = point e (@CategoryStruct.id SegalGamma _ (1 : ℕ)) φ := by
  have h₁ : push p (@CategoryStruct.id SegalGamma _ (1 : ℕ)) φ = φ ≫ eqToHom h := by
    have h₂ := Functor.congr_hom (congrArg Cat.Hom.toFunctor (P.map_id (1 : ℕ))) φ
    rw [push, h₂]
    simp
  rw [point, h₁, V.map_comp, ← hx]
  rfl

/-- Natural isomorphisms with the values at the images of objects over `⟨0⟩` are determined at one
object. -/
theorem unitNatIso_app (hP : SegalDiagram P)
    (ε : (Functor.const (gammaLevel P 0)).obj (𝟙_ (ModuleCat.{v} k)) ≅
      gammaPr P (SegalGamma.unitHom ((1 : ℕ) : SegalGamma)) ⋙ V) (q : gammaLevel P 0) :
    (unitNatIso hP (ε.app p)).hom.app q = ε.hom.app q :=
  (ε.hom.naturality (hP.zeroIso p q).hom).symm.trans (Category.id_comp _)

/-- The square of the vector of the unit can be computed at every image of the unit. -/
theorem isIdempotentUnit_of_isIso {S : gammaLevel P 2} (ψ : unitOver p 2 ⟶ S) [IsIso ψ]
    (h : (τ.hom.app S).hom (point e (SegalGamma.segalMorphism 2 0) ψ ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) ψ) = point e (SegalGamma.ofFun ![1, 1]) ψ) :
    IsIdempotentUnit e τ := by
  have h₁ := congrArg (fun f => f.hom (point e (SegalGamma.segalMorphism 2 0) (𝟙 _) ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) (𝟙 _))) (τ.hom.naturality ψ)
  rw [point_eq_map e (SegalGamma.segalMorphism 2 0) ψ,
    point_eq_map e (SegalGamma.segalMorphism 2 1) ψ,
    point_eq_map e (SegalGamma.ofFun ![1, 1]) ψ] at h
  exact (V.mapIso ((gammaPr P (SegalGamma.ofFun ![1, 1])).mapIso
    (asIso ψ))).toLinearEquiv.injective (h₁.symm.trans h)

/-- The vector of the unit is its own square if it is neutral for the product. -/
theorem isIdempotentUnit_of_neutral (hP : SegalDiagram P)
    (ε : (Functor.const (gammaLevel P 0)).obj (𝟙_ (ModuleCat.{v} k)) ≅
      gammaPr P (SegalGamma.unitHom ((1 : ℕ) : SegalGamma)) ⋙ V)
    (f : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ)) (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ))
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = g ≫ SegalGamma.unitHom (1 : ℕ))
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = 𝟙 _) (hc : f ≫ SegalGamma.ofFun ![1, 1] = 𝟙 _)
    (hi : unitOver p 1 = (gammaPr P (@CategoryStruct.id SegalGamma _ (1 : ℕ))).obj (unitOver p 1))
    (h : (V.map (eqToHom (Functor.congr_obj (pr_comp f _ hc) (unitOver p 1)).symm)).hom
      ((τ.hom.app ((gammaPr P f).obj (unitOver p 1))).hom
        ((V.map (eqToHom (Functor.congr_obj (pr_comp f _ ha) (unitOver p 1)))).hom
          ((V.map (eqToHom (Functor.congr_obj (pr_comp g _ rfl) (unitOver p 1)).symm)).hom
            ((ε.hom.app ((gammaPr P g).obj (unitOver p 1))).hom (1 : k))) ⊗ₜ[k]
          (V.map (eqToHom (Functor.congr_obj (pr_comp f _ hb) (unitOver p 1)))).hom
            ((V.map (eqToHom hi)).hom ((ε.hom.app p).hom (1 : k))))) =
      (V.map (eqToHom hi)).hom ((ε.hom.app p).hom (1 : k))) :
    IsIdempotentUnit (ε.app p) τ := by
  have hψ : IsIso (push p f (𝟙 (unitOver p 1))) := by
    dsimp only [push]
    infer_instance
  refine isIdempotentUnit_of_isIso (push p f (𝟙 (unitOver p 1))) ?_
  have h₁ := unitNatIso_point (e := ε.app p) hP g (𝟙 (unitOver p 1))
  rw [unitNatIso_app] at h₁
  have h₂ : (V.map (eqToHom hi)).hom ((ε.hom.app p).hom (1 : k)) =
      point (ε.app p) (@CategoryStruct.id SegalGamma _ (1 : ℕ)) (𝟙 (unitOver p 1)) :=
    point_id _ (by simp) hi
  rw [h₁, h₂, map_eqToHom_point _ f _ ha, map_eqToHom_point _ f _ hb] at h
  rw [← map_eqToHom_point _ f _ hc, ← h]
  exact ((V.mapIso (eqToIso (Functor.congr_obj (pr_comp f _ hc)
    (unitOver p 1)))).toLinearEquiv.apply_symm_apply _).symm

variable (τ) in
/-- The vector of the unit can be rescaled so that its square is itself. -/
theorem exists_isIdempotentUnit (e : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver p 1)) :
    ∃ e' : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver p 1), IsIdempotentUnit e' τ := by
  have hj : ∀ a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      ∃ j : k ≃ₗ[k] V.obj ((gammaPr P a).obj (unitOver p 2)), j 1 = point e a (𝟙 _) := fun a =>
    ⟨(e ≪≫ V.mapIso (eqToIso (unitOver_eq p a))).toLinearEquiv, by
      rw [point, push, CategoryTheory.Functor.map_id, Category.comp_id]
      rfl⟩
  have hs : ∀ t, ∃ d : k, t = d • point e (SegalGamma.segalMorphism 2 0) (𝟙 (unitOver p 2)) ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) (𝟙 (unitOver p 2)) := fun t => by
    obtain ⟨j₀, h₀⟩ := hj (SegalGamma.segalMorphism 2 0)
    obtain ⟨j₁, h₁⟩ := hj (SegalGamma.segalMorphism 2 1)
    induction t with
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | tmul x y =>
      refine ⟨j₀.symm x * j₁.symm y, ?_⟩
      rw [← TensorProduct.smul_tmul_smul, ← h₀, ← h₁, ← map_smul, ← map_smul]
      simp
    | add t t' h h' =>
      obtain ⟨d, rfl⟩ := h
      obtain ⟨d', rfl⟩ := h'
      exact ⟨d + d', (add_smul _ _ _).symm⟩
  let y := point e (SegalGamma.ofFun ![1, 1]) (𝟙 (unitOver p 2))
  let j := (τ.app (unitOver p 2)).toLinearEquiv
  obtain ⟨d, hd⟩ := hs (j.symm y)
  have hd' : y = d • j (point e (SegalGamma.segalMorphism 2 0) (𝟙 (unitOver p 2)) ⊗ₜ[k]
      point e (SegalGamma.segalMorphism 2 1) (𝟙 (unitOver p 2))) := by
    rw [← map_smul, ← hd, LinearEquiv.apply_symm_apply]
  have hd₀ : d ≠ 0 := by
    rintro rfl
    obtain ⟨j', h'⟩ := hj (SegalGamma.ofFun ![1, 1])
    rw [zero_smul] at hd'
    exact one_ne_zero (α := k) (j'.injective (h'.trans (hd'.trans (map_zero _).symm)))
  refine ⟨(LinearEquiv.smulOfNeZero k k d hd₀).toModuleIso ≪≫ e, ?_⟩
  have h : ∀ a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      point ((LinearEquiv.smulOfNeZero k k d hd₀).toModuleIso ≪≫ e) a (𝟙 (unitOver p 2)) =
        d • point e a (𝟙 _) := fun a => by
    rw [point, point, ← map_smul, ← map_smul]
    rfl
  rw [IsIdempotentUnit, h, h, h, TensorProduct.smul_tmul_smul, map_smul, mul_smul]
  exact congrArg (d • ·) hd'.symm

section Scalar

variable {e' : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver p 1)} {c : k}
  (hc : e'.hom.hom (1 : k) = c • e.hom.hom (1 : k))
include hc

/-- Isomorphisms with the values of the unit that differ by a scalar at one object over `⟨0⟩` differ
by it at all. -/
theorem unitNatIso_app_eq_smul (hP : SegalDiagram P) (q : gammaLevel P 0) :
    (unitNatIso hP e').hom.app q = c • (unitNatIso hP e).hom.app q := by
  have h : e'.hom = c • e.hom := by
    ext
    simpa using hc
  simp [unitNatIso, h]

/-- Comparisons of tensor products for which the vectors of the unit are their own squares differ by
the same scalar as these vectors. -/
theorem smul_hom_app_eq (hP : SegalDiagram P)
    (hV : ∀ X, Function.Surjective fun f : unitOver p 1 ⟶ X => V.map f)
    {τ' : (gammaPr P (SegalGamma.segalMorphism 2 0) ⋙ V).prod'
        (gammaPr P (SegalGamma.segalMorphism 2 1) ⋙ V) ⋙ tensor (ModuleCat.{v} k) ≅
      gammaPr P (SegalGamma.ofFun ![1, 1]) ⋙ V}
    (he : IsIdempotentUnit e τ) (he' : IsIdempotentUnit e' τ') (S : gammaLevel P 2) :
    c • τ'.hom.app S = τ.hom.app S := by
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact one_ne_zero (α := k) (e'.toLinearEquiv.injective (hc.trans (map_zero _).symm))
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  obtain ⟨φ, hφ⟩ := exists_point (e := e) hP hV (W := S) (Fin.cons x (Fin.cons y fun i => i.elim0))
  obtain rfl := hφ 0
  obtain rfl := hφ 1
  have h : ∀ a : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), point e' a φ = c • point e a φ :=
    fun a => by rw [point, hc, map_smul, point]
  have h₁ := hom_point he' φ
  rw [h, h, h, TensorProduct.smul_tmul_smul, map_smul, mul_smul, ← hom_point he φ] at h₁
  exact smul_right_injective _ hc₀ h₁

end Scalar

end Point

end UnitMorphism

/-! ### Symmetric monoidal structures -/

open UnitMorphism

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {k : Type v} [Field k]
  (hP : SegalDiagram (hoDiagram A)) {V : hoCat (A.obj (1 : ℕ)) ⥤ ModuleCat.{v} k}
  (hV : ∀ (p : hoCat (A.obj (0 : ℕ))) (X : hoCat (A.obj (1 : ℕ))), Function.Surjective
    fun f : (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj p ⟶ X => V.map f)
include hP hV

/-- A functor to vector spaces that sends the unit to a line and is full on the morphisms out of the
unit is symmetric monoidal if it sends tensor products to tensor products. -/
theorem exists_hoTensorStructure_of_full
    (hu : ∀ p : hoCat (A.obj (0 : ℕ)),
      Nonempty (V.obj ((hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj p) ≅
        𝟙_ (ModuleCat.{v} k)))
    (τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ V).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ V) ⋙ tensor (ModuleCat.{v} k) ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ V) :
    ∃ S : HoTensorStructure A V, S.tensorIso = τ := by
  let p : hoCat (A.obj (0 : ℕ)) := hP.lift Fin.elim0
  obtain ⟨e, he⟩ := exists_isIdempotentUnit (P := hoDiagram A) (p := p) τ (hu p).some.symm
  have ht : ∀ {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      {W : hoCat (A.obj (m : ℕ))} (φ : unitOver (P := hoDiagram A) p m ⟶ W),
      (HoTensorStructure.tensorIsoAt A τ f ha hb hc W).hom.hom
        (point (P := hoDiagram A) e a φ ⊗ₜ[k] point (P := hoDiagram A) e b φ) =
          point (P := hoDiagram A) e c φ := fun f _ _ _ ha hb hc _ φ =>
    map_hom_point (P := hoDiagram A) he f ha hb hc φ
  refine ⟨⟨τ, unitNatIso hP e, fun T => ?_, fun T => ?_, fun X => ?_⟩, rfl⟩
  · refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => ?_
    obtain ⟨φ, hφ⟩ := exists_point (P := hoDiagram A) (e := e) hP (hV p) (W := T)
      (Fin.cons x (Fin.cons y (Fin.cons z fun i => i.elim0)))
    obtain rfl := hφ 0
    obtain rfl := hφ 1
    obtain rfl := hφ 2
    have h₁ := ht (SegalGamma.ofFun ![0, 1, 2]) (a := SegalGamma.segalMorphism 3 1)
      (b := SegalGamma.segalMorphism 3 2) (c := SegalGamma.ofFun ![0, 1, 1])
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    have h₂ := ht (SegalGamma.ofFun ![1, 2, 2]) (a := SegalGamma.segalMorphism 3 0)
      (b := SegalGamma.ofFun ![0, 1, 1]) (c := SegalGamma.ofFun ![1, 1, 1])
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    have h₃ := ht (SegalGamma.ofFun ![1, 2, 0]) (a := SegalGamma.segalMorphism 3 0)
      (b := SegalGamma.segalMorphism 3 1) (c := SegalGamma.ofFun ![1, 1, 0])
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    have h₄ := ht (SegalGamma.ofFun ![1, 1, 2]) (a := SegalGamma.ofFun ![1, 1, 0])
      (b := SegalGamma.segalMorphism 3 2) (c := SegalGamma.ofFun ![1, 1, 1])
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    exact ((congrArg (fun v => (HoTensorStructure.tensorIsoAt A τ _ _ _ _ T).hom.hom
      (point (P := hoDiagram A) e _ φ ⊗ₜ[k] v)) h₁).trans h₂).trans
        ((congrArg (fun v => (HoTensorStructure.tensorIsoAt A τ _ _ _ _ T).hom.hom
          (v ⊗ₜ[k] point (P := hoDiagram A) e _ φ)) h₃).trans h₄).symm
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    obtain ⟨φ, hφ⟩ := exists_point (P := hoDiagram A) (e := e) hP (hV p) (W := T)
      (Fin.cons x (Fin.cons y fun i => i.elim0))
    obtain rfl := hφ 0
    obtain rfl := hφ 1
    have h₁ := ht (SegalGamma.ofFun ![2, 1]) (a := SegalGamma.segalMorphism 2 1)
      (b := SegalGamma.segalMorphism 2 0) (c := SegalGamma.ofFun ![1, 1])
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    have h₂ := hom_point (P := hoDiagram A) he φ
    exact h₁.trans h₂.symm
  · refine ModuleCat.MonoidalCategory.tensor_ext fun t x => ?_
    obtain ⟨φ, hφ⟩ := hV p X (e.inv ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (t • x)))
    have hx : (V.map φ).hom (e.hom.hom (1 : k)) = t • x :=
      (congrArg (fun g => g.hom (e.hom.hom (1 : k))) hφ).trans
        ((congrArg (LinearMap.toSpanSingleton k _ (t • x))
          (e.toLinearEquiv.symm_apply_apply (1 : k))).trans (one_smul k _))
    have h₁ := ht (SegalGamma.ofFun ![2])
      (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _) (c := 𝟙 _)
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide)) φ
    have h₂ := unitNatIso_point (P := hoDiagram A) (e := e) hP (SegalGamma.ofFun (m' := 0) ![0]) φ
    have h₃ := point_id (P := hoDiagram A) (e := e) φ hx
      (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((hoDiagram A).map_id (1 : ℕ))) X).symm
    have h₄ : (t ⊗ₜ[k] x : k ⊗[k] V.obj X) = (1 : k) ⊗ₜ[k] (t • x) := by
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    have h₅ : (V.map (hoGammaIdIso A X).hom).hom
        (point (P := hoDiagram A) e (@CategoryStruct.id SegalGamma _ (1 : ℕ)) φ) = t • x :=
      (congrArg (V.map (hoGammaIdIso A X).hom).hom h₃.symm).trans
        ((V.mapIso (hoGammaIdIso A X)).toLinearEquiv.apply_symm_apply (t • x))
    refine (congrArg _ h₄).trans (Eq.trans ?_ (congrArg _ h₄.symm))
    refine ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans (one_smul k _)).trans
      (h₅.symm.trans (congrArg (V.map (hoGammaIdIso A X).hom).hom (h₁.symm.trans ?_)))
    exact (congrArg₂ (fun u v => (HoTensorStructure.tensorIsoAt A τ _ _ _ _ X).hom.hom (u ⊗ₜ[k] v))
      h₂ h₃).symm

omit hV in
/-- The vector of the unit is its own square in every symmetric monoidal structure. -/
theorem HoTensorStructure.isIdempotentUnit (S : HoTensorStructure A V) (p : hoCat (A.obj (0 : ℕ))) :
    IsIdempotentUnit (P := hoDiagram A) (S.unitIso.app p) S.tensorIso := by
  let X : hoCat (A.obj (1 : ℕ)) := unitOver (P := hoDiagram A) p 1
  have h := congrArg (fun g => g.hom ((1 : k) ⊗ₜ[k] (S.unitIso.hom.app p).hom (1 : k)))
    (S.unitality X)
  refine isIdempotentUnit_of_neutral (P := hoDiagram A) hP S.unitIso (SegalGamma.ofFun ![2])
    (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.hom_ext (by decide))
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((hoDiagram A).map_id (1 : ℕ))) X).symm ?_
  exact ((V.mapIso (hoGammaIdIso A X)).toLinearEquiv.symm_apply_apply _).symm.trans
    (congrArg (V.map (hoGammaIdIso A X).inv).hom
      (h.symm.trans ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans (one_smul k _))))

/-- The structure of a symmetric monoidal functor is unique up to a scalar: multiplication by it is
an isomorphism of symmetric monoidal functors. -/
theorem exists_smul_eq (S S' : HoTensorStructure A V) :
    ∃ c : k, c ≠ 0 ∧ (∀ T, c • S'.tensorIso.hom.app T = S.tensorIso.hom.app T) ∧
      ∀ p, S'.unitIso.hom.app p = c • S.unitIso.hom.app p := by
  let p : hoCat (A.obj (0 : ℕ)) := hP.lift Fin.elim0
  let e : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver (P := hoDiagram A) p 1) := S.unitIso.app p
  let e' : 𝟙_ (ModuleCat.{v} k) ≅ V.obj (unitOver (P := hoDiagram A) p 1) := S'.unitIso.app p
  let c : k := e.toLinearEquiv.symm (e'.toLinearEquiv (1 : k))
  have hc : e'.hom.hom (1 : k) = c • e.hom.hom (1 : k) :=
    (e.toLinearEquiv.apply_symm_apply (e'.toLinearEquiv (1 : k))).symm.trans
      ((congrArg e.toLinearEquiv (mul_one c).symm).trans (map_smul e.toLinearEquiv c (1 : k)))
  refine ⟨c, fun h => one_ne_zero (α := k) (e'.toLinearEquiv.injective ?_), fun T => ?_,
    fun q => ?_⟩
  · exact (hc.trans ((congrArg (· • e.hom.hom (1 : k)) h).trans (zero_smul k _))).trans
      (map_zero _).symm
  · exact smul_hom_app_eq (P := hoDiagram A) hc hP (hV p) (S.isIdempotentUnit hP p)
      (S'.isIdempotentUnit hP p) T
  · exact (unitNatIso_app (P := hoDiagram A) hP S'.unitIso q).symm.trans
      ((unitNatIso_app_eq_smul (P := hoDiagram A) hc hP q).trans
        (congrArg (c • ·) (unitNatIso_app (P := hoDiagram A) hP S.unitIso q)))

end FurtherNotions
