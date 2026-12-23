/-
Extension of scalars of the duality data of a commutative separable Frobenius algebra.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChangeFrobenius

/-!
# Extension of scalars of the dual of a Frobenius algebra

Let `K` be a commutative algebra over a commutative ring `k` and `A` a commutative `k`-algebra with
a Frobenius form.  The evaluation and the coevaluation of the self-dual algebra `K ⊗ A` are the
extensions of those of `A`, up to the constraints of extension of scalars, and these two comparisons
are mates.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule SplitAlgebraDual

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 400000

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (A : Type u) [CommRing A] [Algebra k A]

/-- The evaluation of `K ⊗ A` is the extension of that of `A`. -/
theorem ev_isHom : IsHom (multEv K (K ⊗[k] A)).str
    (((functor k K).map (multEv k A)).str.restrict (chiEquiv K (of k A) (of k A)).toAlgHom
      (AlgHom.op (unitEquiv k K).toAlgHom)) (LinearEquiv.refl K (K ⊗[k] A)).toLinearMap :=
  ⟨fun p x => LinearMap.congr_fun₂
    (f := (multEv K (K ⊗[k] A)).str.lsmul.toLinearMap)
    (g := ((functor k K).map (multEv k A)).str.lsmul.toLinearMap ∘ₗ
      (chiEquiv K (of k A) (of k A)).toLinearMap)
    (ext_one_tmul₂ K fun a b => ext_one_tmul K fun x => by
      show ((1 : K) ⊗ₜ[k] a * (1 : K) ⊗ₜ[k] b) * (1 : K) ⊗ₜ[k] x =
        (1 * 1 * 1 : K) ⊗ₜ[k] (a * b * x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]) p x,
    fun r x => LinearMap.congr_fun₂
    (f := (multEv K (K ⊗[k] A)).str.rsmul.toLinearMap ∘ₗ (opLinearEquiv K).toLinearMap)
    (g := ((functor k K).map (multEv k A)).str.rsmul.toLinearMap ∘ₗ (opLinearEquiv K).toLinearMap ∘ₗ
      (unitEquiv k K).toLinearMap)
    (LinearMap.ext_ring <| ext_one_tmul K fun x => by
      show (1 : K) ⊗ₜ[k] x * algebraMap K (K ⊗[k] A) 1 =
        (1 * 1 : K) ⊗ₜ[k] (x * algebraMap k A 1)
      rw [map_one, map_one, mul_one, mul_one, mul_one]) r.unop x⟩

/-- The coevaluation of `K ⊗ A` is the extension of that of `A`. -/
theorem coev_isHom : IsHom (multCoev K (K ⊗[k] A)).str
    (((functor k K).map (multCoev k A)).str.restrict (unitEquiv k K).toAlgHom
      (AlgHom.op (chiEquiv K (of k A) (of k A)).toAlgHom))
        (LinearEquiv.refl K (K ⊗[k] A)).toLinearMap :=
  ⟨fun r x => LinearMap.congr_fun₂
    (f := (multCoev K (K ⊗[k] A)).str.lsmul.toLinearMap)
    (g := ((functor k K).map (multCoev k A)).str.lsmul.toLinearMap ∘ₗ
      (unitEquiv k K).toLinearMap)
    (LinearMap.ext_ring <| ext_one_tmul K fun x => by
      show algebraMap K (K ⊗[k] A) 1 * (1 : K) ⊗ₜ[k] x =
        (1 * 1 : K) ⊗ₜ[k] (algebraMap k A 1 * x)
      rw [map_one, map_one, mul_one, one_mul, one_mul]) r x,
    fun p x => LinearMap.congr_fun₂
    (f := (multCoev K (K ⊗[k] A)).str.rsmul.toLinearMap ∘ₗ (opLinearEquiv K).toLinearMap)
    (g := ((functor k K).map (multCoev k A)).str.rsmul.toLinearMap ∘ₗ
      (opLinearEquiv K).toLinearMap ∘ₗ (chiEquiv K (of k A) (of k A)).toLinearMap)
    (ext_one_tmul₂ K fun a b => ext_one_tmul K fun x => by
      show (1 : K) ⊗ₜ[k] x * ((1 : K) ⊗ₜ[k] a * (1 : K) ⊗ₜ[k] b) =
        (1 * 1 * 1 : K) ⊗ₜ[k] (x * (a * b))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_assoc]) p.unop x⟩

/-- The evaluation of a self-dual commutative algebra, typed by the tensor product of objects. -/
abbrev evA (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    (tensorAssociator k).tensorObj (of k A) (of k A) ⟶ (tensorUnit k).unit :=
  multEv k A

/-- The coevaluation of a self-dual commutative algebra, typed by the tensor product of objects. -/
abbrev coevA (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    (tensorUnit k).unit ⟶ (tensorAssociator k).tensorObj (of k A) (of k A) :=
  multCoev k A

/-- The evaluation of the self-dual algebra `K ⊗ A`, typed by extension of scalars. -/
abbrev evK : (tensorAssociator K).tensorObj ((functor k K).obj (of k A))
    ((functor k K).obj (of k A)) ⟶ (tensorUnit K).unit :=
  multEv K (K ⊗[k] A)

/-- The coevaluation of the self-dual algebra `K ⊗ A`, typed by extension of scalars. -/
abbrev coevK : (tensorUnit K).unit ⟶ (tensorAssociator K).tensorObj
    ((functor k K).obj (of k A)) ((functor k K).obj (of k A)) :=
  multCoev K (K ⊗[k] A)

/-- The comparison of the evaluations. -/
def evIso : evK K A ≫ unitApp k K ≅ chiApp K (of k A) (of k A) ≫ (functor k K).map (evA k A) :=
  squareIso (ev_isHom K A)

/-- The comparison of the coevaluations. -/
def coevIso : coevK K A ≫ chiApp K (of k A) (of k A) ≅
    unitApp k K ≫ (functor k K).map (coevA k A) :=
  squareIso (coev_isHom K A)

section Mate

variable {B : Type*} [Bicategory B] {a b c d : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
  {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- A mate is characterised by its compatibility with the two counits. -/
theorem mateEquiv_eq_of_counit (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (σ : g ≫ l₂ ⟶ l₁ ≫ h)
    (τ : r₁ ≫ g ⟶ h ≫ r₂)
    (e : τ ▷ l₂ ≫ (α_ h r₂ l₂).hom ≫ h ◁ adj₂.counit ≫ (ρ_ h).hom =
      (α_ r₁ g l₂).hom ≫ r₁ ◁ σ ≫ (α_ r₁ l₁ h).inv ≫ adj₁.counit ▷ h ≫ (λ_ h).hom) :
    mateEquiv adj₁ adj₂ σ = τ := by
  refine adj₂.homEquiv₂.symm.injective (Eq.trans ?_ e.symm)
  have e' : mateEquiv adj₁ adj₂ σ = adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ σ) := by
    rw [mateEquiv_apply', Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply]
    bicategory
  rw [e', Equiv.symm_apply_apply, Adjunction.homEquiv₁_apply]

end Mate

/-- Two 2-cells out of `(coev ≫ χ) ≫ K ⊗ ev` that agree at the elements
`((1 ⊗ a) ⊗ 1) ⊗ (1 ⊗ b)` are equal. -/
theorem ext_coev_ev {R : (tensorUnit K).unit ⟶ (functor k K).obj (tensorUnit k).unit}
    {η θ : (coevK K A ≫ chiApp K (of k A) (of k A)) ≫ (functor k K).map (evA k A) ⟶ R}
    (h : ∀ a b : A,
      η (tmul (coevK K A ≫ chiApp K (of k A) (of k A)).str ((functor k K).map (evA k A)).str
        (tmul (coevK K A).str (chiApp K (of k A) (of k A)).str ((1 : K) ⊗ₜ[k] a)
          (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A))) ((1 : K) ⊗ₜ[k] b)) =
      θ (tmul (coevK K A ≫ chiApp K (of k A) (of k A)).str ((functor k K).map (evA k A)).str
        (tmul (coevK K A).str (chiApp K (of k A) (of k A)).str ((1 : K) ⊗ₜ[k] a)
          (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A))) ((1 : K) ⊗ₜ[k] b))) : η = θ := by
  refine hom₂_ext₃ fun x (y : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) z => ?_
  have hy : tmul (coevK K A).str (chiApp K (of k A) (of k A)).str x y =
      tmul (coevK K A).str (chiApp K (of k A) (of k A)).str ((coevK K A).str.rsmul (op y) x)
        (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)) :=
    (congrArg (tmul (coevK K A).str (chiApp K (of k A) (of k A)).str x) (mul_one y).symm).trans
      (tmul_rsmul (s := (coevK K A).str) (t := (chiApp K (of k A) (of k A)).str) y x
        (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A))).symm
  rw [hy]
  exact LinearMap.congr_fun₂
    (f := ((tmul (coevK K A ≫ chiApp K (of k A) (of k A)).str
        ((functor k K).map (evA k A)).str).comp
      ((tmul (coevK K A).str (chiApp K (of k A) (of k A)).str).flip
        (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)))).compr₂ η.toLinearMap)
    (g := ((tmul (coevK K A ≫ chiApp K (of k A) (of k A)).str
        ((functor k K).map (evA k A)).str).comp
      ((tmul (coevK K A).str (chiApp K (of k A) (of k A)).str).flip
        (1 : (K ⊗[k] A) ⊗[K] (K ⊗[k] A)))).compr₂ θ.toLinearMap)
    (ext_one_tmul K fun a => ext_one_tmul K fun b => h a b) _ z

variable {A}

/-- The adjunction of the evaluation and the coevaluation of `K ⊗ A`. -/
def adjK (F : FrobeniusForm k A) : Bicategory.Adjunction (evK (k := k) K A) (coevK (k := k) K A) :=
  (frobeniusForm K F).evAdjunction

/-- The adjunction of the evaluation and the coevaluation of `A`. -/
def adjA (F : FrobeniusForm k A) : Bicategory.Adjunction (evA k A) (coevA k A) :=
  F.evAdjunction

/-- The comparisons of the evaluations and of the coevaluations are mates. -/
theorem mateEquiv_evIso (F : FrobeniusForm k A) :
    mateEquiv (adjK K F) ((functor k K).mapAdjunction (adjA F)) (evIso K A).inv =
      (coevIso K A).hom := by
  refine mateEquiv_eq_of_counit _ _ _ _ (ext_coev_ev K A fun a b => ?_)
  let : Based (coevA k A) := ⟨a⟩
  let : Based (evA k A) := ⟨b⟩
  let : Based (coevK (k := k) K A) := ⟨(1 : K) ⊗ₜ[k] a⟩
  let : Based (evK (k := k) K A) := ⟨(1 : K) ⊗ₜ[k] b⟩
  have : Preserves (coevIso (k := k) K A).hom := Preserves.squareIso
    (l := coevK (k := k) K A) (m := (functor k K).map (coevA k A)) (coev_isHom K A) rfl
  have : Preserves (evIso (k := k) K A).hom := Preserves.squareIso
    (l := evK (k := k) K A) (m := (functor k K).map (evA k A)) (ev_isHom K A) rfl
  have h₁ := Preserves.map_base (η := (coevIso (k := k) K A).hom ▷ (functor k K).map (evA k A) ≫
    (α_ (unitApp k K) ((functor k K).map (coevA k A)) ((functor k K).map (evA k A))).hom)
  have h₂ := Preserves.map_base (η := (α_ (coevK (k := k) K A) (chiApp K (of k A) (of k A))
    ((functor k K).map (evA k A))).hom ≫ coevK (k := k) K A ◁ (evIso (k := k) K A).inv ≫
      (α_ (coevK (k := k) K A) (evK (k := k) K A) (unitApp k K)).inv)
  refine (congrArg (unitApp k K ◁ ((functor k K).mapAdjunction (adjA F)).counit ≫
    (ρ_ (unitApp k K)).hom) h₁).trans (Eq.trans ?_ (congrArg ((adjK K F).counit ▷ unitApp k K ≫
      (λ_ (unitApp k K)).hom) h₂).symm)
  show (1 : K) * (F.form (a * b) • (1 * 1 : K)) =
    form K F.form ((1 : K) ⊗ₜ[k] a * (1 : K) ⊗ₜ[k] b) * 1
  rw [Algebra.TensorProduct.tmul_mul_tmul, form_tmul, one_mul, mul_one, mul_one]

end FurtherTheory.MoritaBaseChange
