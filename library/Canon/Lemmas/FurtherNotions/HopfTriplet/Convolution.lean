/-
The convolution ring of maps out of a tensor product of two bialgebras.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.TensorPower
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Convolution on a tensor product of bialgebras

Let `A` and `B` be bialgebras and `X` an algebra over a commutative semiring `k`. The linear maps
`A ⊗ B → X` form a ring under convolution.  It contains the maps that come from `A` alone, those
that come from `B` alone, and the scalar-valued ones.

## Main definitions

* `FurtherNotions.onFst f`, `FurtherNotions.onSnd g`: the maps `a ⊗ b ↦ ε b • f a` and `a ⊗ b ↦ ε a • g b`.
* `FurtherNotions.scalarMap p`: a scalar-valued map, with values in `X`.

## Main results

* `FurtherNotions.onFst_mul_onSnd_tmul`, `FurtherNotions.onSnd_mul_onFst_tmul`: the two products of such
  maps are `a ⊗ b ↦ f a * g b` and `a ⊗ b ↦ g b * f a`.
* `FurtherNotions.convAlgHom f g hc`: the convolution product of two morphisms of algebras whose values
  commute is again a morphism of algebras.
-/

open TensorProduct Coalgebra WithConv

noncomputable section

namespace FurtherNotions

variable {k A B X Y : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B]
  [Bialgebra k B] [Semiring X] [Algebra k X] [Semiring Y] [Algebra k Y]

/-- The convolution product of two maps, for any expression of the coproduct as a sum. -/
theorem convMul_eq_sum {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (f g : WithConv (C →ₗ[k] X)) {ι : Type*} {c : C} {s : Finset ι} {l r : ι → C}
    (hc : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul c) : (f * g) c = ∑ i ∈ s, f (l i) * g (r i) := by
  rw [LinearMap.convMul_apply, ← hc]
  simp

/-- The coproduct of a pure tensor, for any expressions of the two coproducts as sums. -/
theorem comul_tmul_eq_sum {ι κ : Type*} {a : A} {b : B} {s : Finset ι} {l r : ι → A}
    (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) {t : Finset κ} {m n : κ → B}
    (hb : ∑ j ∈ t, m j ⊗ₜ[k] n j = comul b) :
    comul (R := k) (a ⊗ₜ[k] b) = ∑ i ∈ s, ∑ j ∈ t, (l i ⊗ₜ m j) ⊗ₜ (r i ⊗ₜ n j) := by
  rw [TensorProduct.comul_tmul, ← ha, ← hb]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  rfl

/-- The convolution product of two maps on a pure tensor, for any expressions of the two coproducts
as sums. -/
theorem convMul_tmul_eq_sum (F G : WithConv (A ⊗[k] B →ₗ[k] X)) {ι κ : Type*} {a : A} {b : B}
    {s : Finset ι} {l r : ι → A} (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a)
    {t : Finset κ} {m n : κ → B} (hb : ∑ j ∈ t, m j ⊗ₜ[k] n j = comul b) :
    (F * G) (a ⊗ₜ b) = ∑ i ∈ s, ∑ j ∈ t, F (l i ⊗ₜ m j) * G (r i ⊗ₜ n j) := by
  rw [LinearMap.convMul_apply, comul_tmul_eq_sum ha hb]
  simp

/-- The convolution product of two maps on a pure tensor. -/
theorem convMul_tmul (F G : WithConv (A ⊗[k] B →ₗ[k] X)) (a : A) (b : B) :
    (F * G) (a ⊗ₜ b) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      F ((ℛ k a).left i ⊗ₜ (ℛ k b).left j) * G ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) :=
  convMul_tmul_eq_sum F G (ℛ k a).eq (ℛ k b).eq

variable (k A B) in
/-- The projection `a ⊗ b ↦ ε b • a`, a morphism of coalgebras. -/
def fstHom : A ⊗[k] B →ₗc[k] A :=
  (Coalgebra.TensorProduct.rid k k A).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id k A) (counitCoalgHom k B))

variable (k A B) in
/-- The projection `a ⊗ b ↦ ε a • b`, a morphism of coalgebras. -/
def sndHom : A ⊗[k] B →ₗc[k] B :=
  (Coalgebra.TensorProduct.lid k B).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom k A) (CoalgHom.id k B))

/-- The first projection on a pure tensor. -/
@[simp]
theorem fstHom_tmul (a : A) (b : B) : fstHom k A B (a ⊗ₜ b) = counit (R := k) b • a := rfl

/-- The second projection on a pure tensor. -/
@[simp]
theorem sndHom_tmul (a : A) (b : B) : sndHom k A B (a ⊗ₜ b) = counit (R := k) a • b := rfl

/-- Composition with a morphism of coalgebras, as a map of convolution rings. -/
def precomp {C D : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C] [AddCommMonoid D]
    [Module k D] [Coalgebra k D] (X : Type*) [Semiring X] [Algebra k X] (h : C →ₗc[k] D) :
    WithConv (D →ₗ[k] X) →+* WithConv (C →ₗ[k] X) where
  toFun f := toConv (f.ofConv ∘ₗ h.toLinearMap)
  map_one' := by
    refine WithConv.ext (LinearMap.ext fun c => ?_)
    exact congrArg (algebraMap k X) (CoalgHomClass.counit_comp_apply h c)
  map_mul' f g := congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib f g h)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A map on the first factor, `a ⊗ b ↦ ε b • f a`. -/
def onFst (B : Type*) [Semiring B] [Bialgebra k B] :
    WithConv (A →ₗ[k] X) →+* WithConv (A ⊗[k] B →ₗ[k] X) :=
  precomp X (fstHom k A B)

/-- A map on the second factor, `a ⊗ b ↦ ε a • g b`. -/
def onSnd (A : Type*) [Semiring A] [Bialgebra k A] :
    WithConv (B →ₗ[k] X) →+* WithConv (A ⊗[k] B →ₗ[k] X) :=
  precomp X (sndHom k A B)

/-- A map on the first factor on a pure tensor. -/
@[simp]
theorem onFst_tmul (f : WithConv (A →ₗ[k] X)) (a : A) (b : B) :
    onFst B f (a ⊗ₜ b) = counit (R := k) b • f a :=
  map_smul f.ofConv _ _

/-- A map on the second factor on a pure tensor. -/
@[simp]
theorem onSnd_tmul (g : WithConv (B →ₗ[k] X)) (a : A) (b : B) :
    onSnd A g (a ⊗ₜ b) = counit (R := k) a • g b :=
  map_smul g.ofConv _ _

/-- The counit on one leg: `∑ ε b₁ • F b₂ = F b`. -/
theorem sum_counit_smul_apply {M : Type*} [AddCommMonoid M] [Module k M] (F : B →ₗ[k] M) (b : B) :
    ∑ j ∈ (ℛ k b).index, counit (R := k) ((ℛ k b).left j) • F ((ℛ k b).right j) = F b := by
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k b)]
  simp only [map_sum, map_smul]

/-- The counit on one leg: `∑ ε b₂ • F b₁ = F b`. -/
theorem sum_counit_smul_apply' {M : Type*} [AddCommMonoid M] [Module k M] (F : B →ₗ[k] M)
    (b : B) :
    ∑ j ∈ (ℛ k b).index, counit (R := k) ((ℛ k b).right j) • F ((ℛ k b).left j) = F b := by
  have h := congrArg (TensorProduct.lift ((LinearMap.lsmul k M).flip ∘ₗ F))
    (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k b))
  simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearMap.lsmul_apply, one_smul] using h

/-- The product of a map on the first and a map on the second factor. -/
theorem onFst_mul_onSnd_tmul (f : WithConv (A →ₗ[k] X)) (g : WithConv (B →ₗ[k] X)) (a : A)
    (b : B) : (onFst B f * onSnd A g) (a ⊗ₜ b) = f a * g b := by
  rw [convMul_tmul, ← sum_counit_smul_apply' f.ofConv a, ← sum_counit_smul_apply g.ofConv b,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [onFst_tmul, onSnd_tmul, smul_mul_smul_comm, mul_comm]

/-- The product of a map on the second and a map on the first factor. -/
theorem onSnd_mul_onFst_tmul (f : WithConv (A →ₗ[k] X)) (g : WithConv (B →ₗ[k] X)) (a : A)
    (b : B) : (onSnd A g * onFst B f) (a ⊗ₜ b) = g b * f a := by
  rw [convMul_tmul, ← sum_counit_smul_apply f.ofConv a, ← sum_counit_smul_apply' g.ofConv b,
    Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [onFst_tmul, onSnd_tmul, smul_mul_smul_comm, mul_comm]

/-- Maps on different factors whose values commute commute under convolution. -/
theorem onFst_mul_onSnd_comm {f : WithConv (A →ₗ[k] X)} {g : WithConv (B →ₗ[k] X)}
    (h : ∀ a b, Commute (f a) (g b)) : onFst B f * onSnd A g = onSnd A g * onFst B f := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  exact (onFst_mul_onSnd_tmul f g a b).trans ((h a b).trans (onSnd_mul_onFst_tmul f g a b).symm)

/-- Composition with a morphism of algebras, as a map of convolution rings. -/
def postcomp {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C] (φ : X →ₐ[k] Y) :
    WithConv (C →ₗ[k] X) →+* WithConv (C →ₗ[k] Y) where
  toFun f := toConv (φ.toLinearMap ∘ₗ f.ofConv)
  map_one' := WithConv.ext (LinearMap.ext fun _ => φ.commutes _)
  map_mul' f g := congrArg toConv (LinearMap.algHom_comp_convMul_distrib φ f g)
  map_zero' := WithConv.ext (LinearMap.comp_zero _)
  map_add' _ _ := WithConv.ext (LinearMap.comp_add _ _ _)

/-- The values of a map after a morphism of algebras. -/
@[simp]
theorem postcomp_apply {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (φ : X →ₐ[k] Y) (f : WithConv (C →ₗ[k] X)) (c : C) : postcomp φ f c = φ (f c) := rfl

variable (X) in
/-- A scalar-valued map, with values in the algebra `X`. -/
def scalarMap {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C] :
    WithConv (C →ₗ[k] k) →+* WithConv (C →ₗ[k] X) :=
  postcomp (Algebra.ofId k X)

/-- The values of a scalar-valued map in the algebra. -/
@[simp]
theorem scalarMap_apply {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (p : WithConv (C →ₗ[k] k)) (c : C) : scalarMap X p c = algebraMap k X (p c) := rfl

/-- A morphism of algebras keeps the scalar-valued maps. -/
theorem postcomp_scalarMap {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (φ : X →ₐ[k] Y) (p : WithConv (C →ₗ[k] k)) : postcomp φ (scalarMap X p) = scalarMap Y p :=
  WithConv.ext (LinearMap.ext fun _ => φ.commutes _)

/-- A linear map commutes with convolution by scalar-valued maps on the left. -/
theorem comp_scalarMap_mul {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (φ : X →ₗ[k] Y) (p : WithConv (C →ₗ[k] k)) (F : WithConv (C →ₗ[k] X)) :
    toConv (φ ∘ₗ (scalarMap X p * F).ofConv) = scalarMap Y p * toConv (φ ∘ₗ F.ofConv) := by
  refine WithConv.ext (LinearMap.ext fun c => ?_)
  simp only [LinearMap.comp_apply]
  rw [(ℛ k c).convMul_apply, (ℛ k c).convMul_apply]
  simp [← Algebra.smul_def]

/-- A linear map commutes with convolution by scalar-valued maps on the right. -/
theorem comp_mul_scalarMap {C : Type*} [AddCommMonoid C] [Module k C] [Coalgebra k C]
    (φ : X →ₗ[k] Y) (p : WithConv (C →ₗ[k] k)) (F : WithConv (C →ₗ[k] X)) :
    toConv (φ ∘ₗ (F * scalarMap X p).ofConv) = toConv (φ ∘ₗ F.ofConv) * scalarMap Y p := by
  refine WithConv.ext (LinearMap.ext fun c => ?_)
  simp only [LinearMap.comp_apply]
  rw [(ℛ k c).convMul_apply, (ℛ k c).convMul_apply]
  simp [← Algebra.commutes, ← Algebra.smul_def]

/-- The convolution product of two morphisms of algebras whose values commute, which is again a
morphism of algebras. -/
def convAlgHom (f g : A →ₐ[k] X) (hc : ∀ a b, Commute (f a) (g b)) : A →ₐ[k] X :=
  (Algebra.TensorProduct.lift f g hc).comp (Bialgebra.comulAlgHom k A)

/-- Over a commutative ring this is `GarsideBaxter.FiniteGeneration.convPair`. -/
theorem convAlgHom_eq_convPair {k A X : Type*} [CommRing k] [Ring A] [Bialgebra k A] [Ring X]
    [Algebra k X] (f g : A →ₐ[k] X) (hc : ∀ a b, Commute (f a) (g b)) :
    convAlgHom f g hc = GarsideBaxter.FiniteGeneration.convPair f g hc := rfl

/-- The morphism of algebras is the convolution product of the two maps. -/
theorem toConv_convAlgHom (f g : A →ₐ[k] X) (hc : ∀ a b, Commute (f a) (g b)) :
    toConv (convAlgHom f g hc).toLinearMap = toConv f.toLinearMap * toConv g.toLinearMap := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  change Algebra.TensorProduct.lift f g hc (comul a) =
    LinearMap.mul' k X (TensorProduct.map f.toLinearMap g.toLinearMap (comul a))
  generalize comul (R := k) a = t
  induction t with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The convolution product of two morphisms, for any expression of the coproduct as a sum. -/
theorem convAlgHom_apply (f g : A →ₐ[k] X) (hc : ∀ a b, Commute (f a) (g b)) {ι : Type*} {a : A}
    {s : Finset ι} {l r : ι → A} (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a) :
    convAlgHom f g hc a = ∑ i ∈ s, f (l i) * g (r i) :=
  (congrArg (fun F : WithConv (A →ₗ[k] X) => F a) (toConv_convAlgHom f g hc)).trans
    (convMul_eq_sum _ _ ha)

/-- An element that commutes with the values of two maps commutes with those of their
convolution product. -/
theorem commute_convAlgHom {f g : A →ₐ[k] X} {hc : ∀ a b, Commute (f a) (g b)} {x : X}
    (hf : ∀ a, Commute (f a) x) (hg : ∀ a, Commute (g a) x) (a : A) :
    Commute (convAlgHom f g hc a) x := by
  change Commute (Algebra.TensorProduct.lift f g hc (comul a)) x
  rw [← (ℛ k a).eq, map_sum]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  rw [Algebra.TensorProduct.lift_tmul]
  exact (hf _).mul_left (hg _)

end FurtherNotions
