/-
Complexifications of homomorphisms and of products of compact groups.
-/
import Canon.Lie.Complexification
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Complexifications of homomorphisms and of products

A continuous homomorphism of groups extends to the complexifications, and the complexification of a
finite product of groups is the product of the complexifications.

## Main results

* `FurtherProofs.CompactFactors.exists_bialgHom`: homomorphisms.
* `FurtherProofs.CompactFactors.existsUnique_algHom`: products.
-/

open HopfAlgebra Set TensorProduct WithConv

/-- Elements of a tensor product are separated by pure tensors of separating families of forms. -/
theorem TensorProduct.ext_of_forall_map {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {S T : Type*} {φ : S → V →ₗ[k] k} {ψ : T → W →ₗ[k] k}
    (hφ : Function.Injective fun v s => φ s v) (hψ : Function.Injective fun w t => ψ t w)
    {z z' : V ⊗[k] W} (h : ∀ s t, LinearMap.mul' k k (TensorProduct.map (φ s) (ψ t) z) =
      LinearMap.mul' k k (TensorProduct.map (φ s) (ψ t) z')) : z = z' := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have h₁ (s : S) (t : T) (x : V ⊗[k] W) : LinearMap.mul' k k (TensorProduct.map (φ s) (ψ t) x) =
      φ s (TensorProduct.rid k V ((ψ t).lTensor V x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ (t : T) (x : V ⊗[k] W) (i) : ψ t (TensorProduct.equivFinsuppOfBasisLeft b x i) =
      b.repr (TensorProduct.rid k V ((ψ t).lTensor V x)) i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
      simp [Finsupp.mapRange_apply, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i =>
    hψ (funext fun t => ?_))
  simp only [h₂]
  exact congrArg (fun v => b.repr v i) (hφ (funext fun s => by simp only [← h₁, h]))

namespace FurtherProofs.CompactFactors

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {κ : K →* WithConv (B →ₐ[ℂ] ℂ)}

/-- A representative function along a homomorphism is representative. -/
theorem isRepresentativeFunction_comp {u : K → ℂ} (hu : IsRepresentativeFunction u) {q : G →* K}
    (hq : Continuous q) : IsRepresentativeFunction (u ∘ q) := by
  refine ⟨hu.1.comp hq, ?_⟩
  have := hu.2
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (range fun g : K =>
    fun x : K => u (x * g))).map (LinearMap.funLeft ℂ ℂ q)) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨q g, rfl⟩, funext fun x => congrArg u (map_mul q x g).symm⟩

/-- A continuous homomorphism extends to the complexifications. -/
theorem exists_bialgHom (hι : IsComplexification ι) (hκ : IsComplexification κ) {q : G →* K}
    (hq : Continuous q) :
    ∃ f : B →ₐc[ℂ] A, ∀ g x, (ι g).ofConv (f x) = (κ (q g)).ofConv x := by
  have (x : B) : ∃ a : A, ∀ g, (ι g).ofConv a = (κ (q g)).ofConv x := by
    obtain ⟨a, ha⟩ := hι.range_eq.superset
      (isRepresentativeFunction_comp (hκ.range_eq.subset ⟨x, rfl⟩) hq)
    exact ⟨a, congrFun ha⟩
  choose f hf using this
  have hi {a b : A} (h : ∀ g, (ι g).ofConv a = (ι g).ofConv b) : a = b := hι.injective (funext h)
  let F : B →ₐ[ℂ] A :=
    { toFun := f
      map_one' := hi fun g => by simp [hf]
      map_mul' := fun x y => hi fun g => by simp [hf]
      map_zero' := hi fun g => by simp [hf]
      map_add' := fun x y => hi fun g => by simp [hf]
      commutes' := fun c => hi fun g => by simp [hf] }
  refine ⟨.ofAlgHom F (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_), fun g x => hf x g⟩
  · have h := hf x 1
    rw [map_one, map_one, map_one] at h
    exact h
  · refine TensorProduct.ext_of_forall_map (φ := fun g => (ι g).ofConv.toLinearMap)
      (ψ := fun g => (ι g).ofConv.toLinearMap) hι.injective hι.injective fun g g' => ?_
    have h := hf x (g * g')
    rw [map_mul, map_mul, map_mul] at h
    refine Eq.trans ?_ h.symm
    have h' (z : B ⊗[ℂ] B) : LinearMap.mul' ℂ ℂ (TensorProduct.map (ι g).ofConv.toLinearMap
        (ι g').ofConv.toLinearMap (Algebra.TensorProduct.map F F z)) = LinearMap.mul' ℂ ℂ
          (TensorProduct.map (κ (q g)).ofConv.toLinearMap (κ (q g')).ofConv.toLinearMap z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact congrArg₂ (· * ·) (hf x g) (hf y g')
      | add z w hz hw => simp only [map_add, hz, hw]
    exact h' _

section Convolution

variable {k A B R R' : Type*} [CommRing k] [CommRing A] [Bialgebra k A] [CommRing B] [Bialgebra k B]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Points with values in `R` as points with values in `R'`. -/
def pointMap (v : R →ₐ[k] R') : WithConv (A →ₐ[k] R) →* WithConv (A →ₐ[k] R') where
  toFun x := toConv (v.comp x.ofConv)
  map_one' := ofConv_injective (AlgHom.ext fun _ => v.commutes _)
  map_mul' x y := congrArg toConv (AlgHom.comp_convMul_distrib v x y)

/-- The images of points under a homomorphism. -/
def pointComap (f : B →ₐc[k] A) : WithConv (A →ₐ[k] R) →* WithConv (B →ₐ[k] R) where
  toFun x := toConv (x.ofConv.comp f)
  map_one' := ofConv_injective
    (AlgHom.ext fun b => congrArg _ (CoalgHomClass.counit_comp_apply f b))
  map_mul' x y := congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib x y f)

end Convolution

/-- An element of a finite product is the product of its components. -/
theorem prod_map_mulSingle {J : Type*} [DecidableEq J] {K : J → Type*} [∀ j, Monoid (K j)]
    {l : List J} (hl : l.Nodup) (hJ : ∀ j, j ∈ l) (x : ∀ j, K j) :
    (l.map fun j => Pi.mulSingle j (x j)).prod = x := by
  funext i
  calc (l.map fun j => Pi.mulSingle j (x j)).prod i
      = (l.map fun j => Pi.mulSingle j (x j) i).prod := by
        refine (map_list_prod (Pi.evalMonoidHom K i) _).trans ?_
        rw [List.map_map]
        rfl
    _ = Pi.mulSingle i (x i) i ^ l.count i :=
        List.prod_map_eq_pow_single i _ fun j hj _ => Pi.mulSingle_eq_of_ne hj.symm _
    _ = x i := by rw [List.count_eq_one_of_mem hl (hJ i), pow_one, Pi.mulSingle_eq_same]

/-- The complexification of a finite product of groups is the product of their complexifications. -/
theorem existsUnique_algHom {J : Type*} [Finite J] {K : J → Type*} [∀ j, Group (K j)]
    [∀ j, TopologicalSpace (K j)] {B : J → Type*} [∀ j, CommRing (B j)] [∀ j, HopfAlgebra ℂ (B j)]
    {κ : ∀ j, K j →* WithConv (B j →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    (hκ : ∀ j, IsComplexification (κ j)) (e : G ≃ₜ* ∀ j, K j) {f : ∀ j, B j →ₐ[ℂ] A}
    (hf : ∀ j g x, (ι g).ofConv (f j x) = (κ j (e g j)).ofConv x)
    {R : Type*} [CommRing R] [Algebra ℂ R] (u : ∀ j, B j →ₐ[ℂ] R) :
    ∃! v : A →ₐ[ℂ] R, ∀ j, v.comp (f j) = u j := by
  classical
  have := Fintype.ofFinite J
  have hi {a b : A} (h : ∀ g, (ι g).ofConv a = (ι g).ofConv b) : a = b := hι.injective (funext h)
  choose F hF using fun j => exists_bialgHom hι (hκ j) (q := (Pi.evalMonoidHom K j).comp
    e.toMulEquiv.toMonoidHom) ((continuous_apply j).comp e.continuous)
  obtain rfl : (fun j => (F j : B j →ₐ[ℂ] A)) = f := funext fun j => AlgHom.ext fun x =>
    hi fun g => (hF j g x).trans (hf j g x).symm
  choose r hr using fun j => exists_bialgHom (hκ j) hι (q := e.symm.toMulEquiv.toMonoidHom.comp
    (MonoidHom.mulSingle K j)) (e.symm.continuous.comp (continuous_mulSingle j))
  let l := (Finset.univ : Finset J).toList
  let P (w : ∀ j, B j →ₐ[ℂ] R) : WithConv (A →ₐ[ℂ] R) :=
    (l.map fun j => pointComap (r j) (toConv (w j))).prod
  have hid : (l.map fun j => pointComap (r j) (toConv (F j : B j →ₐ[ℂ] A))).prod =
      toConv (AlgHom.id ℂ A) := by
    refine ofConv_injective (AlgHom.ext fun a => hi fun g => ?_)
    have h (j) : pointMap (ι g).ofConv (pointComap (r j) (toConv (F j : B j →ₐ[ℂ] A))) =
        (ι.comp e.symm.toMulEquiv.toMonoidHom) (Pi.mulSingle j (e g j)) :=
      ofConv_injective (AlgHom.ext fun a => (hF j g _).trans (hr j _ a))
    have h' : pointMap (ι g).ofConv
        (l.map fun j => pointComap (r j) (toConv (F j : B j →ₐ[ℂ] A))).prod = ι g := by
      rw [← List.prod_map_hom]
      refine (congrArg List.prod (List.map_congr_left fun j _ => h j)).trans ?_
      refine (List.prod_map_hom l (fun j => Pi.mulSingle j (e g j)) _).trans ?_
      rw [prod_map_mulSingle (Finset.nodup_toList _) fun j => by simp]
      exact congrArg ι (e.symm_apply_apply g)
    exact DFunLike.congr_fun (congrArg ofConv h') a
  have hv (v : A →ₐ[ℂ] R) : toConv v = P fun j => v.comp (F j) :=
    (congrArg (pointMap v) hid.symm).trans (List.prod_map_hom _ _ _).symm
  have hrF (i j k x) : (κ j k).ofConv (r j (F i x)) = (κ i (Pi.mulSingle j k i)).ofConv x := by
    rw [hr, hF]
    exact congrArg (fun k => (κ i (k i)).ofConv x) (e.apply_symm_apply _)
  refine ⟨(P u).ofConv, fun i => ?_, fun v h => toConv_injective ((hv v).trans ?_)⟩
  · have h : pointComap (F i) (P u) = toConv (u i) := by
      refine (List.prod_map_hom _ _ _).symm.trans ?_
      rw [List.prod_map_eq_pow_single i _ fun j hj _ => ?_,
        List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp), pow_one]
      · refine ofConv_injective (AlgHom.ext fun x => congrArg (u i) ?_)
        exact (hκ i).injective (funext fun k => (hrF i i k x).trans
          (congrArg (fun k => (κ i k).ofConv x) (Pi.mulSingle_eq_same i k)))
      · have h (x) : r j (F i x) = algebraMap ℂ (B j) (Coalgebra.counit x) := by
          refine (hκ j).injective (funext fun k => (hrF i j k x).trans ?_)
          rw [Pi.mulSingle_eq_of_ne hj.symm, map_one]
          exact ((κ j k).ofConv.commutes _).symm
        exact ofConv_injective (AlgHom.ext fun x => (congrArg (u j) (h x)).trans ((u j).commutes _))
    exact congrArg ofConv h
  · exact congrArg P (funext h)

end FurtherProofs.CompactFactors
