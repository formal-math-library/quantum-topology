/-
Vanishing of 1-morphisms into the unit object that have adjoints.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# 1-morphisms into the unit object with a right adjoint

A 1-morphism `F : A → vect k` with a right adjoint is detected by linear functors into
finite-dimensional vector spaces, namely by the counit. So an infinite field extension of `k`
that acts on the unit of `A` forces `F` to be zero, and a tensor category with such an action
on a nonzero unit has no duality whose evaluation has a right adjoint.

* `HigherFusion.BimodCatC.Composite.isZero_obj_of_forall_isZero`: vanishing is seen on pure
  tensors.
* `HigherFusion.BimodCatC.Adjunction.isZero_of_isZero_counit`
* `HigherFusion.BimodCatC.Adjunction.isZero_of_infinite_extension`
* `HigherFusion.TensorCatC.Duality.isZero_of_infinite_extension`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace BimodCatC

variable {A B C : TensorCatC k}

/-- A right exact linear functor out of a composite vanishes as soon as it vanishes on pure
tensors. -/
theorem Composite.isZero_obj_of_forall_isZero {M : BimodCatC k A B} {N : BimodCatC k B C}
    {P : BimodCatC k A C} (c : Composite M N P) {L : Type (w + 1)} [Category.{w} L]
    [Preadditive L] [Linear k L] [HasFiniteColimits L] {G : P.carrier ⥤ L}
    (hG : IsRightExactLinear k G)
    (h : ∀ n m, IsZero (G.obj ((c.functor.functor.obj n).obj m))) (p : P.carrier) :
    IsZero (G.obj p) := by
  have := c.isRelativeDeligneKellyProduct.isEquivalence L
  let G' : (rightExactLinear k P.carrier L).FullSubcategory := ⟨G, hG⟩
  let z : G' ⟶ G' := ObjectProperty.homMk (0 : G ⟶ G)
  have hz : 𝟙 G' = z := (c.functor.postcompFunctor L).map_injective (by
    apply BalancedFunctor.Hom.ext
    ext n m
    exact (h n m).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun t : G' ⟶ G' => t.hom.app p) hz

/-- If the counit of `F ⊣ G` vanishes on pure tensors, then `F` is zero. -/
theorem Adjunction.isZero_of_isZero_counit {F : BimodCatC k A B} {G : BimodCatC k B A}
    (adj : Adjunction F G)
    (h : ∀ f g, IsZero (adj.counit.toFunctor.obj ((adj.compFG.functor.functor.obj f).obj g)))
    (m : F.carrier) : IsZero m := by
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, -, -, -, -, ⟨e, -⟩, ⟨φ⟩⟩ := adj.left_zigzag
  have hε := adj.compFG.isZero_obj_of_forall_isZero adj.counit.isRightExactLinear h
  have h2 : ∀ y : Y.carrier, IsZero (h₂.toFunctor.obj y) :=
    cY.isZero_obj_of_forall_isZero h₂.isRightExactLinear fun q f => by
      refine IsZero.of_iso ?_ (e q f)
      have := (F.leftAction_bilinear.2 f).1
      exact ((MonoidalLeftAction.curriedAction B.carrier F.carrier).flip.obj f).map_isZero (hε q)
  exact (h2 _).of_iso
    { hom := φ.inv.1.app m
      inv := φ.hom.1.app m
      hom_inv_id := congrArg (fun t => t.1.app m) φ.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app m) φ.hom_inv_id }

/-- A 1-morphism into the unit object with a right adjoint is zero if every linear functor from
it to finite-dimensional vector spaces is zero. -/
theorem Adjunction.isZero_of_forall_linear_functor {F : BimodCatC k A (TensorCatC.vect k)}
    {G : BimodCatC k (TensorCatC.vect k) A} (adj : Adjunction F G)
    (h : ∀ (Φ : F.carrier ⥤ FGModuleCat.{w} k) [Φ.Additive] [Φ.Linear k] (m : F.carrier),
      IsZero (Φ.obj m))
    (m : F.carrier) : IsZero m := by
  refine adj.isZero_of_isZero_counit (fun f g => ?_) m
  let u : adj.FG.carrier ⥤ FGModuleCat.{w} k := adj.counit.toFunctor
  have : u.Additive := adj.counit.isRightExactLinear.1
  have : u.Linear k := adj.counit.isRightExactLinear.2.1
  obtain ⟨_, _, -⟩ := adj.compFG.functor.isRightExactBilinear.2 g
  exact h (adj.compFG.functor.functor.flip.obj g ⋙ u) f

/-- If an infinite field extension of `k` acts on an object isomorphic to the unit of `A`, then
a 1-morphism `A → vect k` with a right adjoint is zero. -/
theorem Adjunction.isZero_of_infinite_extension {F : BimodCatC k A (TensorCatC.vect k)}
    {G : BimodCatC k (TensorCatC.vect k) A} (adj : Adjunction F G) {K : Type w} [Field K]
    [Algebra k K] (hK : ¬ Module.Finite k K) {a : A.carrier} (e : a ≅ 𝟙_ A.carrier)
    (ρ : K →ₐ[k] End a) (m : F.carrier) : IsZero m := by
  refine adj.isZero_of_forall_linear_functor (fun Φ _ _ n => ?_) m
  let act := (MonoidalRightAction.curriedAction A.carrier F.carrier).flip.obj n
  obtain ⟨_, _, -⟩ := F.rightAction_bilinear.2 n
  let H : A.carrier ⥤ FGModuleCat.{w} k := act ⋙ Φ
  let i : act.obj a ≅ n := act.mapIso e ≪≫ ρᵣ n
  refine IsZero.of_iso ?_ (Φ.mapIso i).symm
  change IsZero (H.obj a)
  by_contra hz
  let ψ : K →ₐ[k] End (H.obj a) := AlgHom.ofLinearMap ((H.mapLinearMap k).comp ρ.toLinearMap)
    (by change H.map (ρ 1) = 𝟙 _; rw [map_one]; exact H.map_id a)
    (fun x y => by
      change H.map (ρ (x * y)) = H.map (ρ y) ≫ H.map (ρ x)
      rw [map_mul, End.mul_def, H.map_comp])
  have : Nontrivial (End (H.obj a)) :=
    ⟨⟨1, 0, fun h1 => hz ((IsZero.iff_id_eq_zero _).2 h1)⟩⟩
  have : Module.Finite k (End (H.obj a)) :=
    inferInstanceAs (Module.Finite k (H.obj a ⟶ H.obj a))
  exact hK (Module.Finite.of_injective ψ.toLinearMap ψ.toRingHom.injective)

end BimodCatC

namespace TensorCatC

variable {A A' : TensorCatC k}

/-- A duality with zero evaluation is a duality of a zero tensor category. -/
theorem Duality.isZero_of_isZero_ev (d : Duality A A') (h : ∀ m : d.ev.carrier, IsZero m)
    (X : A.carrier) : IsZero X := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨eJ⟩, ⟨c⟩, ⟨eqv⟩⟩ := d.zigzag
  have hJ : ∀ j : J.carrier, IsZero j := fun j => by
    have : HasFiniteBiproducts J.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
    have := hasBinaryBiproducts_of_finite_biproducts J.carrier
    have hid : rexFunctors k J.carrier J.carrier (𝟭 _) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    have h0 := natTrans_ext_of_isDeligneKellyProduct eJ.isDeligneKellyProduct hid hid
      (η := 𝟙 (𝟭 J.carrier)) (η' := 0) fun m n => by
        have := (eJ.isDeligneKellyProduct.rexBifunctor.2 n).1
        exact ((eJ.functor.flip.obj n).map_isZero (h m)).eq_of_src _ _
    exact (IsZero.iff_id_eq_zero j).2 (congrArg (fun t => t.app j) h0)
  have hZ : ∀ z : Z.carrier, IsZero z := fun z =>
    c.isZero_obj_of_forall_isZero isRightExactLinear_id (fun j i => by
      have := (c.functor.isRightExactBilinear.2 i).1
      exact (c.functor.functor.flip.obj i).map_isZero (hJ j)) z
  have := eqv.hom.isRightExactLinear.1
  exact (eqv.hom.toFunctor.map_isZero (hZ (eqv.inv.toFunctor.obj X))).of_iso
    { hom := eqv.counit.inv.1.app X
      inv := eqv.counit.hom.1.app X
      hom_inv_id := congrArg (fun t => t.1.app X) eqv.counit.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app X) eqv.counit.hom_inv_id }

/-- If an infinite field extension of `k` acts on the unit of `A` and the evaluation of a
duality of `A` has a right adjoint, then `A` is zero. -/
theorem Duality.isZero_of_infinite_extension (d : Duality A A')
    {G : BimodCatC k (vect k) d.prod} (adj : BimodCatC.Adjunction d.ev G) {K : Type w} [Field K]
    [Algebra k K] (hK : ¬ Module.Finite k K) (ρ : K →ₐ[k] End (𝟙_ A.carrier))
    (X : A.carrier) : IsZero X := by
  let H : A.carrier ⥤ d.prod.carrier :=
    (Functor.curry.obj d.prodPresentation.functor).flip.obj (𝟙_ A'.carrier)
  obtain ⟨_, _, -⟩ := d.prodPresentation.isDeligneKellyProduct.rexBifunctor.2 (𝟙_ A'.carrier)
  let σ : K →ₐ[k] End (H.obj (𝟙_ A.carrier)) :=
    AlgHom.ofLinearMap ((H.mapLinearMap k).comp ρ.toLinearMap)
      (by change H.map (ρ 1) = 𝟙 _; rw [map_one]; exact H.map_id _)
      (fun x y => by
        change H.map (ρ (x * y)) = H.map (ρ y) ≫ H.map (ρ x)
        rw [map_mul, End.mul_def, H.map_comp])
  exact d.isZero_of_isZero_ev
    (adj.isZero_of_infinite_extension hK
      (Functor.Monoidal.εIso d.prodPresentation.functor).symm σ) X

end TensorCatC

end HigherFusion
