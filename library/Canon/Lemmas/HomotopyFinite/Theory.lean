/-
The finite total homotopy theory of a target as a symmetric monoidal functor.
-/
import Canon.Lemmas.HomotopyFinite.BordismRestriction
import Canon.Lemmas.LinearAlgebra.SpanMap
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The finite total homotopy theory

Let `T` be a target whose mapping spaces from closed manifolds and from bordisms are π-finite.
A bordism acts on functions of the components of the mapping spaces of its ends by push-pull
along restriction.  This is invariant under equivalence, takes gluings to composites, cylinders to
identities, mapping cylinders to composition with a diffeomorphism and disjoint unions to tensor
products, so it is a symmetric monoidal functor; a closed manifold acts by the homotopy
cardinality of its mapping space.

## Main definitions

* `HomotopyFinite.theoryFunctor`, `HomotopyFinite.theoryBraided`: the symmetric monoidal functor.

## Main results

* `HomotopyFinite.theoryFunctor_map_mk_apply`: the value on a bordism.
* `HomotopyFinite.theoryMap_closed`: the value on a closed manifold.
-/

open DeltaGeneratedQuillen Topology Manifold CategoryTheory MonoidalCategory
open ContinuousMap (compRightContinuousMap compRightContinuousMap_apply)
open scoped unitInterval ContinuousMap TensorProduct

noncomputable section

namespace HomotopyFinite

open Unoriented Unoriented.BordismB

section Legs

variable {E A A' B B' K : Type*} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace B] [TopologicalSpace B'] [Field K] [CharZero K]

omit [CharZero K] in
/-- Push-pull along a span with composed left leg. -/
theorem pushPull_comp_left (r₀ : C(E, A)) (h : C(A, A')) (r₁ : C(E, B))
    (f : ZerothHomotopy A' → K) :
    pushPull (h.comp r₀) r₁ f = pushPull r₀ r₁ fun C => f (pi0Map h C) := by
  funext β
  refine congrArg _ (funext fun C => congrArg f ?_)
  exact (congrFun (pi0Map_comp r₀ h) _).symm

/-- Push-pull along a span whose right leg is followed by a homeomorphism. -/
theorem pushPull_comp_homeomorph {r₀ : C(E, A)} {r₁ : C(E, B)} (hr : IsSerreFibration r₁)
    (hE : HasFiniteTotalHomotopy E) (hB : HasFiniteTotalHomotopy B) (h : B ≃ₜ B')
    (f : ZerothHomotopy A → K) (y : B') :
    pushPull r₀ ((h : C(B, B')).comp r₁) f (ZerothHomotopy.mk y) =
      pushPull r₀ r₁ f (ZerothHomotopy.mk (h.symm y)) := by
  rw [pushPull_mk (isSerreFibration_comp hr (isSerreFibration_homeomorph h)) hE
    (hasFiniteTotalHomotopy_map (isPiBijective_homeomorph h) hB), pushPull_mk hr hE hB]
  refine Eq.trans ?_ (weightSum_comp_pi0Map (isPiBijective_homeomorph
    ((Homeomorph.refl E).subtype fun x => h.eq_symm_apply.symm :
      Fibre ((h : C(B, B')).comp r₁) y ≃ₜ Fibre r₁ (h.symm y))) _)
  refine congrArg _ (funext fun C => ?_)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective C
  rfl

end Legs

variable (T : Type) [TopologicalSpace T] (K : Type) [Field K] [CharZero K] {m : ℕ}

/-- The mapping spaces into `T` from closed `m`-manifolds and from bordisms between them are
π-finite. -/
structure MappingFinite (m : ℕ) : Prop where
  /-- closed manifolds -/
  closed : ∀ M : ClosedManifold m, HasFiniteTotalHomotopy C(M.carrier, T)
  /-- bordisms -/
  bordism : ∀ (M N : ClosedManifold m) (W : BordismB M N),
    HasFiniteTotalHomotopy C(W.carrier, T)

/-- The functions on the components of the mapping space of a closed manifold. -/
abbrev StateSpace (M : ClosedManifold m) : Type := ZerothHomotopy C(M.carrier, T) → K

variable {T K} (hT : MappingFinite T m) {M N P M' N' : ClosedManifold m}

/-- The linear map of a bordism: push-pull along restriction to the ends. -/
def theoryMap (W : BordismB M N) : StateSpace T K M →ₗ[K] StateSpace T K N where
  toFun := pushPull (compRightContinuousMap T (inEnd W)) (compRightContinuousMap T (outEnd W))
  map_add' := pushPull_add (isSerreFibration_restrict_outEnd T W) (hT.bordism M N W) (hT.closed N)
  map_smul' := pushPull_smul (isSerreFibration_restrict_outEnd T W) (hT.bordism M N W) (hT.closed N)

/-- The value of the linear map at the component of a map `y`. -/
theorem theoryMap_apply_mk (W : BordismB M N) (f : StateSpace T K M) (y : C(N.carrier, T)) :
    theoryMap hT W f (ZerothHomotopy.mk y) =
      weightSum (Fibre (compRightContinuousMap T (outEnd W)) y) fun C =>
        f (pi0Map (compRightContinuousMap T (inEnd W)) (pi0Map (fibreIncl (compRightContinuousMap
            T (outEnd W)) y) C)) :=
  pushPull_mk (isSerreFibration_restrict_outEnd T W) (hT.bordism M N W) (hT.closed N) f y

omit [CharZero K] in
/-- Equivalent bordisms have the same map. -/
theorem theoryMap_eq_of_equiv {W W' : BordismB M N} (h : W.Equiv W') :
    theoryMap (K := K) hT W = theoryMap hT W' := by
  obtain ⟨e, h₀, h₁⟩ := exists_equivHomeomorph T h
  exact LinearMap.ext fun f => (pushPull_congr e h₀ h₁ f).symm

/-- The cylinder is the identity. -/
theorem theoryMap_cylinder (M : ClosedManifold m) :
    theoryMap (K := K) hT (cylinder M) = LinearMap.id :=
  LinearMap.ext fun f => pushPull_cylinder T (hT.bordism M M _) (hT.closed M) f

/-- A gluing is the composite. -/
theorem theoryMap_gluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    theoryMap (K := K) hT X = theoryMap hT W₂ ∘ₗ theoryMap hT W₁ := by
  obtain ⟨e, h₀, h₁⟩ := exists_gluingHomeomorph T h
  exact LinearMap.ext fun f => pushPull_fibreProduct e h₀ h₁
    (isSerreFibration_restrict_outEnd T W₁) (isSerreFibration_restrict_outEnd T W₂)
    (isSerreFibration_restrict_outEnd T X) (hT.bordism M N W₁) (hT.closed N)
    (hT.bordism N P W₂) (hT.closed P) (hT.bordism M P X) f

variable (T K) in
/-- Composition with a map of closed manifolds. -/
def pushforward (g : C(M.carrier, N.carrier)) : StateSpace T K M →ₗ[K] StateSpace T K N :=
  LinearMap.funLeft K K (pi0Map (compRightContinuousMap T g))

open scoped ContDiff Manifold in
/-- The bordism of a diffeomorphism composes with it. -/
theorem theoryMap_ofDiffeo (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    theoryMap (K := K) hT (ofDiffeo g) = pushforward T K ⟨g, g.continuous⟩ := by
  refine LinearMap.ext fun f => funext fun β => ?_
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
  refine (pushPull_comp_homeomorph (r₀ := compRightContinuousMap T (inEnd (cylinder M)))
    (isSerreFibration_restrict_outEnd T (cylinder M)) (hT.bordism M M _) (hT.closed M)
    (g.toHomeomorph.arrowCongr (Homeomorph.refl T)) f y).trans ?_
  exact congrFun (pushPull_cylinder T (hT.bordism M M _) (hT.closed M) f) _

/-! ### Disjoint unions -/

variable (T) in
/-- The components of the mapping space of a disjoint union are pairs of components. -/
def pi0SumEquiv (M M' : ClosedManifold m) :
    ZerothHomotopy C((M.sum M').carrier, T) ≃
      ZerothHomotopy C(M.carrier, T) × ZerothHomotopy C(M'.carrier, T) :=
  (Equiv.ofBijective _ (isPiBijective_homeomorph (mappingSpaceSum M.carrier M'.carrier T)).1).trans
    (Equiv.ofBijective _ bijective_pi0Map_prod)

variable (T K) in
/-- The comparison map of a disjoint union. -/
def tensorMap (M M' : ClosedManifold m) :
    StateSpace T K M ⊗[K] StateSpace T K M' →ₗ[K] StateSpace T K (M.sum M') :=
  LinearMap.funLeft K K (pi0SumEquiv T M M') ∘ₗ LinearMap.funTensor K _ _

omit [CharZero K] in
include hT in
/-- The comparison map is bijective. -/
theorem tensorMap_bijective : Function.Bijective (tensorMap T K M M') := by
  obtain ⟨n, hn⟩ := hT.closed M'
  have := hn.finite_zerothHomotopy
  exact (LinearEquiv.funCongrLeft K K (pi0SumEquiv T M M')).bijective.comp
    LinearMap.funTensor_bijective

/-- The map of a disjoint union of bordisms is the tensor product of the maps. -/
theorem theoryMap_sum (W : BordismB M N) (W' : BordismB M' N') :
    theoryMap hT (W.sum W') ∘ₗ tensorMap T K M M' =
      tensorMap T K N N' ∘ₗ TensorProduct.map (theoryMap hT W) (theoryMap hT W') := by
  refine TensorProduct.ext' fun f f' => funext fun β => ?_
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
  obtain ⟨e, h₀, h₁⟩ := exists_sumHomeomorph T W W'
  let S : C((M.sum M').carrier, T) ≃ₜ C(M.carrier, T) × C(M'.carrier, T) :=
    mappingSpaceSum M.carrier M'.carrier T
  let S' : C((N.sum N').carrier, T) ≃ₜ C(N.carrier, T) × C(N'.carrier, T) :=
    mappingSpaceSum N.carrier N'.carrier T
  have hW := hT.bordism M N W
  have hW' := hT.bordism M' N' W'
  have hN := hT.closed N
  have hN' := hT.closed N'
  obtain ⟨a, ha⟩ := hW
  obtain ⟨a', ha'⟩ := hW'
  obtain ⟨b, hb⟩ := hN
  obtain ⟨b', hb'⟩ := hN'
  have hsum : HasFiniteTotalHomotopy (C(W.carrier, T) × C(W'.carrier, T)) :=
    ⟨max a a', isFiniteGroupoid_prod (isFiniteGroupoid_mono ha (le_max_left a a'))
      (isFiniteGroupoid_mono ha' (le_max_right a a'))⟩
  have hsum' : HasFiniteTotalHomotopy (C(N.carrier, T) × C(N'.carrier, T)) :=
    ⟨max b b', isFiniteGroupoid_prod (isFiniteGroupoid_mono hb (le_max_left b b'))
      (isFiniteGroupoid_mono hb' (le_max_right b b'))⟩
  have step := pushPull_congr e
    (r₀ := (S.symm : C(C(M.carrier, T) × C(M'.carrier, T), C((M.sum M').carrier,
        T))).comp ((compRightContinuousMap T (inEnd W)).prodMap (compRightContinuousMap T (inEnd
            W'))))
    (r₁ := (S'.symm : C(C(N.carrier, T) × C(N'.carrier, T), C((N.sum N').carrier,
        T))).comp ((compRightContinuousMap T (outEnd W)).prodMap (compRightContinuousMap T
            (outEnd W'))))
    (r₀' := compRightContinuousMap T (inEnd (W.sum W'))) (r₁' :=
        compRightContinuousMap T (outEnd (W.sum W')))
    (fun F => (S.eq_symm_apply).2 (h₀ F)) (fun F => (S'.eq_symm_apply).2 (h₁ F))
    (tensorMap T K M M' (f ⊗ₜ f'))
  refine (congrFun step _).trans ?_
  rw [pushPull_comp_left, pushPull_comp_homeomorph (isSerreFibration_prodMap
    (isSerreFibration_restrict_outEnd T W) (isSerreFibration_restrict_outEnd T W')) hsum hsum']
  refine Eq.trans ?_ ((pushPull_prod (r₀ := compRightContinuousMap T (inEnd W)) (r₀' :=
      compRightContinuousMap T (inEnd W'))
    (isSerreFibration_restrict_outEnd T W) (isSerreFibration_restrict_outEnd T W')
    ⟨a, ha⟩ ⟨b, hb⟩ ⟨a', ha'⟩ ⟨b', hb'⟩ f f' (S' y).1 (S' y).2).trans ?_)
  · refine congrArg (fun φ => pushPull _ _ φ (ZerothHomotopy.mk (S' y))) (funext fun C => ?_)
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective C
    rfl
  · rfl

variable (T K) in
/-- The unit: a scalar is the constant function on the one component of maps out of the empty
manifold. -/
def unitMap (m : ℕ) : K →ₗ[K] StateSpace T K (ClosedManifold.empty m) where
  toFun r := fun _ => r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Maps out of the empty manifold form one point. -/
instance uniqueEmptyMaps (m : ℕ) : Unique C((ClosedManifold.empty m).carrier, T) where
  default := ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩
  uniq _ := ContinuousMap.ext fun x => isEmptyElim x

omit [CharZero K] in
/-- The unit is bijective. -/
theorem unitMap_bijective : Function.Bijective (unitMap T K m) := by
  let c : ZerothHomotopy C((ClosedManifold.empty m).carrier, T) := ZerothHomotopy.mk default
  have hc : ∀ c', c' = c := fun c' => by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c'
    exact congrArg ZerothHomotopy.mk (Unique.eq_default y)
  exact ⟨fun r s h => congrFun h c, fun f => ⟨f c, funext fun c' => (congrArg f (hc c')).symm⟩⟩

/-- **Closed manifolds** act by the homotopy cardinality of their mapping space. -/
theorem theoryMap_closed (W : BordismB (ClosedManifold.empty m) (ClosedManifold.empty m))
    (f : StateSpace T K (ClosedManifold.empty m)) :
    theoryMap hT W f = (homotopyCardinality C(W.carrier, T) : K) • f := by
  funext β
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
  exact pushPull_of_contractibleSpace (isSerreFibration_restrict_outEnd T W)
    (hT.bordism _ _ W) (hT.closed _) f y y

variable (K) in
/-- **The functor.** -/
def theoryFunctor : ClosedManifold m ⥤ ModuleCat.{0} K where
  obj M := ModuleCat.of K (StateSpace T K M)
  map {M N} f := Quotient.lift (fun W : BordismB M N => ModuleCat.ofHom (theoryMap (K := K) hT W))
    (fun _ _ h => congrArg ModuleCat.ofHom (theoryMap_eq_of_equiv hT h)) f
  map_id M := by
    change ModuleCat.ofHom (theoryMap (K := K) hT (cylinder M)) = _
    rw [theoryMap_cylinder]
    rfl
  map_comp {M N P} f g := by
    obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, h⟩ := Hom.isComp_comp f g
    change Quotient.lift _ _ (Hom.comp (Hom.mk W₁) (Hom.mk W₂)) = _
    rw [← hX]
    change ModuleCat.ofHom (theoryMap (K := K) hT X) = _
    rw [theoryMap_gluing hT h]
    rfl

/-- The functor on the class of a bordism. -/
theorem theoryFunctor_map_mk (W : BordismB M N) :
    (theoryFunctor K hT).map (Hom.mk W) = ModuleCat.ofHom (theoryMap (K := K) hT W) := rfl

/-- The functor on the class of a bordism, at a function and the component of a point. -/
theorem theoryFunctor_map_mk_apply (W : BordismB M N) (f : StateSpace T K M)
    (y : C(N.carrier, T)) :
    ((theoryFunctor K hT).map (Hom.mk W)).hom f (ZerothHomotopy.mk y) =
      weightSum (Fibre (compRightContinuousMap T (outEnd W)) y) fun C =>
        f (pi0Map (compRightContinuousMap T (inEnd W)) (pi0Map (fibreIncl (compRightContinuousMap
            T (outEnd W)) y) C)) :=
  theoryMap_apply_mk hT W f y

variable (K) in
/-- The comparison isomorphism of a disjoint union. -/
def theoryμIso (M N : ClosedManifold m) :
    (theoryFunctor K hT).obj M ⊗ (theoryFunctor K hT).obj N ≅ (theoryFunctor K hT).obj (M ⊗ N) :=
  (LinearEquiv.ofBijective (tensorMap T K M N) (tensorMap_bijective hT)).toModuleIso

variable (K) in
/-- The monoidal structure of the functor. -/
def theoryCore : (theoryFunctor (m := m) K hT).CoreMonoidal where
  εIso := (LinearEquiv.ofBijective (unitMap T K m) unitMap_bijective).toModuleIso
  μIso := theoryμIso K hT
  μIso_hom_natural_left {M N} f X := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change ((theoryFunctor K hT).map (Hom.mk W : M ⟶ N) ▷ (theoryFunctor K hT).obj X) ≫
        (theoryμIso K hT N X).hom = (theoryμIso K hT M X).hom ≫
      (theoryFunctor K hT).map (Hom.mk (W.sum (cylinder X)) : M ⊗ X ⟶ N ⊗ X)
    rw [theoryFunctor_map_mk, theoryFunctor_map_mk]
    refine ModuleCat.hom_ext ?_
    have h := theoryMap_sum (K := K) hT W (cylinder X)
    rw [theoryMap_cylinder] at h
    exact h.symm
  μIso_hom_natural_right {M N} X f := by
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    change ((theoryFunctor K hT).obj X ◁ (theoryFunctor K hT).map (Hom.mk W : M ⟶ N)) ≫
        (theoryμIso K hT X N).hom = (theoryμIso K hT X M).hom ≫
      (theoryFunctor K hT).map (Hom.mk ((cylinder X).sum W) : X ⊗ M ⟶ X ⊗ N)
    rw [theoryFunctor_map_mk, theoryFunctor_map_mk]
    refine ModuleCat.hom_ext ?_
    have h := theoryMap_sum (K := K) hT (cylinder X) W
    rw [theoryMap_cylinder] at h
    exact h.symm
  associativity M N P := by
    change _ ≫ _ ≫ (theoryFunctor K hT).map (Hom.mk (ofDiffeo
      (ClosedManifold.sumAssoc M N P))) = _
    rw [theoryFunctor_map_mk, theoryMap_ofDiffeo]
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun f g h => funext fun β => ?_)
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
    exact mul_assoc _ _ _
  left_unitality M := by
    change _ = _ ≫ _ ≫ (theoryFunctor K hT).map (Hom.mk (ofDiffeo (ClosedManifold.emptySum M)))
    rw [theoryFunctor_map_mk, theoryMap_ofDiffeo]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r f => funext fun β => ?_)
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
    rfl
  right_unitality M := by
    change _ = _ ≫ _ ≫ (theoryFunctor K hT).map (Hom.mk (ofDiffeo (ClosedManifold.sumEmpty M)))
    rw [theoryFunctor_map_mk, theoryMap_ofDiffeo]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f r => funext fun β => ?_)
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
    exact mul_comm _ _

variable (K) in
/-- **The symmetric monoidal structure of the functor.** -/
@[instance_reducible]
def theoryBraided : (theoryFunctor (m := m) K hT).Braided :=
  { (theoryCore K hT).toMonoidal with
    braided := fun M N => by
      change ((theoryCore K hT).μIso M N).hom ≫ (theoryFunctor K hT).map (Hom.mk (ofDiffeo
        (ClosedManifold.sumComm M N))) = _ ≫ ((theoryCore K hT).μIso N M).hom
      rw [theoryFunctor_map_mk, theoryMap_ofDiffeo]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun f g => funext fun β => ?_)
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective β
      exact mul_comm _ _ }

end HomotopyFinite
