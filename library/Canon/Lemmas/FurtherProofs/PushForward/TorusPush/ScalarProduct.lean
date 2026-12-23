/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.FurtherProofs.PushForward.ThomHom

/-!
# Exterior products of scalar classes as exterior multiplication

A function on `X × Y` that vanishes at infinity is one on `Y` with values in the functions on `X`.
The exterior product of a class over `X` and one over `Y` becomes the class over `X` multiplied by
the class of scalar functions on the one-point compactification of `Y`.

## Main definitions

* `KTheory.CompactOperatorBundle.scalarCurry`: functions on a product as functions with values in
  functions.

## Main results

* `KTheory.CompactOperatorBundle.k0Map_of_isProduct`: exterior products with a scalar class.
* `KTheory.CompactOperatorBundle.k0Map_scalarCurry_of_isProduct`: the untwisted case.
-/

noncomputable section

open Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory

/-- Equivariant maps with `f'' ∘ f' ∘ f = k' ∘ k` give such maps of equivariant `K_0`. -/
theorem k0_map_pentagon {G R S S' T U : Type*} [Group G] [TopologicalSpace G]
    [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring S'] [Algebra ℂ S'] [Semiring T]
    [Algebra ℂ T] [Semiring U] [Algebra ℂ U] {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)}
    {τ' : G →* (S' →ₐ[ℂ] S')} {υ : G →* (T →ₐ[ℂ] T)} {ω : G →* (U →ₐ[ℂ] U)} (f : R →ₐ[ℂ] S)
    (hf : ∀ g r, f (σ g r) = τ g (f r)) (f' : S →ₐ[ℂ] T) (hf' : ∀ g r, f' (τ g r) = υ g (f' r))
    (f'' : T →ₐ[ℂ] U) (hf'' : ∀ g r, f'' (υ g r) = ω g (f'' r)) (k : R →ₐ[ℂ] S')
    (hk : ∀ g r, k (σ g r) = τ' g (k r)) (k' : S' →ₐ[ℂ] U) (hk' : ∀ g r, k' (τ' g r) = ω g (k' r))
    (he : ∀ r, f'' (f' (f r)) = k' (k r)) (x : equivariantK0 σ) :
    equivariantK0.map f'' hf'' (equivariantK0.map f' hf' (equivariantK0.map f hf x)) =
      equivariantK0.map k' hk' (equivariantK0.map k hk x) := by
  have hc : ∀ g r, f'.comp f (σ g r) = υ g (f'.comp f r) := fun g r => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, hf']
  rw [k0_map_map_eq f hf f' hf' (f'.comp f) hc fun _ => rfl]
  exact k0_map_square _ _ _ _ _ _ _ _ he x

namespace CompactOperatorBundle

open AlgAction

section slices

variable {G X Y H P V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

variable (V) in
/-- A section over the pairs as a function with values in the sections. -/
def sliceCurry :
    (τ.pullback (compFst (V := V) f)).Sections →ₙₐ[ℂ] C₀(V, (τ.pullback f).Sections) :=
  ((τ.pullback f).curry V).comp ((τ.isBundleMap_sliceFrame f).pullback isProperMap_id)

/-- The classes over the two algebras of sections with a unit adjoined agree. -/
theorem map_toNormed_eq [IsTopologicalGroup G] [CompactSpace G]
    (x : equivariantK0 τ.sectionsAction.unitAction) :
    equivariantK0.map τ.toNormed τ.toNormed_action x = τ.sectionsAction.k0ToL1 x :=
  k0_map_congr (Unitization.algHom_ext'' fun s => WithLp.ofLp_injective 1 <|
    (τ.ofLp_toNormed _).trans (by simp; rfl)) _ _ x

variable [T2Space V]

/-- The value of the map of functions of a map to functions vanishing at infinity. -/
theorem onePointHom_unitMap_inr {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] (φ : A →ₙₐ[ℂ] C₀(V, B)) (a : A) :
    onePointHom V (unitMap φ (a : Unitization ℂ A)) = extendHom V (φ a) := by
  simp [onePointHom, unitMap, Unitization.lift_apply]

/-- A section over the pairs becomes the function of its slices. -/
theorem thomValues_target (t : (τ.pullback (compFst (V := V) f)).sectionAlgebra) :
    τ.thomValues f V ((τ.scalarPairing f).targetMap (t : Unitization ℂ _)) =
      τ.sliceValues f V t := by
  refine τ.functionValues_injective f V (funext fun z => ?_)
  refine (τ.scalarAndValues_thomValues f V _ z).trans ?_
  refine (congrArg (τ.ambientValue f V z) (show ((τ.scalarPairing f (V := V)).targetMap
    (t : Unitization ℂ _)).1 = (τ.scalarPairing f).ofTarget t by
      simp [Pairing.targetMap, Unitization.lift_apply])).trans ?_
  exact τ.ambientValue_ofTarget f V t z

/-- A section over the pairs with a unit adjoined becomes the function of its slices. -/
theorem thomValues_targetMap
    (t : Unitization ℂ (τ.pullback (compFst (V := V) f)).sectionAlgebra) :
    τ.thomValues f V ((τ.scalarPairing f).targetMap t) =
      onePointHom V (unitMap (τ.sliceCurry V f) t) := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := (τ.thomValues f V).comp (τ.scalarPairing f).targetMap)
    (ψ := (onePointHom V).comp (unitMap (τ.sliceCurry V f))) fun a => ?_) t
  refine (τ.thomValues_target f a).trans ?_
  exact (onePointHom_unitMap_inr (τ.sliceCurry V f) (Sections.mk a.1 a.2)).symm

end slices

section transfer

variable {G X Y V H P Q Q' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G Y X}
  {σ : CompactOperatorBundle G Y H Q} {F₁ : Q → τ.PullbackFrames f}
  (hb₁ : IsBundleMap σ (τ.pullback f) id F₁)

/-- The normed algebra of sections of a pull-back to that of an isomorphic twisting. -/
def transferValues :
    WithLp 1 (Unitization ℂ (τ.pullback f).Sections) →ₐ[ℂ] WithLp 1 (Unitization ℂ σ.Sections) :=
  (toL1Hom σ.Sections).comp
    ((unitMap (hb₁.pullback isProperMap_id)).comp (ofL1Hom (τ.pullback f).Sections))

/-- The map of the normed algebras of sections is continuous. -/
theorem continuous_transferValues : Continuous (transferValues hb₁) :=
  continuous_toL1Hom_unitMap (hb₁.continuous_pullback isProperMap_id)

variable [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V]

variable (V) in
/-- The algebra of products for a pull-back as functions with values in the sections of an
isomorphic twisting. -/
def slicesTo : (τ.scalarPairing f (V := V)).productAlgebra →ₐ[ℂ]
    C(OnePoint V, WithLp 1 (Unitization ℂ σ.Sections)) :=
  ((transferValues hb₁).compLeftContinuous ℂ (continuous_transferValues hb₁)).comp
    (τ.thomValues f V)

variable [IsTopologicalGroup G] [CompactSpace G]

omit [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V] in
/-- The map of the normed algebras of sections commutes with the actions. -/
theorem transferValues_action (g : G) (r : WithLp 1 (Unitization ℂ (τ.pullback f).Sections)) :
    transferValues hb₁ ((τ.pullback f).sectionsAction.l1Action g r) =
      σ.sectionsAction.l1Action g (transferValues hb₁ r) :=
  congrArg (toL1Hom _) ((hb₁.isEquivariant_pullback isProperMap_id).unitMap g (WithLp.ofLp r))

omit [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V] in
/-- The sections of the pull-back with a unit adjoined map equivariantly. -/
theorem transferValues_toNormed_action (g : G)
    (r : Unitization ℂ (τ.pullback f).sectionAlgebra) :
    (transferValues hb₁).comp (τ.pullback f).toNormed ((τ.pullback f).action g r) =
      σ.sectionsAction.l1Action g ((transferValues hb₁).comp (τ.pullback f).toNormed r) :=
  (congrArg (transferValues hb₁) ((τ.pullback f).toNormed_action g r)).trans
    (transferValues_action hb₁ g _)

/-- The map from the algebra of products commutes with the actions. -/
theorem slicesTo_action (g : G) (d : (τ.scalarPairing f (V := V)).productAlgebra) :
    slicesTo V hb₁ ((τ.scalarPairing f).productAction g d) =
      onePointAction V σ.sectionsAction.l1Action σ.sectionsAction.continuous_l1Action g
        (slicesTo V hb₁ d) :=
  (congrArg ((transferValues hb₁).compLeftContinuous ℂ (continuous_transferValues hb₁))
    (τ.thomValues_action f V g d)).trans
      (compLeft_onePointAction _ _ (transferValues_action hb₁) g _)

/-- The map from the algebra of products takes products to exterior products. -/
theorem map_slicesTo_cross (x : equivariantK0 (τ.pullback f).action)
    (y : equivariantK0 (trivialTwisting G V ℂ).action) :
    equivariantK0.map (slicesTo V hb₁) (slicesTo_action hb₁)
        (equivariantK0.cross (τ.scalarPairing f).commutingMaps x y) =
      exteriorMul V σ.sectionsAction.l1Action σ.sectionsAction.continuous_l1Action
        (equivariantK0.map (scalarValues G V) scalarValues_action y)
        (equivariantK0.map ((transferValues hb₁).comp (τ.pullback f).toNormed)
          (transferValues_toNormed_action hb₁) x) :=
  map_cross_eq_exteriorMul (τ.scalarPairing f (V := V)).commutingMaps _ (slicesTo_action hb₁) _
    (transferValues_toNormed_action hb₁) (scalarValues G V) scalarValues_action
    (fun a => (congrArg ((transferValues hb₁).compLeftContinuous ℂ (continuous_transferValues hb₁))
      (τ.thomValues_left f V a)).trans rfl)
    (fun b => (congrArg ((transferValues hb₁).compLeftContinuous ℂ (continuous_transferValues hb₁))
      (τ.thomValues_right f V b)).trans
        (ContinuousMap.ext fun _ => (transferValues hb₁).commutes _)) x y

variable [T2Space Y]

omit [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V] in
/-- The map of the normed algebras of sections undoes the push-forward. -/
theorem map_transferValues_push (x : equivariantK0 σ.action) :
    equivariantK0.map ((transferValues hb₁).comp (τ.pullback f).toNormed)
      (transferValues_toNormed_action hb₁) (hb₁.push .id x) =
      equivariantK0.map σ.toNormed σ.toNormed_action x := by
  refine k0_map_map_eq _ _ _ (transferValues_toNormed_action hb₁) _ σ.toNormed_action
    (fun r => WithLp.ofLp_injective 1 ?_) x
  refine (congrArg (unitMap (hb₁.pullback isProperMap_id)) ((τ.pullback f).ofLp_toNormed _)).trans
    (Eq.trans ?_ (σ.ofLp_toNormed r).symm)
  have hs : ∀ s : σ.sectionAlgebra, hb₁.pullback isProperMap_id
      ((τ.pullback f).sectionsOf (hb₁.extendSection .id s)) = σ.sectionsOf s := fun s =>
    Sections.ext fun p => hb₁.extend_apply_map .id (σ.sectionsOf s) p
  ext
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl, hs]

variable [TopologicalSpace Q'] [MulAction G Q'] {σ' : CompactOperatorBundle G (Y × V) H Q'}
  {μ : Pairing σ (trivialTwisting G V ℂ) σ'
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V))}
  {F : Q' → τ.PullbackFrames (compFst (V := V) f)}
  (hb : IsBundleMap σ' (τ.pullback (compFst (V := V) f)) id F)
  (hF : ∀ p q, (τ.scalarPairing f).frame (F₁ p) q = F (μ.frame p q))
  {κ : σ'.Sections →ₙₐ[ℂ] C₀(V, σ.Sections)}
  (hκ : ∀ s v p, κ s v p = s (μ.frame p (unitFrame G v)))

omit [IsTopologicalGroup G] [CompactSpace G] in
include hF hκ in
/-- The slices of an extended section. -/
theorem slicesTo_targetMap (r : Unitization ℂ σ'.sectionAlgebra) :
    slicesTo V hb₁ ((τ.scalarPairing f).targetMap (sectionUnitMap (hb.extendSection .id) r)) =
      onePointHom V (unitMap κ r) := by
  refine (congrArg ((transferValues hb₁).compLeftContinuous ℂ (continuous_transferValues hb₁))
    (τ.thomValues_targetMap f _)).trans ?_
  refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
  have hs : ∀ (s : σ'.sectionAlgebra) (v : V), hb₁.pullback isProperMap_id
      (τ.sliceCurry V f (hb.extendSection .id s) v) = κ s v := fun s v => Sections.ext fun p => by
    refine Eq.trans ?_ (hκ s v p).symm
    refine (congrArg (hb.extendSection .id s).1 (hF p (unitFrame G v))).trans ?_
    exact hb.extend_apply_map .id s _
  set t := sectionUnitMap (hb.extendSection .id) r with ht
  have ht₁ : (unitMap (τ.sliceCurry V f) t).fst = (unitMap κ r).fst :=
    (fst_unitMap (τ.sliceCurry V f) t).trans (Eq.trans
      (by simp [ht, sectionUnitMap, Unitization.algebraMap_eq_inl]) (fst_unitMap κ r).symm)
  have ht₂ : ∀ v, hb₁.pullback isProperMap_id ((unitMap (τ.sliceCurry V f) t).snd v) =
      (unitMap κ r).snd v := fun v => by
    refine (congrArg (fun c => hb₁.pullback isProperMap_id (c v))
      (snd_unitMap (τ.sliceCurry V f) t)).trans (Eq.trans ?_
        (congrArg (fun c => c v) (snd_unitMap κ r)).symm)
    have ht₀ : t.snd = hb.extendSection .id r.snd := by
      simp [ht, sectionUnitMap, Unitization.algebraMap_eq_inl]
    exact (congrArg (fun s => hb₁.pullback isProperMap_id (τ.sliceCurry V f s v)) ht₀).trans
      (hs r.snd v)
  change unitMap (hb₁.pullback isProperMap_id) (WithLp.ofLp (onePointHom V
    (unitMap (τ.sliceCurry V f) t) z)) = _
  induction z using OnePoint.rec with
  | infty =>
    rw [ofLp_onePointHom_infty, ofLp_onePointHom_infty]
    ext <;> simp [ht₁]
  | coe v =>
    rw [ofLp_onePointHom_coe, ofLp_onePointHom_coe]
    ext <;> simp [ht₁, ht₂]

variable [LocallyCompactSpace V]
  (he : σ'.sectionsAction.IsEquivariant (σ.sectionsAction.zeroAtInftySpace V) κ)

include hF hκ in
/-- The slices of an extended class. -/
theorem map_slicesTo_target (z : σ'.sectionsAction.k0) :
    equivariantK0.map (slicesTo V hb₁) (slicesTo_action hb₁) (equivariantK0.map
      (τ.scalarPairing f).targetMap (τ.scalarPairing f).targetMap_action (hb.push .id z.1)) =
      σ.sectionsAction.sectionsHom V (k0Map κ he z) :=
  k0_map_pentagon (sectionUnitMap (hb.extendSection .id))
    (sectionUnitMap_action _ (hb.extendSection_translate .id)) (τ.scalarPairing f).targetMap
    (τ.scalarPairing f).targetMap_action _ (slicesTo_action hb₁) (unitMap κ)
    he.unitMap (onePointHom V) (σ.sectionsAction.onePointHom_equivariant V)
    (slicesTo_targetMap hb₁ hb hF hκ) z.1

include hb₁ hb hF hκ in
/-- **Exterior products with a scalar class are exterior multiplication**, for a pairing that is
isomorphic to the one of a pull-back with no twisting. -/
theorem k0Map_of_isProduct (hl : (τ.scalarPairing f (V := V)).left = μ.left)
    (hr : (τ.scalarPairing f (V := V)).right = μ.right) {x : σ.sectionsAction.k0}
    {y : equivariantK0 (trivialTwisting G V ℂ).action}
    (hy : equivariantK0.map (evalHom (∞ : OnePoint V))
      (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues G V) scalarValues_action y) = 0)
    {z : σ'.sectionsAction.k0} (hz : μ.IsProduct x.1 y z.1) :
    k0Map κ he z = σ.sectionsAction.thomHom hy x := by
  have hb₂ : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hz.push (μ' := τ.scalarPairing f) hb₁ hb₂ hb .id .id .id hl hr hF
    (Homeomorph.refl _).isHomeomorph fun _ => rfl
  rw [hb₂.push_eq_self _ fun _ => rfl] at h
  refine σ.sectionsAction.sectionsHom_injective V
    (Eq.trans ?_ (σ.sectionsAction.sectionsHom_thomHom hy x).symm)
  refine Eq.trans ?_ ((map_slicesTo_cross hb₁ _ y).trans (congrArg (exteriorMul V _ _ _)
    ((map_transferValues_push hb₁ x.1).trans (σ.map_toNormed_eq x.1))))
  exact (map_slicesTo_target hb₁ hb hF hκ he z).symm.trans
    (congrArg (equivariantK0.map _ (slicesTo_action hb₁)) h.map_eq_cross)

end transfer

section curry

variable (G X Y : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The frames over a point of `X` and a point of `Y`, as frames over the pair. -/
theorem isBundleMap_pairFrame : IsBundleMap ((trivialTwisting G X ℂ).prodSpace Y)
    (trivialTwisting G (X × Y) ℂ) id fun q => ((q.1.1, q.2), q.1.2) where
  continuous_map := by fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- A scalar function on a product as a function with values in the scalar functions. -/
def scalarCurry : (trivialTwisting G (X × Y) ℂ).Sections →ₙₐ[ℂ]
    C₀(Y, (trivialTwisting G X ℂ).Sections) :=
  ((trivialTwisting G X ℂ).curry Y).comp ((isBundleMap_pairFrame G X Y).pullback isProperMap_id)

variable {G X Y}

/-- The values of the function of a scalar function on a product. -/
theorem scalarCurry_apply (s : (trivialTwisting G (X × Y) ℂ).Sections) (x : X) (y : Y) :
    scalarCurry G X Y s y (unitFrame G x) = s (unitFrame G (x, y)) :=
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [LocallyCompactSpace Y]

/-- Currying a scalar function commutes with the actions. -/
theorem isEquivariant_scalarCurry : (trivialTwisting G (X × Y) ℂ).sectionsAction.IsEquivariant
    ((trivialTwisting G X ℂ).sectionsAction.zeroAtInftySpace Y) (scalarCurry G X Y) :=
  isEquivariant_curry.comp ((isBundleMap_pairFrame G X Y).isEquivariant_pullback isProperMap_id)

/-- **Exterior products of scalar classes are exterior multiplication.** -/
theorem k0Map_scalarCurry_of_isProduct [T2Space Y] [T2Space X]
    {x : (trivialTwisting G X ℂ).sectionsAction.k0}
    {y : equivariantK0 (trivialTwisting G Y ℂ).action}
    (hy : equivariantK0.map (evalHom (∞ : OnePoint Y))
      (evalInfty_onePointAction (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues G Y) scalarValues_action y) = 0)
    {z : (trivialTwisting G (X × Y) ℂ).sectionsAction.k0}
    (hz : (trivialPairing G X Y).IsProduct x.1 y z.1) :
    k0Map (scalarCurry G X Y) isEquivariant_scalarCurry z =
      (trivialTwisting G X ℂ).sectionsAction.thomHom hy x :=
  k0Map_of_isProduct (τ := trivialTwisting G X ℂ) (f := ⟨ContinuousMap.id X, fun _ _ => rfl⟩)
    (F₁ := fun p : (trivialProjectiveRep G ℂ).Frames X => ⟨(p.1, p), rfl⟩)
    (F := fun p : (trivialProjectiveRep G ℂ).Frames (X × Y) => ⟨(p.1, (p.1.1, p.2)), rfl⟩)
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨by fun_prop, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ => rfl)
    (fun _ _ _ => rfl) isEquivariant_scalarCurry rfl rfl hy hz

end curry

end CompactOperatorBundle

end KTheory
