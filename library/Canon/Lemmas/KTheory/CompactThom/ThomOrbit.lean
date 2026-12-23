/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ThomProduct

/-!
# Induction from a subgroup and the Thom isomorphism

Let a compact group act on a compact space with one orbit and a continuous choice of elements that
move a point to the others.  Functions on this space with values in an algebra then have the
equivariant `K_0` of the algebra for the stabiliser.  So the Thom isomorphism for the group gives
that for the stabiliser.

## Main definitions

* `KTheory.AlgAction.exchange`: the exchange of the arguments of iterated functions.
* `KTheory.AlgAction.restrictValues`: the change of group and values.

## Main results

* `KTheory.AlgAction.isInducedMap_orbitEval`: the value at a point is an induced map.
* `KTheory.SpinorModule.thomHom_bijective_of_orbit`: the Thom isomorphism for the stabiliser.
-/

noncomputable section

open Matrix Topology
open ZeroAtInftyContinuousMap (mapValues)
open scoped ZeroAtInfty

namespace KTheory.AlgAction

variable {H G X : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction H X]
  [ContinuousSMul H X] {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] (α : AlgAction H A) {φ : G →* H} (hφ : Continuous φ) {x₀ : X}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The value at a fixed point of a subgroup is equivariant. -/
theorem isEquivariant_orbitEval (hφx : ∀ g, φ g • x₀ = x₀) :
    ((α.zeroAtInftySpace X).comap φ hφ).IsEquivariant (α.comap φ hφ)
      (ZeroAtInftyContinuousMap.evalHom x₀) := fun g f => by
  show α.toFun (φ g) (f ((φ g)⁻¹ • x₀)) = α.toFun (φ g) (f x₀)
  rw [← map_inv, hφx]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the transforms of a matrix of functions. -/
theorem twist_zeroAtInftySpace_apply {m n : ℕ} (π' : H →* Matrix (Fin m) (Fin m) ℂ)
    (π : H →* Matrix (Fin n) (Fin n) ℂ) (h : H) (a : Matrix (Fin m) (Fin n) C₀(X, A)) (x : X) :
    ((α.zeroAtInftySpace X).twist π' π h a).map (fun f => f x) =
      α.twist π' π h (a.map fun f => f (h⁻¹ • x)) := by
  ext i j
  have hs := fun (t : Finset (Fin m)) (F : Fin m → C₀(X, A)) =>
    map_sum (ZeroAtInftyContinuousMap.evalHom x) F t
  have hs' := fun (t : Finset (Fin n)) (F : Fin n → C₀(X, A)) =>
    map_sum (ZeroAtInftyContinuousMap.evalHom x) F t
  simp only [ZeroAtInftyContinuousMap.evalHom_apply] at hs hs'
  rw [Matrix.map_apply, twist_apply, twist_apply, hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hs']
  rfl

/-- **The value at a point of an orbit is an induced map.** -/
theorem isInducedMap_orbitEval (hφx : ∀ g, φ g • x₀ = x₀)
    (hst : ∀ h : H, h • x₀ = x₀ → h ∈ Set.range φ) {s : X → H} (hs : Continuous s)
    (hsx : ∀ x, s x • x₀ = x) :
    IsInducedMap (α.zeroAtInftySpace X).unitAction (α.comap φ hφ).unitAction φ
      (unitMap (ZeroAtInftyContinuousMap.evalHom x₀)) (Unitization.fstHom ℂ _)
      (Unitization.fstHom ℂ _) := by
  refine isInducedMap_of_twist (α.isEquivariant_orbitEval hφ hφx) fun m n π' π hπ' hπ u hu => ?_
  have hfix : ∀ h h' : H, h • x₀ = h' • x₀ → α.twist π' π h u = α.twist π' π h' u :=
    fun h h' hh => by
    obtain ⟨g, hg⟩ := hst (h'⁻¹ * h) (by rw [mul_smul, hh, inv_smul_smul])
    have h1 : α.twist π' π (φ g) u = u := by
      refine Eq.trans ?_ (hu g)
      ext i j
      simp [twist_apply, AlgAction.comap]
    conv_rhs => rw [← h1]
    rw [twist_twist, hg, mul_inv_cancel_left]
  let a : Matrix (Fin m) (Fin n) C₀(X, A) := fun i j =>
    { toFun := fun x => α.twist π' π (s x) u i j
      continuous_toFun := by
        simp only [twist_apply]
        exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
          (((hπ'.comp hs).matrix_elem i k).mul ((hπ.comp hs.inv).matrix_elem l j)).smul
            (α.continuous.comp (hs.prodMk continuous_const))
      zero_at_infty' := by
        rw [Filter.cocompact_eq_bot]
        exact Filter.tendsto_bot }
  have ha : ∀ x, a.map (fun f => f x) = α.twist π' π (s x) u := fun x => rfl
  have hmat : ∀ b b' : Matrix (Fin m) (Fin n) C₀(X, A),
      (∀ x, b.map (fun f => f x) = b'.map fun f => f x) → b = b' := fun b b' h =>
    Matrix.ext fun i j => ZeroAtInftyContinuousMap.ext fun x => congrFun (congrFun (h x) i) j
  refine ⟨a, ⟨fun h => hmat _ _ fun x => ?_, ?_⟩, fun b hb => hmat _ _ fun x => ?_⟩
  · rw [twist_zeroAtInftySpace_apply, ha, ha, twist_twist]
    exact hfix _ _ (by rw [mul_smul, hsx, hsx, smul_inv_smul])
  · refine (ha x₀).trans ((hfix (s x₀) 1 (by rw [hsx, one_smul])).trans ?_)
    ext i j
    simp [twist_apply, α.map_one, Matrix.one_apply]
  · rw [ha, ← hb.1 (s x), twist_zeroAtInftySpace_apply]
    refine congrArg _ ?_
    rw [inv_smul_eq_iff.2 (hsx x).symm]
    exact hb.2

section exchange

variable (X A Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The exchange of the arguments of iterated functions vanishing at infinity. -/
def exchange : C₀(X, C₀(Y, A)) →ₙₐ[ℂ] C₀(Y, C₀(X, A)) :=
  curryZeroAtInfty.comp ((ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
    (Homeomorph.prodComm Y X).toCocompactMap).comp uncurryZeroAtInfty)

end exchange

section descent

variable [IsTopologicalGroup G] {V : Type*} [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] [MulAction H V] [ContinuousSMul H V] [MulAction G V] [ContinuousSMul G V]
  (hV : ∀ (g : G) (v : V), g • v = φ g • v) {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] {β : AlgAction H B} {γ : AlgAction G A}
  {f : B →ₙₐ[ℂ] A} (hf : (β.comap φ hφ).IsEquivariant γ f) (hc : Continuous f)
  {b : equivariantK0 (onePointAction V (1 : H →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (OnePoint.infty : OnePoint V))
    (evalInfty_onePointAction (1 : H →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

/-- The change of group and algebra for functions that vanish at infinity. -/
def restrictValues : (β.zeroAtInftySpace V).k0 →+ (γ.zeroAtInftySpace V).k0 :=
  (k0Map (mapValues V f hc) (hf.mapValuesSpace hc)).comp
    ((k0Map (NonUnitalAlgHom.id ℂ _) (β.isEquivariant_id_comap hφ hV)).comp
      ((β.zeroAtInftySpace V).k0Restrict φ hφ))

/-- Exterior multiplication descends along a change of group and algebra that is bijective. -/
theorem thomHom_bijective_of_restrictValues
    (h₁ : Function.Bijective fun y => k0Map f hf (β.k0Restrict φ hφ y))
    (h₂ : Function.Bijective (restrictValues hφ hV hf hc))
    (h : Function.Bijective (β.thomHom hb)) :
    Function.Bijective (γ.thomHom (map_infty_restrictScalarFun hφ hV hb)) := by
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂.comp h using 1
  funext y
  rw [Function.comp_apply, Function.comp_apply, thomHom_k0Map _ hf hc,
    ← β.thomHom_k0Restrict hφ hV hb]
  rfl

omit [T2Space V] in
/-- The change of group and algebra is bijective for the value at a point of an orbit. -/
theorem restrictValues_orbitEval_bijective (hφx : ∀ g, φ g • x₀ = x₀)
    (hst : ∀ h : H, h • x₀ = x₀ → h ∈ Set.range φ) {s : X → H} (hs : Continuous s)
    (hsx : ∀ x, s x • x₀ = x) [CompactSpace H] [CompactSpace G] [CompleteSpace A]
    (hsum : HasRestrictedSummands φ) :
    Function.Bijective (restrictValues hφ hV (α.isEquivariant_orbitEval hφ hφx)
      (ZeroAtInftyContinuousMap.continuous_evalHom x₀)) := by
  let σ : ((α.zeroAtInftySpace X).zeroAtInftySpace V).k0 ≃+
      ((α.zeroAtInftySpace V).zeroAtInftySpace X).k0 :=
    k0Equiv (exchange V A X) (exchange X A V) (fun h F => by ext x v; rfl)
      (fun h F => by ext x v; rfl) (fun F => by ext x v; rfl) fun F => by ext x v; rfl
  let ι : ((α.zeroAtInftySpace V).comap φ hφ).k0 ≃+ ((α.comap φ hφ).zeroAtInftySpace V).k0 :=
    k0Equiv (NonUnitalAlgHom.id ℂ _) (NonUnitalAlgHom.id ℂ _) (α.isEquivariant_id_comap hφ hV)
      (fun g F => (α.isEquivariant_id_comap hφ hV g F).symm) (fun _ => rfl) fun _ => rfl
  have h := ι.bijective.comp ((k0Map_k0Restrict_bijective hφ
    ((α.zeroAtInftySpace V).isEquivariant_orbitEval hφ hφx)
    ((α.zeroAtInftySpace V).isInducedMap_orbitEval hφ hφx hst hs hsx) hsum).comp σ.bijective)
  convert h using 1
  funext x
  refine (k0Map_k0Map _ _ _).trans (Eq.symm ?_)
  refine (congrArg (fun w => ι (k0Map _ _ w)) (k0Restrict_k0Map φ hφ _ x)).trans
    ((congrArg ι (k0Map_k0Map _ _ _)).trans ((k0Map_k0Map _ _ _).trans ?_))
  exact k0Map_congr _ _ (fun F => rfl) _

end descent

end KTheory.AlgAction

namespace KTheory.SpinorModule

variable {H G X V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [MulAction H X] [ContinuousSMul H X] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] [MulAction H V] [ContinuousSMul H V]
  [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule H V q) {φ : G →* H}
  (hφ : Continuous φ) (hV : ∀ (g : G) (v : V), g • v = φ g • v) {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
  (α : AlgAction H A)

/-- **The Thom isomorphism of a stabiliser** follows from that of the group for functions on the
orbit. -/
theorem thomHom_bijective_of_orbit {x₀ : X} (hφx : ∀ g, φ g • x₀ = x₀)
    (hst : ∀ h : H, h • x₀ = x₀ → h ∈ Set.range φ) {s : X → H} (hs : Continuous s)
    (hsx : ∀ x, s x • x₀ = x) (hsum : HasRestrictedSummands φ)
    (h : Function.Bijective (S.thomHom (α.zeroAtInftySpace X))) :
    Function.Bijective ((S.comap φ hφ hV).thomHom (α.comap φ hφ)) := by
  have h₁ := AlgAction.k0Map_k0Restrict_bijective hφ (α.isEquivariant_orbitEval hφ hφx)
    (α.isInducedMap_orbitEval hφ hφx hst hs hsx) hsum
  have h₂ := α.restrictValues_orbitEval_bijective hφ hV hφx hst hs hsx hsum
  have h' := AlgAction.thomHom_bijective_of_restrictValues hφ hV _ _ S.map_infty_scalarThomClass
    h₁ h₂ h
  have key : ∀ b b', b = b' → ∀ hb hb', Function.Bijective ((α.comap φ hφ).thomHom (V := V)
      (b := b) hb) → Function.Bijective ((α.comap φ hφ).thomHom (V := V) (b := b') hb') := by
    rintro _ _ rfl _ _ h
    exact h
  exact key _ _ (S.restrictScalarFun_scalarThomClass φ hφ hV) _ _ h'

end KTheory.SpinorModule

end
