/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Product
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableMultiple
import Canon.Lemmas.FurtherProofs.PushForward.PowerPush
import Canon.Lemmas.FurtherProofs.PushForward.UnitClass

/-!
# The first power of a twisting

The first exterior power of a twisting of a group acting on itself is a multiple of the twisting by
one of a point, for the diagonal in the first power of the group.  So the push-forward of the Thom
class of one circle comes from that along the tube around the unit, and is zero at an element of a
torus only if this is.

## Main results

* `KTheory.CompactOperatorBundle.IsStablePush.of_mul`: push-forwards in multiples of a multiple.
* `FurtherProofs.PushForward.exists_isStablePush_unitTube`: from one circle to the unit.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Multiples of a class that is zero at `t` are zero at `t`. -/
theorem IsZeroAlong.zsmul {A G Z H Q : Type*} [Group A] [IsMulCommutative A] [TopologicalSpace A]
    [Group G] [TopologicalSpace G] [TopologicalSpace Z] [T2Space Z] [MulAction G Z]
    [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G Z H Q}
    {φ : A →ₜ* G} {t : A} {f : equivariantK0 (1 : A →* (ℂ →ₐ[ℂ] ℂ))} {z : equivariantK0 τ.action}
    (h : τ.IsZeroAlong φ t f z) (m : ℤ) : τ.IsZeroAlong φ t f (m • z) := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, (map_zsmul ((repAct e).comp (((τ.along φ).pullbackK0 (fixedInclusion t)
    (isProperMap_fixedInclusion t)).comp ((repAct f).comp (τ.alongK0 φ)))) m z).trans
      ((congrArg (m • ·) h).trans (smul_zero m))⟩

section stable

variable {G W X H P P' Q₀ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q₀] [MulAction G Q₀] {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle G X H P'}
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q₀}

/-- **A class is a push-forward in a multiple** if a multiple of it is. -/
theorem IsStablePush.of_mul {J : EquivariantMap G W X} {hJ : IsOpenEmbedding J.1} {u z}
    (ν : Pairing τ σ₀ τ' EquivariantMap.fst) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    {z' : equivariantK0 τ'.action} (hz' : ν.IsProduct z c₀ z') (h : τ'.IsStablePush hJ u z') :
    τ.IsStablePush hJ u z := by
  obtain ⟨Q₁, _, _, σ₁, c₁, Q, i₁, i₂, τ'', ν₁, D, z'', hc₁, hz'', hD⟩ := h
  have hf : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z (WithTrivialAction G PUnit.{1})).isHomeomorph
  obtain ⟨Q₂, i₃, i₄, σ₂, ⟨κ⟩⟩ := exists_pairing_of_tensor σ₀ σ₁ ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hf
  obtain ⟨ν', hν'⟩ := Pairing.exists_isAssociated (g' := EquivariantMap.fst) ν ν₁ κ hf
    fun _ _ _ => rfl
  obtain ⟨c₂, hc, hc₂⟩ := κ.exists_isProduct_one hf hc₀ hc₁
  exact ⟨Q₂, i₃, i₄, σ₂, c₂, Q, i₁, i₂, τ'', ν', D, z'', hc₂, .assoc hν' hf hz' hc hz'', hD⟩

/-- Push-forwards of classes that agree up to a sign agree up to this sign. -/
theorem IsStablePush.of_eq_smul [T2Space W] {J : EquivariantMap G W X} {hJ : IsOpenEmbedding J.1}
    {u u' z} (h : τ.IsStablePush hJ u z) {η : ℤˣ} (hu : u = (η : ℤ) • u') :
    τ.IsStablePush hJ u' ((η : ℤ) • z) := by
  have h' := h.zsmul (η : ℤ)
  rwa [hu, smul_smul, Int.units_coe_mul_self, one_smul] at h'

end stable

end KTheory.CompactOperatorBundle

namespace KTheory

open ConjugationTwisting LieAlgebra.IsKilling

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The Thom class of the power of one circle** is that of the circle, up to a sign. -/
theorem exists_scalarPull_thomClass_diagonal
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
    [ContinuousSMul G V] {q : V → ℝ} {q' : (Fin 1 → V) → ℝ} (S₁ : SpinorModule G V q)
    (S : SpinorModule (Fin 1 → G) (Fin 1 → V) q') {v : V → Fin 1 → V} (hv : IsProperMap v)
    (hvg : ∀ (g : G) w, v (g • w) = (diagonalHom G 1).toMonoidHom g • v w) (h : ∀ w i, v w i = w) :
    ∃ η : ℤˣ, scalarPull (map_continuous (diagonalHom G 1)) hv hvg S.thomClass =
      (η : ℤ) • S₁.thomClass := by
  let p : (Fin 1 → G) →ₜ* G := factorHom G 0
  let e : Along p V ≃ₜ (Fin 1 → V) := (Homeomorph.funUnique (Fin 1) V).symm
  let k : EquivariantMap (Fin 1 → G) (Along p V) (Fin 1 → V) :=
    ⟨⟨e, e.continuous⟩, fun g w => funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl⟩
  let k' : EquivariantMap (Fin 1 → G) (Fin 1 → V) (Along p V) :=
    ⟨⟨e.symm, e.symm.continuous⟩, fun g w => rfl⟩
  have hk : IsHomeomorph k.1 := e.isHomeomorph
  let u := scalarPull (ψ := MonoidHom.id (Fin 1 → G)) continuous_id
    hk.isClosedEmbedding.isProperMap k.2 S.thomClass
  have hu : IsFreeGenerator u := .of_scalarPush (e := k) (e' := k') hk.isOpenEmbedding
    e.symm.isHomeomorph.isOpenEmbedding e.symm_apply_apply
      ((scalarPush_scalarPull hk S.thomClass).symm ▸ isFreeGenerator_thomClass hG S)
  obtain ⟨η, hη⟩ := hu.exists_eq_smul (fun _ _ => eq_repOne_or_neg_pi hG)
    (isFreeGenerator_thomClass hG (S₁.along p))
  have hp : IsProperMap (Along.mk p : V → Along p V) := isProperMap_id
  let D : ScalarK (Fin 1 → G) (Along p V) →+ ScalarK G V :=
    scalarPull (ψ := (diagonalHom G 1).toMonoidHom) (map_continuous (diagonalHom G 1)) hp
      fun _ _ => rfl
  have h₁ : D (S₁.along p).thomClass = S₁.thomClass := by
    rw [← S₁.scalarPull_thomClass p]
    exact (scalarPull_scalarPull (W := Along p V) _ _ _ _ hp _ (ω := MonoidHom.id G) continuous_id
      (y := (id : V → V)) isProperMap_id (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _).trans
        (scalarPull_id _ _ (fun _ => rfl) _)
  refine ⟨η, (scalarPull_scalarPull (W := Along p V) _ _ _ _ hp _ _ hv hvg (fun _ => rfl)
    (fun w => funext fun i => h w i) S.thomClass).symm.trans ((congrArg D hη).trans ?_)⟩
  rw [map_zsmul, h₁]

end KTheory

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}

variable (G d) in
/-- The circle as a power of one. -/
def oneCircle : EquivariantMap G (Suspended G (Conjugation G) d)
    (Along (diagonalHom G 1) (CirclePower G d 1)) :=
  ⟨⟨fun x => Along.mk _ fun _ => x, continuous_pi fun _ => continuous_id⟩, fun _ _ => rfl⟩

variable {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- The first power of a twisting is a multiple of it. -/
theorem exists_pairing_oneCircle (T : PowerSystem τ d) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q),
      Nonempty (Pairing (τ.suspension d) σ
        (((T.twisting 1).along (diagonalHom G 1)).pullback (oneCircle G d))
          EquivariantMap.fst) := by
  let φ : G →ₜ* (Fin 1 → G) := diagonalHom G 1
  let ρ := (T.twisting 0).along (powerHom G (Fin.castSucc (n := 0)))
  let e : EquivariantMap G (WithTrivialAction G PUnit.{1})
      (Along φ (Along (powerHom G (Fin.castSucc (n := 0))) (CirclePower G d 0))) :=
    ⟨⟨fun _ => Along.mk _ (Along.mk _ default), continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  have h₁ : IsBundleMapAlong φ.toMonoidHom (τ.suspension d)
      ((τ.suspension d).along (factorHom G (Fin.last 0))) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ := ρ.isBundleMapAlong_pullback φ e
  let μ := (T.pairing 0).exchange (f' := (snocMap 0).flip) fun _ _ => rfl
  exact ⟨_, _, _, _, ⟨μ.pullAlong h₁ h₂ fun q => funext fun i => by
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Fin.snoc_last (α := fun _ : Fin (0 + 1) => Suspended G (Conjugation G) d) q.1
      (e.1 q.2).out.out).symm⟩⟩

end KTheory.ConjugationTwisting

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieAlgebra.IsKilling

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  tubeAction tubeSMul circlesSMul continuousSMul_tube continuousSMul_circles

/-- A map is an open embedding if its power by one point is. -/
theorem isOpenEmbedding_of_piMap {V Z : Type*} [TopologicalSpace V] [TopologicalSpace Z] {f : V → Z}
    (h : IsOpenEmbedding fun (w : Fin 1 → V) i => f (w i)) : IsOpenEmbedding f :=
  ((Homeomorph.funUnique (Fin 1) Z).isOpenEmbedding.comp h).comp
    (Homeomorph.funUnique (Fin 1) V).symm.isOpenEmbedding

/-- The tube around the unit of a power of one circle is that around the unit. -/
theorem isOpenEmbedding_unitTube {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {d : ℕ} {ε : ℝ}
    (h : IsOpenEmbedding (circlesTube G d ε 1).1) : IsOpenEmbedding (unitTube G d ε).1 :=
  isOpenEmbedding_of_piMap h

/-- **From the first power of the circle to the circle**: the push-forward of a Thom class comes
from one along the tube around the unit, which is zero at the elements where it is. -/
theorem exists_isStablePush_unitTube {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {d : ℕ}
    (S₁ : SpinorModule G (ThomSpace G d) thomForm)
    (S : SpinorModule (Fin 1 → G) (Fin 1 → ThomSpace G d) powerForm) {ε : ℝ}
    (hε₁ : IsOpenEmbedding (unitTube G d ε).1) (hε : IsOpenEmbedding (circlesTube G d ε 1).1)
    {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
    {T : PowerSystem τ d} {E : T.CirclesK 1}
    (hE : (T.twisting 1).IsStablePush hε S.thomClass E.val) :
    ∃ x : τ.TwistedKDegree d, (τ.suspension d).IsStablePush hε₁ S₁.thomClass x.val ∧
      ∀ {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
        [IsMulCommutative A] {ψ : A →ₜ* G} {t : A} {f : equivariantK0 (1 : A →* (ℂ →ₐ[ℂ] ℂ))},
        (T.twisting 1).IsZeroAlong ((diagonalHom G 1).comp ψ) t f E.val →
          (τ.suspension d).IsZeroAlong ψ t f x.val := by
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨Q, _, _, σ, ⟨ν⟩⟩ := exists_pairing_oneCircle T
  have hb := (T.twisting 1).isBundleMapAlong_pullback (diagonalHom G 1) (oneCircle G d)
  have he : IsProperMap fun x => ((oneCircle G d).1 x).out :=
    (Homeomorph.funUnique (Fin 1) (Suspended G (Conjugation G) d)).symm.isProperMap
  have hV : Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  obtain ⟨c₀, hc₀, -⟩ := σ.existsUnique_isSplitRepresentationClass _ hV
  obtain ⟨M, hM⟩ := ν.exists_addEquiv hc₀
  have hE' := hb.augmentation_pullClass he (map_continuous (diagonalHom G 1)) E.2
  have hx := (hM (M.symm ⟨_, hE'⟩) ⟨_, hE'⟩).1 (M.apply_symm_apply _)
  have hv : IsProperMap fun (w : ThomSpace G d) (_ : Fin 1) => w :=
    (Homeomorph.funUnique (Fin 1) (ThomSpace G d)).symm.isProperMap
  obtain ⟨η, hη⟩ := exists_scalarPull_thomClass_diagonal hG S₁ S hv (fun _ _ => rfl) fun _ _ => rfl
  have hp := hE.pull (map_continuous (diagonalHom G 1)) hb he hv (fun _ _ => rfl) hε₁ (fun _ => rfl)
    fun x ⟨w, hw⟩ => ⟨w 0, congrFun hw 0⟩
  exact ⟨⟨_, zsmul_mem (M.symm ⟨_, hE'⟩).2 η⟩, (hp.of_mul ν hc₀ hx).of_eq_smul hη,
    fun h => ((isZeroAlong_iff_of_isProduct hc₀ ν (M.symm _).2 hx).1
      (h.pullClass hb he (map_continuous (diagonalHom G 1)) fun _ => rfl)).zsmul η⟩

end FurtherProofs.PushForward
