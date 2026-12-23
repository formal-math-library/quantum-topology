/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.SystemWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight

/-!
# The restrictions of a class of weight `l` at the late levels

For fundamental classes the transition maps carry the weight subspaces of the members onto one
another, so a class of cohomology of weight `l` comes at every late level from the weight subspace
of `l`: there it restricts to zero on the closures of the semi-infinite orbits of the other
cocharacters of its degree.

## Main results

* `LanglandsSatake.exists_mem_closureWeightsTotal_of_isSatakeModule`
* `LanglandsSatake.exists_mem_closureWeightsTotal_of_mem_closureWeightPart`
* `LanglandsSatake.exists_deRhamRestriction_eq_zero_of_mem_closureWeightPart`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.StableSystemCat AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- An element of a subspace that is an image, read along an equal functor, is an image. -/
theorem exists_apply_eq_of_heq_map {R : Type*} [Ring R] {C : Type*} [Category C]
    {K K' : C ⥤ ModuleCat R} (hK : K = K') {A : C} {M : ModuleCat R} {l : M →ₗ[R] K.obj A}
    {l' : M →ₗ[R] K'.obj A} (hl : HEq l l') {T : Submodule R (K.obj A)}
    {T' : Submodule R (K'.obj A)} (hT : HEq T T') {W : Submodule R M} (h : W.map l' = T')
    {w : K.obj A} (hw : w ∈ T) : ∃ z ∈ W, l z = w := by
  subst hK
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hT
  subst h
  exact hw

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hG hγ in
/-- **A class of weight `l` comes from the weight subspace of `l` at every level from which on the
members are Satake modules.** -/
theorem exists_mem_closureWeightsTotal_of_isSatakeModule (A : ρ.SatakeCategory P) {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N)
    (hsat : ∀ n, N ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    {l : X →+ ℤ} {x : (ρ.cohomology P γ).obj A} (hx : x ∈ ρ.closureWeightPart P γ A l) :
    ∃ y ∈ ρ.closureWeightsTotal P N l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N),
      cohomologyLevel γ A hN y = x := by
  have := isIso_levelTransition ρ γ hγ
  have h := map_levelPrecomp_eq (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι A hN (fun n Y => ρ.closureWeightsTotal P n l Y)
    (fun n _ _ e => map_closureWeightsTotal_of_iso P ρ n l e)
    (fun n hn => map_closureWeightsTotal_levelTransition ρ P hG (hγ n) (hsat n hn)
      ((hsat (n + 1) (by omega)).of_iso
        (StableSystem.iso ((ρ.IsSatakeSystem P).ι.obj A) n (hN.trans hn)).symm) l)
  obtain ⟨y, hy, hyx⟩ := exists_apply_eq_of_heq_map (cohomology_eq_comp P ρ γ)
    (cohomologyLevel_heq P ρ γ A hN) (T := ρ.closureWeightPart P γ A l) HEq.rfl h hx
  exact ⟨y, hy, hyx⟩

include hG hγ in
/-- **A class of weight `l` comes at all late levels from the weight subspace of `l`.** -/
theorem exists_mem_closureWeightsTotal_of_mem_closureWeightPart (A : ρ.SatakeCategory P)
    {l : X →+ ℤ} {x : (ρ.cohomology P γ).obj A} (hx : x ∈ ρ.closureWeightPart P γ A l) :
    ∃ n₀, ∀ N, n₀ ≤ N → ∀ hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N,
      ∃ y ∈ ρ.closureWeightsTotal P N l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N),
        cohomologyLevel γ A hN y = x := by
  obtain ⟨a, ha⟩ := A.property
  exact ⟨a, fun N hN₀ hN => exists_mem_closureWeightsTotal_of_isSatakeModule hG P ρ γ hγ A hN
    (fun n hn => ha n (hN₀.trans hn)) hx⟩

include hG hγ in
/-- **A class of weight `l` restricts to zero at all late levels on the closures of the
semi-infinite orbits of the other cocharacters of its degree.** -/
theorem exists_deRhamRestriction_eq_zero_of_mem_closureWeightPart (A : ρ.SatakeCategory P)
    {l : X →+ ℤ} {w : (ρ.cohomology P γ).obj A} (hw : w ∈ ρ.closureWeightPart P γ A l) :
    ∃ n₀, ∀ N, n₀ ≤ N →
      ∀ (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N)
        (v : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj
          (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N)),
        cohomologyLevel γ A hN (DirectSum.lof k ℤ (fun e =>
          ((pointPushforward (ρ.latticeAmbient N k) e).obj
            (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N) : Type u)) (l P.twoRho) v) = w →
        ∀ m : X →+ ℤ, m ≠ l → m P.twoRho = l P.twoRho →
          ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N m)
            (l P.twoRho)).app (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N)).hom v = 0 := by
  obtain ⟨a, ha⟩ :=
    exists_mem_closureWeightsTotal_of_mem_closureWeightPart hG P ρ γ hγ A hw
  refine ⟨a, fun N hN₀ hN v hv m hm hd => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := ha N hN₀ hN
  obtain rfl : y = v := DirectSum.of_injective (l P.twoRho)
    ((bijective_cohomologyLevel P ρ γ hγ A hN).1 (hz.trans hv.symm))
  simp only [MatrixRealisation.closureWeights, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, SetLike.mem_coe] at hy
  exact hy.2 m hm hd

end LanglandsSatake

end
