/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.MatrixFactorization.BorelStable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic

/-!
# Factorizations without corrections are strictly equivariant

If an operator on regular maps commutes with the infinitesimal action of a root, then it commutes
with its one-parameter subgroup.  Without corrections this applies to the differential of an
equivariant factorization, as its total operator has square `F`.  So the differential is
equivariant for the whole group `G × B^ℓ × T_sc`, with the degree `t`.

## Main results

* `MatrixFactorization.EquivariantFactorization.diff_smul_of_strict`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}

/-- The translates of a polynomial curve of regular maps along a root subgroup are one. -/
theorem mapRep_curve_mem (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {y : ℂ → regularMaps S.ring W}
    (hy : y ∈ regularMaps polyRing (regularMaps S.ring W)) :
    (fun t => S.mapRep ρ (rootSubgroup a t) (y t).1) ∈ regularMaps polyRing (S.Point → W) := by
  refine regularMaps_induction (P := fun y : ℂ → regularMaps S.ring W =>
    (fun t => S.mapRep ρ (rootSubgroup a t) (y t).1) ∈ regularMaps polyRing (S.Point → W)) hy
    (fun b hb v => ?_) (fun f g hf hg => ?_)
  · have h := bilinear_mem_regularMaps (LinearMap.lsmul ℂ (S.Point → W))
      (regularMaps_complex.2 hb) (curve_mem hρ a v.2)
    convert h using 2 with t
    exact map_smul (S.mapRep ρ (rootSubgroup a t)) (b t) v.1
  · convert add_mem hf hg using 2 with t
    exact map_add (S.mapRep ρ (rootSubgroup a t)) (f t).1 (g t).1

/-- An operator that commutes with the infinitesimal action of a root commutes with its
one-parameter subgroup. -/
theorem mapRep_apply_of_lie (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    {L : S.Point → W →ₗ[ℂ] W'} (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W')
    {a : Root n ℓ} (hL : ∀ f ∈ regularMaps S.ring W,
      S.lie ρ' a (fun z => L z (f z)) = fun z => L z (S.lie ρ a f z))
    (t : ℂ) {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    S.mapRep ρ' (rootSubgroup a t) (fun z => L z (f z)) =
      fun z => L z (S.mapRep ρ (rootSubgroup a t) f z) := by
  let A : regularMaps S.ring W →ₗ[ℂ] regularMaps S.ring W' :=
    { toFun := fun f => ⟨fun z => L z (f.1 z), apply_mem_regularMaps hreg f.2⟩
      map_add' := fun f g => Subtype.ext (funext fun z => map_add (L z) _ _)
      map_smul' := fun c f => Subtype.ext (funext fun z => map_smul (L z) _ _) }
  let y : regularMaps S.ring W → ℂ → regularMaps S.ring W := fun g s => S.curve ρ a g (-1 * s)
  have hy : ∀ g, y g ∈ regularMaps polyRing (regularMaps S.ring W) := fun g =>
    comp_mem_regularMaps (R' := polyRing) (fun s : ℂ => -1 * s) (fun p hp => by
      induction hp using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact polyRing.smul_mem id_mem_polyRing (-1)
      | algebraMap k => exact polyRing.algebraMap_mem k
      | add x y _ _ hx hy => exact polyRing.add_mem hx hy
      | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy) (curve_mem_regularMaps hρ a g)
  have hAy : ∀ g, (fun s => A (y g s)) ∈ regularMaps polyRing (regularMaps S.ring W') := fun g =>
    linearMap_comp_mem_regularMaps A (hy g)
  let c : regularMaps S.ring W → ℂ → S.Point → W' := fun g s =>
    S.mapRep ρ' (rootSubgroup a s) (A (y g s)).1
  have hy0 : ∀ g, y g 0 = g := fun g => Subtype.ext (by
    simp [y, curve, rootSubgroup_zero])
  have hc0 : ∀ g, curveDeriv (c g) = 0 := fun g => by
    refine (curveDeriv_mapRep hρ' a (hAy g)).trans ?_
    rw [curveDeriv_linearMap A (hy g), curveDeriv_scale (-1) (curve_mem_regularMaps hρ a g), hy0,
      neg_one_smul, map_neg, Submodule.coe_neg, add_neg_eq_zero]
    refine (hL g.1 g.2).trans (funext fun z => ?_)
    rw [← coe_curveDeriv_curve hρ a g]
    rfl
  have hadd : ∀ g s u, c g (s + u) = S.mapRep ρ' (rootSubgroup a s) (c (y g s) u) := fun g s u => by
    have h : y g (s + u) = y (y g s) u := Subtype.ext (by
      show S.mapRep ρ (rootSubgroup a (-1 * (s + u))) g.1 = S.mapRep ρ (rootSubgroup a (-1 * u))
        (S.mapRep ρ (rootSubgroup a (-1 * s)) g.1)
      rw [← Module.End.mul_apply, ← map_mul, ← rootSubgroup_add, mul_add, add_comm])
    show S.mapRep ρ' (rootSubgroup a (s + u)) (A (y g (s + u))).1 =
      S.mapRep ρ' (rootSubgroup a s) (S.mapRep ρ' (rootSubgroup a u) (A (y (y g s) u)).1)
    rw [h, rootSubgroup_add, map_mul, Module.End.mul_apply]
  have hconst : ∀ g s, c g s = (A g).1 := fun g s => by
    have h0 : c g 0 = (A g).1 := by
      show S.mapRep ρ' (rootSubgroup a 0) (A (y g 0)).1 = _
      rw [hy0, rootSubgroup_zero, map_one, Module.End.one_apply]
    rw [← h0, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have hd : ∀ s, HasDerivAt (fun u => φ (c g u)) 0 s := fun s => by
      have h : HasDerivAt (fun u => φ (S.mapRep ρ' (rootSubgroup a s) (c (y g s) u)))
          (φ (S.mapRep ρ' (rootSubgroup a s) (curveDeriv (c (y g s))))) 0 :=
        hasDerivAt_curveDeriv (mapRep_curve_mem hρ' a (hAy (y g s)))
          (φ.comp (S.mapRep ρ' (rootSubgroup a s)))
      rw [hc0, map_zero, map_zero] at h
      have h' := h.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
      rw [zero_mul] at h'
      refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      show φ (c g u) = φ (S.mapRep ρ' (rootSubgroup a s) (c (y g s) (u - s)))
      rw [← hadd, add_sub_cancel]
    rw [map_sub, sub_eq_zero]
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  have h := hconst (S.curve ρ a ⟨f, hf⟩ t) t
  have h1 : y (S.curve ρ a ⟨f, hf⟩ t) t = ⟨f, hf⟩ := Subtype.ext (by
    show S.mapRep ρ (rootSubgroup a (-1 * t)) (S.mapRep ρ (rootSubgroup a t) f) = f
    rw [← Module.End.mul_apply, ← map_mul, ← rootSubgroup_add, neg_one_mul, neg_add_cancel,
      rootSubgroup_zero, map_one, Module.End.one_apply])
  have h2 : S.mapRep ρ' (rootSubgroup a t) (A (y (S.curve ρ a ⟨f, hf⟩ t) t)).1 = _ := h
  rw [h1] at h2
  exact h2

end BorelSpace

namespace EquivariantFactorization

variable {F : S.Point → ℂ} {X : MixedFactorization S F}

/-- Without corrections the differential commutes with the infinitesimal action of the roots. -/
theorem lie_diff_of_strict (hX : ∀ T, T ≠ ∅ → X.diff T = 0) (a : Root n ℓ)
    {f : S.Point → X.carrier} (hf : f ∈ regularMaps S.ring X.carrier) :
    S.lie X.rep a (fun z => X.diff ∅ z (f z)) = fun z => X.diff ∅ z (S.lie X.rep a f z) := by
  have hs : ∀ g : S.Point → X.carrier, Forms.signedMap (X.diff ∅) (Forms.single ∅ g) =
      Forms.single (∅ : Finset (Root n ℓ)) fun z => X.diff ∅ z (g z) := fun g => funext fun T => by
    by_cases hT : T = ∅
    · subst hT
      funext z
      simp [Forms.signedMap, Forms.single_apply_self]
    · funext z
      simp [Forms.signedMap, Forms.single_apply_ne hT]
  have hce : ∀ g : S.Point → X.carrier, S.ce X.rep (Forms.single ∅ g) {a} = S.lie X.rep a g :=
    fun g => by
      rw [BorelSpace.ce, BorelSpace.ceOn_single_empty, Finset.sum_apply,
        Finset.sum_eq_single_of_mem a (by simp) fun b _ hb => ?_, ← Forms.single_singleton,
        Forms.single_apply_self]
      rw [← Forms.single_singleton, Forms.single_apply_ne (by simpa using hb.symm)]
  have hm := BorelSpace.single_mem_cochains ∅ hf
  have hreg := X.homogeneous.regular ∅
  have h := congrFun (X.total_total (Forms.single ∅ f) hm) {a}
  change X.total (X.total _) _ = _ at h
  have hne : ({a} : Finset (Root n ℓ)) ≠ ∅ := Finset.singleton_ne_empty a
  rw [total_eq_of_strict hX, total_eq_of_strict hX, BorelSpace.ce, BorelSpace.ce,
    BorelSpace.ceOn_add X.rational
    (BorelSpace.ceOn_mem_cochains X.rational hm) (BorelSpace.signedMap_mem_cochains hreg hm),
    BorelSpace.ceOn_ceOn X.rational hm, zero_add, Forms.signedMap_add, Forms.signedMap_signedMap,
    hs] at h
  funext z
  have hz := congrFun h z
  simp only [Pi.add_apply, BorelSpace.potentialMul, Forms.single_apply_ne hne, Pi.zero_apply,
    map_zero, smul_zero, add_zero, Forms.signedMap, Finset.card_singleton, pow_one] at hz
  rw [show S.ceOn X.rep Finset.univ (Forms.single ∅ fun z => X.diff ∅ z (f z)) {a} = _ from hce _,
    show S.ceOn X.rep Finset.univ (Forms.single ∅ f) {a} = _ from hce _, neg_one_smul,
    add_neg_eq_zero] at hz
  exact hz

/-- **Without corrections the differential is equivariant for the whole group**, of degree `t`. -/
theorem diff_smul_of_strict (hX : ∀ T, T ≠ ∅ → X.diff T = 0) (h : EquivGroup G n ℓ) (z : S.Point)
    (w : X.carrier) :
    X.diff ∅ (h • z) (X.rep h w) = (h.2.2.2 : ℂ) • X.rep h (X.diff ∅ z w) := by
  let H : Subgroup (EquivGroup G n ℓ) :=
    { carrier := {h | ∀ z w, X.diff ∅ (h • z) (X.rep h w) =
        (h.2.2.2 : ℂ) • X.rep h (X.diff ∅ z w)}
      one_mem' := fun z w => by simp
      mul_mem' := fun {g h} hg hh z w => by
        rw [map_mul, mul_smul, Module.End.mul_apply, Module.End.mul_apply, hg, hh, map_smul,
          smul_smul]
        rfl
      inv_mem' := fun {h} hh z w => by
        have e := hh (h⁻¹ • z) (X.rep h⁻¹ w)
        have hr : ∀ v, X.rep h (X.rep h⁻¹ v) = v := fun v => by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        have hr' : ∀ v, X.rep h⁻¹ (X.rep h v) = v := fun v => by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [smul_inv_smul, hr] at e
        rw [e, map_smul, hr', smul_smul]
        show _ = ((h.2.2.2⁻¹ : ℂˣ) * h.2.2.2 : ℂ) • _
        rw [Units.inv_mul, one_smul] }
  refine equivGroup_mem_of_root_mem (H := H) (fun s z w => ?_) (fun a t z w => ?_) h z w
  · have e := X.homogeneous.equivariant s ∅ z w
    rw [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul, zpow_one] at e
    exact e
  · have e := congrFun (BorelSpace.mapRep_apply_of_lie X.rational X.rational
      (X.homogeneous.regular ∅) (fun f hf => lie_diff_of_strict hX a hf) t
      (const_mem_regularMaps w)) (rootSubgroup (G := G) a t • z)
    rw [BorelSpace.mapRep_apply, BorelSpace.mapRep_apply, inv_smul_smul] at e
    exact e.symm.trans (one_smul ℂ _).symm

end EquivariantFactorization

end MatrixFactorization
