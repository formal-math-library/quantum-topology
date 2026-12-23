/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulAnticommutator

/-!
# Koszul complexes with values in a factorization

The push-forward of a factorization `M` from the common zeros of some functions `g k` consists of
the exterior powers on generators `θ k` with values in `M`.  The differential is the multiplication
with `∑ g k θ k`, up to terms that do not raise the degree, and in degree zero it restricts to that
of `M`.

## Main definitions

* `FurtherTheory.KoszulExtension M i g χ N`: the factorization `N` is of this kind.
* `FurtherTheory.KoszulExtension.push`: a push-forward from the zeros of one equation more.

## Main results

* `FurtherTheory.KoszulExtension.exists_exterior`: the exterior powers.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting
open scoped TensorProduct

namespace FurtherTheory

/-- The factorization `N` consists of the exterior powers on generators `θ k` of weight `χ k` with
values in `M`.  They are given by the multiplications and contractions and by the part of degree
zero.  The differential of `N` is the multiplication with `∑ g k θ k`, up to terms that do not raise
the degree.  In degree zero it restricts to that of `M`, and so do the corrections. -/
structure KoszulExtension {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {Z S : BorelSpace G R₀ n ℓ} {F₀ : Z.Point → ℂ} {F : S.Point → ℂ} (M : MixedFactorization Z F₀)
    (i : Z.Point → S.Point) {ι : Type} [Fintype ι] (g : ι → S.Point → ℂ)
    (χ : ι → EquivGroup G n ℓ →* ℂˣ) (N : MixedFactorization S F) where
  /-- The multiplications and contractions. -/
  pair : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ N.carrier
  pair_pair : ∀ u v, pair u (pair u v) = (∑ k, u.1 k * u.2 k) • v
  rep_pair : ∀ h u v, N.rep h (pair u v) =
    pair (fun k => χ k h * u.1 k, fun k => ((χ k h)⁻¹ : ℂˣ) * u.2 k) (N.rep h v)
  sign_pair : ∀ u v, N.sign (pair u v) = -pair u (N.sign v)
  /-- The part of degree zero. -/
  vac : M.carrier →ₗ[ℂ] N.carrier
  vac_injective : Function.Injective vac
  range_vac : LinearMap.range vac = degreeLT pair 1
  rep_vac : ∀ h v, N.rep h (vac v) = vac (M.rep h v)
  sign_vac : ∀ v, N.sign (vac v) = vac (M.sign v)
  diff_vac : ∀ T z v, N.diff T (i z) (vac v) = vac (M.diff T z v)
  diff_mem : ∀ T z k, ∀ v ∈ degreeLT pair k,
    N.diff T z v - raiseField pair g T z v ∈ degreeLT pair k
  diff_pair : ∀ z x k, ∀ v ∈ degreeLT pair k,
    N.diff ∅ z (pair (x, 0) v) + pair (x, 0) (N.diff ∅ z v) ∈ degreeLT pair k

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z₀ Z S : BorelSpace G R₀ n ℓ}

section Step

variable (E : Equation Z S) {F : S.Point → ℂ} (X : MixedFactorization Z fun z => F (E.toFun z))
  {ι : Type} [Fintype ι] {F₀ : Z₀.Point → ℂ} {M : MixedFactorization Z₀ F₀}
  {i : Z₀.Point → Z.Point} {g : ι → Z.Point → ℂ} (hg : ∀ k, g k ∈ Z.ring)
  {χ : ι → EquivGroup G n ℓ →* ℂˣ}
  (hχ : ∀ k, (fun h => (χ k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)
  {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier}
  (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
  (hσ : ∀ u v, X.sign (γ u v) = -γ u (X.sign v))
  (hρ : ∀ h u v, X.rep h (γ u v) =
    γ (fun k => χ k h * u.1 k, fun k => ((χ k h)⁻¹ : ℂˣ) * u.2 k) (X.rep h v))
  (hd : ∀ T z k, ∀ v ∈ degreeLT γ k,
    X.diff T z v - raiseField γ g T z v ∈ degreeLT γ k)
  (ha : ∀ z x k, ∀ v ∈ degreeLT γ k,
    X.diff ∅ z (γ (x, 0) v) + γ (x, 0) (X.diff ∅ z v) ∈ degreeLT γ k)
  {vac : M.carrier →ₗ[ℂ] X.carrier} (hv : Function.Injective vac)
  (hv' : LinearMap.range vac = degreeLT γ 1)
  (hρv : ∀ h v, X.rep h (vac v) = (E.twist h : ℂ) • vac (M.rep h v))
  (hσv : ∀ v, X.sign (vac v) = -vac (M.sign v))
  (hdv : ∀ T z v, X.diff T (i z) (vac v) = vac (M.diff T z v))

/-- The push-forward from the zeros of an equation extends the Koszul complex with one function
more. -/
def koszulExtension : KoszulExtension M (E.toFun ∘ i)
    (fun k : Option ι => k.elim E.eqn fun k => (E.lift ⟨g k, hg k⟩).1)
    (fun k => k.elim E.twist χ) (E.koszul X hF hF') where
  pair := optionPair γ X.sign
  pair_pair := optionPair_optionPair hγ X.sign_sign hσ
  rep_pair := by
    have key : ∀ (h : EquivGroup G n ℓ) (u : (Option ι → ℂ) × (Option ι → ℂ))
        (v : X.carrier × X.carrier),
        X.rep.prod (twistRep E.line X.rep) h (optionPair γ X.sign u v) =
          optionPair γ X.sign (fun k => k.elim E.twist χ h * u.1 k,
            fun k => ((k.elim E.twist χ h)⁻¹ : ℂˣ) * u.2 k)
              (X.rep.prod (twistRep E.line X.rep) h v) := fun h u v => by
      rw [optionPair_apply, optionPair_apply]
      refine Prod.ext ?_ ?_
      · show X.rep h (γ (u.1 ∘ some, u.2 ∘ some) v.1 + u.1 none • X.sign v.2) = γ _ (X.rep h v.1) +
          ((E.twist h : ℂ) * u.1 none) • X.sign ((((E.twist h)⁻¹ : ℂˣ) : ℂ) • X.rep h v.2)
        rw [map_add, hρ, _root_.map_smul, ← X.sign_rep, _root_.map_smul, smul_smul, mul_right_comm,
          Units.mul_inv, one_mul]
        rfl
      · show (((E.twist h)⁻¹ : ℂˣ) : ℂ) • X.rep h (γ (u.1 ∘ some, u.2 ∘ some) v.2 +
          u.2 none • X.sign v.1) = γ _ ((((E.twist h)⁻¹ : ℂˣ) : ℂ) • X.rep h v.2) +
            ((((E.twist h)⁻¹ : ℂˣ) : ℂ) * u.2 none) • X.sign (X.rep h v.1)
        rw [map_add, hρ, _root_.map_smul, ← X.sign_rep, _root_.map_smul, smul_add, smul_smul]
        rfl
    exact key
  sign_pair := by
    have key : ∀ (u : (Option ι → ℂ) × (Option ι → ℂ)) (v : X.carrier × X.carrier),
        X.sign.prodMap (-X.sign) (optionPair γ X.sign u v) =
          -optionPair γ X.sign u (X.sign.prodMap (-X.sign) v) := fun u v => by
      rw [optionPair_apply, optionPair_apply]
      exact Prod.ext (by simp [hσ, X.sign_sign, add_comm]) (by simp [hσ, X.sign_sign, add_comm])
    exact key
  vac := LinearMap.inr ℂ X.carrier X.carrier ∘ₗ vac
  vac_injective := LinearMap.inr_injective.comp hv
  range_vac := by
    have key : LinearMap.range (LinearMap.inr ℂ X.carrier X.carrier ∘ₗ vac) =
        degreeLT (optionPair γ X.sign) 1 := by
      ext v
      rw [mem_degreeLT_optionPair X.sign_sign hσ, mem_degreeLT_zero, ← hv']
      refine ⟨?_, ?_⟩
      · rintro ⟨v, rfl⟩
        exact ⟨rfl, v, rfl⟩
      · rintro ⟨h₁, w, h₂⟩
        exact ⟨w, Prod.ext h₁.symm h₂⟩
    exact key
  rep_vac h v := Prod.ext (map_zero (X.rep h)) (by
    show (((E.twist h)⁻¹ : ℂˣ) : ℂ) • X.rep h (vac v) = vac (M.rep h v)
    rw [hρv, smul_smul, Units.inv_mul, one_smul])
  sign_vac v := Prod.ext (map_zero X.sign) (by
    show -X.sign (vac v) = vac (M.sign v)
    rw [hσv, neg_neg])
  diff_vac T z v := by
    refine Prod.ext ((E.koszul_diff_fst X hF hF' T _ (0, vac v)).trans ?_)
      ((E.koszul_diff_snd X hF hF' T _ (0, vac v)).trans ?_)
    · rw [map_zero, zero_add]
      by_cases h : T = ∅
      · subst h
        rw [Forms.single_apply_self]
        exact (congrArg (· • _) (E.eqn_toFun (i z))).trans (zero_smul ℂ _)
      · rw [Forms.single_apply_ne h]
        rfl
    · rw [map_zero, map_zero, map_zero]
      exact (sub_zero _).trans
        ((congrArg (· (vac v)) (E.liftField_toFun X.diff _ T (i z))).trans (hdv T z v))
  diff_mem := by
    have hρ₁ : ∀ (a : Root n ℓ) t y v, γ (0, y) (X.rep (rootSubgroup (G := G) a t) v) =
        X.rep (rootSubgroup (G := G) a t) (γ (0, y) v) := fun a t y v => by
      rw [hρ]
      simp only [character_rootSubgroup (hχ _)]
      simp
      rfl
    have key : ∀ T s k, ∀ v ∈ degreeLT (optionPair γ X.sign) k, ∀ d : X.carrier × X.carrier,
        d.1 = E.liftDiff X T s v.1 + Forms.single ∅ (fun s => E.eqn s • X.sign v.2) T s →
        d.2 = E.liftDiff X T s v.2 - (signC X.sign (E.curvature X hF (constC v.1))).1 T s →
        d - raiseField (optionPair γ X.sign) (fun k : Option ι => k.elim E.eqn fun k =>
            (E.lift ⟨g k, hg k⟩).1) T s v ∈ degreeLT (optionPair γ X.sign) k := by
      rintro T s (_ | k) v hv d h₁ h₂
      · have hd0 : d = 0 := by
          rw [mem_degreeLT_zero.1 hv] at h₁ h₂
          refine Prod.ext (h₁.trans ?_) (h₂.trans ?_)
          · by_cases h : T = ∅ <;> simp [h, Forms.single]
          · simp
        rw [hd0, mem_degreeLT_zero.1 hv, map_zero]
        exact sub_mem (zero_mem _) (zero_mem _)
      · rw [mem_degreeLT_optionPair X.sign_sign hσ] at hv ⊢
        rw [raiseField_optionPair]
        refine ⟨?_, ?_⟩
        · rw [Prod.fst_sub, h₁, add_sub_add_right_eq_sub]
          exact E.liftDiff_sub_mem X hg hd T s hv.1
        · rw [Prod.snd_sub, h₂, sub_right_comm]
          refine sub_mem (E.liftDiff_sub_mem X hg hd T s hv.2) (Submodule.smul_mem _ _ ?_)
          exact sign_mem_degreeLT hσ (E.curvature_mem_valuedIn X hg hd hγ hσ hρ₁ hF hv.1 T s)
    exact fun T s k v hv =>
      key T s k v hv _ (E.koszul_diff_fst X hF hF' T s v) (E.koszul_diff_snd X hF hF' T s v)
  diff_pair := by
    have key : ∀ s (x : Option ι → ℂ) k, ∀ v ∈ degreeLT (optionPair γ X.sign) k,
        ∀ d : Module.End ℂ (X.carrier × X.carrier),
        (∀ w, (d w).1 = E.liftDiff X ∅ s w.1 + E.eqn s • X.sign w.2) →
        (∀ w, (d w).2 = E.liftDiff X ∅ s w.2 -
          X.sign ((E.curvature X hF (constC w.1)).1 ∅ s)) →
        d (optionPair γ X.sign (x, 0) v) + optionPair γ X.sign (x, 0) (d v) ∈
          degreeLT (optionPair γ X.sign) k := by
      rintro s x (_ | k) v hv d h₁ h₂
      · rw [mem_degreeLT_zero.1 hv, map_zero, map_zero, map_zero, add_zero]
        exact zero_mem _
      · rw [mem_degreeLT_optionPair X.sign_sign hσ] at hv ⊢
        let c : X.carrier →ₗ[ℂ] X.carrier := LinearMap.proj s ∘ₗ LinearMap.proj ∅ ∘ₗ
          (S.cochains X.carrier).subtype ∘ₗ E.curvature X hF ∘ₗ constC
        have hc {k w} (hw : w ∈ degreeLT γ k) : c w ∈ degreeLT γ k :=
          E.curvature_apply_empty_mem X hg ha hd hγ hF s hw
        have hL w : E.liftDiff X ∅ s (X.sign w) = -X.sign (E.liftDiff X ∅ s w) := by
          have h := (E.isHomogeneousFor_liftDiff X).parity ∅ s w
          rw [h]
          simp
        have hp w : optionPair γ X.sign (x, 0) w =
            (γ (x ∘ some, 0) w.1 + x none • X.sign w.2, γ (x ∘ some, 0) w.2) :=
          (optionPair_apply γ X.sign (x, 0) w).trans (Prod.ext rfl (by simp))
        have h₃ {k w} (hw : w ∈ degreeLT γ k) :=
          E.liftDiff_anticomm_mem X ha s (x ∘ some) hw
        refine ⟨?_, ?_⟩
        · convert sub_mem (h₃ hv.1) (Submodule.smul_mem _ (x none) (hc hv.1)) using 1
          rw [Prod.fst_add, h₁, hp, hp, h₁, h₂]
          simp only [map_add, map_sub, map_smul, hL, hσ, X.sign_sign]
          show _ = _ - x none • (E.curvature X hF (constC v.1)).1 ∅ s
          module
        · have h₄ : γ (x ∘ some, 0) v.1 + x none • X.sign v.2 ∈ degreeLT γ (k + 1) :=
            add_mem (mul_mem_degreeLT hγ _ hv.1)
              (Submodule.smul_mem _ _ (sign_mem_degreeLT hσ hv.2))
          convert sub_mem (h₃ hv.2) (add_mem (sign_mem_degreeLT hσ (hc h₄))
            (mul_mem_degreeLT hγ (x ∘ some) (sign_mem_degreeLT hσ (hc hv.1)))) using 1
          rw [Prod.snd_add, h₂, hp, hp, h₂]
          simp only [map_sub]
          exact sub_add_sub_comm (_ : X.carrier) _ _ _
    exact fun s x k v hv => key s x k v hv ((E.koszul X hF hF').diff ∅ s) (fun w => by
      refine (E.koszul_diff_fst X hF hF' ∅ s w).trans ?_
      rw [Forms.single_apply_self]) fun w => by
        refine (E.koszul_diff_snd X hF hF' ∅ s w).trans ?_
        rw [coe_signC, Forms.totalSign, Finset.card_empty, pow_zero, one_smul]

end Step

variable {F₀ : Z₀.Point → ℂ} {M : MixedFactorization Z₀ F₀} {ι : Type} [Fintype ι]
  {χ : ι → EquivGroup G n ℓ →* ℂˣ} {F : S.Point → ℂ}

/-- The push-forward of the twist by the line of the equation. -/
def KoszulExtension.push (E : Equation Z S) {N : MixedFactorization Z fun z => F (E.toFun z)}
    {i : Z₀.Point → Z.Point} {g : ι → Z.Point → ℂ} (P : KoszulExtension M i g χ N)
    (hg : ∀ k, g k ∈ Z.ring) (hχ : ∀ k, (fun h => (χ k h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hF : F ∈ S.ring) (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    KoszulExtension M (E.toFun ∘ i)
      (fun k : Option ι => k.elim E.eqn fun k => (E.lift ⟨g k, hg k⟩).1)
      (fun k => k.elim E.twist χ)
      (E.koszul ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj N)) hF hF') :=
  have hσ : ∀ u v, (-1 : ℂ) ^ 1 • N.sign (P.pair u v) =
      -P.pair u ((-1 : ℂ) ^ 1 • N.sign v) := fun u v => by
    rw [P.sign_pair, _root_.map_smul, smul_neg]
  have hρ : ∀ h u v, (E.twist h : ℂ) • N.rep h (P.pair u v) = P.pair (fun k => χ k h * u.1 k,
      fun k => ((χ k h)⁻¹ : ℂˣ) * u.2 k) ((E.twist h : ℂ) • N.rep h v) := fun h u v => by
    rw [P.rep_pair, _root_.map_smul]
  have hσv : ∀ v, (-1 : ℂ) ^ 1 • N.sign (P.vac v) = -P.vac (M.sign v) := fun v => by
    rw [P.sign_vac, pow_one, neg_one_smul]
  koszulExtension E ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj N)) hg hχ hF hF'
    P.pair_pair hσ hρ P.diff_mem P.diff_pair P.vac_injective P.range_vac
    (fun h v => congrArg ((E.twist h : ℂ) • ·) (P.rep_vac h v)) hσv P.diff_vac

/-- A factorization extends the Koszul complex of no functions with values in itself. -/
def KoszulExtension.refl (M : MixedFactorization Z₀ F₀) (g : Empty → Z₀.Point → ℂ)
    (χ : Empty → EquivGroup G n ℓ →* ℂˣ) : KoszulExtension M id g χ M :=
  have h : ∀ k v,
      v ∈ degreeLT (0 : (Empty → ℂ) × (Empty → ℂ) →ₗ[ℂ] Module.End ℂ M.carrier) (k + 1) :=
    fun k v => mem_degreeLT_succ.2 fun y => by
      rw [LinearMap.zero_apply, LinearMap.zero_apply]
      exact zero_mem _
  { pair := 0
    pair_pair := fun u v => by simp
    rep_pair := fun h u v => by simp
    sign_pair := fun u v => by simp
    vac := LinearMap.id
    vac_injective := fun _ _ h => h
    range_vac := by
      rw [LinearMap.range_id]
      exact (eq_top_iff.2 fun v _ => h 0 v).symm
    rep_vac := fun _ _ => rfl
    sign_vac := fun _ => rfl
    diff_vac := fun _ _ _ => rfl
    diff_mem := fun T z k v hv => by
      cases k with
      | zero =>
        rw [mem_degreeLT_zero.1 hv, map_zero, map_zero, sub_zero]
        exact zero_mem _
      | succ k => exact h k _
    diff_pair := fun z x k v hv => by
      simpa only [LinearMap.zero_apply, map_zero, add_zero] using zero_mem _ }

/-- The functions can be numbered in another way. -/
def KoszulExtension.reindex {i : Z₀.Point → S.Point} {g : ι → S.Point → ℂ}
    {N : MixedFactorization S F} (P : KoszulExtension M i g χ N) {κ : Type} [Fintype κ]
    (e : κ ≃ ι) : KoszulExtension M i (fun k => g (e k)) (fun k => χ (e k)) N :=
  let c := (LinearMap.funLeft ℂ ℂ e.symm).prodMap (LinearMap.funLeft ℂ ℂ e.symm)
  have hc : ∀ u : ι → ℂ, (fun k => u (e k)) ∘ e.symm = u := fun u =>
    funext fun k => congrArg u (e.apply_symm_apply k)
  have hd : ∀ k, degreeLT (P.pair ∘ₗ c) k = degreeLT P.pair k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      ext v
      rw [mem_degreeLT_succ, mem_degreeLT_succ, ih]
      refine ⟨fun h y => ?_, fun h y => h _⟩
      have := h fun k => y (e k)
      rwa [← hc y]
  { pair := P.pair ∘ₗ c
    pair_pair := fun u v => (P.pair_pair _ v).trans
      (congrArg (· • v) (e.symm.sum_comp fun k => u.1 k * u.2 k))
    rep_pair := fun h u v => by
      refine (P.rep_pair h _ v).trans (congrArg (P.pair · (N.rep h v)) (Prod.ext ?_ ?_)) <;>
        exact funext fun k => by simp [c]
    sign_pair := fun u v => P.sign_pair _ v
    vac := P.vac
    vac_injective := P.vac_injective
    range_vac := P.range_vac.trans (hd 1).symm
    rep_vac := P.rep_vac
    sign_vac := P.sign_vac
    diff_vac := P.diff_vac
    diff_mem := fun T z k v hv => by
      rw [hd] at hv ⊢
      have h := P.diff_mem T z k v hv
      by_cases hT : T = ∅
      · subst hT
        simp only [raiseField, Forms.single_apply_self] at h ⊢
        convert h using 3
        exact congrArg P.pair (Prod.ext (hc fun k => g k z) rfl)
      · simpa only [raiseField, Forms.single_apply_ne hT] using h
    diff_pair := fun z x k v hv => by
      rw [hd] at hv ⊢
      exact P.diff_pair z (x ∘ e.symm) k v hv }

/-- The part of degree less than `k` of the exterior powers with values in a vector space. -/
def exteriorLT {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W) (k : ℕ) : Submodule ℂ W :=
  Submodule.span ℂ {x | ∃ j < k, ∃ ω ∈ ⋀[ℂ]^j (ι → ℂ), ∃ v, gens (ω ⊗ₜ v) = x}

/-- By `gens` the factorization `N` is the product `M̃ ⊗ K(g)` of an extension of `M` and the Koszul
complex of the functions `g k`, on generators of weight `χ k`.  The differential is `D̃ + d + d⁻`,
where `D̃` extends that of `M`, `d` is the multiplication with `∑ g k θ k`, and `d⁻` lowers the
degree.  The corrections do not raise the degree, and in degree zero they restrict to those of
`M`. -/
def IsPushForward (i : Z.Point → S.Point) (g : ι → S.Point → ℂ)
    (χ : ι → EquivGroup G n ℓ →* ℂˣ) {F₀ : Z.Point → ℂ} {M : MixedFactorization Z F₀}
    {N : MixedFactorization S F} (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] N.carrier) :
    Prop :=
  (∀ h ω v, N.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ M.rep h v)) ∧
  (∀ ω v, N.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ M.sign v)) ∧
  (∃ D : S.Point → M.carrier →ₗ[ℂ] M.carrier, (∀ z, D (i z) = M.diff ∅ z) ∧
    ∀ z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, N.diff ∅ z (gens (ω ⊗ₜ v)) -
      gens (CliffordAlgebra.involute ω ⊗ₜ D z v +
        (ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) ∈ exteriorLT gens k) ∧
  (∀ T z v, N.diff T (i z) (gens (1 ⊗ₜ v)) = gens (1 ⊗ₜ M.diff T z v)) ∧
  ∀ T ≠ ∅, ∀ z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v,
    N.diff T z (gens (ω ⊗ₜ v)) ∈ exteriorLT gens (k + 1)

/-- The factorization in terms of exterior powers. -/
theorem KoszulExtension.exists_exterior {i : Z.Point → S.Point} {g : ι → S.Point → ℂ}
    {F₀ : Z.Point → ℂ} {M : MixedFactorization Z F₀} {N : MixedFactorization S F}
    (P : KoszulExtension M i g χ N) :
    ∃ gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] N.carrier,
      (∀ v, gens (1 ⊗ₜ v) = P.vac v) ∧ IsPushForward i g χ gens := by
  obtain ⟨gens, h1, hmul⟩ := exists_exterior_equiv P.pair_pair P.vac_injective fun v => by
    rw [P.range_vac, mem_degreeLT_succ]
    rfl
  have hι : ∀ x ω v, gens ((ExteriorAlgebra.ι ℂ x * ω) ⊗ₜ v) = P.pair (x, 0) (gens (ω ⊗ₜ v)) :=
    fun x ω v => by
      rw [← hmul, exteriorPair_apply]
      simp
  have hdeg : ∀ k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, gens (ω ⊗ₜ v) ∈ degreeLT P.pair (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro ω hω v
      rw [ExteriorAlgebra.exteriorPower, pow_zero] at hω
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hω
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, h1, ← P.range_vac]
      exact ⟨_, rfl⟩
    | succ k ih =>
      intro ω hω v
      rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hω
      induction hω using Submodule.mul_induction_on' with
      | mem_mul_mem x hx ω hω =>
        obtain ⟨x, rfl⟩ := hx
        rw [hι]
        exact mul_mem_degreeLT P.pair_pair x (ih ω hω v)
      | add ω _ ω' _ h h' =>
        rw [TensorProduct.add_tmul, map_add]
        exact add_mem h h'
  have hU : ∀ k, degreeLT P.pair k ≤ exteriorLT gens k := by
    rintro (_ | k)
    · exact bot_le
    · refine degreeLT_succ_le P.pair_pair (U := fun k => exteriorLT gens (k + 1)) ?_
        (fun k l h => Submodule.span_mono ?_) (fun k x => ?_) k
      · rw [← P.range_vac]
        rintro _ ⟨w, rfl⟩
        exact Submodule.subset_span ⟨0, zero_lt_one, 1, by
          rw [ExteriorAlgebra.exteriorPower, pow_zero]
          exact Submodule.one_le.1 le_rfl, w, h1 w⟩
      · rintro _ ⟨j, hj, hx⟩
        exact ⟨j, hj.trans_le (Nat.succ_le_succ h), hx⟩
      · refine (Submodule.span_le.2 ?_ :
          exteriorLT gens (k + 1) ≤ (exteriorLT gens (k + 1 + 1)).comap (P.pair (x, 0)))
        rintro _ ⟨j, hj, ω, hω, v, rfl⟩
        refine Submodule.subset_span ⟨j + 1, Nat.succ_lt_succ hj, ExteriorAlgebra.ι ℂ x * ω, ?_, v,
          hι x ω v⟩
        rw [ExteriorAlgebra.exteriorPower, pow_succ']
        exact Submodule.mul_mem_mul ⟨x, rfl⟩ hω
  refine ⟨gens, h1, ⟨fun h => apply_exterior_tmul h1 hmul (T := N.rep h)
    (fun x => ExteriorAlgebra.map_apply_ι _ x) (fun x v => ?_) (P.rep_vac h),
      apply_exterior_tmul h1 hmul (T := N.sign) (s := CliffordAlgebra.involute)
        (fun x => (CliffordAlgebra.involute_ι x).trans (map_neg _ x).symm) (fun x v => ?_)
          P.sign_vac, ?_, fun T z v => by rw [h1, h1, P.diff_vac],
            fun T hT z k ω hω v => hU _ ?_⟩⟩
  · refine (P.rep_pair h _ v).trans (congrArg (P.pair · (N.rep h v)) (Prod.ext rfl ?_))
    exact funext fun k => by simp
  · rw [P.sign_pair, ← LinearMap.neg_apply, ← map_neg]
    exact congrArg (P.pair · (N.sign v)) (Prod.ext rfl neg_zero)
  · have hr : ∀ z v, N.diff ∅ z (P.vac v) - P.pair (fun k => g k z, 0) (P.vac v) ∈
        LinearMap.range P.vac := fun z v => by
      have h := P.diff_mem ∅ z 1 (P.vac v) (P.range_vac ▸ ⟨v, rfl⟩)
      rwa [raiseField, Forms.single_apply_self, ← P.range_vac] at h
    let e := LinearEquiv.ofInjective P.vac P.vac_injective
    let D (z : S.Point) : M.carrier →ₗ[ℂ] M.carrier := e.symm.toLinearMap ∘ₗ
      ((N.diff ∅ z - P.pair (fun k => g k z, 0)) ∘ₗ P.vac).codRestrict _ (hr z)
    have hD : ∀ z v, P.vac (D z v) = N.diff ∅ z (P.vac v) - P.pair (fun k => g k z, 0) (P.vac v) :=
      fun z v => congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨D, fun z => LinearMap.ext fun v => P.vac_injective ?_, fun z k ω hω v => hU k ?_⟩
    · rw [hD, P.diff_vac, sub_eq_self]
      by_cases h0 : P.vac v = 0
      · rw [h0, map_zero]
      · have h₁ := sub_mem (P.diff_vac ∅ z v ▸ ⟨_, rfl⟩ :
          N.diff ∅ (i z) (P.vac v) ∈ LinearMap.range P.vac) (hr (i z) v)
        rw [sub_sub_cancel, P.range_vac, mem_degreeLT_succ] at h₁
        have h₂ := mem_degreeLT_succ.1 (P.range_vac ▸ ⟨v, rfl⟩ : P.vac v ∈ degreeLT P.pair 1)
        have hx : (fun k => g k (i z)) = 0 := funext fun k => by
          classical
          have h := mem_degreeLT_zero.1 (h₁ (Pi.single k 1))
          rw [pair_anticomm P.pair_pair, mem_degreeLT_zero.1 (h₂ _), map_zero, sub_zero] at h
          simpa [h0, Pi.single_apply] using h
        rw [hx]
        exact LinearMap.congr_fun (map_zero P.pair) _
    · have hv : ∀ v, N.diff ∅ z (P.vac v) = P.vac (D z v) + P.pair (fun k => g k z, 0) (P.vac v) :=
        fun v => by rw [hD, sub_add_cancel]
      induction k generalizing ω with
      | zero =>
        rw [ExteriorAlgebra.exteriorPower, pow_zero] at hω
        obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hω
        rw [mem_degreeLT_zero, map_add, hι, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, TensorProduct.smul_tmul, h1, h1, hv, map_smul (D z),
          sub_self]
      | succ k ih =>
        rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hω
        induction hω using Submodule.mul_induction_on' with
        | mem_mul_mem x hx ω hω =>
          obtain ⟨x, rfl⟩ := hx
          convert sub_mem (P.diff_pair z x (k + 1) _ (hdeg k ω hω v))
            (mul_mem_degreeLT P.pair_pair x (ih ω hω)) using 1
          have h₁ : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ x * ω) =
              -(ExteriorAlgebra.ι ℂ x * CliffordAlgebra.involute ω) := by
            rw [map_mul, ExteriorAlgebra.ι, CliffordAlgebra.involute_ι, neg_mul]
          have h₂ : ExteriorAlgebra.ι ℂ (fun k => g k z) * (ExteriorAlgebra.ι ℂ x * ω) =
              -(ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ (fun k => g k z) * ω)) := by
            rw [← mul_assoc, ← mul_assoc, ← neg_mul,
              eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ x)]
          rw [h₁, h₂, TensorProduct.neg_tmul, TensorProduct.neg_tmul, map_add, map_neg, map_neg,
            hι, hι, hι, map_sub, map_add gens, map_add (P.pair (x, 0))]
          abel
        | add ω _ ω' _ h h' =>
          convert add_mem h h' using 1
          simp only [TensorProduct.add_tmul, map_add, mul_add]
          abel
  · have h := P.diff_mem T z (k + 1) _ (hdeg k ω hω v)
    rw [raiseField, Forms.single_apply_ne hT] at h
    exact (congrArg (· ∈ degreeLT P.pair (k + 1)) (sub_zero _)).mp h

end FurtherTheory
