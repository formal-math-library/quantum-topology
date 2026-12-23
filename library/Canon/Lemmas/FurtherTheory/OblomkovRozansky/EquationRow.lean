/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationValue
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ExteriorVacuum
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul
import Canon.MatrixFactorization.Equivariant.FibreModule

/-!
# The push-forward of a Koszul factorization

The push-forward of a Koszul factorization from the zeros of an equation is a Koszul factorization
with one row more: the equation, and the potential divided by it after the products of the other
rows are subtracted.

## Main results

* `FurtherTheory.nonempty_koszulPresentation_of_pair`: a presentation from the operators of the
  generators.
* `FurtherTheory.Equation.exists_koszulPresentation_twist`: the presentation of the push-forward.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

section Exterior

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The elements of the exterior algebra that all contractions kill are the scalars. -/
theorem exists_algebraMap_eq {ω : ExteriorAlgebra R (ι → R)} (h : ∀ y, exteriorPair (0, y) ω = 0) :
    ∃ c, algebraMap R _ c = ω := by
  classical
  refine mem_of_killed exteriorPair_exteriorPair (N := LinearMap.range (Algebra.linearMap R _))
    ?_ (fun ω => ?_) h
  · rintro _ ⟨c, rfl⟩ y
    simp [exteriorPair_apply, CliffordAlgebra.contractLeft_algebraMap]
  · induction ω using CliffordAlgebra.left_induction with
    | algebraMap c => exact ⟨_, ⟨c, rfl⟩, 0, by simp⟩
    | add x y hx hy =>
      obtain ⟨w, hw, q, rfl⟩ := hx
      obtain ⟨w', hw', q', rfl⟩ := hy
      refine ⟨w + w', add_mem hw hw', q + q', ?_⟩
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
    | ι_mul ω x h =>
      refine ⟨0, zero_mem _, fun i => x i • ω, ?_⟩
      have e : ExteriorAlgebra.ι R x = ∑ i, x i • ExteriorAlgebra.ι R (Pi.single i 1) := by
        conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      simp [exteriorPair_apply, e, Finset.sum_mul]

end Exterior

section Option

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]
  (γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ V) (σ : Module.End ℂ V)

/-- The multiplications and contractions of one generator more, on two copies. -/
def optionPair : (Option ι → ℂ) × (Option ι → ℂ) →ₗ[ℂ] Module.End ℂ (V × V) where
  toFun u := (γ (u.1 ∘ some, u.2 ∘ some)).prodMap (γ (u.1 ∘ some, u.2 ∘ some)) +
    (u.1 none • LinearMap.inl ℂ V V ∘ₗ σ ∘ₗ LinearMap.snd ℂ V V +
      u.2 none • LinearMap.inr ℂ V V ∘ₗ σ ∘ₗ LinearMap.fst ℂ V V)
  map_add' u u' := by
    have h : γ ((u + u').1 ∘ some, (u + u').2 ∘ some) =
      γ (u.1 ∘ some, u.2 ∘ some) + γ (u'.1 ∘ some, u'.2 ∘ some) :=
      map_add γ (u.1 ∘ some, u.2 ∘ some) (u'.1 ∘ some, u'.2 ∘ some)
    rw [h]
    exact LinearMap.ext fun v => Prod.ext (by simp; module) (by simp; module)
  map_smul' c u := by
    have h : γ ((c • u).1 ∘ some, (c • u).2 ∘ some) = c • γ (u.1 ∘ some, u.2 ∘ some) :=
      map_smul γ c (u.1 ∘ some, u.2 ∘ some)
    rw [h]
    exact LinearMap.ext fun v => Prod.ext (by simp [mul_smul]) (by simp [mul_smul])

/-- The multiplication by the new generator moves the second copy to the first one through `σ`, the
contraction with it the first copy to the second one. -/
theorem optionPair_apply (u : (Option ι → ℂ) × (Option ι → ℂ)) (v : V × V) :
    optionPair γ σ u v = (γ (u.1 ∘ some, u.2 ∘ some) v.1 + u.1 none • σ v.2,
      γ (u.1 ∘ some, u.2 ∘ some) v.2 + u.2 none • σ v.1) :=
  Prod.ext (by simp [optionPair]) (by simp [optionPair])

variable {γ σ}

/-- If `σ` is an involution that anticommutes with the old operators, then the square of a new one
is the pairing of its two arguments. -/
theorem optionPair_optionPair [Fintype ι] (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
    (hσ : ∀ v, σ (σ v) = v) (h : ∀ u v, σ (γ u v) = -γ u (σ v))
    (u : (Option ι → ℂ) × (Option ι → ℂ)) (v : V × V) :
    optionPair γ σ u (optionPair γ σ u v) = (∑ k, u.1 k * u.2 k) • v := by
  rw [Fintype.sum_option, optionPair_apply, optionPair_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_add, map_smul, hγ, h, hσ, Prod.smul_fst, Function.comp_apply]
    module
  · simp only [map_add, map_smul, hγ, h, hσ, Prod.smul_snd, Function.comp_apply]
    module

/-- If the old contractions kill exactly the multiples of `x`, then the new ones kill exactly those
of `(0, x)`. -/
theorem optionPair_killed (hσ : ∀ v, σ (σ v) = v) {x : V}
    (hx : ∀ v, (∃ c : ℂ, c • x = v) ↔ ∀ y, γ (0, y) v = 0) (v : V × V) :
    (∃ c : ℂ, c • ((0 : V), x) = v) ↔ ∀ y, optionPair γ σ (0, y) v = 0 := by
  have e : ∀ y, optionPair γ σ (0, y) v =
      (γ (0, y ∘ some) v.1, γ (0, y ∘ some) v.2 + y none • σ v.1) := fun y =>
    (optionPair_apply γ σ _ _).trans (Prod.ext (by simp) rfl)
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩ y
    rw [e]
    exact Prod.ext (by simp) (by simpa using (hx _).1 ⟨c, rfl⟩ (y ∘ some))
  · have h₁ : v.1 = 0 := by
      have h0 : γ (0, fun _ => 0) = 0 := map_zero γ
      rw [← hσ v.1]
      simpa [Function.comp_def, h0] using
        congrArg σ (congrArg Prod.snd ((e fun k => k.elim 1 0).symm.trans (h _)))
    obtain ⟨c, hc⟩ := (hx v.2).2 fun y => by
      simpa [h₁, Function.comp_def] using
        congrArg Prod.snd ((e fun k => k.elim 0 y).symm.trans (h _))
    exact ⟨c, Prod.ext (by simp [h₁]) (by simpa using hc)⟩

/-- An operator that moves the old multiplications moves the new one by `c`, if it acts on the
second copy with the additional factor `c⁻¹`. -/
theorem map_optionPair {τ : Module.End ℂ V} (hτ : ∀ v, τ (σ v) = σ (τ v)) {c : ℂˣ}
    {u u' : Option ι → ℂ} (h₀ : u' none = u none * c)
    (h : ∀ v, τ (γ (u ∘ some, 0) v) = γ (u' ∘ some, 0) (τ v)) (v : V × V) :
    τ.prodMap (((c⁻¹ : ℂˣ) : ℂ) • τ) (optionPair γ σ (u, 0) v) =
      optionPair γ σ (u', 0) (τ.prodMap (((c⁻¹ : ℂˣ) : ℂ) • τ) v) := by
  rw [optionPair_apply, optionPair_apply]
  refine Prod.ext ?_ ?_
  · simp [h, hτ, h₀, smul_smul]
  · simp [h]

end Option

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] {a b : ι → S.Point → ℂ}
  {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {X : MixedFactorization S F}

/-- Operators with the relations of the multiplications and contractions present a factorization by
a Koszul matrix. -/
theorem nonempty_koszulPresentation_of_pair {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier}
    (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v) {x : X.carrier} (hx : x ≠ 0)
    (hx' : ∀ v, (∃ c : ℂ, c • x = v) ↔ ∀ y, γ (0, y) v = 0)
    (hrep : ∀ h u v, X.rep h (γ (u, 0) v) = γ (ρ h u, 0) (X.rep h v)) (hrep' : ∀ h, X.rep h x = x)
    (hsign : ∀ u v, X.sign (γ (u, 0) v) = γ (-u, 0) (X.sign v)) (hsign' : X.sign x = x)
    (hdiff : ∀ z v, X.diff ∅ z v = γ (fun k => a k z, fun k => b k z) v) :
    Nonempty (KoszulPresentation a b ρ X) := by
  obtain ⟨gens, h1, hmul⟩ := exists_exterior_equiv hγ (vac := LinearMap.toSpanSingleton ℂ _ x)
    (smul_left_injective ℂ hx) hx'
  refine ⟨.ofDiff ((TensorProduct.rid ℂ _).symm.trans gens) (fun h v => ?_) (fun v => ?_)
    fun z v => ?_⟩
  · exact apply_exterior_tmul (t := LinearMap.id) h1 hmul
      (fun x => ExteriorAlgebra.map_apply_ι _ x) (hrep h) (fun c => by simp [hrep']) v 1
  · exact apply_exterior_tmul (t := LinearMap.id) h1 hmul (s := CliffordAlgebra.involute)
      (fun x => (CliffordAlgebra.involute_ι x).trans (map_neg _ x).symm) hsign
      (fun c => by simp [hsign']) v 1
  · rw [hdiff]
    exact (hmul _ v 1).symm

namespace KoszulPresentation

variable (P : KoszulPresentation a b ρ X)

/-- The multiplications and contractions on a presented factorization. -/
def pair : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier :=
  P.gens.conj.toLinearMap ∘ₗ exteriorPair

/-- On the generators the operators are the multiplications and contractions of the exterior
algebra. -/
theorem pair_gens (u : (ι → ℂ) × (ι → ℂ)) (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    P.pair u (P.gens ω) = P.gens (exteriorPair u ω) := by
  simp [pair, LinearEquiv.conj_apply_apply]

/-- The square of a multiplication plus a contraction is the pairing of the two. -/
theorem pair_pair (u : (ι → ℂ) × (ι → ℂ)) (v : X.carrier) :
    P.pair u (P.pair u v) = (∑ k, u.1 k * u.2 k) • v := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  rw [pair_gens, pair_gens, exteriorPair_exteriorPair, map_smul]

/-- The multiplications and contractions are odd. -/
theorem sign_pair (u : (ι → ℂ) × (ι → ℂ)) (v : X.carrier) :
    X.sign (P.pair u v) = -P.pair u (X.sign v) := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  rw [pair_gens, P.sign_gens, P.sign_gens, pair_gens, ← map_neg]
  exact congrArg P.gens (involute_koszulMap u.1 u.2 v)

/-- The group acts on the multiplications through its action on the generators. -/
theorem rep_pair (h : EquivGroup G n ℓ) (x : ι → ℂ) (v : X.carrier) :
    X.rep h (P.pair (x, 0) v) = P.pair (ρ h x, 0) (X.rep h v) := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  rw [pair_gens, P.rep_gens, P.rep_gens, pair_gens]
  simp [exteriorPair_apply]

/-- The differential multiplies with the first column of the matrix and contracts with the second
one. -/
theorem diff_eq_pair (z : S.Point) (v : X.carrier) :
    X.diff ∅ z v = P.pair (fun k => a k z, fun k => b k z) v := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  rw [pair_gens, P.diff_gens]
  rfl

/-- The contractions kill exactly the multiples of the unit of the exterior algebra. -/
theorem exists_smul_eq_iff (v : X.carrier) :
    (∃ c : ℂ, c • P.gens 1 = v) ↔ ∀ y, P.pair (0, y) v = 0 := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  simp only [pair_gens, ← map_smul, P.gens.injective.eq_iff, LinearEquiv.map_eq_zero_iff]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩ y
    simp [exteriorPair_apply]
  · obtain ⟨c, rfl⟩ := exists_algebraMap_eq h
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩

end KoszulPresentation

namespace Equation

variable (E : Equation Z S) (X : MixedFactorization Z fun z => F (E.toFun z))
  {a b : ι → Z.Point → ℂ} (ha : ∀ k, a k ∈ Z.ring) (hb : ∀ k, b k ∈ Z.ring)
  {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier}
  (hd : ∀ z v, X.diff ∅ z v = γ (fun k => a k z, fun k => b k z) v)
include hd

/-- The differential of a Koszul factorization is extended by extending the columns. -/
theorem liftDiff_eq_pair (s : S.Point) (v : X.carrier) : E.liftDiff X ∅ s v =
    γ (fun k => (E.lift ⟨a k, ha k⟩).1 s, fun k => (E.lift ⟨b k, hb k⟩).1 s) v := by
  have hc : (fun z => (fun k => a k z, fun k => b k z)) ∈
      regularMaps Z.ring ((ι → ℂ) × (ι → ℂ)) :=
    mk_mem_regularMaps (regularMaps_pi fun k => regularMaps_complex.2 (ha k))
      (regularMaps_pi fun k => regularMaps_complex.2 (hb k))
  have h := E.map_liftMap hc (γ.flip v) ((isHomogeneousFor_top X.homogeneous).regular ∅ v)
    (fun z => hd z v) s
  refine h.symm.trans (congrArg (γ · v) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)))
  · exact E.dual_liftMap hc (LinearMap.proj k ∘ₗ LinearMap.fst ℂ _ _) s
  · exact E.dual_liftMap hc (LinearMap.proj k ∘ₗ LinearMap.snd ℂ _ _) s

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)

/-- The push-forward of a Koszul factorization has one row more: the equation and the rest of the
potential. -/
theorem exists_koszulPresentation (hsum : ∀ z, ∑ k, a k z * b k z = F (E.toFun z))
    (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
    (hσ : ∀ u v, X.sign (γ u v) = -γ u (X.sign v)) {x : X.carrier} (hx : x ≠ 0)
    (hx' : ∀ v, (∃ c : ℂ, c • x = v) ↔ ∀ y, γ (0, y) v = 0)
    (hρ : ∀ h u v, X.rep h (γ (u, 0) v) = γ (ρ h u, 0) (X.rep h v))
    (hρx : ∀ h, X.rep h x = (E.twist h : ℂ) • x) (hσx : X.sign x = -x)
    {ρ' : EquivGroup G n ℓ → (Option ι → ℂ) →ₗ[ℂ] (Option ι → ℂ)}
    (h₀ : ∀ h u, ρ' h u none = u none * E.twist h)
    (h₁ : ∀ h u, ρ' h u ∘ some = ρ h (u ∘ some)) :
    ∃ y : S.Point → ℂ, Nonempty (KoszulPresentation
      (fun k : Option ι => k.elim E.eqn fun k => (E.lift ⟨a k, ha k⟩).1)
      (fun k : Option ι => k.elim y fun k => (E.lift ⟨b k, hb k⟩).1) ρ' (E.koszul X hF hF')) := by
  have hm := sub_mem hF (sum_mem (t := Finset.univ) fun k _ =>
    mul_mem (E.lift ⟨a k, ha k⟩).2 (E.lift ⟨b k, hb k⟩).2)
  obtain ⟨y, hy, e⟩ := E.exists_eq_mul _ hm fun z => by simp [E.lift_toFun, hsum]
  have hd' := E.koszul_diff_empty X hF hF' hy fun s v => by
    rw [E.liftDiff_eq_pair X ha hb hd, E.liftDiff_eq_pair X ha hb hd, hγ, ← e]
    simp
  have hs : X.sign.prodMap (-X.sign) = X.sign.prodMap ((((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • X.sign) := by
    simp
  refine ⟨y, nonempty_koszulPresentation_of_pair (γ := optionPair γ X.sign)
    (optionPair_optionPair hγ X.sign_sign hσ) (x := (0, x)) (fun h => hx (congrArg Prod.snd h))
      (optionPair_killed X.sign_sign hx') (fun h u v => ?_)
        (fun h => Prod.ext (map_zero (X.rep h)) ?_) (fun u v => ?_)
          (Prod.ext (map_zero X.sign) ?_) fun s v => ?_⟩
  · refine map_optionPair (fun v => (X.sign_rep h v).symm) (h₀ h u) (fun v => ?_) v
    rw [h₁, hρ]
  · show (((E.twist h)⁻¹ : ℂˣ) : ℂ) • X.rep h x = x
    rw [hρx, smul_smul, Units.inv_mul, one_smul]
  · show X.sign.prodMap (-X.sign) _ = optionPair γ X.sign (-u, 0) (X.sign.prodMap (-X.sign) v)
    rw [hs]
    refine map_optionPair (fun _ => rfl) (by simp) (fun v => ?_) v
    rw [hσ, ← LinearMap.neg_apply, ← map_neg]
    exact congrArg (γ · (X.sign v)) (Prod.ext rfl neg_zero)
  · show -X.sign x = x
    rw [hσx, neg_neg]
  · refine (hd' s v).trans ((optionPair_apply γ X.sign _ _).trans ?_).symm
    rw [E.liftDiff_eq_pair X ha hb hd, E.liftDiff_eq_pair X ha hb hd]
    rfl

omit hd

variable {X}

/-- The push-forward of a Koszul factorization, twisted by the line of the equation, has one row
more: the equation and the rest of the potential. -/
theorem exists_koszulPresentation_twist {θ : StrongGroup G n ℓ → ℂˣ}
    (hθ : ∀ h, E.twist h = (θ (strongProj G n ℓ h))⁻¹) {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (P : KoszulPresentation a b (weightAction χ) X) :
    ∃ y : S.Point → ℂ, Nonempty (KoszulPresentation
      (fun k : Option ι => k.elim E.eqn fun k => (E.lift ⟨a k, P.left_mem k⟩).1)
      (fun k : Option ι => k.elim y fun k => (E.lift ⟨b k, P.right_mem k⟩).1)
      (weightAction fun k => k.elim θ χ)
      (E.koszul ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj X)) hF hF')) := by
  have hσ : ∀ u v, (-1 : ℂ) ^ 1 • X.sign (P.pair u v) =
      -P.pair u ((-1 : ℂ) ^ 1 • X.sign v) := fun u v => by
    rw [P.sign_pair, _root_.map_smul, smul_neg]
  have hρ : ∀ h u v, (E.twist h : ℂ) • X.rep h (P.pair (u, 0) v) =
      P.pair (weightAction χ h u, 0) ((E.twist h : ℂ) • X.rep h v) := fun h u v => by
    rw [P.rep_pair, _root_.map_smul]
  have h₁ : P.gens 1 ≠ 0 := by simp
  have hσ₁ : (-1 : ℂ) ^ 1 • X.sign (P.gens 1) = -P.gens 1 := by
    rw [P.sign_gens, map_one, pow_one, neg_one_smul]
  have hρ₁ : ∀ h, (E.twist h : ℂ) • X.rep h (P.gens 1) = (E.twist h : ℂ) • P.gens 1 := fun h => by
    rw [P.rep_gens, map_one]
  exact E.exists_koszulPresentation
    ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj X)) P.left_mem P.right_mem
      P.diff_eq_pair hF hF' P.sum_mul P.pair_pair hσ h₁ P.exists_smul_eq_iff hρ hρ₁ hσ₁
        (fun h u => (congrArg (· * u none) (congrArg Units.val (hθ h).symm)).trans (mul_comm _ _))
          fun h u => rfl

end Equation

end FurtherTheory
