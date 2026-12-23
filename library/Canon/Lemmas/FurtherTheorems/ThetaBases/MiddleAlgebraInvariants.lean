/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.ThetaBases.MiddleAlgebra

/-!
# The middle cluster algebra of `X` is an algebra of invariants

The torus `T_N°` acts on the middle cluster algebra of `A_prin`: the theta function of `(m, n)` has
the weight `m - p*(n)`. Gross, Hacking, Keel and Kontsevich define the middle cluster algebra of `X`
as the invariant part.

## Main results

* `FurtherTheorems.ThetaBases.exists_torusAction`: the action of the torus `T_N°`.
* `FurtherTheorems.ThetaBases.isMiddleAlgebraX_iff_invariants`: `mid(X)` is the invariant part.
* `FurtherTheorems.ThetaBases.exists_isMiddleAlgebraX`: it exists for every seed.
* `FurtherTheorems.ThetaBases.IsMiddleAlgebraX.existsUnique_algEquiv`: it is unique.
-/

noncomputable section

open Cluster Cluster.ScatteringDiagram FurtherTheory.MiddleProduct Matrix

namespace FurtherTheorems.ThetaBases

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+} {P : Matrix ι ι ℤ}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix
    (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
  {h : 𝔇.IsClusterDiagram (Sum.elim d d)}
  {M M' : Type*} [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']
  {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}

/-- The weight `m - p*(n)` of a point `(m, n)` of `M° ⊕ N` under the torus `T_N°`, whose lattice of
characters is `M°`. -/
def torusWeight (P : Matrix ι ι ℤ) (g : ι ⊕ ι → ℤ) : ι → ℤ :=
  g ∘ Sum.inl - P *ᵥ (g ∘ Sum.inr)

/-- The product of theta functions adds the weights. -/
theorem torusWeight_of_repr_ne_zero (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) {p q r : Θ}
    (hr : ϑ.repr (ϑ p * ϑ q) r ≠ 0) : torusWeight P r = torusWeight P p + torusWeight P q := by
  have hc := hϑ.2.2.2 p q r
  rw [coordinateProduct_single_one] at hc
  by_cases hν : ∃ ν, dualBasisPoint (Sum.elim d d) r.1 = dualBasisPoint (Sum.elim d d) p.1 +
      dualBasisPoint (Sum.elim d d) q.1 + wallExponent (principalCoefficientMatrix
        (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) ν
  · obtain ⟨ν, e⟩ := hν
    have e' : r.1 = p.1 + q.1 + Sum.elim (P *ᵥ degreeCoord ν) (degreeCoord ν) := by
      refine dualBasisHom_injective (Sum.elim d d) (e.trans ?_)
      rw [map_add, map_add]
      exact congrArg _ (wallExponent_principalCoefficientMatrix _ d (fun a j => P a j)
        (fun _ _ => rfl) ν)
    have e1 : r.1 ∘ Sum.inr = p.1 ∘ Sum.inr + q.1 ∘ Sum.inr + degreeCoord ν := by
      rw [e']
      rfl
    have e2 : r.1 ∘ Sum.inl = p.1 ∘ Sum.inl + q.1 ∘ Sum.inl + P *ᵥ degreeCoord ν := by
      rw [e']
      rfl
    rw [torusWeight, torusWeight, torusWeight, e1, e2, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  · exact absurd (hc.unique (h.hasStructureConstant_zero (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _) fun ν e => hν ⟨ν, e⟩)) hr

omit [Fintype ι] [DecidableEq ι] [CharZero k] in
theorem repr_constr_smul (ϑ : Module.Basis Θ k M) (c : Θ → k) (x : M) (r : Θ) :
    ϑ.repr (ϑ.constr k (fun p => c p • ϑ p) x) r = c r * ϑ.repr x r := by
  classical
  have e : Finsupp.lapply r ∘ₗ ϑ.repr.toLinearMap ∘ₗ ϑ.constr k (fun p => c p • ϑ p) =
      c r • (Finsupp.lapply r ∘ₗ ϑ.repr.toLinearMap) := ϑ.ext fun p => by
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, LinearEquiv.coe_coe, map_smul,
      Module.Basis.repr_self, Finsupp.lapply_apply, LinearMap.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with hp
    · rw [hp]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun e x

/-- **The torus `T_N°` acts on the middle cluster algebra of `A_prin`** by automorphisms, and the
theta functions are its eigenvectors: a point `τ`, given by the values of the characters, multiplies
the theta function of `(m, n)` by the value of its weight `m - p*(n)`. -/
theorem exists_torusAction (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) :
    ∃ ρ : (Multiplicative (ι → ℤ) →* kˣ) →* (M →ₐ[k] M),
      ∀ τ (p : Θ), ρ τ (ϑ p) = (τ (.ofAdd (torusWeight P p)) : k) • ϑ p := by
  classical
  let L (τ : Multiplicative (ι → ℤ) →* kˣ) : M →ₗ[k] M :=
    ϑ.constr k fun p => (τ (.ofAdd (torusWeight P p)) : k) • ϑ p
  have hL (τ x r) : ϑ.repr (L τ x) r = τ (.ofAdd (torusWeight P r)) * ϑ.repr x r :=
    repr_constr_smul ϑ (fun p : Θ => (τ (.ofAdd (torusWeight P p)) : k)) x r
  have hb (τ p) : L τ (ϑ p) = (τ (.ofAdd (torusWeight P p)) : k) • ϑ p := ϑ.constr_basis _ _ _
  have hcomp (τ τ' x) : L (τ * τ') x = L τ (L τ' x) := ϑ.repr.injective (Finsupp.ext fun r => by
    rw [hL, hL, hL, MonoidHom.mul_apply, Units.val_mul, mul_assoc])
  have hid (x) : L 1 x = x := ϑ.repr.injective (Finsupp.ext fun r => by
    rw [hL, MonoidHom.one_apply, Units.val_one, one_mul])
  have hmul (τ x y) : L τ (x * y) = L τ x * L τ y := by
    suffices e : (LinearMap.mul k M).compr₂ (L τ) = (LinearMap.mul k M).compl₁₂ (L τ) (L τ) from
      LinearMap.congr_fun₂ e x y
    refine ϑ.ext fun p => ϑ.ext fun q => ϑ.repr.injective (Finsupp.ext fun r => ?_)
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.mul_apply', hL, hb, hb, smul_mul_smul_comm, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
    by_cases hr : ϑ.repr (ϑ p * ϑ q) r = 0
    · rw [hr, mul_zero, mul_zero]
    · rw [torusWeight_of_repr_ne_zero hϑ hr, ofAdd_add, map_mul, Units.val_mul]
  have hone (τ) : L τ 1 = 1 := by
    have h1 : L τ (L τ⁻¹ 1) = 1 :=
      (hcomp τ τ⁻¹ 1).symm.trans ((congrArg (L · 1) (mul_inv_cancel τ)).trans (hid 1))
    have h2 := hmul τ 1 (L τ⁻¹ 1)
    rwa [one_mul, h1, mul_one, eq_comm] at h2
  exact ⟨{ toFun τ := AlgHom.ofLinearMap (L τ) (hone τ) (hmul τ)
           map_one' := AlgHom.ext hid
           map_mul' τ τ' := AlgHom.ext (hcomp τ τ') }, hb⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A weight at which all points of the torus have the value `1` is zero. -/
theorem eq_zero_of_forall_torus (w : ι → ℤ)
    (hw : ∀ τ : Multiplicative (ι → ℤ) →* kˣ, τ (.ofAdd w) = 1) : w = 0 := by
  funext i
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h1 := congrArg Units.val (hw
    { toFun n := Units.mk0 2 h2 ^ n.toAdd i
      map_one' := zpow_zero _
      map_mul' a b := zpow_add _ _ _ })
  have h3 : (2 : ℚ) ^ w i = 1 := Rat.cast_injective (α := k) (by
    rw [Rat.cast_zpow, Rat.cast_ofNat, Rat.cast_one]
    simpa using h1)
  exact (zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)) (by simpa using h3)

/-- **`mid(X)` is the invariant part of `mid(A_prin)`.**  Let `ρ` be the action of the torus `T_N°`
on `mid(A_prin)`. An algebra with a basis is the middle cluster algebra of `X` exactly when the
basis is labelled by the `n` with `(-p*(n), -n)` in the set `Θ` of `A_prin` and the algebra is the
invariant part of `mid(A_prin)`, in which the basis vector of `n` is the theta function of
`(-p*(n), -n)`. -/
theorem isMiddleAlgebraX_iff_invariants {s : CoordinateSeed ι} {hd : ∀ i, s.d i = (d i : ℕ)}
    {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen}
    {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    {ρ : (Multiplicative (ι → ℤ) →* kˣ) →* (M →ₐ[k] M)}
    (hρ : ∀ τ (p : Θ), ρ τ (ϑ p) = (τ (.ofAdd (torusWeight P p)) : k) • ϑ p)
    {Θ' : Set (ι → ℤ)} (ϑ' : Module.Basis Θ' k M') :
    IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ' ↔ Θ' = {n | Sum.elim (-(P *ᵥ n)) (-n) ∈ Θ} ∧
      ∃ f : M' →ₐ[k] M, Function.Injective f ∧ Set.range f = {x | ∀ τ, ρ τ x = x} ∧
        ∀ n : Θ', ∃ p : Θ, p.1 = Sum.elim (-(P *ᵥ n.1)) (-n.1) ∧ f (ϑ' n) = ϑ p := by
  classical
  have hset : {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h} =
      {n | Sum.elim (-(P *ᵥ n)) (-n) ∈ Θ} := by
    rw [hϑ.1]
    rfl
  rw [IsMiddleAlgebraX, hset]
  refine and_congr_right fun hΘ => ?_
  subst hΘ
  let ξ (n : {n | Sum.elim (-(P *ᵥ n)) (-n) ∈ Θ}) : Θ := ⟨_, n.2⟩
  have hξ : Function.Injective ξ := fun a b e => Subtype.ext (funext fun i => neg_injective
    (congrFun (congrArg Subtype.val e) (Sum.inr i)))
  have hw (n) : torusWeight P (ξ n) = 0 := by
    change -(P *ᵥ n.1) - P *ᵥ (-n.1) = 0
    rw [Matrix.mulVec_neg, sub_self]
  have hw' (p : Θ) (hp : torusWeight P p = 0) : ∃ n, ξ n = p := by
    have e : Sum.elim (-(P *ᵥ (-(p.1 ∘ Sum.inr)))) (-(-(p.1 ∘ Sum.inr))) = p.1 := by
      rw [Matrix.mulVec_neg, neg_neg, neg_neg, ← sub_eq_zero.1 hp, Sum.elim_comp_inl_inr]
    refine ⟨⟨-(p.1 ∘ Sum.inr), ?_⟩, Subtype.ext e⟩
    rw [Set.mem_ofPred_eq, e]
    exact p.2
  let f : M' →ₗ[k] M := ϑ'.constr k (ϑ ∘ ξ)
  have hfξ (n) : f (ϑ' n) = ϑ (ξ n) := ϑ'.constr_basis _ _ _
  have hf (x : M') : ϑ.repr (f x) = Finsupp.mapDomain ξ (ϑ'.repr x) := by
    refine LinearMap.congr_fun (f := ϑ.repr.toLinearMap ∘ₗ f)
      (g := Finsupp.lmapDomain k k ξ ∘ₗ ϑ'.repr.toLinearMap) (ϑ'.ext fun n => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hfξ, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      ϑ.repr_self, ϑ'.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hf1 (x n) : ϑ.repr (f x) (ξ n) = ϑ'.repr x n := by rw [hf, Finsupp.mapDomain_apply hξ]
  have hf0 (x) (r : Θ) (hr : torusWeight P r ≠ 0) : ϑ.repr (f x) r = 0 := by
    rw [hf]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨n, rfl⟩
    exact hr (hw n)
  have hinj : Function.Injective f := fun x y e => ϑ'.repr.injective (Finsupp.ext fun n => by
    rw [← hf1, e, hf1])
  have hrρ (τ x r) : ϑ.repr (ρ τ x) r = τ (.ofAdd (torusWeight P r)) * ϑ.repr x r := by
    rw [← repr_constr_smul ϑ fun p : Θ => (τ (.ofAdd (torusWeight P p)) : k)]
    refine congrArg (ϑ.repr · r) (LinearMap.congr_fun (f := (ρ τ).toLinearMap)
      (ϑ.ext fun p => ?_) x)
    rw [ϑ.constr_basis]
    exact hρ τ p
  have hrange : Set.range f = {x | ∀ τ, ρ τ x = x} := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨x, rfl⟩ τ
      refine ϑ.repr.injective (Finsupp.ext fun r => ?_)
      rw [hrρ]
      by_cases hr : torusWeight P r = 0
      · rw [hr, ofAdd_zero, map_one, Units.val_one, one_mul]
      · rw [hf0 x r hr, mul_zero]
    · refine ⟨ϑ'.repr.symm (Finsupp.comapDomain ξ (ϑ.repr x) hξ.injOn),
        ϑ.repr.injective (Finsupp.ext fun r => ?_)⟩
      by_cases hr : torusWeight P r = 0
      · obtain ⟨n, rfl⟩ := hw' r hr
        rw [hf1, LinearEquiv.apply_symm_apply, Finsupp.comapDomain_apply]
      · rw [hf0 _ r hr]
        by_contra h0
        refine hr (eq_zero_of_forall_torus (k := k) _ fun τ => Units.ext ?_)
        have h1 := hrρ τ x r
        rw [hx τ] at h1
        exact (mul_eq_right₀ (Ne.symm h0)).1 h1.symm
  constructor
  · intro hX
    have hmul (x y) : f (x * y) = f x * f y := by
      suffices e : (LinearMap.mul k M').compr₂ f = (LinearMap.mul k M).compl₁₂ f f from
        LinearMap.congr_fun₂ e x y
      refine ϑ'.ext fun a => ϑ'.ext fun b => ϑ.repr.injective (Finsupp.ext fun r => ?_)
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.mul_apply', hfξ, hfξ]
      by_cases hr : torusWeight P r = 0
      · obtain ⟨c, rfl⟩ := hw' r hr
        have h1 := hX.2.2 a b c
        have h2 := hϑ.2.2.2 (ξ a) (ξ b) (ξ c)
        rw [coordinateProduct_single_one] at h1 h2
        rw [hf1]
        exact h1.unique h2
      · rw [hf0 _ r hr]
        by_contra h0
        exact hr ((torusWeight_of_repr_ne_zero hϑ (Ne.symm h0)).trans (by rw [hw, hw, add_zero]))
    have hone : f 1 = 1 := by
      obtain ⟨y, hy⟩ : (1 : M) ∈ Set.range f := hrange ▸ fun τ => map_one (ρ τ)
      have h1 := hmul 1 y
      rwa [one_mul, hy, mul_one, eq_comm] at h1
    exact ⟨AlgHom.ofLinearMap f hone hmul, hinj, hrange, fun n => ⟨ξ n, rfl, hfξ n⟩⟩
  · rintro ⟨g, -, -, hg⟩
    have hgf : g.toLinearMap = f := ϑ'.ext fun n => by
      obtain ⟨p, hp, e⟩ := hg n
      rw [hfξ]
      exact e.trans (congrArg ϑ (Subtype.ext hp))
    refine ⟨hset.ge, fun a b r hr => hϑ.2.2.1 (ξ a) (ξ b) _ hr, fun a b c => ?_⟩
    have h1 := hϑ.2.2.2 (ξ a) (ξ b) (ξ c)
    rw [coordinateProduct_single_one, ← hfξ, ← hfξ, ← hgf] at h1
    rw [coordinateProduct_single_one, ← hf1, ← hgf]
    exact (map_mul g (ϑ' a) (ϑ' b)).symm ▸ h1

/-- The middle cluster algebra of `X` exists for every seed. -/
theorem exists_isMiddleAlgebraX.{u, v} {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {k : Type u} [Field k] [CharZero k] {d : ι → ℕ+} (s : CoordinateSeed ι)
    (hd : ∀ i, s.d i = (d i : ℕ)) (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
      (ϑ : Module.Basis Θ k M), IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ := by
  obtain ⟨h₀, mul, hmul, hassoc, hcomm, hone⟩ := exists_isMiddleProductX s hd hex P hP h rfl
  obtain ⟨M, _, _, ϑ, -, hϑ⟩ := exists_algebra_basis mul _ hassoc hcomm hone
  exact ⟨M, inferInstance, inferInstance, _, ϑ, rfl,
    (LinearMap.ext₂ hϑ : coordinateProduct ϑ = mul) ▸ hmul⟩

/-- The middle cluster algebra of `X` is unique: exactly one isomorphism of algebras between two of
them preserves the theta functions, also when two diagrams represent the cluster diagram. -/
theorem IsMiddleAlgebraX.existsUnique_algEquiv {s : CoordinateSeed ι}
    {hd : ∀ i, s.d i = (d i : ℕ)} {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen}
    {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
    {𝔇' : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)} {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ k M'} (hϑ : IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ)
    (hϑ' : IsMiddleAlgebraX s hd hex P hP 𝔇' h' ϑ') : ∃! e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  existsUnique_algEquiv_of_repr_mul fun p q r => by
    have h1 := hϑ.2.2.2 p q r
    have h2 := hϑ'.2.2.2 p q r
    rw [coordinateProduct_single_one] at h1 h2
    exact ((hasStructureConstant_iff_of_isClusterDiagram h h'
      (wallExponent_principal_injective _ d) (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _)).1 h1).unique h2

end FurtherTheorems.ThetaBases

end
