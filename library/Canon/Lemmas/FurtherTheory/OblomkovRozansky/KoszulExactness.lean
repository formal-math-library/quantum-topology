import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.PushValue

/-!
# Exactness of Koszul complexes

The entries of `g` below the diagonal outside a block are a regular sequence: the maps from an
exterior algebra on generators `θ k` to functions that vanish on all multiples of `∑ g k θ k` are
themselves composites with the multiplication by `∑ g k θ k`, if their values on the part of degree
zero vanish where all `g k` do.

## Main definitions

* `FurtherTheory.IsKoszulExact`: the exactness.

## Main results

* `FurtherTheory.isKoszulExact_lowerG`: the entries outside a block.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z₀ Z S : BorelSpace G R₀ n ℓ}

/-- A linear map to cochains that is homogeneous of degree `p` for the parity and for
`G × T^ℓ × T_sc`. -/
structure IsValueMap {W Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (p : ℤ) (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (ρ' : Representation ℂ (EquivGroup G n ℓ) Y) (σ' : Y →ₗ[ℂ] Y) (φ : W →ₗ[ℂ] S.cochains Y) :
    Prop where
  map_sign : ∀ w, φ (σ w) = (-1 : ℂ) ^ p • signC σ' (φ w)
  map_weight : ∀ s w,
    φ (ρ (strongIncl G n ℓ s) w) = (s.2.2.2 : ℂ) ^ p • weightC ρ' s (φ w)

section ValueMap

variable {W Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] {p : ℤ}
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y}

theorem signC_constC (w : W) : signC σ (constC w : S.cochains W) = constC (σ w) :=
  Subtype.ext (funext fun T => funext fun z => by
    by_cases hT : T = ∅ <;> simp [Forms.totalSign, Forms.single, hT])

theorem weightC_constC (s : StrongGroup G n ℓ) (w : W) :
    weightC ρ s (constC w : S.cochains W) = constC (ρ (strongIncl G n ℓ s) w) :=
  Subtype.ext (funext fun T => funext fun z => by
    by_cases hT : T = ∅ <;> simp [Forms.single, hT])

/-- The values of an operator on the constants. -/
theorem isValueMap_constC {A : S.cochains W →ₗ[ℂ] S.cochains Y}
    (hA : IsFormMap ⊤ p ρ σ ρ' σ' A) : IsValueMap p ρ σ ρ' σ' (A ∘ₗ constC) where
  map_sign w := by
    rw [LinearMap.comp_apply, ← signC_constC, hA.map_sign]
    rfl
  map_weight s w := by
    rw [LinearMap.comp_apply, ← weightC_constC, hA.map_weight s trivial]
    rfl

/-- A homogeneous map to cochains extends to an operator. -/
theorem IsValueMap.exists_formMap {φ : W →ₗ[ℂ] S.cochains Y} (hφ : IsValueMap p ρ σ ρ' σ' φ)
    (h : IsParityRep R₀ ρ σ) (h' : IsParityRep R₀ ρ' σ') :
    ∃ A : S.cochains W →ₗ[ℂ] S.cochains Y, IsFormMap ⊤ p ρ σ ρ' σ' A ∧
      ∀ w, A (constC w) = φ w := by
  let f : S.Field W Y := fun T z =>
    LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ (S.cochains Y).subtype ∘ₗ φ
  have hf : IsHomogeneousFor S ⊤ ρ σ ρ' σ' p f :=
    { regular := fun T w => (φ w).2 T
      parity := fun T z w => by
        have e := congrFun₂ (congrArg Subtype.val (hφ.map_sign w)) T z
        show σ' ((φ w).1 T z) = (-1 : ℂ) ^ (p + T.card) • (φ (σ w)).1 T z
        rw [e, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_signC, Forms.totalSign,
          smul_smul, smul_smul, zpow_add₀ (by norm_num), zpow_natCast, mul_right_comm _ _ (_ ^ p),
          neg_one_zpow_mul_self, one_mul, ← mul_pow]
        simp
      equivariant := fun s _ T z w => by
        have e := congrFun₂ (congrArg Subtype.val (hφ.map_weight s w)) T (strongIncl G n ℓ s • z)
        show (φ (ρ (strongIncl G n ℓ s) w)).1 T (strongIncl G n ℓ s • z) = _ • ρ' _ ((φ w).1 T z)
        rw [e, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_weightC, inv_smul_smul,
          smul_smul, monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod, mul_comm] }
  exact ⟨_, isFormMap_actC h h' hf, fun w => Subtype.ext (coe_actC_constC f hf.regular w)⟩

end ValueMap

/-- Multiplications `θ k` and contractions `d k`, with the parity `σ` and the weights `χ k`. -/
structure IsExteriorFamily {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
    (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W)
    (χ : ι → StrongGroup G n ℓ → ℂˣ) (θ d : ι → Module.End ℂ W) : Prop where
  mul_mul : ∀ k l v, θ k (θ l v) = -θ l (θ k v)
  con_con : ∀ k l v, d k (d l v) = -d l (d k v)
  con_mul_self : ∀ k v, d k (θ k v) = v - θ k (d k v)
  con_mul : ∀ k l, k ≠ l → ∀ v, d k (θ l v) = -θ l (d k v)
  sign_mul : ∀ k v, σ (θ k v) = -θ k (σ v)
  sign_con : ∀ k v, σ (d k v) = -d k (σ v)
  rep_mul : ∀ s k v, ρ (strongIncl G n ℓ s) (θ k v) = (χ k s : ℂ) • θ k (ρ (strongIncl G n ℓ s) v)
  rep_con : ∀ s k v,
    ρ (strongIncl G n ℓ s) (d k v) = (((χ k s)⁻¹ : ℂˣ) : ℂ) • d k (ρ (strongIncl G n ℓ s) v)

/-- The complex of the functions `g k` is exact: a map `φ` that vanishes on the multiples of
`∑ g k θ k` is a composite with the multiplication by this sum, if its values on the vectors that
all contractions kill vanish on the image of `i`. -/
def IsKoszulExact (i : Z₀.Point → S.Point) {ι : Type} [Fintype ι] (g : ι → S.ring)
    (χ : ι → StrongGroup G n ℓ → ℂˣ) : Prop :=
  ∀ ⦃W Y : Type⦄ [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y}, IsParityRep R₀ ρ σ →
    IsParityRep R₀ ρ' σ' → ∀ {θ d : ι → Module.End ℂ W}, IsExteriorFamily ρ σ χ θ d →
    ∀ {p : ℤ} {φ : W →ₗ[ℂ] S.cochains Y}, IsValueMap p ρ σ ρ' σ' φ →
      (∀ w, ∑ k, mulC (g k) (φ (θ k w)) = 0) →
      (∀ w, (∀ k, d k w = 0) → ∀ T z, (φ w).1 T (i z) = 0) →
      ∃ ψ : W →ₗ[ℂ] S.cochains Y, IsValueMap (p - 1) ρ σ ρ' σ' ψ ∧
        ∀ w, ∑ k, mulC (g k) (ψ (θ k w)) = φ w

section Family

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W} {χ : ι → StrongGroup G n ℓ → ℂˣ}
  {θ d : ι → Module.End ℂ W}

theorem IsExteriorFamily.mul_self (h : IsExteriorFamily ρ σ χ θ d) (k : ι) (v : W) :
    θ k (θ k v) = 0 :=
  have : IsAddTorsionFree W := .of_isTorsionFree ℂ W
  self_eq_neg.1 (h.mul_mul k k v)

theorem IsExteriorFamily.con_self (h : IsExteriorFamily ρ σ χ θ d) (k : ι) (v : W) :
    d k (d k v) = 0 :=
  have : IsAddTorsionFree W := .of_isTorsionFree ℂ W
  self_eq_neg.1 (h.con_con k k v)

theorem IsExteriorFamily.comp {κ : Type*} (h : IsExteriorFamily ρ σ χ θ d) {e : κ → ι}
    (he : Function.Injective e) :
    IsExteriorFamily ρ σ (fun k => χ (e k)) (fun k => θ (e k)) fun k => d (e k) where
  mul_mul _ _ := h.mul_mul _ _
  con_con _ _ := h.con_con _ _
  con_mul_self _ := h.con_mul_self _
  con_mul _ _ hkl := h.con_mul _ _ (he.ne hkl)
  sign_mul _ := h.sign_mul _
  sign_con _ := h.sign_con _
  rep_mul s _ := h.rep_mul s _
  rep_con s _ := h.rep_con s _

/-- The projection to the vectors that one contraction kills commutes with the other
multiplications. -/
theorem IsExteriorFamily.con_mul_mul (h : IsExteriorFamily ρ σ χ θ d) {a k : ι} (hk : k ≠ a)
    (v : W) : d a (θ a (θ k v)) = θ k (d a (θ a v)) := by
  rw [h.mul_mul a, map_neg, h.con_mul _ _ hk.symm, neg_neg]

theorem IsExteriorFamily.con_mul_con (h : IsExteriorFamily ρ σ χ θ d) (a : ι) (v : W) :
    d a (θ a (d a v)) = d a v := by
  rw [h.con_mul_self, h.con_self, map_zero, sub_zero]

/-- A combination with antisymmetric terms vanishes. -/
theorem sum_sum_eq_zero {A κ : Type*} [AddCommGroup A] [Module ℂ A] [Fintype κ] {F : κ → κ → A}
    (h : ∀ k l, F k l = -F l k) : ∑ k, ∑ l, F k l = 0 := by
  have : IsAddTorsionFree A := .of_isTorsionFree ℂ A
  refine self_eq_neg.1 ?_
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← h]

/-- A map that vanishes on the multiples of `∑ m k θ k` is a composite with the multiplication by
this sum, once a part of it is so up to the multiples of `m a`. -/
theorem IsExteriorFamily.sum_quotient {A : Type*} [AddCommGroup A] [Module ℂ A] [Fintype ι]
    [DecidableEq ι] (h : IsExteriorFamily ρ σ χ θ d) {a : ι} {m : ι → Module.End ℂ A}
    (hm : ∀ k l v, m k (m l v) = m l (m k v)) (ha : Function.Injective (m a)) {φ ψ C : W →ₗ[ℂ] A}
    (hφ : ∀ w, ∑ k, m k (φ (θ k w)) = 0)
    (hC : ∀ w, m a (C w) = ∑ k : {k // k ≠ a}, m k (ψ (θ k (d a (θ a w)))) - φ (d a (θ a w)))
    (w : W) : ∑ k, m k (ψ (d a (θ a (θ k w))) - C (d a (θ k w))) = φ w := by
  have hφ' : ∀ w, ∑ k : {k // k ≠ a}, m k (φ (θ k w)) = -m a (φ (θ a w)) := fun w => by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hφ w]
    exact (Fintype.sum_eq_add_sum_subtype_ne (fun k => m k (φ (θ k w))) a).symm
  have hc : ∀ (k : {k // k ≠ a}) v, d a (θ a (θ k v)) = θ k (d a (θ a v)) := fun k =>
    h.con_mul_mul k.2
  have hq : ∑ k : {k // k ≠ a}, m k (C (θ k (d a w))) = φ (θ a (d a w)) := ha (by
    simp only [map_sum, hm a, hC, hc, h.con_mul_con, map_sub, Finset.sum_sub_distrib, hφ']
    rw [sum_sum_eq_zero fun k l => by rw [h.mul_mul, map_neg, map_neg, map_neg, hm], zero_sub,
      neg_neg])
  have hk : ∀ k : {k // k ≠ a}, m k (ψ (d a (θ a (θ k w))) - C (d a (θ k w))) =
      m k (ψ (θ k (d a (θ a w)))) + m k (C (θ k (d a w))) := fun k => by
    rw [hc, h.con_mul _ _ k.2.symm, map_neg, sub_neg_eq_add, map_add]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a, Fintype.sum_congr _ _ hk, Finset.sum_add_distrib, hq,
    h.mul_self, map_zero, map_zero, zero_sub, map_neg, hC, h.con_mul_self a (d a (θ a w)),
    h.con_self, map_zero, sub_zero, h.con_mul_self a w, map_sub]
  abel

end Family

section Operations

variable {W Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] {p : ℤ}
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y} {φ ψ : W →ₗ[ℂ] S.cochains Y}

theorem IsValueMap.sub (hφ : IsValueMap p ρ σ ρ' σ' φ) (hψ : IsValueMap p ρ σ ρ' σ' ψ) :
    IsValueMap p ρ σ ρ' σ' (φ - ψ) where
  map_sign w := by simp [hφ.map_sign, hψ.map_sign, smul_sub]
  map_weight s w := by simp [hφ.map_weight, hψ.map_weight, smul_sub]

theorem IsValueMap.comp (hφ : IsValueMap p ρ σ ρ' σ' φ) {e : Module.End ℂ W}
    (hσ : ∀ w, e (σ w) = σ (e w))
    (hρ : ∀ s w, e (ρ (strongIncl G n ℓ s) w) = ρ (strongIncl G n ℓ s) (e w)) :
    IsValueMap p ρ σ ρ' σ' (φ ∘ₗ e) where
  map_sign w := by simp [hσ, hφ.map_sign]
  map_weight s w := by simp [hρ, hφ.map_weight]

/-- Values that are carried to another space keep the parity and the weights. -/
theorem IsValueMap.carry (hφ : IsValueMap p ρ σ ρ' σ' φ) {f : Z.Point → S.Point}
    (hf : ∀ (h : EquivGroup G n ℓ) z, f (h • z) = h • f z) {P : S.cochains Y →ₗ[ℂ] Z.cochains Y}
    (hP : ∀ m T z, (P m).1 T z = m.1 T (f z)) : IsValueMap p ρ σ ρ' σ' (P ∘ₗ φ) where
  map_sign w := Subtype.ext (funext fun T => funext fun z => by
    simp [hP, hφ.map_sign, Forms.totalSign])
  map_weight s w := Subtype.ext (funext fun T => funext fun z => by
    simp [hP, hφ.map_weight, hf])

theorem mulC_weightC {g : S.ring} {c : ℂ} {s : StrongGroup G n ℓ}
    (h : ∀ z, g.1 (strongIncl G n ℓ s • z) = c * g.1 z) (m : S.cochains Y) :
    mulC g (weightC ρ' s m) = c • weightC ρ' s (mulC g m) :=
  Subtype.ext (funext fun T => funext fun z => by
    have e := h ((strongIncl G n ℓ s)⁻¹ • z)
    rw [smul_inv_smul] at e
    simp only [coe_mulC, coe_weightC, Submodule.coe_smul, Pi.smul_apply, e, map_smul]
    module)

variable {ι : Type*} {g : ι → S.ring} {χ : ι → StrongGroup G n ℓ → ℂˣ} {θ d : ι → Module.End ℂ W}
  (hg : ∀ k s z, (g k).1 (strongIncl G n ℓ s • z) = (χ k s * s.2.2.2 : ℂ) * (g k).1 z)
include hg

/-- The composite with the multiplication by `∑ g k θ k`. -/
theorem IsValueMap.sum_mulC [Fintype ι] (hθ : IsExteriorFamily ρ σ χ θ d)
    (hψ : IsValueMap (p - 1) ρ σ ρ' σ' ψ) :
    IsValueMap p ρ σ ρ' σ' (∑ k, mulC (g k) ∘ₗ ψ ∘ₗ θ k) where
  map_sign w := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : θ k (σ w) = -σ (θ k w) := by rw [hθ.sign_mul, neg_neg]
    rw [h, map_neg, hψ.map_sign, map_neg, map_smul, Equation.mulC_signC,
      zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    module
  map_weight s w := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg (fun v => mulC (g k) (ψ v)) (hθ.rep_mul s k w)
    simp only [map_smul, hψ.map_weight, mulC_weightC (hg k s), smul_smul] at h
    refine smul_right_injective _ (Units.ne_zero (χ k s)) (h.symm.trans ?_)
    simp only [smul_smul]
    rw [zpow_sub_one₀ (Units.ne_zero s.2.2.2)]
    congr 1
    field_simp

/-- The quotient of a value map by one of the functions, after the contraction. -/
theorem IsValueMap.comp_con (hθ : IsExteriorFamily ρ σ χ θ d) {a : ι}
    (ha : Function.Injective (mulC (g a) : Module.End ℂ (S.cochains Y)))
    (hψ : IsValueMap p ρ σ ρ' σ' (mulC (g a) ∘ₗ ψ)) :
    IsValueMap (p - 1) ρ σ ρ' σ' (ψ ∘ₗ d a) where
  map_sign w := ha (by
    have h : d a (σ w) = -σ (d a w) := by rw [hθ.sign_con, neg_neg]
    have e := hψ.map_sign (d a w)
    simp only [LinearMap.comp_apply] at e ⊢
    rw [h, map_neg, map_neg, e, map_smul, Equation.mulC_signC,
      zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    module)
  map_weight s w := ha (by
    have h : d a (ρ (strongIncl G n ℓ s) w) = (χ a s : ℂ) • ρ (strongIncl G n ℓ s) (d a w) := by
      rw [hθ.rep_con, smul_smul, Units.mul_inv, one_smul]
    have e := hψ.map_weight s (d a w)
    simp only [LinearMap.comp_apply] at e ⊢
    rw [h, map_smul, map_smul, e, map_smul, mulC_weightC (hg a s), smul_smul, smul_smul,
      zpow_sub_one₀ (Units.ne_zero s.2.2.2)]
    congr 1
    field_simp)

end Operations

theorem Equation.exists_valueMap (E : Equation Z S) {W Y : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Y] [Module ℂ Y] {p : ℤ} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    {σ : W →ₗ[ℂ] W} {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y}
    (hρ : IsParityRep R₀ ρ σ) (hρ' : IsParityRep R₀ ρ' σ') {φ : W →ₗ[ℂ] Z.cochains Y}
    (hφ : IsValueMap p ρ σ ρ' σ' φ) :
    ∃ ψ : W →ₗ[ℂ] S.cochains Y, IsValueMap p ρ σ ρ' σ' ψ ∧ ∀ w, E.res (ψ w) = φ w := by
  obtain ⟨A, hA, eA⟩ := hφ.exists_formMap hρ hρ'
  obtain ⟨B, hB, eB⟩ := E.exists_lift hρ hρ' hA
  refine ⟨B ∘ₗ constC, isValueMap_constC hB, fun w => ?_⟩
  rw [LinearMap.comp_apply, eB, ← eA]
  exact congrArg A (Subtype.ext (funext fun T => funext fun z => by
    by_cases hT : T = ∅ <;> simp [Forms.single, hT]))

/-- The functions on the zeros of an equation whose complex is exact, and the equation. -/
theorem IsKoszulExact.of_equation (E : Equation Z S) {i : Z₀.Point → Z.Point} {ι : Type} [Fintype ι]
    [DecidableEq ι] {g : ι → S.ring} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (hg : ∀ k s z, (g k).1 (strongIncl G n ℓ s • z) = (χ k s * s.2.2.2 : ℂ) * (g k).1 z) {a : ι}
    (ha : g a = E.fn)
    (h : IsKoszulExact i (fun k : {k // k ≠ a} => ⟨_, E.regular _ (g k).2⟩) fun k => χ k) :
    IsKoszulExact (fun z => E.toFun (i z)) g χ := by
  intro W Y _ _ _ _ ρ σ ρ' σ' hρ hρ' θ d hθ p φ hφ h₁ h₂
  have hθ' := hθ.comp (Subtype.val_injective (p := fun k => k ≠ a))
  let e : Module.End ℂ W := d a * θ a
  have hde : ∀ v, d a (e v) = 0 := fun v => hθ.con_self a (θ a v)
  have heθ : ∀ (k : {k // k ≠ a}) v, e (θ k v) = θ k (e v) := fun k => hθ.con_mul_mul k.2
  have heσ : ∀ v, e (σ v) = σ (e v) := fun v => by
    show d a (θ a (σ v)) = σ (d a (θ a v))
    rw [hθ.sign_con, hθ.sign_mul, map_neg, neg_neg]
  have heρ : ∀ s v, e (ρ (strongIncl G n ℓ s) v) = ρ (strongIncl G n ℓ s) (e v) := fun s v => by
    show d a (θ a (ρ _ v)) = ρ _ (d a (θ a v))
    rw [hθ.rep_con, hθ.rep_mul, map_smul, smul_smul, Units.inv_mul, one_smul]
  have hres : ∀ (k : {k // k ≠ a}) (m : S.cochains Y), E.res (mulC (g k) m) =
      mulC ⟨_, E.regular _ (g k).2⟩ (E.res m) := fun k m =>
    Subtype.ext (funext fun T => funext fun z => by simp)
  obtain ⟨ψ₁, hψ₁, e₁⟩ := h hρ hρ' hθ' (φ := E.res ∘ₗ φ ∘ₗ e)
    ((hφ.comp heσ heρ).carry E.map_smul E.coe_res)
    (fun w => by
      have := congrArg E.res (h₁ (e w))
      rw [Fintype.sum_eq_add_sum_subtype_ne _ a, ha, map_add, E.res_mulC_fn, zero_add, map_sum,
        map_zero] at this
      simpa only [hres, heθ, LinearMap.comp_apply] using this)
    (fun w hw T z => by
      refine (E.coe_res _ T _).trans (h₂ (e w) (fun k => ?_) T z)
      by_cases hk : k = a
      · rw [hk, hde]
      · show d k (d a (θ a w)) = 0
        rw [hθ.con_con, hθ.con_mul _ _ hk, hw ⟨k, hk⟩, map_zero, neg_zero, map_zero, neg_zero])
  obtain ⟨ψ, hψ, eψ⟩ := E.exists_valueMap hρ hρ' hψ₁
  let D : W →ₗ[ℂ] S.cochains Y := (∑ k : {k // k ≠ a}, mulC (g k) ∘ₗ ψ ∘ₗ θ k - φ) ∘ₗ e
  have hD : IsValueMap p ρ σ ρ' σ' D :=
    ((hψ.sum_mulC (g := fun k : {k // k ≠ a} => g k) (fun k => hg k) hθ').sub hφ).comp heσ heρ
  have hD' : ∀ w, D w = ∑ k : {k // k ≠ a}, mulC (g k) (ψ (θ k (e w))) - φ (e w) := fun w => by
    simp [D, LinearMap.sum_apply]
  choose c hc using fun w => E.exists_mulC_fn_eq (D w) (by
    rw [hD', map_sub, map_sum]
    simp only [hres, eψ]
    rw [e₁, sub_eq_zero]
    exact congrArg (fun v => E.res (φ v)) (hθ.con_mul_con a _))
  let C : W →ₗ[ℂ] S.cochains Y :=
    { toFun := c
      map_add' := fun w w' => E.mulC_fn_injective (by rw [hc, map_add D, map_add, hc, hc])
      map_smul' := fun t w => E.mulC_fn_injective (by
        rw [hc, map_smul D, RingHom.id_apply, map_smul, hc]) }
  rw [← ha] at hc
  have hi : Function.Injective (mulC (g a) : Module.End ℂ (S.cochains Y)) :=
    ha ▸ E.mulC_fn_injective
  refine ⟨ψ ∘ₗ e - C ∘ₗ d a, (hψ.comp heσ heρ).sub (IsValueMap.comp_con hg hθ hi ?_),
    hθ.sum_quotient (a := a) (m := fun k => mulC (g k)) (ψ := ψ) (C := C)
      (fun k l m => Subtype.ext (funext fun T => funext fun z => smul_comm _ _ _)) hi h₁ fun w =>
        (hc w).trans (hD' w)⟩
  convert hD using 1
  exact LinearMap.ext hc

/-- The complex of no functions is exact if every point is in the image. -/
theorem isKoszulExact_of_isEmpty {i : Z₀.Point → S.Point} (hi : Function.Surjective i) {ι : Type}
    [Fintype ι] [IsEmpty ι] (g : ι → S.ring) (χ : ι → StrongGroup G n ℓ → ℂˣ) :
    IsKoszulExact i g χ := by
  intro W Y _ _ _ _ ρ σ ρ' σ' _ _ θ d _ p φ _ _ h
  refine ⟨0, ⟨fun _ => by simp, fun _ _ => by simp⟩, fun w => ?_⟩
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  obtain ⟨z, rfl⟩ := hi z
  rw [h w (fun k => isEmptyElim k)]
  simp

/-- Nothing changes under the identification with the space of all points. -/
theorem IsKoszulExact.whole {V : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] (hV : ∀ z, z ∈ V) {i : Z₀.Point → (S.restrictSpace V).Point}
    {ι : Type} [Fintype ι] {g : ι → S.ring} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    (h : IsKoszulExact i (fun k => ⟨_, (S.inclusion V).regular _ (g k).2⟩) χ) :
    IsKoszulExact (fun z => (i z).1) g χ := by
  intro W Y _ _ _ _ ρ σ ρ' σ' hρ hρ' θ d hθ p φ hφ h₁ h₂
  let P : S.cochains Y →ₗ[ℂ] (S.restrictSpace V).cochains Y :=
    { toFun := fun m => ⟨fun T z => m.1 T z.1, fun T =>
        comp_mem_regularMaps _ (S.inclusion V).regular (m.2 T)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Q : (S.restrictSpace V).cochains Y →ₗ[ℂ] S.cochains Y :=
    { toFun := fun m => ⟨fun T z => m.1 T ⟨z, hV z⟩, fun T =>
        comp_mem_regularMaps _ (toWhole S hV).regular (m.2 T)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨ψ, hψ, e⟩ := h hρ hρ' hθ (φ := P ∘ₗ φ)
    (hφ.carry (S.inclusion V).map_smul fun _ _ _ => rfl)
    (fun w => by
      have := congrArg P (h₁ w)
      rw [map_sum, map_zero] at this
      exact this)
    fun w hw T z => h₂ w hw T z
  refine ⟨Q ∘ₗ ψ, hψ.carry (toWhole S hV).map_smul fun _ _ _ => rfl, fun w => ?_⟩
  have := congrArg Q (e w)
  rw [map_sum] at this
  exact this

section Lower

variable {n : ℕ} {A R : Finset (Root n 1)}

/-- The functions of the remaining entries, where the entries in `A` vanish. -/
theorem isKoszulExact_of_lowerLocus {Z₀ : BorelSpace Unit unitFunctions n 2}
    (hA : IsWideClosed A) (hR : A ⊆ R) {i : Z₀.Point → (lowerSpace A hA).Point}
    (h : ∀ {ι : Type} [Fintype ι] {e : ι → Root n 1}, Function.Injective e →
      (∀ b, b ∈ Set.range e ↔ b ∈ R ∧ b ∉ A) → IsKoszulExact i
        (fun k => ⟨fun z => lowerG (e k) z.1, lowerG (e k), g_mem_reducedRing _ _, rfl⟩)
        fun k s => lowerTwist (e k) (strongIncl Unit n 2 s))
    {ι : Type} [Fintype ι] {e : ι → Root n 1} (he : Function.Injective e)
    (he' : ∀ b, b ∈ Set.range e ↔ b ∈ R) :
    IsKoszulExact (S := reducedSpace n) (fun z => (i z).1)
      (fun k => ⟨lowerG (e k), g_mem_reducedRing _ _⟩)
      fun k s => lowerTwist (e k) (strongIncl Unit n 2 s) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ lowerLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      exact IsKoszulExact.whole (g := fun k => ⟨lowerG (e k), g_mem_reducedRing _ _⟩) hV
        (h he (by simpa using he'))
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerIncl A hA hB)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hb, rfl⟩)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
        (fun k => k.elim) linearIndependent_empty_type
      let E := lowerStep ha hB lift h₁ h₂
      refine ih _ (Finset.erase_ssubset ha) hB ((Finset.erase_subset a A).trans hR)
        (i := fun z => E.toFun (i z)) fun {κ} _ f hf hf' => ?_
      classical
      obtain ⟨k, hk⟩ := (hf' a).2 ⟨hR ha, Finset.notMem_erase a A⟩
      refine IsKoszulExact.of_equation E (fun l s z => ?_) (a := k)
        (Subtype.ext (funext fun z => congrArg (lowerG · z.1) hk))
        (h (hf.comp Subtype.val_injective) fun b => ?_)
      · refine (hasWeight_lowerG (f l) s z.1).trans (congrArg (· * lowerG (f l) z.1) ?_)
        exact (Units.inv_mul_cancel_right _ s.2.2.2).symm
      · refine ⟨?_, fun hb => ?_⟩
        · rintro ⟨⟨l, hl⟩, rfl⟩
          obtain ⟨h₁, h₂⟩ := (hf' (f l)).1 ⟨l, rfl⟩
          exact ⟨h₁, fun h => h₂ (Finset.mem_erase.2 ⟨fun e => hl (hf (e.trans hk.symm)), h⟩)⟩
        · obtain ⟨l, rfl⟩ := (hf' b).2 ⟨hb.1, fun h => hb.2 (Finset.mem_of_mem_erase h)⟩
          exact ⟨⟨l, fun e => hb.2 (e ▸ hk ▸ ha)⟩, rfl⟩

/-- The entries of `g` below the diagonal outside a block are a regular sequence. -/
theorem isKoszulExact_lowerG {b : Fin n → ℕ} (hb : Monotone b) :
    IsKoszulExact (parabolicInclusion b hb).toFun
      (fun k : outerRoots b => (⟨lowerG k.1, g_mem_reducedRing _ _⟩ : (reducedSpace n).ring))
      fun k s => lowerTwist k.1 (strongIncl Unit n 2 s) := by
  let i : (parabolicSpace b hb).Point →
      (lowerSpace (outerRoots b) (isWideClosed_outerRoots hb)).Point := fun z =>
    ⟨z.1, (SetLike.ext_iff.1 (lowerLocus_outerRoots hb) z.1).2 z.2⟩
  refine isKoszulExact_of_lowerLocus (isWideClosed_outerRoots hb) subset_rfl (i := i)
    (e := Subtype.val) (fun {κ} _ f _ hf => ?_) Subtype.val_injective fun b => by simp
  have : IsEmpty κ := ⟨fun k => by simpa using (hf (f k)).1 ⟨k, rfl⟩⟩
  have hi : Function.Surjective i := fun z =>
    ⟨⟨z.1, (SetLike.ext_iff.1 (lowerLocus_outerRoots hb) z.1).1 z.2⟩, rfl⟩
  exact isKoszulExact_of_isEmpty hi _ _

end Lower

end FurtherTheory
