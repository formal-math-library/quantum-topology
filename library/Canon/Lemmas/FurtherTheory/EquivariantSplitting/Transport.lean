import Canon.MatrixFactorization.Equivariant.Torus

/-!
# Transport of Chevalley–Eilenberg forms

A map of spaces that carries the root subgroups of one action to those of another, up to a factor
for each root, pulls back forms with values in representations.  The pull-back commutes with the
Chevalley–Eilenberg differential, up to a factor, and with the action of fields of operators.

Instances are the orbit maps of a point, the translations of a group, and the action of the torus.

## Main definitions

* `FurtherTheory.EquivariantSplitting.pullForm`: the pull-back of forms.

## Main results

* `FurtherTheory.EquivariantSplitting.pullForm_ceOn`: the pull-back commutes with the differential.
* `FurtherTheory.EquivariantSplitting.act_pullForm`: the pull-back commutes with the action of
  fields.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

section Forms

variable {I Y Z V V' : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V']

/-- The coefficients of the product of a generator and a form. -/
theorem ext_coeff (a : I) (m : Finset I → Z → V) (T : Finset I) (z : Z) :
    Forms.ext a m T z =
      if a ∈ T then Forms.shuffle {a} (T.erase a) • m (T.erase a) z else 0 := by
  by_cases h : a ∈ T
  · rw [if_pos h, Forms.ext, Forms.mul, Finset.sum_eq_single_of_mem {a}
      (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 h))
      fun U _ hU => by simp [Forms.single_apply_ne hU]]
    simp [Forms.single_apply_self, Finset.sdiff_singleton_eq_erase]
  · rw [if_neg h, Forms.ext, Forms.mul]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [Forms.single_apply_ne fun e : U = {a} =>
      h (Finset.singleton_subset_iff.1 (e ▸ Finset.mem_powerset.1 hU))]
    simp

/-- The pull-back of forms along a map of spaces `φ` and a linear map of values `L`, with the
factor `κ a` for the generator `ξ_a`. -/
def pullForm (κ : I → ℂ) (φ : Y → Z) (L : V →ₗ[ℂ] V') :
    (Finset I → Z → V) →ₗ[ℂ] (Finset I → Y → V') where
  toFun m T u := (∏ a ∈ T, κ a) • L (m T (φ u))
  map_add' m m' := by
    funext T u
    simp
  map_smul' c m := by
    funext T u
    simp [smul_comm c]

variable (κ : I → ℂ) (φ : Y → Z) (L : V →ₗ[ℂ] V')

omit [LinearOrder I] in
@[simp] theorem pullForm_apply (m : Finset I → Z → V) (T : Finset I) (u : Y) :
    pullForm κ φ L m T u = (∏ a ∈ T, κ a) • L (m T (φ u)) :=
  rfl

theorem pullForm_ext (a : I) (m : Finset I → Z → V) :
    pullForm κ φ L (Forms.ext a m) = κ a • Forms.ext a (pullForm κ φ L m) := by
  funext T u
  simp only [pullForm_apply, Pi.smul_apply, ext_coeff]
  split_ifs with h
  · rw [← Finset.mul_prod_erase T κ h, map_smul, mul_smul, smul_comm (∏ b ∈ T.erase a, κ b)]
  · simp

theorem pullForm_int (a : I) (m : Finset I → Z → V) :
    κ a • pullForm κ φ L (Forms.int a m) = Forms.int a (pullForm κ φ L m) := by
  funext T u
  simp only [pullForm_apply, Pi.smul_apply, Forms.int]
  split_ifs with h
  · simp
  · rw [Finset.prod_insert h, map_smul, mul_smul, smul_comm (Forms.shuffle {a} T),
      smul_comm (Forms.shuffle {a} T)]

end Forms

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S Q : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {ρ' : Representation ℂ (EquivGroup G n ℓ) W'}

/-- The pull-back of a cochain along a regular map is a cochain. -/
theorem pullForm_mem_cochains {φ : Q.Point → S.Point}
    (hφ : ∀ a ∈ S.ring, (fun u => a (φ u)) ∈ Q.ring) (κ : Root n ℓ → ℂ) (L : W →ₗ[ℂ] W')
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    pullForm κ φ L m ∈ Q.cochains W' := fun T =>
  Submodule.smul_mem _ (∏ a ∈ T, κ a) (linearMap_comp_mem_regularMaps L (f := fun u => m T (φ u))
    (comp_mem_regularMaps φ hφ (hm T)))

/-- A root subgroup moves past an element of the torus, scaled by the inverse of the root. -/
theorem rootSubgroup_mul_strongIncl (s : StrongGroup G n ℓ) (a : Root n ℓ) (t : ℂ) :
    rootSubgroup (G := G) a t * strongIncl G n ℓ s = strongIncl G n ℓ s *
      rootSubgroup a ((s.2.1 a.copy a.col : ℂ) * (s.2.1 a.copy a.row : ℂ)⁻¹ * t) := by
  refine Prod.ext (by simp [rootSubgroup]) (Prod.ext (funext fun k => ?_) (by simp [rootSubgroup]))
  by_cases hk : k = a.copy
  · subst hk
    refine Subtype.ext (Units.ext ?_)
    simp only [rootSubgroup, strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, Prod.snd_mul,
      Prod.fst_mul, Pi.mul_apply, Function.update_self, Subgroup.coe_mul, Units.val_mul,
      coe_borelTransvection, coe_borelDiag, Matrix.transvection]
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply]
    by_cases h : a.row = p ∧ a.col = q
    · obtain ⟨rfl, rfl⟩ := h
      simp [Matrix.one_apply_ne a.row_lt_col.ne]
      field_simp
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, Matrix.single_apply_of_ne _ _ _ _ _ h]
      by_cases hpq : p = q <;> simp [hpq, Matrix.one_apply]
  · simp [rootSubgroup, strongIncl, Function.update_of_ne hk]

theorem comp_mul_mem_polyRing (θ : ℂ) {p : ℂ → ℂ} (hp : p ∈ polyRing) :
    (fun t => p (θ * t)) ∈ polyRing := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact polyRing.smul_mem id_mem_polyRing θ
  | algebraMap k => exact polyRing.algebraMap_mem k
  | add x y _ _ hx hy => exact polyRing.add_mem hx hy
  | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy

/-- A map that carries the root subgroup of `a` to itself, scaled by `θ`, carries its infinitesimal
action to a multiple. -/
theorem lie_pullForm (hρ : IsRationalRep R₀ ρ) {φ : Q.Point → S.Point} {L : W →ₗ[ℂ] W'}
    (a : Root n ℓ) (θ : ℂ)
    (hφ : ∀ t u, φ (rootSubgroup (G := G) a t • u) = rootSubgroup (G := G) a (θ * t) • φ u)
    (hL : ∀ t w, L (ρ (rootSubgroup (G := G) a (θ * t)) w) = ρ' (rootSubgroup (G := G) a t) (L w))
    {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    Q.lie ρ' a (fun u => L (f (φ u))) = fun u => θ • L (S.lie ρ a f (φ u)) := by
  let A : (S.Point → W) →ₗ[ℂ] (Q.Point → W') :=
    { toFun := fun f u => L (f (φ u))
      map_add' := fun f g => funext fun u => map_add L _ _
      map_smul' := fun c f => funext fun u => map_smul L c _ }
  have hc := curve_mem hρ a hf
  have hc' : (fun t => S.mapRep ρ (rootSubgroup a (θ * t)) f) ∈
      regularMaps polyRing (S.Point → W) :=
    comp_mem_regularMaps (fun t : ℂ => θ * t) (fun _ => comp_mul_mem_polyRing θ) hc
  calc Q.lie ρ' a (fun u => L (f (φ u)))
      = curveDeriv fun t => A (S.mapRep ρ (rootSubgroup a (θ * t)) f) := by
        rw [lie]
        congr 1
        funext t u
        have h := hφ (-t) u
        rw [← rootSubgroup_inv, mul_neg, ← rootSubgroup_inv] at h
        simp only [mapRep_apply, h]
        exact (hL t _).symm
    _ = A (θ • S.lie ρ a f) := by
        rw [curveDeriv_linearMap A hc', curveDeriv_scale θ hc]
        rfl
    _ = _ := funext fun u => map_smul L θ _

/-- The pull-back of forms commutes with the Chevalley–Eilenberg differential. -/
theorem pullForm_ceOn (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀ ρ')
    {φ : Q.Point → S.Point} (hreg : ∀ a ∈ S.ring, (fun u => a (φ u)) ∈ Q.ring) {L : W →ₗ[ℂ] W'}
    {κ θ : Root n ℓ → ℂ} {c : ℂ} (hκ : ∀ a, κ a = c * θ a)
    (hbr : ∀ (a : Root n ℓ) (j : Fin n) (h₁ : a.row < j) (h₂ : j < a.col),
      κ ⟨a.copy, a.row, j, h₁⟩ * κ ⟨a.copy, j, a.col, h₂⟩ = c * κ a)
    (hφ : ∀ (a : Root n ℓ) t u,
      φ (rootSubgroup (G := G) a t • u) = rootSubgroup (G := G) a (θ a * t) • φ u)
    (hL : ∀ (a : Root n ℓ) t w,
      L (ρ (rootSubgroup (G := G) a (θ a * t)) w) = ρ' (rootSubgroup (G := G) a t) (L w))
    (K : Finset (Fin ℓ)) {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.cochains W) :
    pullForm κ φ L (S.ceOn ρ K m) = c • Q.ceOn ρ' K (pullForm κ φ L m) := by
  rw [ceOn, ceOn, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlie : Q.lieForm ρ' a (pullForm κ φ L m) = θ a • pullForm κ φ L (S.lieForm ρ a m) := by
    funext T
    have h : pullForm κ φ L m T = (∏ b ∈ T, κ b) • fun u => L (m T (φ u)) := rfl
    rw [lieForm, h, lie_smul hρ' a _ (linearMap_comp_mem_regularMaps L (f := fun u => m T (φ u))
      (comp_mem_regularMaps φ hreg (hm T))), lie_pullForm hρ a (θ a) (hφ a) (hL a) (hm T)]
    funext u
    simp [lieForm, smul_comm (θ a)]
  rw [map_sub, smul_sub, pullForm_ext, hlie, Forms.ext_smul, smul_smul, ← hκ]
  congr 1
  rw [bracketForm, bracketForm, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pullForm_ext, pullForm_ext, ← pullForm_int, Forms.ext_smul, Forms.ext_smul, Forms.ext_smul,
    smul_smul, smul_smul, hbr a j.1 j.2.1 j.2.2]

/-- The pull-back of forms commutes with fields of operators that correspond to each other. -/
theorem act_pullForm {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {σ₁ : W₁ →ₗ[ℂ] W₁} {σ₂ : W₂ →ₗ[ℂ] W₂}
    {f : S.Field W W'} {f' : Q.Field W₁ W₂} {φ : Q.Point → S.Point} {κ : Root n ℓ → ℂ} {b : ℂ}
    {L : W →ₗ[ℂ] W₁} {L' : W' →ₗ[ℂ] W₂} (hL : ∀ w, σ₁ (L w) = L (σ w))
    (hL' : ∀ w, σ₂ (L' w) = L' (σ' w))
    (hf : ∀ T u w, f' T u (L w) = (b * ∏ a ∈ T, κ a) • L' (f T (φ u) w))
    (m : Finset (Root n ℓ) → S.Point → W) :
    Q.act σ₁ σ₂ f' (pullForm κ φ L m) = b • pullForm κ φ L' (S.act σ σ' f m) := by
  have hpow : ∀ (k : ℕ) T u w, (conjParity σ₁ σ₂ ^ k) (f' T u) (L w) =
      (b * ∏ a ∈ T, κ a) • L' ((conjParity σ σ' ^ k) (f T (φ u)) w) := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      intro T u w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply, hL, ih, map_smul, hL']
  funext T u
  simp only [act, Forms.mul, Pi.smul_apply, pullForm_apply, map_sum, Finset.smul_sum,
    LinearMap.id_coe, id_eq]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [map_smul, hpow, map_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    ← Finset.prod_sdiff (Finset.mem_powerset.1 hU)]
  congr 1
  ring

end FurtherTheory.EquivariantSplitting
