import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt

/-!
# Extensions out of a cyclic module with a regular presentation

Let commuting elements of a ring `D` give, by right multiplication, a regular family on `D` with
quotient `N`. If the first `c` of them act regularly on a module `L` with quotient `K`, the
extensions of `N` by `L` vanish below degree `c`, and in degree `c` they are the elements of `K`
killed by the other elements.

## Main results

* `Semipurity.ext_cyclicQuotient`: the extensions in degrees up to `c`.
-/

universe w t u

open CategoryTheory Limits Abelian CochainComplex

open scoped ModuleCat

noncomputable section

namespace Semipurity

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{u} D)]

/-- Right multiplication by an element acts on extensions out of the operators as the element. -/
theorem extOperatorsEquiv_mul (L : ModuleCat.{u} D) (P : D)
    (α : Ext.{w} (ModuleCat.of D D) L 0) :
    extOperatorsEquiv k L
        (extPrecomp k (ModuleCat.ofHom (LinearMap.toSpanSingleton D D P)) L 0 α) =
      P • extOperatorsEquiv k L α := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Ext.mk₀ φ = α := (Ext.mk₀_bijective _ _).2 α
  have h : ∀ ψ : ModuleCat.of D D ⟶ L, extOperatorsEquiv k L (Ext.mk₀ ψ) = ψ.hom (1 : D) :=
    fun ψ => congrArg (fun χ : ModuleCat.of D D ⟶ L => χ.hom (1 : D))
      (Ext.addEquiv₀.apply_symm_apply ψ)
  change extOperatorsEquiv k L ((Ext.mk₀ _).comp (Ext.mk₀ φ) (zero_add 0)) = _
  rw [Ext.mk₀_comp_mk₀, h, h]
  change φ.hom ((1 : D) • P) = _
  rw [one_smul, ← φ.hom.map_smul, smul_eq_mul, mul_one]

/-- If `c` of the relations act regularly on `L` with quotient `K`, the extensions of the cyclic
module by `L` vanish below `c` and in degree `c` are the elements of `K` killed by the others. -/
theorem ext_cyclicQuotient {n : ℕ} (P : Fin n → D) (hP : ∀ i l, Commute (P i) (P l))
    {N : ModuleCat.{u} D} (a : ModuleCat.of D D ⟶ N)
    (hpres : IsRegularFamily (fun i => LinearMap.toSpanSingleton D D (P i)) a.hom)
    {c : ℕ} (hc : c ≤ n) (L : ModuleCat.{u} D) {K : Type w} [AddCommGroup K] [Module k K]
    (b : L →ₗ[k] K) (d : Fin c → Module.End k L)
    (hd : ∀ i (ℓ : L), d i ℓ = P (Fin.castLE hc i) • ℓ) (hsurj : Function.Surjective b)
    (hker : LinearMap.ker b = ⨆ i, LinearMap.range (d i))
    (hreg : ∀ (j : Fin c) ℓ, d j ℓ ∈ (⨆ i : {i // i < j}, LinearMap.range (d i.1)) →
      ℓ ∈ ⨆ i : {i // i < j}, LinearMap.range (d i.1)) :
    (∀ i, i < c → Subsingleton (Ext.{w} N L i)) ∧
      ∃ τ : Ext.{w} N L c →ₗ[k] K, Function.Injective τ ∧
        ∀ z, z ∈ LinearMap.range τ ↔
          ∃ ℓ, b ℓ = z ∧ ∀ l : Fin n, c ≤ l → b (P l • ℓ) = 0 := by
  let e := extOperatorsEquiv (k := k) L
  let f : Fin n → (ModuleCat.of D D ⟶ ModuleCat.of D D) :=
    fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton D D (P i))
  have : Projective (ModuleCat.of D D) :=
    (IsProjective.iff_projective (R := D) D).1 inferInstance
  have hrange : ∀ i : Fin c, LinearMap.range (extPrecomp k (f (Fin.castLE hc i)) L 0) =
      (LinearMap.range (d i)).map e.symm.toLinearMap := fun i => by
    ext α
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨_, ⟨e β, rfl⟩, e.symm_apply_eq.2 (by rw [hd, extOperatorsEquiv_mul])⟩
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      refine ⟨e.symm ℓ, (e.eq_symm_apply (y := _)).2 ?_⟩
      rw [extOperatorsEquiv_mul, e.apply_symm_apply, hd]
  obtain ⟨hN, τ, hτ, hτr⟩ := ext_quotient_of_isRegularFamily (k := k) c n hc f
    (fun i l => LinearMap.ext fun Q => by
      change (Q • P l) • P i = (Q • P i) • P l
      simp only [smul_eq_mul, mul_assoc, (hP i l).eq])
    a hpres L 0
    (fun i hi => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective)
    (b ∘ₗ e.toLinearMap)
    ⟨hsurj.comp e.surjective, by
      simp only [hrange, ← Submodule.map_iSup, LinearMap.ker_comp, hker]
      rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm], fun j α h => by
      simp only [hrange, ← Submodule.map_iSup, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
        at h ⊢
      refine hreg j _ ?_
      rw [hd, ← extOperatorsEquiv_mul]
      exact h⟩ c (zero_add c).symm
  refine ⟨hN, τ, hτ, fun z => (hτr z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨α, rfl, h⟩
    refine ⟨e α, rfl, fun l hl => ?_⟩
    rw [← extOperatorsEquiv_mul]
    exact h l hl
  · rintro ⟨ℓ, rfl, h⟩
    refine ⟨e.symm ℓ, congrArg b (e.apply_symm_apply ℓ), fun l hl => ?_⟩
    change b (e _) = 0
    rw [extOperatorsEquiv_mul, e.apply_symm_apply]
    exact h l hl

end Semipurity
