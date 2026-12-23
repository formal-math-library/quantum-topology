import Canon.Lemmas.LanglandsStatement.Semipurity.CyclicExt
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Extensions of a quotient concentrated in one degree

Let `N` be the quotient of a module `M` by a regular family of endomorphisms and let the
extensions of `M` by `L` be concentrated in degree `j`, the first `c` endomorphisms acting there
as a regular family with quotient `K`. If each of the others maps the common kernel of its
predecessors on `K` onto itself, the extensions of `N` by `L` are concentrated in degree `j + c`.
In characteristic zero the partial derivatives of a polynomial ring have this property, by the
existence of antiderivatives.

## Main results

* `LanglandsSatake.subsingleton_ext_quotient`: the concentration.
* `LanglandsSatake.subsingleton_ext_cyclicQuotient`: the same out of a cyclic module.
* `LanglandsSatake.exists_pderiv_eq`: antiderivatives of polynomials.
-/

universe t w v u

open CategoryTheory Limits Abelian CochainComplex Semipurity

open scoped ModuleCat

noncomputable section

namespace LanglandsSatake

section Quotient

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{v} D)]

/-- If each endomorphism maps the common kernel of its predecessors on the extensions of `M` in
degree `j` onto itself and the other extensions vanish, those of the quotient vanish outside
degree `j`. -/
theorem subsingleton_ext_quotient_of_surjective : ∀ (n : ℕ) {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N), IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
    (∀ l β, (∀ l', l' < l → extPrecomp k (f l') L j β = 0) →
      ∃ α, (∀ l', l' < l → extPrecomp k (f l') L j α = 0) ∧ extPrecomp k (f l) L j α = β) →
    ∀ i, i ≠ j → Subsingleton (Ext.{w} N L i)
  | 0, M, N, f, _, a, ⟨hs, hk, _⟩, L, j, hM, _, i, hi => by
    have hinj : Function.Injective a.hom := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).2 ⟨hinj, hs⟩
    have := hM i hi
    refine Function.Injective.subsingleton (f := extPrecomp k a L i) fun α β h => ?_
    have h' := congrArg (extPrecomp k (inv a) L i) h
    rw [extPrecomp_comp, extPrecomp_comp, IsIso.inv_hom_id] at h'
    exact (Ext.mk₀_id_comp α).symm.trans (h'.trans (Ext.mk₀_id_comp β))
  | n + 1, M, N, f, hf, a, hreg, L, j, hM, hsurj, i, hi => by
    obtain ⟨hinj, a', -, hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    let q : M ⟶ cutQuotient f := ModuleCat.ofHom (LinearMap.range (f 0).hom).mkQ
    have hcut : ∀ p, p ≠ j → Subsingleton (Ext.{w} (cutQuotient f) L p) := fun p hp => by
      refine subsingleton_of_forall_eq 0 fun γ => ?_
      have hg : (Ext.mk₀ (cutSequence f).g).comp γ (zero_add p) = 0 := by
        have := hM p hp
        exact Subsingleton.elim _ _
      cases p with
      | zero =>
        have := hS.epi_g
        exact Ext.precomp_mk₀_injective_of_epi L (cutSequence f).g (by simpa using hg)
      | succ p =>
        obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L γ hg (add_comm 1 p)
        by_cases hpj : p = j
        · subst hpj
          obtain ⟨α, -, hα⟩ := hsurj 0 β fun l' hl' => absurd hl' (by simp)
          exact (connecting_eq_zero_iff hS L β).2 ⟨α, hα⟩
        · have := hM p hpj
          rw [Subsingleton.elim β 0, Ext.comp_zero]
    have hq : Function.Injective (extPrecomp k q L j) := fun γ γ' h => by
      rw [← sub_eq_zero] at h ⊢
      rw [← map_sub] at h
      cases j with
      | zero =>
        have := hS.epi_g
        exact Ext.precomp_mk₀_injective_of_epi L q
          (h.trans (Ext.comp_zero (Ext.mk₀ q) L 0 0 (zero_add 0)).symm)
      | succ j =>
        obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS L _ h (add_comm 1 j)
        have := hM j (by omega)
        rw [← hβ, Subsingleton.elim β 0, Ext.comp_zero]
    have hcomm : ∀ (l : Fin n) β, extPrecomp k q L j (extPrecomp k (cutEndo f hf l) L j β) =
        extPrecomp k (f l.succ) L j (extPrecomp k q L j β) := fun l β => by
      rw [extPrecomp_comp, extPrecomp_comp]
      rfl
    refine subsingleton_ext_quotient_of_surjective n (cutEndo f hf) (cutEndo_comm f hf)
      (ModuleCat.ofHom a') hreg' L j hcut (fun l β hβ => ?_) i hi
    obtain ⟨α, hα, hαl⟩ := hsurj l.succ (extPrecomp k q L j β) fun l' hl' => by
      induction l' using Fin.cases with
      | zero =>
        rw [extPrecomp_comp, (cutSequence f).zero]
        exact (congrArg (fun e => Ext.comp e _ (zero_add j)) (Ext.mk₀_zero _ _)).trans
          (Ext.zero_comp _ _ _ _ _)
      | succ l' => rw [← hcomm, hβ l' (Fin.succ_lt_succ_iff.1 hl'), map_zero]
    obtain ⟨α', hα'⟩ := Ext.contravariant_sequence_exact₂ hS L α (hα 0 (Fin.succ_pos l))
    replace hα' : extPrecomp k q L j α' = α := hα'
    exact ⟨α', fun l' hl' => hq (by
        rw [hcomm, hα', hα _ (Fin.succ_lt_succ_iff.2 hl'), map_zero]),
      hq (by rw [hcomm, hα', hαl])⟩

/-- If the extensions of `M` are concentrated in degree `j`, the first `c` endomorphisms act there
as a regular family with quotient `K` and each of the others maps the common kernel of its
predecessors on `K` onto itself, those of the quotient vanish outside degree `j + c`. -/
theorem subsingleton_ext_quotient : ∀ (c n : ℕ) (hc : c ≤ n) {M N : ModuleCat.{v} D}
    (f : Fin n → (M ⟶ M)) (_ : ∀ i l, (f i).hom ∘ₗ (f l).hom = (f l).hom ∘ₗ (f i).hom)
    (a : M ⟶ N), IsRegularFamily (fun i => (f i).hom) a.hom → ∀ (L : ModuleCat.{v} D) (j : ℕ),
    (∀ i, i ≠ j → Subsingleton (Ext.{w} M L i)) →
    ∀ {K : Type w} [AddCommGroup K] [Module k K] (b : Ext.{w} M L j →ₗ[k] K),
    IsRegularFamily (fun i : Fin c => extPrecomp k (f (Fin.castLE hc i)) L j) b →
    (∀ l : Fin n, c ≤ l → ∀ β,
      (∀ l' : Fin n, c ≤ l' → l' < l → b (extPrecomp k (f l') L j β) = 0) →
      ∃ α, (∀ l' : Fin n, c ≤ l' → l' < l → b (extPrecomp k (f l') L j α) = 0) ∧
        b (extPrecomp k (f l) L j α) = b β) →
    ∀ i, i ≠ j + c → Subsingleton (Ext.{w} N L i)
  | 0, n, hc, M, N, f, hf, a, hreg, L, j, hM, K, _, _, b, ⟨_, hk, _⟩, hsurj, i, hi => by
    have hb : Function.Injective b := by
      rw [← LinearMap.ker_eq_bot, hk, iSup_eq_bot]
      exact fun i => i.elim0
    refine subsingleton_ext_quotient_of_surjective (k := k) n f hf a hreg L j hM
      (fun l β hβ => ?_) i (by omega)
    obtain ⟨α, hα, hαl⟩ := hsurj l l.1.zero_le β fun l' _ hl' => by rw [hβ l' hl', map_zero]
    exact ⟨α, fun l' hl' => hb (by rw [hα l' l'.1.zero_le hl', map_zero]), hb hαl⟩
  | c + 1, 0, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd hc (by omega)
  | c + 1, n + 1, hc, M, N, f, hf, a, hreg, L, j, hM, K, _, _, b, hb, hsurj, i, hi => by
    obtain ⟨hinj, a', -, hreg'⟩ := isRegularFamily_quotientEndo hf hreg
    have hS := shortExact_cutSequence f hinj
    obtain ⟨hM', b', hb', hregb⟩ :=
      exists_isRegularFamily_cut f hf (Nat.le_of_succ_le_succ hc) hS hM b hb
    refine subsingleton_ext_quotient c n (Nat.le_of_succ_le_succ hc) (cutEndo f hf)
      (cutEndo_comm f hf) (ModuleCat.ofHom a') hreg' L (j + 1) hM' b' hregb
      (fun l hl γ hγ => ?_) i (by omega)
    obtain ⟨β, rfl⟩ : ∃ β, cutConnecting (k := k) f hS β = γ := connecting_surjective hS L hM γ
    obtain ⟨α, hα, hαl⟩ := hsurj l.succ (by simpa using hl) β fun l' hl' hlt => by
      obtain ⟨l', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x := l') (by
        intro h0; simp [h0] at hl')
      rw [← hb', ← cutConnecting_comm f hf hS]
      exact hγ l' (by simpa using hl') (Fin.succ_lt_succ_iff.1 hlt)
    exact ⟨cutConnecting (k := k) f hS α,
      fun l' hl' hlt => by
        rw [cutConnecting_comm f hf hS, hb']
        exact hα _ (by simpa using hl') (Fin.succ_lt_succ_iff.2 hlt),
      by rw [cutConnecting_comm f hf hS, hb', hαl, hb']⟩

end Quotient

section Cyclic

variable {k : Type t} [Field k] {D : Type u} [Ring D] [Algebra k D]
  [HasExt.{w} (ModuleCat.{u} D)]

/-- A regular action on the module gives a regular family on the extensions out of the
operators. -/
theorem isRegularFamily_extPrecomp_operators {n : ℕ} (P : Fin n → D) {c : ℕ} (hc : c ≤ n)
    (L : ModuleCat.{u} D) {K : Type w} [AddCommGroup K] [Module k K] (b : L →ₗ[k] K)
    (d : Fin c → Module.End k L) (hd : ∀ i (ℓ : L), d i ℓ = P (Fin.castLE hc i) • ℓ)
    (hsurj : Function.Surjective b) (hker : LinearMap.ker b = ⨆ i, LinearMap.range (d i))
    (hreg : ∀ (j : Fin c) ℓ, d j ℓ ∈ (⨆ i : {i // i < j}, LinearMap.range (d i.1)) →
      ℓ ∈ ⨆ i : {i // i < j}, LinearMap.range (d i.1)) :
    IsRegularFamily (fun i : Fin c => extPrecomp k
        (ModuleCat.ofHom (LinearMap.toSpanSingleton D D (P (Fin.castLE hc i)))) L 0)
      (b ∘ₗ (extOperatorsEquiv (k := k) L).toLinearMap) := by
  let e := extOperatorsEquiv (k := k) L
  have hrange : ∀ i : Fin c, LinearMap.range (extPrecomp k
      (ModuleCat.ofHom (LinearMap.toSpanSingleton D D (P (Fin.castLE hc i)))) L 0) =
        (LinearMap.range (d i)).map e.symm.toLinearMap := fun i => by
    ext α
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨_, ⟨e β, rfl⟩, e.symm_apply_eq.2 (by rw [hd, extOperatorsEquiv_mul])⟩
    · rintro ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      refine ⟨e.symm ℓ, (e.eq_symm_apply (y := _)).2 ?_⟩
      rw [extOperatorsEquiv_mul, e.apply_symm_apply, hd]
  refine ⟨hsurj.comp e.surjective, ?_, fun j α h => ?_⟩
  · simp only [hrange, ← Submodule.map_iSup, LinearMap.ker_comp, hker]
    rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  · simp only [hrange, ← Submodule.map_iSup, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
      at h ⊢
    refine hreg j _ ?_
    rw [hd, ← extOperatorsEquiv_mul]
    exact h

/-- If `c` of the relations act regularly on `L` with quotient `K` and each of the others maps the
common kernel of its predecessors on `K` onto itself, the extensions of the cyclic module by `L`
vanish outside degree `c`. -/
theorem subsingleton_ext_cyclicQuotient {n : ℕ} (P : Fin n → D)
    (hP : ∀ i l, Commute (P i) (P l)) {N : ModuleCat.{u} D} (a : ModuleCat.of D D ⟶ N)
    (hpres : IsRegularFamily (fun i => LinearMap.toSpanSingleton D D (P i)) a.hom)
    {c : ℕ} (hc : c ≤ n) (L : ModuleCat.{u} D) {K : Type w} [AddCommGroup K] [Module k K]
    (b : L →ₗ[k] K) (d : Fin c → Module.End k L)
    (hd : ∀ i (ℓ : L), d i ℓ = P (Fin.castLE hc i) • ℓ) (hsurj : Function.Surjective b)
    (hker : LinearMap.ker b = ⨆ i, LinearMap.range (d i))
    (hreg : ∀ (j : Fin c) ℓ, d j ℓ ∈ (⨆ i : {i // i < j}, LinearMap.range (d i.1)) →
      ℓ ∈ ⨆ i : {i // i < j}, LinearMap.range (d i.1))
    (honto : ∀ l : Fin n, c ≤ l → ∀ ℓ : L,
      (∀ l' : Fin n, c ≤ l' → l' < l → b (P l' • ℓ) = 0) →
      ∃ m : L, (∀ l' : Fin n, c ≤ l' → l' < l → b (P l' • m) = 0) ∧ b (P l • m) = b ℓ)
    {i : ℕ} (hi : i ≠ c) : Subsingleton (Ext.{w} N L i) := by
  let e := extOperatorsEquiv (k := k) L
  have : Projective (ModuleCat.of D D) :=
    (IsProjective.iff_projective (R := D) D).1 inferInstance
  refine subsingleton_ext_quotient (k := k) c n hc
    (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton D D (P i)))
    (fun i l => LinearMap.ext fun Q => by
      change (Q • P l) • P i = (Q • P i) • P l
      simp only [smul_eq_mul, mul_assoc, (hP i l).eq])
    a hpres L 0
    (fun i hi => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective)
    (b ∘ₗ e.toLinearMap) (isRegularFamily_extPrecomp_operators P hc L b d hd hsurj hker hreg)
    (fun l hl α hα => ?_) i (by omega)
  obtain ⟨m, hm, hml⟩ := honto l hl (e α) fun l' hl' hlt => by
    rw [← extOperatorsEquiv_mul]
    exact hα l' hl' hlt
  refine ⟨e.symm m, fun l' hl' hlt => ?_, ?_⟩
  · change b (e _) = 0
    rw [extOperatorsEquiv_mul, e.apply_symm_apply, hm l' hl' hlt]
  · change b (e _) = b (e α)
    rw [extOperatorsEquiv_mul, e.apply_symm_apply, hml]

end Cyclic

section Antiderivative

open MvPolynomial

variable {σ k : Type*} [Field k] [CharZero k]

/-- A polynomial has an antiderivative in each variable, free of every variable it is free of:
on the common kernel of other partial derivatives a partial derivative is onto. -/
theorem exists_pderiv_eq (i : σ) (g : MvPolynomial σ k) :
    ∃ a : MvPolynomial σ k, pderiv i a = g ∧
      ∀ l, l ≠ i → pderiv l g = 0 → pderiv l a = 0 := by
  classical
  refine ⟨∑ α ∈ g.support, monomial (α + Finsupp.single i 1) (coeff α g / (α i + 1)), ?_,
    fun l hl hg => ?_⟩
  · conv_rhs => rw [g.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv_monomial, add_tsub_cancel_right]
    have h : (α i : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero (α i)
    simp [h]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    have h0 : α l = 0 := by
      by_contra h
      have := congrArg (coeff (α - Finsupp.single l 1)) hg
      rw [coeff_pderiv, coeff_zero,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))] at this
      rcases mul_eq_zero.1 this with h' | h'
      · exact mem_support_iff.1 hα h'
      · exact Nat.cast_add_one_ne_zero _ h'
    simp [pderiv_monomial, Finsupp.single_eq_of_ne hl, h0]

end Antiderivative

end LanglandsSatake
