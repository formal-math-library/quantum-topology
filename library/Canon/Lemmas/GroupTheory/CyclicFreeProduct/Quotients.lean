import Canon.Lemmas.GroupTheory.CyclicFreeProduct.Gadget
import Canon.Lemmas.GroupTheory.CyclicFreeProduct.Magnus
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Schreier

/-!
# Quotients of free products of cyclic groups with prescribed orders on given words

Let `O` be the free product of a free group of finite rank and finitely many finite cyclic groups,
given by its universal property.  The kernel of a map to a finite group that keeps the orders of
the cyclic factors embeds in a free group.  If words `b i = β i * ∏ u c ^ e u⁻¹`, each letter in
one word at most, have infinite order and are their own centralisers, then for large primes `q`
and, after `q`, large primes `p`, there are finite quotients in which each `b i` has order `q * p`
and which separate given elements from one and from the subgroups of the words.  These are the
quotients of the base orbifold of a Seifert fibred piece that gluing along its boundary needs.

## Main results

* `Group.exists_injective_ker_freeGroup`: the embedding.
* `Group.exists_quotient_orders_mul`: the quotients.
-/

open Subgroup
open scoped commutatorElement

namespace Group

variable {O : Type} [Group O] {ι J : Type} [Finite ι] [Finite J] {f₀ : FreeGroup ι →* O}
  {c : J → O} {α : J → ℕ}

/-- The kernel of a map to a finite group that keeps the orders of the cyclic factors embeds in a
free group of finite rank. -/
theorem exists_injective_ker_freeGroup
    (hgen : closure (Set.range f₀ ∪ Set.range c) = ⊤)
    (hUP : ∀ (G : Type) [Group G] (f : FreeGroup ι →* G) (C : J → G), (∀ j, C j ^ α j = 1) →
      ∃ φ : O →* G, φ.comp f₀ = f ∧ ∀ j, φ (c j) = C j)
    (hc : ∀ j, c j ^ α j = 1) {G : Type} [Group G] [Finite G] (φ : O →* G)
    (hφ : ∀ j, orderOf (φ (c j)) = α j) :
    ∃ (X : Type) (_ : Finite X) (ω : φ.ker →* FreeGroup X), Function.Injective ω := by
  classical
  let X := (G × ι) ⊕ (G × J)
  let shift : G → Equiv.Perm X := fun g =>
    { toFun := Sum.map (fun z => (g * z.1, z.2)) fun z => (g * z.1, z.2)
      invFun := Sum.map (fun z => (g⁻¹ * z.1, z.2)) fun z => (g⁻¹ * z.1, z.2)
      left_inv := fun z => by rcases z with z | z <;> simp
      right_inv := fun z => by rcases z with z | z <;> simp }
  let π : G →* MulAut (FreeGroup X) :=
    { toFun := fun g => FreeGroup.freeGroupCongr (shift g)
      map_one' := MulEquiv.ext fun x => by
        have h : shift 1 = Equiv.refl X := Equiv.ext fun z => by rcases z with z | z <;> simp [shift]
        simp [h]
      map_mul' := fun g h => MulEquiv.ext fun x => by
        have e : shift (g * h) = (shift h).trans (shift g) :=
          Equiv.ext fun z => by rcases z with z | z <;> simp [shift, mul_assoc]
        show FreeGroup.freeGroupCongr (shift (g * h)) x =
          FreeGroup.freeGroupCongr (shift g) (FreeGroup.freeGroupCongr (shift h) x)
        rw [e, ← FreeGroup.freeGroupCongr_trans]
        rfl }
  let z : J → FreeGroup X ⋊[π] G := fun j => SemidirectProduct.inl (FreeGroup.of (Sum.inr (1, j)))
  obtain ⟨Θ, hΘf, hΘc⟩ := hUP (FreeGroup X ⋊[π] G)
    (FreeGroup.lift fun i => SemidirectProduct.inl (FreeGroup.of (Sum.inl (1, i))) *
      SemidirectProduct.inr (φ (f₀ (FreeGroup.of i))))
    (fun j => z j * SemidirectProduct.inr (φ (c j)) * (z j)⁻¹) fun j => by
      rw [conj_pow, ← map_pow, ← map_pow, hc, map_one, map_one, mul_one, mul_inv_cancel]
  -- the monomial representation of `O` on the cosets
  let τ : G →* MulAut (G → O) :=
    { toFun := fun g =>
        { toFun := fun w h => w (g⁻¹ * h)
          invFun := fun w h => w (g * h)
          left_inv := fun w => funext fun h => by simp
          right_inv := fun w => funext fun h => by simp
          map_mul' := fun a b => rfl }
      map_one' := MulEquiv.ext fun w => funext fun h => by simp
      map_mul' := fun g g' => MulEquiv.ext fun w => funext fun h => by simp [mul_assoc] }
  have hτ : ∀ g w h, τ g w h = w (g⁻¹ * h) := fun g w h => rfl
  have hk : ∀ j, ∃ w : G → O, ∀ h, w h = c j * w ((φ (c j))⁻¹ * h) := fun j => by
    set s : Setoid G := QuotientGroup.rightRel (Subgroup.zpowers (φ (c j)))
    have hex : ∀ h, ∃ k : ℤ, φ (c j) ^ k = h * (Quotient.out (Quotient.mk s h))⁻¹ := fun h =>
      mem_zpowers_iff.1 (QuotientGroup.rightRel_apply.1
        (Quotient.exact (Quotient.out_eq (Quotient.mk s h))))
    choose k hk using hex
    refine ⟨fun h => c j ^ k h, fun h => ?_⟩
    have hcl : Quotient.mk s ((φ (c j))⁻¹ * h) = Quotient.mk s h :=
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
    have hφk : φ (c j) ^ (k ((φ (c j))⁻¹ * h) + 1) = φ (c j) ^ k h := by
      rw [add_comm, zpow_one_add, hk, hcl, hk]
      group
    have hdvd := zpow_eq_zpow_iff_modEq.1 hφk
    rw [hφ j] at hdvd
    show c j ^ k h = c j * c j ^ k ((φ (c j))⁻¹ * h)
    rw [← zpow_one_add, add_comm, zpow_eq_zpow_iff_modEq]
    exact (hdvd.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one (hc j)))).symm
  choose w hw using hk
  let ρ : FreeGroup X →* (G → O) := FreeGroup.lift fun x =>
    match x with
    | Sum.inl (_, i) => fun _ => f₀ (FreeGroup.of i)
    | Sum.inr (g, j) => τ g (w j)
  let Θ' : FreeGroup X ⋊[π] G →* (G → O) ⋊[τ] G := SemidirectProduct.map ρ (MonoidHom.id G)
    fun g => FreeGroup.ext_hom _ _ fun x => by
      rcases x with ⟨h, i⟩ | ⟨h, j⟩
      · funext y
        simp [ρ, π, shift, hτ]
      · funext y
        simp [ρ, π, shift, hτ]
  let κ : O →* (G → O) ⋊[τ] G :=
    { toFun := fun o => ⟨fun _ => o, φ o⟩
      map_one' := SemidirectProduct.ext (funext fun _ => rfl) (map_one φ)
      map_mul' := fun a b => SemidirectProduct.ext (funext fun _ => rfl) (map_mul φ a b) }
  have hgens : ∀ {H : Type} [Group H] (ψ₁ ψ₂ : O →* H),
      (∀ i, ψ₁ (f₀ (FreeGroup.of i)) = ψ₂ (f₀ (FreeGroup.of i))) →
      (∀ j, ψ₁ (c j) = ψ₂ (c j)) → ψ₁ = ψ₂ := fun {H} _ ψ₁ ψ₂ h₁ h₂ => by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ (⟨x, rfl⟩ | ⟨j, rfl⟩)
    · exact DFunLike.congr_fun (FreeGroup.ext_hom (ψ₁.comp f₀) (ψ₂.comp f₀) h₁) x
    · exact h₂ j
  have hΘi : ∀ i, Θ (f₀ (FreeGroup.of i)) = SemidirectProduct.inl (FreeGroup.of (Sum.inl (1, i))) *
      SemidirectProduct.inr (φ (f₀ (FreeGroup.of i))) := fun i =>
    (DFunLike.congr_fun hΘf (FreeGroup.of i)).trans FreeGroup.lift_apply_of
  have hright : SemidirectProduct.rightHom.comp Θ = φ :=
    hgens _ _ (fun i => by simp [hΘi]) fun j => by simp [hΘc, z]
  have hκ : Θ'.comp Θ = κ := hgens _ _
    (fun i => by
      rw [MonoidHom.comp_apply, hΘi]
      refine SemidirectProduct.ext (funext fun y => ?_) ?_ <;> simp [Θ', κ, ρ, SemidirectProduct.map])
    fun j => by
      rw [MonoidHom.comp_apply, hΘc]
      refine SemidirectProduct.ext (funext fun y => ?_) ?_
      · simp [Θ', κ, ρ, z, π, shift, SemidirectProduct.map, hτ]
        rw [hw j y, mul_assoc, mul_inv_cancel, mul_one]
      · simp [Θ', κ, z, SemidirectProduct.map]
  have hr : ∀ n : φ.ker, (Θ n).right = 1 := fun n =>
    (DFunLike.congr_fun hright (n : O)).trans n.2
  refine ⟨X, inferInstance, MonoidHom.mk' (fun n => (Θ n).left) fun a b => ?_, fun a b h => ?_⟩
  · simp [SemidirectProduct.mul_left, hr a]
  · have e : Θ a = Θ b := SemidirectProduct.ext h ((hr a).trans (hr b).symm)
    have e' := congrArg Θ' e
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hκ] at e'
    exact Subtype.ext (congrFun (congrArg SemidirectProduct.left e') 1)

/-- The quotients in which the given words have order `q * p`. -/
theorem exists_quotient_orders_mul
    (hgen : closure (Set.range f₀ ∪ Set.range c) = ⊤)
    (hUP : ∀ (G : Type) [Group G] (f : FreeGroup ι →* G) (C : J → G), (∀ j, C j ^ α j = 1) →
      ∃ φ : O →* G, φ.comp f₀ = f ∧ ∀ j, φ (c j) = C j)
    (hc : ∀ j, c j ^ α j = 1) (hα : ∀ j, 0 < α j) {I : Type} [Finite I] (b : I → O)
    (β : I → FreeGroup ι) (n : I → ℕ) (u : ∀ i, Fin (n i) → FreeGroup ι)
    (letter : ∀ i, Fin (n i) → J)
    (hletter : Function.Injective fun m : Σ i, Fin (n i) => letter m.1 m.2)
    (e : ∀ i, Fin (n i) → ℕ) (he : ∀ i m, ¬ α (letter i m) ∣ e i m)
    (hb : ∀ i, b i = f₀ (β i) *
      (List.ofFn fun m => f₀ (u i m) * c (letter i m) ^ e i m * (f₀ (u i m))⁻¹).prod)
    (hinf : ∀ i, ¬ IsOfFinOrder (b i))
    (hcomm : ∀ (i : I) (s : O) (m : ℕ), m ≠ 0 → Commute s (b i ^ m) → s ∈ zpowers (b i))
    (S : Finset O) (hS : 1 ∉ S) (T : Finset (I × O)) (hT : ∀ x ∈ T, x.2 ∉ zpowers (b x.1)) :
    ∃ N, ∀ q : ℕ, q.Prime → N ≤ q → ∃ M, ∀ p : ℕ, p.Prime → M ≤ p → ∃ K : Subgroup O,
      K.Normal ∧ K.FiniteIndex ∧ (∀ i (m : ℤ), b i ^ m ∈ K ↔ (q * p : ℤ) ∣ m) ∧
      (∀ s ∈ S, s ∉ K) ∧ ∀ x ∈ T, x.2 ∉ K ⊔ zpowers (b x.1) := by
  classical
  cases nonempty_fintype I
  obtain ⟨N, hN⟩ := FreeGroup.exists_exponent_prime_quotient
    ((Finset.univ.image β).erase 1) (by simp)
  refine ⟨N, fun q hq hNq => ?_⟩
  obtain ⟨K₁, hK₁n, hK₁f, hK₁q, hK₁⟩ := hN q hq hNq
  let r := QuotientGroup.mk' K₁
  have hne : ∀ i, r (β i) ≠ 1 ∨ 2 ≤ n i := fun i => by
    refine or_iff_not_imp_right.2 fun hn hr => hinf i ?_
    have hβ : β i = 1 := by
      by_contra h
      exact hK₁ (β i) (Finset.mem_erase.2 ⟨h, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ((QuotientGroup.eq_one_iff _).1 hr)
    rw [hb i, hβ, map_one, one_mul]
    obtain hn' | hn' : n i = 0 ∨ n i = 1 := by omega
    · rw [List.ofFn_eq_nil_iff.2 hn', List.prod_nil]
      exact IsOfFinOrder.one
    · have : ∀ (k : ℕ) (t : Fin k → O), k = 1 → (∀ m, IsOfFinOrder (t m)) →
          IsOfFinOrder (List.ofFn t).prod := by
        rintro _ t rfl ht
        simpa using ht 0
      refine this _ _ hn' fun m => isOfFinOrder_iff_pow_eq_one.2 ⟨α (letter i m), hα _, ?_⟩
      rw [conj_pow, ← pow_mul, mul_comm, pow_mul, hc, one_pow, mul_one, mul_inv_cancel]
  obtain ⟨G, _, _, f, C, hC, -, hord⟩ := Group.exists_orderOf_words r hq
    (fun y => by obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K₁ y
                 exact (QuotientGroup.eq_one_iff _).2 (hK₁q y))
    α hα β n u letter hletter e he hne
  obtain ⟨φ, hφf, hφc⟩ := hUP G f C fun j => by rw [← hC j, pow_orderOf_eq_one]
  have hφb : ∀ i, orderOf (φ (b i)) = q := fun i => by
    rw [← hord i, hb i, map_mul, map_list_prod, List.map_ofFn]
    simp [Function.comp_def, hφc, ← hφf]
  obtain ⟨X, _, ω, hω⟩ :=
    exists_injective_ker_freeGroup hgen hUP hc φ fun j => by rw [hφc, hC]
  have hy : ∀ i, b i ^ q ∈ φ.ker := fun i => by
    rw [MonoidHom.mem_ker, map_pow, ← hφb i, pow_orderOf_eq_one]
  -- what is to survive in the free group
  let Z : Finset φ.ker := (Finset.univ.image fun i => (⟨b i ^ q, hy i⟩ : φ.ker)) ∪
    S.subtype (· ∈ φ.ker) ∪
    T.biUnion fun x => if h : ∃ j : ℤ, b x.1 ^ j * x.2 ∈ φ.ker then
      {⁅(⟨_, h.choose_spec⟩ : φ.ker), ⟨b x.1 ^ q, hy x.1⟩⁆} else ∅
  obtain ⟨M, hM⟩ := FreeGroup.exists_exponent_prime_quotient ((Z.image ω).erase 1) (by simp)
  refine ⟨M, fun p hp hMp => ?_⟩
  obtain ⟨K₀, hK₀n, hK₀f, hK₀p, hK₀⟩ := hM p hp hMp
  let L : Subgroup O := (K₀.comap ω).map φ.ker.subtype
  have hLf : L.FiniteIndex := by
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
    have : (K₀.comap ω).FiniteIndex := ⟨by
      rw [index_comap]
      exact (Subgroup.finiteIndex_of_le (le_refl K₀)).index_ne_zero ∘ fun h =>
        Nat.eq_zero_of_zero_dvd (h ▸ relIndex_dvd_index_of_normal K₀ ω.range)⟩
    exact ⟨by
      rw [index_map_subtype]
      exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero⟩
  have hkerL : ∀ {o : O}, o ∈ L → ∃ h : o ∈ φ.ker, ω ⟨o, h⟩ ∈ K₀ := fun {o} ho => by
    obtain ⟨o, ho, rfl⟩ := ho
    exact ⟨o.2, ho⟩
  have hout : ∀ o ∈ Z, o ≠ 1 → (o : O) ∉ L.normalCore := fun o ho h1 hoL => by
    obtain ⟨h, hmem⟩ := hkerL (normalCore_le L hoL)
    exact hK₀ (ω o) (Finset.mem_erase.2
      ⟨fun h => h1 (hω (h.trans (map_one ω).symm)), Finset.mem_image_of_mem _ ho⟩) hmem
  have hpow : ∀ {o : O}, o ∈ φ.ker → o ^ p ∈ L.normalCore := fun {o} ho g => by
    rw [← conj_pow]
    exact ⟨⟨_, MonoidHom.normal_ker φ |>.conj_mem o ho g⟩ ^ p,
      by show ω (_ ^ p) ∈ K₀; rw [map_pow]; exact hK₀p _, rfl⟩
  have hle : ∀ {o : O}, o ∈ L.normalCore → φ o = 1 := fun ho => (hkerL (normalCore_le L ho)).1
  have hyne : ∀ i, b i ^ q ≠ 1 := fun i h =>
    hinf i (isOfFinOrder_iff_pow_eq_one.2 ⟨q, hq.pos, h⟩)
  refine ⟨L.normalCore, inferInstance, inferInstance, fun i m => ⟨fun hm => ?_, fun hm => ?_⟩,
    fun s hs hsK => ?_, fun x hx hxK => ?_⟩
  · obtain ⟨k, rfl⟩ : (q : ℤ) ∣ m := by
      rw [← hφb i, orderOf_dvd_iff_zpow_eq_one, ← map_zpow]
      exact hle hm
    rw [zpow_mul, zpow_natCast, ← QuotientGroup.eq_one_iff (N := L.normalCore),
      QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one] at hm
    have : Fact p.Prime := ⟨hp⟩
    rw [orderOf_eq_prime (p := p)] at hm
    · exact mul_dvd_mul_left _ hm
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hpow (hy i)
    · rw [ne_eq, QuotientGroup.eq_one_iff]
      exact hout ⟨b i ^ q, hy i⟩ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) fun h => hyne i (congrArg Subtype.val h)
  · obtain ⟨k, rfl⟩ := hm
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact zpow_mem (hpow (hy i)) k
  · exact hout ⟨s, hle hsK⟩ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_subtype.2 hs))) (fun h => hS (by
        have : s = 1 := congrArg Subtype.val h
        exact this ▸ hs)) hsK
  · obtain ⟨k, hk, _, ⟨m, rfl⟩, hkm⟩ := mem_sup_of_normal_left.1 hxK
    have hex : ∃ j : ℤ, b x.1 ^ j * x.2 ∈ φ.ker := ⟨-m, by
      rw [MonoidHom.mem_ker, map_mul, ← hkm, map_mul, hle hk, one_mul, ← map_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, map_one]⟩
    set g : φ.ker := ⟨_, hex.choose_spec⟩
    set y : φ.ker := ⟨b x.1 ^ q, hy x.1⟩
    have hcne : ⁅g, y⁆ ≠ 1 := fun h => by
      have hc' : Commute (b x.1 ^ hex.choose * x.2) (b x.1 ^ q) :=
        congrArg Subtype.val (commutatorElement_eq_one_iff_commute.1 h)
      refine hT x hx ?_
      have := mul_mem (zpow_mem (mem_zpowers (b x.1)) (-hex.choose))
        (hcomm x.1 _ q hq.ne_zero hc')
      rwa [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this
    have hmemZ : ⁅g, y⁆ ∈ Z := Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨x, hx, by rw [dif_pos hex]; exact Finset.mem_singleton_self _⟩)
    refine hout _ hmemZ hcne ?_
    have hcomm' : Commute ((g : O) : O ⧸ L.normalCore) ((y : O) : O ⧸ L.normalCore) := by
      show Commute (((b x.1 ^ hex.choose * x.2 : O)) : O ⧸ L.normalCore) _
      have hx2 : ((x.2 : O) : O ⧸ L.normalCore) = ((b x.1 ^ m : O) : O ⧸ L.normalCore) :=
        QuotientGroup.eq.2 (by
          have h' := (inferInstance : L.normalCore.Normal).conj_mem _ (inv_mem hk) (b x.1 ^ m)⁻¹
          rw [inv_inv] at h'
          show x.2⁻¹ * b x.1 ^ m ∈ L.normalCore
          rw [show x.2⁻¹ * b x.1 ^ m = (b x.1 ^ m)⁻¹ * k⁻¹ * b x.1 ^ m by
            rw [show x.2⁻¹ = (k * b x.1 ^ m)⁻¹ from congrArg (·⁻¹) hkm.symm, mul_inv_rev]]
          exact h')
      rw [QuotientGroup.mk_mul, hx2, ← QuotientGroup.mk_mul, ← zpow_add, QuotientGroup.mk_zpow,
        QuotientGroup.mk_pow]
      exact ((Commute.refl _).zpow_left _).pow_right _
    rw [← QuotientGroup.eq_one_iff]
    show ((⁅(g : O), (y : O)⁆ : O) : O ⧸ L.normalCore) = 1
    rw [← QuotientGroup.mk'_apply, map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hcomm'

end Group
