import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldQuotients
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Finite quotients in which given words have prime order

Elements of equal order of a finite group become conjugate under its regular representation.
So a homomorphism `r` of a group `F` to a finite group of prime exponent `q` extends to values for
finitely many further letters, of prescribed orders, in a finite group in which words
`β * ∏ u c ^ e u⁻¹`, each letter in one word at most, have exactly order `q`: the orders of the
factors are realised by a finite quotient of a triangle or polygon group.

## Main results

* `Equiv.Perm.exists_conj_toPerm`: regular representations of elements of equal order.
* `Group.exists_orderOf_words`: the values of the letters.
-/

open MulAction

/-- In the regular representation elements of equal order are conjugate. -/
theorem Equiv.Perm.exists_conj_toPerm {K : Type*} [Group K] [Finite K] {a b : K}
    (h : orderOf a = orderOf b) :
    ∃ σ : Equiv.Perm K, σ * toPermHom K K a * σ⁻¹ = toPermHom K K b := by
  classical
  set A := Subgroup.zpowers a
  set B := Subgroup.zpowers b
  have hpow : ∀ m n : ℤ, a ^ m = a ^ n ↔ b ^ m = b ^ n := fun m n => by
    rw [zpow_eq_zpow_iff_modEq, zpow_eq_zpow_iff_modEq, h]
  have hAB : Nat.card A = Nat.card B := by rw [Nat.card_zpowers, Nat.card_zpowers, h]
  have hq : Nat.card (K ⧸ A) = Nat.card (K ⧸ B) := by
    have hA := A.card_eq_card_quotient_mul_card_subgroup
    have hB := B.card_eq_card_quotient_mul_card_subgroup
    rw [hA, hAB] at hB
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hB
  obtain ⟨e⟩ := Finite.card_eq.1 hq
  choose k hk using fun x : K =>
    Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : K ⧸ A)))
  let σ : K → K := fun x => Quotient.out (e (x : K ⧸ A)) * b ^ k x
  have hσ : ∀ x, σ (x * a⁻¹) = σ x * b⁻¹ := fun x => by
    have hcl : ((x * a⁻¹ : K) : K ⧸ A) = x := QuotientGroup.eq.2 (by simp [A])
    have h' : a ^ k (x * a⁻¹) = a ^ (k x - 1) := by
      rw [hk, hcl, zpow_sub_one, hk, mul_assoc]
    simp only [σ, hcl]
    rw [(hpow _ _).1 h', zpow_sub_one, mul_assoc]
  have hinj : Function.Injective σ := fun x y hxy => by
    have hcl : e (x : K ⧸ A) = e (y : K ⧸ A) := by
      have hx : ((σ x : K) : K ⧸ B) = e (x : K ⧸ A) := by
        rw [← QuotientGroup.out_eq' (e (x : K ⧸ A))]
        exact QuotientGroup.eq.2 (by simp [σ, B, ← zpow_neg])
      have hy : ((σ y : K) : K ⧸ B) = e (y : K ⧸ A) := by
        rw [← QuotientGroup.out_eq' (e (y : K ⧸ A))]
        exact QuotientGroup.eq.2 (by simp [σ, B, ← zpow_neg])
      rw [← hx, ← hy, hxy]
    have hxy' := e.injective hcl
    simp only [σ, hcl, mul_right_inj] at hxy
    have hak := (hpow _ _).2 hxy
    rw [hk, hk, hxy'] at hak
    exact mul_left_cancel hak
  let s : Equiv.Perm K := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨((Equiv.inv K).trans s).trans (Equiv.inv K), ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  show (σ (a * x)⁻¹)⁻¹ = b * (σ x⁻¹)⁻¹
  rw [show (a * x)⁻¹ = x⁻¹ * a⁻¹ from mul_inv_rev a x, hσ, mul_inv_rev, inv_inv]

namespace Group

open NormalSurfaces.SeifertClass in
/-- A finite group with at least three elements of prescribed orders and product one. -/
theorem exists_prod_eq_one {k : ℕ} (hk : 3 ≤ k) (α : Fin k → ℕ) (hα : ∀ i, 2 ≤ α i) :
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (x : Fin k → T),
      (∀ i, orderOf (x i) = α i) ∧ (List.ofFn x).prod = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact exists_finite_sphere α hα

/-- The letters `c j` get values of orders `α j` in a finite group, over the regular
representation of a group of prime exponent `q`, so that words `β i * ∏ u c ^ e u⁻¹` have order
`q`. -/
theorem exists_orderOf_words.{u₁, u₂, u₃, u₄} {F : Type u₁} {U : Type u₂} [Group F] [Group U] [Finite U] (r : F →* U) {q : ℕ}
    (hq : q.Prime) (hU : ∀ y : U, y ^ q = 1) {J : Type u₃} [Finite J] (α : J → ℕ)
    (hα : ∀ j, 0 < α j) {I : Type u₄} [Finite I] (β : I → F) (n : I → ℕ)
    (u : ∀ i, Fin (n i) → F) (letter : ∀ i, Fin (n i) → J)
    (hletter : Function.Injective fun m : Σ i, Fin (n i) => letter m.1 m.2)
    (e : ∀ i, Fin (n i) → ℕ) (he : ∀ i m, ¬ α (letter i m) ∣ e i m)
    (hne : ∀ i, r (β i) ≠ 1 ∨ 2 ≤ n i) :
    ∃ (G : Type (max u₂ u₃ u₄)) (_ : Group G) (_ : Finite G) (f : F →* G) (C : J → G),
      (∀ j, orderOf (C j) = α j) ∧ f.ker = r.ker ∧
        ∀ i, orderOf (f (β i) * (List.ofFn fun m =>
          f (u i m) * C (letter i m) ^ e i m * (f (u i m))⁻¹).prod) = q := by
  classical
  -- the orders of the factors, and polygon groups for them
  let d : ∀ i, Fin (n i) → ℕ := fun i m =>
    orderOf (Multiplicative.ofAdd ((e i m : ℕ) : ZMod (α (letter i m))))
  have hd : ∀ i m, 2 ≤ d i m := fun i m => by
    have : NeZero (α (letter i m)) := ⟨(hα _).ne'⟩
    have hpos : 0 < d i m := orderOf_pos _
    have h1 : d i m ≠ 1 := fun h => he i m <| (ZMod.natCast_eq_zero_iff _ _).1 <|
      (Multiplicative.ofAdd.injective (a₂ := (0 : ZMod (α (letter i m))))) (orderOf_eq_one_iff.1 h)
    omega
  have hT : ∀ i, ∃ (T : Type) (_ : Group T) (_ : Finite T) (x₀ : T) (x : Fin (n i) → T),
      (∀ m, orderOf (x m) = d i m) ∧ orderOf x₀ = orderOf (r (β i)) ∧
        orderOf (x₀ * (List.ofFn x).prod) = q := fun i => by
    by_cases hy : r (β i) = 1
    · have hn := (hne i).resolve_left (not_not_intro hy)
      obtain ⟨T, _, _, x, hx, hprod⟩ :=
        exists_prod_eq_one (k := n i + 1) (by omega) (Fin.snoc (d i) q) fun m => by
          refine Fin.lastCases ?_ (fun m => ?_) m
          · rw [Fin.snoc_last]; exact hq.two_le
          · rw [Fin.snoc_castSucc]; exact hd i m
      refine ⟨T, inferInstance, inferInstance, 1, fun m => x m.castSucc, fun m => ?_,
        by rw [hy, orderOf_one, orderOf_one], ?_⟩
      · rw [hx, Fin.snoc_castSucc]
      · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
          mul_eq_one_iff_eq_inv] at hprod
        rw [one_mul, hprod, orderOf_inv, hx, Fin.snoc_last]
    · have := Fact.mk hq
      have horder : orderOf (r (β i)) = q := orderOf_eq_prime (hU _) hy
      by_cases hn : n i = 0
      · have : NeZero q := ⟨hq.ne_zero⟩
        refine ⟨Multiplicative (ZMod q), inferInstance, inferInstance, Multiplicative.ofAdd 1,
          fun m => absurd m.2 (by omega), fun m => absurd m.2 (by omega),
          ?_, ?_⟩
        · rw [horder, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
        · rw [List.ofFn_eq_nil_iff.2 hn, List.prod_nil, mul_one, orderOf_ofAdd_eq_addOrderOf,
            ZMod.addOrderOf_one]
      obtain ⟨T, _, _, x, hx, hprod⟩ := exists_prod_eq_one (k := n i + 1 + 1) (by omega)
        (Fin.cons q (Fin.snoc (d i) q)) fun m => by
          refine Fin.cases ?_ (fun m => Fin.lastCases ?_ (fun m => ?_) m) m
          · rw [Fin.cons_zero]; exact hq.two_le
          · rw [Fin.cons_succ, Fin.snoc_last]; exact hq.two_le
          · rw [Fin.cons_succ, Fin.snoc_castSucc]; exact hd i m
      refine ⟨T, inferInstance, inferInstance, x 0, fun m => x m.castSucc.succ, fun m => ?_,
        by rw [hx, Fin.cons_zero, horder], ?_⟩
      · rw [hx, Fin.cons_succ, Fin.snoc_castSucc]
      · rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.concat_eq_append,
          List.prod_append, List.prod_singleton, ← mul_assoc, mul_eq_one_iff_eq_inv] at hprod
        rw [hprod, orderOf_inv, hx, Fin.cons_succ, Fin.snoc_last]
  choose T instT finT x₀ x hx hx₀ hprod using hT
  -- all of them act on one set
  let K := U × (∀ i, T i) × ∀ j, Multiplicative (ZMod (α j))
  have : ∀ j, NeZero (α j) := fun j => ⟨(hα j).ne'⟩
  let L : K →* Equiv.Perm K := toPermHom K K
  have hL : Function.Injective L := fun a b h => by simpa [L] using congrArg (fun π => π 1) h
  let inT : ∀ i, T i →* K := fun i =>
    (MonoidHom.inr U _).comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle T i))
  let inC : ∀ j, Multiplicative (ZMod (α j)) →* K := fun j =>
    (MonoidHom.inr U _).comp
      ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun j => Multiplicative (ZMod (α j))) j))
  have hinT : ∀ i, Function.Injective (inT i) := fun i a b h =>
    Pi.mulSingle_injective i (congrArg (fun z : K => z.2.1) h)
  have hinC : ∀ j, Function.Injective (inC j) := fun j a b h =>
    Pi.mulSingle_injective j (congrArg (fun z : K => z.2.2) h)
  let gen : ∀ j, K := fun j => inC j (Multiplicative.ofAdd 1)
  let f : F →* Equiv.Perm K := L.comp ((MonoidHom.inl U _).comp r)
  have hσ : ∀ i, ∃ σ : Equiv.Perm K, σ * L (inT i (x₀ i)) * σ⁻¹ = f (β i) := fun i =>
    Equiv.Perm.exists_conj_toPerm (by
      rw [orderOf_injective _ (hinT i), hx₀]
      exact (orderOf_injective (MonoidHom.inl U ((∀ i, T i) × ∀ j, Multiplicative (ZMod (α j))))
        (fun a b h => congrArg Prod.fst h) _).symm)
  choose σ hσ using hσ
  have hτ : ∀ i m, ∃ τ : Equiv.Perm K,
      τ * L (gen (letter i m) ^ e i m) * τ⁻¹ = L (inT i (x i m)) := fun i m =>
    Equiv.Perm.exists_conj_toPerm (by
      rw [orderOf_injective _ (hinT i), hx, ← map_pow, orderOf_injective _ (hinC _), ← ofAdd_nsmul,
        nsmul_one])
  choose τ hτ using hτ
  have hC : ∀ j, ∃ π : Equiv.Perm K, ∀ i m, letter i m = j → π = (f (u i m))⁻¹ * σ i * τ i m :=
    fun j => by
      by_cases h : ∃ i m, letter i m = j
      · obtain ⟨i, m, rfl⟩ := h
        exact ⟨_, fun i' m' h' => by
          cases hletter (a₁ := ⟨i, m⟩) (a₂ := ⟨i', m'⟩) h'.symm
          rfl⟩
      · exact ⟨1, fun i m h' => (h ⟨i, m, h'⟩).elim⟩
  choose π hπ using hC
  refine ⟨Equiv.Perm K, inferInstance, inferInstance, f, fun j => π j * L (gen j) * (π j)⁻¹,
    fun j => ?_, ?_, fun i => ?_⟩
  · show orderOf (π j * L (gen j) * (π j)⁻¹) = α j
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_injective _ hL,
      orderOf_injective _ (hinC j), orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  · exact MonoidHom.ker_comp_of_injective _ _ hL |>.trans
      (MonoidHom.ker_comp_of_injective _ _ fun a b h => congrArg Prod.fst h)
  · have hterm : ∀ m, f (u i m) * (π (letter i m) * L (gen (letter i m)) * (π (letter i m))⁻¹) ^
        e i m * (f (u i m))⁻¹ = σ i * L (inT i (x i m)) * (σ i)⁻¹ := fun m => by
      rw [conj_pow, hπ _ i m rfl, ← map_pow, ← hτ i m]
      group
    simp only [hterm]
    have hmap : (List.ofFn fun m => σ i * L (inT i (x i m)) * (σ i)⁻¹).prod =
        MulAut.conj (σ i) (L (inT i (List.ofFn (x i)).prod)) := by
      rw [map_list_prod, map_list_prod, map_list_prod]
      simp [List.map_ofFn, Function.comp_def, MulAut.conj_apply]
    rw [hmap, ← hσ i, ← MulAut.conj_apply, ← map_mul, ← map_mul, ← map_mul,
      MulEquiv.orderOf_eq, orderOf_injective _ hL, orderOf_injective _ (hinT i), hprod]

end Group
