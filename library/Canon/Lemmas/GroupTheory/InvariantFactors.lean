/-
Cyclic decompositions in which each order divides the next.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Invariant factors of a finitely generated commutative group

## Main results

* `InvariantFactors.exists_addEquiv`: a finitely generated commutative group is a product of copies
  of `ℤ` and of nontrivial finite cyclic groups, the order of each dividing the order of the next.
* `InvariantFactors.map_eq_of_addEquiv`: the orders in such a product are determined by the group.
-/

open Function

namespace InvariantFactors

/-- The cyclic group whose order is the exponent of a finite commutative group is a direct
summand of it. -/
theorem exists_prod_addEquiv (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ K : AddSubgroup A, Nonempty (ZMod (AddMonoid.exponent A) × K ≃+ A) := by
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := A))
  have : NeZero (AddMonoid.exponent A) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  let f : ZMod (AddMonoid.exponent A) →+ A := ZMod.lift _ ⟨zmultiplesHom A g, by
    simp [AddMonoid.exponent_nsmul_eq_zero]⟩
  have hf : Injective f := (ZMod.lift_injective _).2 fun m hm => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hg]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    f hf ZMod.toAddCircle
  have hs (a : A) : ∃ x : ZMod (AddMonoid.exponent A), ZMod.toAddCircle x = χ a := by
    obtain ⟨m, -, h⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos (AddMonoid.exponent A))).1
      (show _ • χ a = 0 by rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero])
    exact ⟨m, by rw [← h, ZMod.toAddCircle_natCast, mul_one]⟩
  have hχf x : χ (f x) = ZMod.toAddCircle x := DFunLike.congr_fun hχ x
  refine ⟨χ.ker, ⟨AddEquiv.ofBijective (f.coprod χ.ker.subtype) ⟨?_, fun a => ?_⟩⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun ⟨x, k, hk⟩ h => ?_
    obtain rfl : x = 0 := ZMod.toAddCircle_eq_zero.1 (by
      simpa [hχf, χ.mem_ker.1 hk] using congrArg χ h)
    simpa using h
  · obtain ⟨x, hx⟩ := hs a
    exact ⟨(x, ⟨a - f x, by simp [AddMonoidHom.mem_ker, hχf, hx]⟩), by simp⟩

/-- A finite commutative group is a product of nontrivial cyclic groups, the order of each being
divisible by the order of the next. -/
theorem exists_addEquiv_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    ∃ (k : ℕ) (m : Fin k → ℕ), (∀ i, 2 ≤ m i) ∧ (∀ i j, i ≤ j → m j ∣ m i) ∧
      Nonempty (A ≃+ ∀ i, ZMod (m i)) := by
  induction h : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst h
    rcases subsingleton_or_nontrivial A with hA | hA
    · have := uniqueOfSubsingleton (0 : A)
      exact ⟨0, ![], nofun, nofun, ⟨AddEquiv.ofUnique⟩⟩
    obtain ⟨K, ⟨e⟩⟩ := exists_prod_addEquiv A
    have h2 : 2 ≤ AddMonoid.exponent A := by
      have := AddMonoid.exponent_ne_zero_of_finite (G := A)
      have := mt AddMonoid.exp_eq_one_iff.1 (not_subsingleton A)
      omega
    obtain ⟨k, m, hm, hd, ⟨f⟩⟩ := ih (Nat.card K) (by
      rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod]
      nlinarith [Nat.card_pos (α := K)]) K rfl
    have hdvd i : m i ∣ AddMonoid.exponent A := by
      have h0 : AddMonoid.exponent A • f.symm (Pi.single i 1) = 0 :=
        Subtype.ext (AddMonoid.exponent_nsmul_eq_zero _)
      rw [← map_nsmul, map_eq_zero_iff _ f.symm.injective] at h0
      simpa [ZMod.natCast_eq_zero_iff] using congrFun h0 i
    let m' : Fin (k + 1) → ℕ := Fin.cons (AddMonoid.exponent A) m
    refine ⟨k + 1, m', Fin.cases h2 hm, ?_,
      ⟨e.symm.trans ((AddEquiv.prodCongr (AddEquiv.refl _) f).trans
        (Fin.consLinearEquiv ℤ fun i => ZMod (m' i)).toAddEquiv)⟩⟩
    refine Fin.cases (fun j _ => ?_) fun i => Fin.cases (fun h => ?_) fun j h => ?_
    · exact Fin.cases dvd_rfl hdvd j
    · simp at h
    · exact hd i j (Fin.succ_le_succ_iff.1 h)

/-- A finitely generated commutative group is a product of copies of `ℤ` and of nontrivial finite
cyclic groups, the order of each dividing the order of the next. -/
theorem exists_addEquiv (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    ∃ (r k : ℕ) (m : Fin k → ℕ), (∀ i, 2 ≤ m i) ∧ (∀ i j, i ≤ j → m i ∣ m j) ∧
      Nonempty (A ≃+ (Fin r → ℤ) × ∀ i, ZMod (m i)) := by
  obtain ⟨r, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have i₁ i : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ (DirectSum.addEquivProd _).toEquiv.symm
  obtain ⟨k, m, hm, hd, ⟨g⟩⟩ := exists_addEquiv_of_finite (DirectSum ι fun i => ZMod (p i ^ e i))
  refine ⟨r, k, m ∘ Fin.rev, fun i => hm _, fun i j h => hd _ _ (Fin.rev_le_rev.2 h),
    ⟨f.trans (AddEquiv.prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ _).toAddEquiv (g.trans
      (LinearEquiv.piCongrLeft' ℤ (fun i => ZMod (m i)) Fin.revPerm).toAddEquiv))⟩⟩

/-- A list of numbers above one, each divisible by the next, is determined by the products of the
greatest common divisors of its entries with the numbers that are not zero. -/
theorem eq_of_prod_gcd_eq {l l' : List ℕ} (h₁ : ∀ a ∈ l, 2 ≤ a) (h₂ : ∀ a ∈ l', 2 ≤ a)
    (hl : l.Pairwise fun a b => b ∣ a) (hl' : l'.Pairwise fun a b => b ∣ a)
    (h : ∀ n ≠ 0, (l.map (·.gcd n)).prod = (l'.map (·.gcd n)).prod) : l = l' := by
  have full {l : List ℕ} {n : ℕ} (h : ∀ c ∈ l, c ∣ n) : (l.map (·.gcd n)).prod = l.prod := by
    rw [List.map_congr_left fun c hc => Nat.gcd_eq_left (h c hc), List.map_id']
  -- the first entry of each list divides that of the other
  have key {l l' : List ℕ} {a b : ℕ} (ha : 2 ≤ a) (h₂ : ∀ c ∈ b :: l', 2 ≤ c)
      (hl : (a :: l).Pairwise fun a b => b ∣ a) (hl' : (b :: l').Pairwise fun a b => b ∣ a)
      (h : ∀ n ≠ 0, ((a :: l).map (·.gcd n)).prod = ((b :: l').map (·.gcd n)).prod) : b ∣ a := by
    have hb := h₂ b (by simp)
    have da : ∀ c ∈ a :: l, c ∣ a := List.forall_mem_cons.2 ⟨dvd_rfl, (List.pairwise_cons.1 hl).1⟩
    have db : ∀ c ∈ b :: l', c ∣ b :=
      List.forall_mem_cons.2 ⟨dvd_rfl, (List.pairwise_cons.1 hl').1⟩
    have e := h (a * b) (by positivity)
    rw [full fun c hc => (da c hc).mul_right b, full fun c hc => (db c hc).mul_left a, ← full da,
      h a (by omega), List.map_cons, List.prod_cons, List.prod_cons] at e
    have hX : (l'.map (·.gcd a)).prod ≤ l'.prod := by
      simpa using List.prod_le_prod' (f := fun c : ℕ => c.gcd a) (g := id) fun c hc =>
        Nat.gcd_le_left a (two_pos.trans_le ((List.forall_mem_cons.1 h₂).2 c hc))
    exact Nat.gcd_eq_left_iff_dvd.1 ((Nat.gcd_le_left a (by omega)).antisymm
      (Nat.le_of_mul_le_mul_right (e.symm.le.trans (Nat.mul_le_mul_left _ hX))
        (List.prod_pos fun c hc => two_pos.trans_le ((List.forall_mem_cons.1 h₂).2 c hc))))
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' =>
      have hb := h₂ b (by simp)
      have := Nat.eq_one_of_mul_eq_one_right (by simpa using (h b (by omega)).symm)
      omega
  | cons a l ih =>
    have ha := h₁ a (by simp)
    cases l' with
    | nil =>
      have := Nat.eq_one_of_mul_eq_one_right (by simpa using (h a (by omega)))
      omega
    | cons b l' =>
      obtain rfl := Nat.dvd_antisymm
        (key (h₂ b (by simp)) h₁ hl' hl fun n hn => (h n hn).symm) (key ha h₂ hl hl' h)
      rw [ih (List.forall_mem_cons.1 h₁).2 (List.forall_mem_cons.1 h₂).2 hl.of_cons hl'.of_cons
        fun n hn => Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hn))
          (by simpa only [List.map_cons, List.prod_cons] using h n hn)]

/-- The number of elements of a product of copies of `ℤ` and of finite cyclic groups that are
killed by a number that is not zero. -/
theorem card_nsmul_eq_zero {r k n : ℕ} {m : Fin k → ℕ} (hn : n ≠ 0) (hm : ∀ i, 2 ≤ m i) :
    Nat.card {x : (Fin r → ℤ) × ∀ i, ZMod (m i) // n • x = 0} = ∏ i, (m i).gcd n := by
  have e : {x : (Fin r → ℤ) × ∀ i, ZMod (m i) // n • x = 0} ≃
      ∀ i, (nsmulAddMonoidHom n : ZMod (m i) →+ ZMod (m i)).ker :=
    { toFun x i := ⟨x.1.2 i, congrFun (congrArg Prod.snd x.2) i⟩
      invFun y := ⟨(0, fun i => y i), Prod.ext (smul_zero n) (funext fun i => (y i).2)⟩
      left_inv x := Subtype.ext (Prod.ext
        ((smul_eq_zero_iff_right hn).1 (congrArg Prod.fst x.2)).symm rfl)
      right_inv y := rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : NeZero (m i) := ⟨by have := hm i; omega⟩
  rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]

/-- The orders of the finite summands in such a product, each dividing the next, are determined by
the group. -/
theorem map_eq_of_addEquiv {r k r' k' : ℕ} {m : Fin k → ℕ} {m' : Fin k' → ℕ}
    (h₁ : ∀ i, 2 ≤ m i) (h₂ : ∀ i, 2 ≤ m' i) (hm : ∀ i j, i ≤ j → m i ∣ m j)
    (hm' : ∀ i j, i ≤ j → m' i ∣ m' j)
    (e : (Fin r → ℤ) × (∀ i, ZMod (m i)) ≃+ (Fin r' → ℤ) × ∀ i, ZMod (m' i)) :
    Finset.univ.val.map m = Finset.univ.val.map m' := by
  have hl {k : ℕ} {m : Fin k → ℕ} (hm : ∀ i j, i ≤ j → m i ∣ m j) :
      (List.ofFn m).reverse.Pairwise fun a b => b ∣ a :=
    List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun i j h => hm i j h.le)
  rw [Fin.univ_val_map, Fin.univ_val_map, ← List.reverse_injective (eq_of_prod_gcd_eq
    (by simpa using h₁) (by simpa using h₂) (hl hm) (hl hm') fun n hn => ?_)]
  simp only [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn, comp_apply]
  rw [← card_nsmul_eq_zero hn h₁, ← card_nsmul_eq_zero hn h₂]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => show n • x = 0 ↔ n • e x = 0 by
    rw [← map_nsmul, map_eq_zero_iff e e.injective])

end InvariantFactors
