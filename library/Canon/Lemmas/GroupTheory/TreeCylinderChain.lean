/-
Cyclic chains of cylinders in a group acting on a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Cyclic chains of cylinders give rank two abelian subgroups

A group `G` acts on a tree.  A cylinder with equal powers at its two ends is a pair of consecutive
edges, without backtracking, both fixed by one cyclic subgroup.  A chain of cylinders that comes
back to a translate of its first edge with a translate of its cyclic subgroup is a walk along
which this subgroup is fixed and which the translating element moves along itself.  This element
therefore has no power in the stabiliser of a vertex, and its square and the generator span a
free abelian group of rank two.

## Main results

* `TreeChain.zpow_smul_ne`: a periodic walk without backtracking is moved freely.
* `TreeChain.exists_mulEquiv_intProd`: the rank two subgroup.
* `TreeChain.exists_intProd_of_transGen`: the same from a cycle of the relation of being joined.
-/

namespace TreeChain

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- A walk without backtracking in a tree never returns. -/
theorem apply_ne_of_lt (hT : T.IsTree) {f : ℕ → V} (hadj : ∀ i, T.Adj (f i) (f (i + 1)))
    (hturn : ∀ i, f i ≠ f (i + 2)) : ∀ {i j}, i < j → f i ≠ f j := by
  have key : ∀ n i, ∃ p : T.Walk (f i) (f (i + (n + 1))), p.IsPath ∧ p.snd = f (i + 1) ∧
      ¬ p.Nil := by
    intro n
    induction n with
    | zero => exact fun i => ⟨.cons (hadj i) .nil, by simp [(hadj i).ne], by simp, by simp⟩
    | succ n ih =>
      intro i
      obtain ⟨p, hp, hsnd, hnil⟩ := ih (i + 1)
      have hnot : f i ∉ p.support := fun h =>
        hturn i ((hT.isAcyclic.eq_snd_of_adj_start hp (hadj i).symm h).trans hsnd)
      exact ⟨(SimpleGraph.Walk.cons (hadj i) p).copy rfl (by congr 1; omega),
        SimpleGraph.Walk.isPath_copy .. |>.2 (hp.cons hnot), by simp, by simp⟩
  intro i j hij h
  obtain ⟨p, hp, -, hnil⟩ := key (j - i - 1) i
  have e : f (i + (j - i - 1 + 1)) = f i := by rw [show i + (j - i - 1 + 1) = j by omega, h]
  have hp' : (p.copy rfl e).IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).2 hp
  exact hnil (by simpa using SimpleGraph.Walk.isPath_iff_nil.1 hp')

/-- An element that moves a walk without backtracking along itself has no power fixing its first
vertex. -/
theorem zpow_smul_ne (hT : T.IsTree) {f : ℕ → V} (hadj : ∀ i, T.Adj (f i) (f (i + 1)))
    (hturn : ∀ i, f i ≠ f (i + 2)) {t : G} {n : ℕ} (hn : 0 < n)
    (hper : ∀ i, f (i + n) = t • f i) {k : ℤ} (hk : k ≠ 0) : t ^ k • f 0 ≠ f 0 := by
  have hpow : ∀ m : ℕ, t ^ m • f 0 = f (m * n) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, ← hper]; rw [Nat.succ_mul]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, hpow]
    exact (apply_ne_of_lt hT hadj hturn (Nat.mul_pos (by omega) hn)).symm
  · intro h
    rw [zpow_neg, zpow_natCast, inv_smul_eq_iff, hpow] at h
    exact apply_ne_of_lt hT hadj hturn (Nat.mul_pos (by omega) hn) h

/-- An element conjugating `c` to itself or its inverse, no power of which fixes a point that `c`
fixes, spans with `c` of infinite order a free abelian group of rank two. -/
theorem exists_mulEquiv_intProd {c t : G} {v : V} (hc : c • v = v) (hc0 : ¬ IsOfFinOrder c)
    (hct : t * c * t⁻¹ = c ∨ t * c * t⁻¹ = c⁻¹) (ht : ∀ k : ℤ, k ≠ 0 → t ^ k • v ≠ v) :
    ∃ H : Subgroup G, c ∈ H ∧ Nonempty (H ≃* Multiplicative (ℤ × ℤ)) := by
  have hcomm : Commute c (t * t) := by
    have h2 : t * t * c * (t * t)⁻¹ = c := by
      rcases hct with h | h
      · calc t * t * c * (t * t)⁻¹ = t * (t * c * t⁻¹) * t⁻¹ := by group
          _ = c := by rw [h, h]
      · calc t * t * c * (t * t)⁻¹ = t * (t * c * t⁻¹) * t⁻¹ := by group
          _ = t * c⁻¹ * t⁻¹ := by rw [h]
          _ = (t * c * t⁻¹)⁻¹ := conj_inv.symm
          _ = c := by rw [h, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  let φ : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun x => c ^ x.toAdd.1 * (t * t) ^ x.toAdd.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact (hcomm.zpow_zpow y.toAdd.1 x.toAdd.2).mul_mul_mul_comm _ _ }
  have hφ : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun x hx => by
    have hx' : c ^ x.toAdd.1 * (t * t) ^ x.toAdd.2 = 1 := hx
    have h2 : x.toAdd.2 = 0 := by
      by_contra h
      refine ht (2 * x.toAdd.2) (by omega) ?_
      have hfix : c ^ (-x.toAdd.1) • v = v :=
        (MulAction.stabilizer G v).zpow_mem (show c ∈ MulAction.stabilizer G v from hc) _
      rw [zpow_mul, zpow_two, eq_inv_of_mul_eq_one_right hx', ← zpow_neg, hfix]
    rw [h2, zpow_zero, mul_one] at hx'
    have h1 : x.toAdd.1 = 0 := by
      by_contra h
      exact hc0 (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, h, hx'⟩)
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  exact ⟨φ.range, ⟨Multiplicative.ofAdd (1, 0), by simp [φ]⟩,
    ⟨(MonoidHom.ofInjective hφ).symm⟩⟩

/-- Two classes of edges with cyclic subgroups are joined when representatives of them are
consecutive edges, without backtracking, with one subgroup fixing both. -/
def Joined (T : SimpleGraph V) {X : Type*} (cls : V → V → Subgroup G → X) (x y : X) : Prop :=
  ∃ (u v w : V) (P : Subgroup G), T.Adj u v ∧ T.Adj v w ∧ u ≠ w ∧
    (∀ p ∈ P, p • u = u ∧ p • v = v ∧ p • w = w) ∧ x = cls u v P ∧ y = cls v w P

/-- **A cycle of cylinders gives a rank two abelian subgroup.** If the classes of edges with
cyclic subgroups are orbits and some class is joined to itself by a chain, then some infinite
cyclic subgroup of that class lies in a free abelian subgroup of rank two. -/
theorem exists_intProd_of_transGen (hT : T.IsTree)
    (hTadj : ∀ (g : G) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y)) {X : Type*}
    (cls : V → V → Subgroup G → X)
    (hcls : ∀ u v P u' v' P', cls u v P = cls u' v' P' → ∃ g : G,
      g • u = u' ∧ g • v = v' ∧ P.map (MulAut.conj g).toMonoidHom = P')
    (hcls' : ∀ (g : G) u v P, cls (g • u) (g • v) (P.map (MulAut.conj g).toMonoidHom) = cls u v P)
    {x : X} (hx : Relation.TransGen (Joined T cls) x x) :
    ∃ (u v : V) (P : Subgroup G), cls u v P = x ∧ T.Adj u v ∧
      ∀ c : G, P = Subgroup.zpowers c → ¬ IsOfFinOrder c →
        ∃ H : Subgroup G, c ∈ H ∧ Nonempty (H ≃* Multiplicative (ℤ × ℤ)) := by
  -- lift the chain to one walk with one subgroup
  have hlift : ∀ y, Relation.TransGen (Joined T cls) x y → ∃ (f : ℕ → V) (n : ℕ) (P : Subgroup G),
      0 < n ∧ (∀ i ≤ n, T.Adj (f i) (f (i + 1))) ∧ (∀ i < n, f i ≠ f (i + 2)) ∧
      (∀ i ≤ n + 1, ∀ p ∈ P, p • f i = f i) ∧ cls (f 0) (f 1) P = x ∧
      cls (f n) (f (n + 1)) P = y := by
    intro y hy
    induction hy with
    | single h =>
      obtain ⟨u, v, w, P, h1, h2, h3, h4, rfl, rfl⟩ := h
      refine ⟨fun i => if i = 0 then u else if i = 1 then v else w, 1, P, one_pos, ?_, ?_, ?_,
        rfl, rfl⟩
      · intro i hi; interval_cases i <;> simpa
      · intro i hi; interval_cases i; simpa
      · intro i hi p hp; interval_cases i <;> simp [h4 p hp]
    | tail _ h ih =>
      obtain ⟨f, n, P, hn, hadj, hturn, hfix, hx0, hy0⟩ := ih
      obtain ⟨u, v, w, Q, h1, h2, h3, h4, heq, rfl⟩ := h
      obtain ⟨g, hgu, hgv, hgQ⟩ := hcls _ _ _ _ _ _ (heq.symm.trans hy0.symm)
      subst hgQ
      refine ⟨fun i => if i ≤ n + 1 then f i else g • w, n + 1, _, by omega, ?_, ?_, ?_,
        by simpa using hx0, ?_⟩
      · intro i hi
        rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
        · simpa [hi'.le, show i + 1 ≤ n + 1 by omega] using hadj i (by omega)
        · obtain rfl : i = n + 1 := by omega
          simpa [← hgv] using hTadj g h2
      · intro i hi
        rcases Nat.lt_or_ge i n with hi' | hi'
        · simpa [show i ≤ n + 1 by omega, show i + 2 ≤ n + 1 by omega] using hturn i hi'
        · obtain rfl : i = n := by omega
          simpa [← hgu] using h3
      · intro i hi p hp
        rcases Nat.lt_or_ge i (n + 2) with hi' | hi'
        · simpa [show i ≤ n + 1 by omega] using hfix i (by omega) p hp
        · obtain rfl : i = n + 2 := by omega
          obtain ⟨q, hq, rfl⟩ := hp
          simp [mul_smul, (h4 q hq).2.2]
      · dsimp only
        rw [if_pos le_rfl, if_neg (by omega), ← hgv]
        exact hcls' ..
  obtain ⟨f, n, P, hn, hadj, hturn, hfix, hx0, hxn⟩ := hlift x hx
  refine ⟨f 0, f 1, P, hx0, hadj 0 (Nat.zero_le _), ?_⟩
  rintro c rfl hc0
  obtain ⟨t, ht0, ht1, htc⟩ := hcls _ _ _ _ _ _ (hx0.trans hxn.symm)
  -- the periodic walk
  set F : ℕ → V := fun i => t ^ (i / n) • f (i % n) with hF
  have hF' : ∀ i j, i ≤ 1 → F (j * n + n + i) = t ^ j • f (n + i) := by
    intro i j hi
    rcases Nat.lt_or_ge i n with hlt | hge
    · have e : j * n + n + i = i + (j + 1) * n := by ring
      simp only [hF, e, Nat.add_mul_div_right _ _ hn, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, zero_add, pow_succ, mul_smul]
      interval_cases i <;> simp [ht0, ht1]
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ n = 1 := by omega
      simp only [hF, Nat.div_one, Nat.mod_one, mul_one]
      rw [pow_succ, pow_succ, mul_smul, mul_smul, ht0, ← ht1]
  have hFeq : ∀ r, r ≤ n + 1 → ∀ j, F (j * n + r) = t ^ j • f r := by
    intro r hr j
    rcases Nat.lt_or_ge r n with hlt | hge
    · simp only [hF, add_comm (j * n), Nat.add_mul_div_right _ _ hn, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, zero_add]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [← add_assoc]
      exact hF' i j (by omega)
  have hdiv : ∀ i, i = i / n * n + i % n := fun i => (Nat.div_add_mod' i n).symm
  have hFadj : ∀ i, T.Adj (F i) (F (i + 1)) := fun i => by
    have hr := Nat.mod_lt i hn
    rw [hdiv i, add_assoc, hFeq _ (by omega), hFeq _ (by omega)]
    exact hTadj _ (hadj _ hr.le)
  have hFturn : ∀ i, F i ≠ F (i + 2) := fun i => by
    have hr := Nat.mod_lt i hn
    rw [hdiv i, add_assoc, hFeq _ (by omega), hFeq _ (by omega)]
    exact fun h => hturn _ hr (MulAction.injective _ h)
  have hFper : ∀ i, F (i + n) = t • F i := fun i => by
    simp [hF, Nat.add_div_right _ hn, pow_succ', mul_smul]
  have hcfix : c • F 0 = F 0 := by
    simpa [hF] using hfix 0 (by omega) c (Subgroup.mem_zpowers c)
  rw [MonoidHom.map_zpowers] at htc
  refine exists_mulEquiv_intProd hcfix hc0 ?_
    fun k hk => zpow_smul_ne hT hFadj hFturn hn hFper hk
  have hd : (MulAut.conj t).toMonoidHom c = t * c * t⁻¹ := by simp
  rw [hd] at htc
  obtain ⟨a, ha⟩ : t * c * t⁻¹ ∈ Subgroup.zpowers c := htc ▸ Subgroup.mem_zpowers _
  obtain ⟨b, hb⟩ : c ∈ Subgroup.zpowers (t * c * t⁻¹) := htc ▸ Subgroup.mem_zpowers _
  have hab : a * b = 1 := injective_zpow_iff_not_isOfFinOrder.2 hc0 (by
    change c ^ (a * b) = c ^ (1 : ℤ)
    rw [zpow_mul, zpow_one, show c ^ a = t * c * t⁻¹ from ha]
    exact hb)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
  · exact Or.inl (by simpa using ha.symm)
  · exact Or.inr (by simpa using ha.symm)

end TreeChain
