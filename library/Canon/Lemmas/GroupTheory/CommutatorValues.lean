import Canon.Lemmas.GroupTheory.JohnsonBracketKernel
import Canon.Lemmas.GroupTheory.LeadingLieNatural
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.OrzechProperty

/-!
# Two conditions on values in a term of the lower central series

Let `y a` generate a free group and `l a` lie in the term `k ≥ 1` of its lower central series.
Conjugating each `y a` by `l a` fixes their product modulo the term `k + 2` exactly when the sum
of the brackets of leading Lie elements vanishes, and so does moving the generators of a product
of commutators. If an invertible integer matrix carries every solution of the first condition to
a solution of the second, then it carries the solutions onto the solutions: both bracket maps are
onto the same finitely generated module.

## Main results

* `FreeGroup.prod_conj_mem_iff`: the first condition in the free Lie ring.
* `FreeGroup.prod_commutator_mem_iff`: the second condition in the free Lie ring.
* `FreeGroup.exists_values_of_imp`: the transfer.
-/

noncomputable section

open scoped commutatorElement

namespace LinearMap

/-- If `A` and `B` are onto one finitely generated module, `T` is onto and maps the kernel of
`A` into that of `B`, then it maps the kernel of `A` onto that of `B`. -/
theorem exists_mem_ker_of_surjective {R V V' W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] [AddCommGroup W] [Module R W] [Module.Finite R W]
    {A : V →ₗ[R] W} {B : V' →ₗ[R] W} {T : V →ₗ[R] V'} (hA : Function.Surjective A)
    (hB : Function.Surjective B) (hT : Function.Surjective T)
    (h : ∀ v, A v = 0 → B (T v) = 0) {z : V'} (hz : B z = 0) : ∃ v, A v = 0 ∧ T v = z := by
  let φ : W →ₗ[R] W := (Submodule.liftQ (LinearMap.ker A) (B.comp T) h).comp
    (A.quotKerEquivOfSurjective hA).symm.toLinearMap
  have hφA : ∀ v, φ (A v) = B (T v) := fun v => by
    have e : (A.quotKerEquivOfSurjective hA).symm (A v) = Submodule.Quotient.mk v :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    change (Submodule.liftQ (LinearMap.ker A) (B.comp T) h)
      ((A.quotKerEquivOfSurjective hA).symm (A v)) = _
    rw [e]
    rfl
  have hφ : Function.Injective φ := OrzechProperty.injective_of_surjective_endomorphism φ fun w => by
    obtain ⟨z', rfl⟩ := hB w
    obtain ⟨v, rfl⟩ := hT z'
    exact ⟨A v, hφA v⟩
  obtain ⟨v, rfl⟩ := hT z
  exact ⟨v, hφ ((hφA v).trans (hz.trans (map_zero φ).symm)), rfl⟩

end LinearMap

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- For finitely many generators the homogeneous parts are finitely generated. -/
theorem gradedPart_fg [Finite X] (n : ℕ) : (gradedPart R X n).FG := by
  classical
  cases n with
  | zero => rw [gradedPart_zero]; exact Submodule.fg_bot
  | succ n =>
    rw [gradedPart_succ_eq_leftNormed]
    induction n with
    | zero => exact Submodule.fg_span (Set.finite_range _)
    | succ n ih =>
      have h : leftNormed R X (n + 1) = ⨆ x : X, (leftNormed R X n).map
          (LieModule.toEnd R (FreeLieAlgebra R X) (FreeLieAlgebra R X) (of R x)) := by
        apply le_antisymm
        · rw [leftNormed, Submodule.span_le]
          rintro _ ⟨⟨t, x⟩, ht, rfl⟩
          change ⁅t, of R x⁆ ∈ _
          refine Submodule.mem_iSup_of_mem x ?_
          rw [show ⁅t, of R x⁆ = -⁅of R x, t⁆ from (lie_skew _ _).symm]
          exact neg_mem ⟨t, ht, rfl⟩
        · refine iSup_le fun x => ?_
          rintro _ ⟨t, ht, rfl⟩
          have hx := Submodule.neg_mem _ (lie_of_mem_leftNormed ht x)
          rwa [lie_skew] at hx
      rw [h]
      exact Submodule.fg_iSup _ fun x => ih.map _

end FreeLieAlgebra

namespace FreeGroup

open FreeLieAlgebra

variable {X : Type*} {k m n : ℕ}

/-- A product leads with the sum of the leading Lie elements. -/
theorem leadsIn_list_prod {d : ℕ} (hd : 0 < d) {ι : Type*} (l : List ι) {g : ι → FreeGroup X}
    {ℓ : ι → FreeLieAlgebra ℤ X} (h : ∀ i, LeadsIn ℤ X d (g i) (ℓ i)) :
    LeadsIn ℤ X d (l.map g).prod (l.map ℓ).sum := by
  induction l with
  | nil => exact leadsIn_one _
  | cons i l ih => exact (h i).mul hd ih

/-- An element of the term `d` lies in the term `d + 1` exactly when it leads in degree `d + 1`
with zero. -/
theorem mem_succ_iff_of_leadsIn {d : ℕ} {g : FreeGroup X} {ℓ : FreeLieAlgebra ℤ X}
    (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries d)
    (h : LeadsIn ℤ X (d + 1) g ℓ) :
    g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (d + 1) ↔ ℓ = 0 := by
  refine ⟨fun hg' => h.eq_of_charZero (leadsIn_zero_of_mem_lowerCentralSeries_succ hg'),
    fun h0 => ?_⟩
  have hker : (⟨g, hg⟩ : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries d) ∈
      (leadingLie X d).ker :=
    Multiplicative.toAdd.injective (Subtype.ext (by
      rw [leadingLie_eq h, h0]
      rfl))
  rw [leadingLie_ker] at hker
  exact hker

/-- Conjugating each of the elements `y a` by `l a` fixes their product modulo the term `k + 2`
exactly when the sum of the brackets of the leading Lie elements vanishes. -/
theorem prod_conj_mem_iff (y : Fin m → FreeGroup X)
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (List.ofFn y).prod⁻¹ * (List.ofFn fun a => (l a).1 * y a * (l a).1⁻¹).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) ↔
      ∑ a, ⁅((leadingLie X k (l a)).toAdd : FreeLieAlgebra ℤ X),
        generators ℤ X (exponentVector X (y a)).toAdd⁆ = 0 := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  let π := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2))
  have hc : ∀ a, ⁅(l a).1, y a⁆ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) :=
    fun a => Subgroup.commutator_mem_commutator (l a).2 (Subgroup.mem_top _)
  have hmem : ∀ L : List (Fin m), (L.map fun a => ⁅(l a).1, y a⁆).prod ∈
      (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) := fun L =>
    list_prod_mem fun p hp => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
      exact hc a
  have hcent : ∀ {c : FreeGroup X}, c ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) →
      ∀ d, π c * π d = π d * π c := fun {c} hc d => by
    have h : π ⁅c, d⁆ = 1 := (QuotientGroup.eq_one_iff _).2
      (Subgroup.commutator_mem_commutator hc (Subgroup.mem_top d))
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
  have hsplit : ∀ L : List (Fin m), π (L.map fun a => (l a).1 * y a * (l a).1⁻¹).prod =
      π (L.map y).prod * π (L.map fun a => ⁅(l a).1, y a⁆).prod := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil, _root_.map_one, mul_one]
    | cons a L ih =>
      have e : (l a).1 * y a * (l a).1⁻¹ = ⁅(l a).1, y a⁆ * y a := by
        simp only [commutatorElement_def]; group
      simp only [List.map_cons, List.prod_cons, _root_.map_mul π, ih, e]
      have h := hcent (hc a) (y a * (L.map y).prod)
      rw [_root_.map_mul π] at h
      rw [mul_assoc (π ⁅(l a).1, y a⁆) (π (y a)), ← mul_assoc (π (y a)), ← mul_assoc, h]
      simp only [mul_assoc]
  have hlead := leadsIn_list_prod (d := k + 1 + 1) (Nat.succ_pos _) (List.finRange m)
    (g := fun a => ⁅(l a).1, y a⁆) (fun a => (leadsIn_leadingLie (l a)).commutator
      (leadsIn_exponentVector (y a)))
  rw [← QuotientGroup.eq, ← List.sum_ofFn, List.ofFn_eq_map,
    ← mem_succ_iff_of_leadsIn (hmem _) hlead, ← QuotientGroup.eq_one_iff]
  change π _ = π _ ↔ π _ = 1
  rw [hsplit, left_eq_mul]

/-- Moving the entries of a product of commutators of generators by elements of the term `k ≥ 1`
fixes it modulo the term `k + 2` exactly when the sum of the brackets with the leading Lie
elements vanishes. -/
theorem prod_commutator_mem_iff (hk : 0 < k) (a b : Fin n → X)
    (u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (List.ofFn fun i => ⁅of (a i), of (b i)⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(u (a i)).1 * of (a i), (u (b i)).1 * of (b i)⁆).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) ↔
      ∑ i, (⁅FreeLieAlgebra.of ℤ (a i), (leadingLie X k (u (b i))).toAdd.1⁆ +
        ⁅(leadingLie X k (u (a i))).toAdd.1, FreeLieAlgebra.of ℤ (b i)⁆) = 0 := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map,
    Subgroup.prod_commutator_mul_mem_lowerCentralSeries_iff hk (fun i => (u (a i)).2)
      (fun i => (u (b i)).2)]
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  refine mem_succ_iff_of_leadsIn (d := k + 1) (list_prod_mem fun p hp => ?_)
    (leadsIn_prod_commutator_mul a b u _)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  refine mul_mem ?_ (Subgroup.commutator_mem_commutator (u _).2 (Subgroup.mem_top _))
  rw [← commutatorElement_inv]
  exact inv_mem (Subgroup.commutator_mem_commutator (u _).2 (Subgroup.mem_top _))

/-- The product `∏ a, l a ^ c a` of powers of elements of a term. -/
def powProd (c : Fin m → ℤ) (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k :=
  (List.ofFn fun a => l a ^ c a).prod

/-- The product of powers leads with the integral combination. -/
theorem leadingLie_powProd (c : Fin m → ℤ)
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (leadingLie X k (powProd c l)).toAdd = ∑ a, c a • (leadingLie X k (l a)).toAdd := by
  rw [powProd, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, map_zpow, toAdd_zpow]

/-- The transfer: if an invertible matrix carries the solutions of the conjugation condition to
solutions of the commutator condition, it carries them onto these solutions. -/
theorem exists_values_of_imp [DecidableEq X] (e : Fin n ⊕ Fin n ≃ X) (hk : 0 < k) (y : Fin m → FreeGroup X)
    (hy : Subgroup.closure (Set.range y) = ⊤) (δ : X → Fin m → ℤ) (δ' : Fin m → X → ℤ)
    (hδ : ∀ x x', ∑ a, δ x a * δ' a x' = if x = x' then 1 else 0)
    (himp : ∀ l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
      (List.ofFn y).prod⁻¹ * (List.ofFn fun a => (l a).1 * y a * (l a).1⁻¹).prod ∈
          (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) →
        (List.ofFn fun i => ⁅of (e (.inl i)), of (e (.inr i))⁆).prod⁻¹ *
            (List.ofFn fun i => ⁅(powProd (δ (e (.inl i))) l).1 * of (e (.inl i)),
              (powProd (δ (e (.inr i))) l).1 * of (e (.inr i))⁆).prod ∈
          (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2))
    (z : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (hz : (List.ofFn fun i => ⁅of (e (.inl i)), of (e (.inr i))⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(z (e (.inl i))).1 * of (e (.inl i)),
          (z (e (.inr i))).1 * of (e (.inr i))⁆).prod ∈
      (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2)) :
    ∃ l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
      (List.ofFn y).prod⁻¹ * (List.ofFn fun a => (l a).1 * y a * (l a).1⁻¹).prod ∈
          (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) ∧
      ∀ x, (z x).1⁻¹ * (powProd (δ x) l).1 ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1) := by
  let _ : Fintype X := Fintype.ofEquiv _ e
  let L := gradedPart ℤ X (k + 1)
  let W := gradedPart ℤ X (k + 2)
  have : Module.Finite ℤ W := Module.Finite.iff_fg.2 (gradedPart_fg (k + 2))
  let v : Fin m → FreeLieAlgebra ℤ X := fun a => generators ℤ X (exponentVector X (y a)).toAdd
  have hv : ∀ a, v a ∈ gradedPart ℤ X 1 := fun a => (leadsIn_exponentVector (y a)).2.1
  have hbr : ∀ {p q : FreeLieAlgebra ℤ X}, p ∈ gradedPart ℤ X (k + 1) → q ∈ gradedPart ℤ X 1 →
      ⁅p, q⁆ ∈ W := fun hp hq => lie_mem_gradedPart (p := k + 1) (q := 1) hp hq
  have hbr' : ∀ {p q : FreeLieAlgebra ℤ X}, p ∈ gradedPart ℤ X 1 → q ∈ gradedPart ℤ X (k + 1) →
      ⁅p, q⁆ ∈ W := fun {p q} hp hq => by
    rw [← lie_skew]
    exact Submodule.neg_mem _ (hbr hq hp)
  let A : (Fin m → L) →ₗ[ℤ] W := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun ℓ => ∑ a, (⟨⁅(ℓ a).1, v a⁆, hbr (ℓ a).2 (hv a)⟩ : W))
    (fun ℓ ℓ' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Subtype.ext (add_lie _ _ _))
  let B : (X → L) →ₗ[ℤ] W := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun u => ∑ i, ((⟨⁅FreeLieAlgebra.of ℤ (e (.inl i)), (u (e (.inr i))).1⁆,
        hbr' (of_mem_gradedPart_one _) (u _).2⟩ : W) +
      ⟨⁅(u (e (.inl i))).1, FreeLieAlgebra.of ℤ (e (.inr i))⁆,
        hbr (u _).2 (of_mem_gradedPart_one _)⟩))
    (fun u u' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Subtype.ext ?_
      simp only [Pi.add_apply, Submodule.coe_add, lie_add, add_lie]
      abel)
  let T : (Fin m → L) →ₗ[ℤ] (X → L) := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun ℓ x => ∑ a, δ x a • ℓ a)
    (fun ℓ ℓ' => funext fun x => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])
  let ofL : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k → L := fun g =>
    (leadingLie X k g).toAdd
  choose g hg using fun w : L => leadingLie_surjective (X := X) k (Multiplicative.ofAdd w)
  have hofL : ∀ w, ofL (g w) = w := fun w => congrArg Multiplicative.toAdd (hg w)
  have hA0 : ∀ l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, A (fun a => ofL (l a)) = 0 ↔
      (List.ofFn y).prod⁻¹ * (List.ofFn fun a => (l a).1 * y a * (l a).1⁻¹).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) := fun l => by
    rw [prod_conj_mem_iff, ← Subtype.coe_inj]
    exact Iff.of_eq (congrArg₂ Eq (AddSubmonoidClass.coe_finsetSum _ _) rfl)
  have hB0 : ∀ u : X → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, B (fun x => ofL (u x)) = 0 ↔
      (List.ofFn fun i => ⁅of (e (.inl i)), of (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅(u (e (.inl i))).1 * of (e (.inl i)),
            (u (e (.inr i))).1 * of (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) := fun u => by
    rw [prod_commutator_mem_iff hk, ← Subtype.coe_inj]
    exact Iff.of_eq (congrArg₂ Eq (AddSubmonoidClass.coe_finsetSum _ _) rfl)
  have hA : Function.Surjective A := by
    have hrange : ∀ s : L, ∀ p : FreeGroup X, ∃ ℓ, ((A ℓ : W) : FreeLieAlgebra ℤ X) =
        ⁅s.1, generators ℤ X (exponentVector X p).toAdd⁆ := by
      intro s p
      have hp : p ∈ Subgroup.closure (Set.range y) := hy ▸ Subgroup.mem_top p
      induction hp using Subgroup.closure_induction with
      | mem p hp =>
        obtain ⟨a, rfl⟩ := hp
        refine ⟨Pi.single a s, ?_⟩
        refine (AddSubmonoidClass.coe_finsetSum _ _).trans ?_
        rw [Finset.sum_eq_single a]
        · simp [v]
        · intro c _ hc
          simp [hc]
        · simp
      | one => exact ⟨0, by simp⟩
      | mul p q _ _ hp hq =>
        obtain ⟨ℓ, hℓ⟩ := hp
        obtain ⟨ℓ', hℓ'⟩ := hq
        exact ⟨ℓ + ℓ', by simp [hℓ, hℓ', map_add]⟩
      | inv p _ hp =>
        obtain ⟨ℓ, hℓ⟩ := hp
        exact ⟨-ℓ, by simp [hℓ]⟩
    rintro ⟨w, hw⟩
    have hw' := hw
    change w ∈ gradedPart ℤ X (k + 1 + 1) at hw'
    rw [gradedPart_succ_eq_leftNormed, leftNormed] at hw'
    clear hz himp
    suffices h : ∃ ℓ, ((A ℓ : W) : FreeLieAlgebra ℤ X) = w by
      obtain ⟨ℓ, hℓ⟩ := h
      exact ⟨ℓ, Subtype.ext hℓ⟩
    clear hw
    induction hw' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨s, x⟩, hs, rfl⟩ := hw
      obtain ⟨ℓ, hℓ⟩ := hrange ⟨s, (gradedPart_succ_eq_leftNormed (R := ℤ) (X := X) k).ge hs⟩
        (of x)
      exact ⟨ℓ, by rw [hℓ, (leadsIn_exponentVector (of x)).eq_of_charZero (leadsIn_of x)]⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨ℓ, hℓ⟩ := hp
      obtain ⟨ℓ', hℓ'⟩ := hq
      exact ⟨ℓ + ℓ', by simp [hℓ, hℓ']⟩
    | smul c p _ hp =>
      obtain ⟨ℓ, hℓ⟩ := hp
      exact ⟨c • ℓ, by rw [map_smul, Submodule.coe_smul, hℓ]⟩
  have hBsingle : ∀ (s : L) (j : Fin n),
      ((B (Pi.single (e (.inr j)) s) : W) : FreeLieAlgebra ℤ X) =
          ⁅FreeLieAlgebra.of ℤ (e (.inl j)), s.1⁆ ∧
        ((B (Pi.single (e (.inl j)) s) : W) : FreeLieAlgebra ℤ X) =
          ⁅s.1, FreeLieAlgebra.of ℤ (e (.inr j))⁆ := by
    intro s j
    constructor <;> refine (AddSubmonoidClass.coe_finsetSum _ _).trans ?_ <;>
      rw [Finset.sum_eq_single j]
    all_goals simp +contextual [e.injective.eq_iff]
  have hB : Function.Surjective B := by
    rintro ⟨w, hw⟩
    suffices h : ∃ u, ((B u : W) : FreeLieAlgebra ℤ X) = w by
      obtain ⟨u, hu⟩ := h
      exact ⟨u, Subtype.ext hu⟩
    change w ∈ gradedPart ℤ X (k + 1 + 1) at hw
    rw [gradedPart_succ_eq_leftNormed, leftNormed] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨s, x⟩, hs, rfl⟩ := hw
      let s' : L := ⟨s, (gradedPart_succ_eq_leftNormed (R := ℤ) (X := X) k).ge hs⟩
      obtain ⟨i | i, rfl⟩ := e.surjective x
      · exact ⟨-Pi.single (e (.inr i)) s', by
          rw [map_neg, Submodule.coe_neg, (hBsingle s' i).1, lie_skew]⟩
      · exact ⟨Pi.single (e (.inl i)) s', (hBsingle s' i).2⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨ℓ, hℓ⟩ := hp
      obtain ⟨ℓ', hℓ'⟩ := hq
      exact ⟨ℓ + ℓ', by simp [hℓ, hℓ']⟩
    | smul c p _ hp =>
      obtain ⟨ℓ, hℓ⟩ := hp
      exact ⟨c • ℓ, by rw [map_smul, Submodule.coe_smul, hℓ]⟩
  have hT : Function.Surjective T := fun u => by
    refine ⟨fun a => ∑ x', δ' a x' • u x', funext fun x => ?_⟩
    change ∑ a, δ x a • ∑ x', δ' a x' • u x' = u x
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hδ]
  have hTpow : ∀ l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, T (fun a => ofL (l a)) = fun x => ofL (powProd (δ x) l) := fun l =>
    funext fun x => (leadingLie_powProd (δ x) l).symm
  obtain ⟨ℓ, hℓ, hTℓ⟩ := LinearMap.exists_mem_ker_of_surjective hA hB hT (fun ℓ hℓ => by
    have e1 : ℓ = fun a => ofL (g (ℓ a)) := funext fun a => (hofL _).symm
    rw [e1] at hℓ ⊢
    rw [hTpow, hB0 (fun x => powProd (δ x) fun a => g (ℓ a))]
    exact himp _ ((hA0 fun a => g (ℓ a)).1 hℓ)) ((hB0 z).2 hz)
  have e1 : ℓ = fun a => ofL (g (ℓ a)) := funext fun a => (hofL _).symm
  rw [e1] at hℓ hTℓ
  refine ⟨fun a => g (ℓ a), (hA0 fun a => g (ℓ a)).1 hℓ, fun x => ?_⟩
  rw [hTpow] at hTℓ
  have hker : (z x)⁻¹ * powProd (δ x) (fun a => g (ℓ a)) ∈ (leadingLie X k).ker := by
    rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv,
      show leadingLie X k (powProd (δ x) fun a => g (ℓ a)) = leadingLie X k (z x) from
        Multiplicative.toAdd.injective (congrFun hTℓ x), inv_mul_cancel]
  rw [leadingLie_ker] at hker
  exact hker

end FreeGroup

end
