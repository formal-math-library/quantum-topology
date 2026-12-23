import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps
import Canon.Lemmas.FurtherNotions.KnorrerPush.Contraction

/-!
# The filtration by generators

The cochains with values in a Koszul complex are filtered by the number of generators in forms and,
for the same number of those, by the number of generators of the complex.  The contraction raises
this filtration by one.  The total operator of a factorization preserves it apart from the Koszul
differential.

## Main definitions

* `FurtherNotions.KnorrerPush.generatorPart`: the elements with at least `j` generators.
* `FurtherNotions.KnorrerPush.generatorFiltration`: the filtration of the cochains.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory FurtherNotions.OblomkovRozansky
open FurtherTheory.EquivariantSplitting hiding valueC

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-! ### The first nonzero part of a cochain -/

/-- The Chevalley–Eilenberg differential adds a generator. -/
theorem ceC_apply_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) {m : S.cochains W}
    {T : Finset (Root n ℓ)} (h : ∀ U, U.card < T.card → m.1 U = 0) (z : S.Point) :
    (ceC hρ m).1 T z = 0 := by
  have hint (a b c : Root n ℓ) : Forms.ext b (Forms.ext c (Forms.int a m.1)) T z = 0 := by
    rw [ext_coeff]
    split_ifs with hb
    · rw [ext_coeff]
      split_ifs with hc
      · rw [Forms.int]
        split_ifs with ha
        · simp
        · have hcard : (insert a ((T.erase b).erase c)).card < T.card := by
            rw [Finset.card_insert_of_notMem ha, Finset.card_erase_add_one hc]
            exact Finset.card_erase_lt_of_mem hb
          rw [h _ hcard]
          simp
      · simp
    · rfl
  have hext (a : Root n ℓ) : Forms.ext a (S.lieForm ρ a m.1) T z = 0 := by
    rw [ext_coeff]
    split_ifs with ha
    · have e : S.lieForm ρ a m.1 (T.erase a) = 0 := by
        rw [lieForm, h _ (Finset.card_erase_lt_of_mem ha), lie]
        simp only [map_zero]
        exact curveDeriv_const _
      rw [e]
      simp
    · rfl
  rw [coe_ceC, ce, ceOn, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, hext, bracketForm, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_zero fun j _ => hint a _ _, sub_zero]

variable {F : S.Point → ℂ}

/-- On the first nonzero part of a cochain the total operator is the differential. -/
theorem cochainTotal_apply (P : MixedFactorization S F) {m : S.cochains P.carrier}
    {T : Finset (Root n ℓ)} (h : ∀ U, U.card < T.card → m.1 U = 0) (z : S.Point) :
    (cochainTotal P m).1 T z = (-1 : ℂ) ^ T.card • P.diff ∅ z (m.1 T z) := by
  have hP := isHomogeneousFor_top P.homogeneous
  have e : (cochainTotal P m).1 T z = (ceC P.rational m).1 T z +
      S.act P.sign P.sign P.diff m.1 T z := rfl
  rw [e, ceC_apply_eq_zero P.rational h, zero_add, act, Forms.mul,
    Finset.sum_eq_single ∅ (fun U hU hU' => ?_) fun h => absurd (Finset.empty_mem_powerset T) h]
  · rw [Forms.shuffle_empty_left, one_smul, Finset.sdiff_empty,
      conjParity_pow_field hP.parity P.sign_sign]
    simp
  · have hU := Finset.mem_powerset.1 hU
    have hcard : (T \ U).card < T.card := Finset.card_lt_card (Finset.sdiff_ssubset hU
      (Finset.nonempty_iff_ne_empty.2 hU'))
    rw [h _ hcard]
    simp

/-! ### The number of generators -/

section Generators

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W] {e i : ι → Module.End ℂ W} {j : ℕ}

/-- The elements with at least `j` generators. -/
def generatorPart (e : ι → Module.End ℂ W) (j : ℕ) : Submodule ℂ W :=
  ⨆ B : {B : Finset ι // j ≤ B.card}, ⨅ a ∈ B.1, LinearMap.ker (e a)

theorem mem_generatorPart {B : Finset ι} (hB : j ≤ B.card) {v : W} (hv : ∀ a ∈ B, e a v = 0) :
    v ∈ generatorPart e j :=
  Submodule.mem_iSup_of_mem ⟨B, hB⟩ (by simpa using hv)

/-- A linear map of the elements with at least `j` generators, by its values on those that some `j`
generators kill. -/
theorem map_mem_of_generatorPart {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {L : W →ₗ[ℂ] W'}
    {V : Submodule ℂ W'}
    (h : ∀ B : Finset ι, j ≤ B.card → ∀ v, (∀ a ∈ B, e a v = 0) → L v ∈ V) {v : W}
    (hv : v ∈ generatorPart e j) : L v ∈ V :=
  (iSup_le fun B v hv => h B.1 B.2 v (by simpa using hv) : generatorPart e j ≤ V.comap L) hv

theorem generatorPart_zero : generatorPart e 0 = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_generatorPart (B := ∅) le_rfl (by simp)

theorem generatorPart_anti {k : ℕ} (h : j ≤ k) : generatorPart e k ≤ generatorPart e j := fun _ =>
  map_mem_of_generatorPart (L := LinearMap.id) fun _ hB _ => mem_generatorPart (h.trans hB)

theorem generatorPart_eq_bot [Fintype ι] (h : Fintype.card ι < j) : generatorPart e j = ⊥ :=
  eq_bot_iff.2 fun _ => map_mem_of_generatorPart (L := LinearMap.id) fun B hB _ =>
    absurd (B.card_le_univ) (by omega)

/-- An operator that commutes with the generators up to sign keeps their number. -/
theorem map_mem_generatorPart {L : Module.End ℂ W} (hL : ∀ a v, e a (L v) = -L (e a v)) {v : W}
    (hv : v ∈ generatorPart e j) : L v ∈ generatorPart e j :=
  map_mem_of_generatorPart (fun B hB v hv => mem_generatorPart hB fun a ha => by
    rw [hL, hv a ha, map_zero, neg_zero]) hv

theorem IsKoszulAction.ext_mem (he : IsKoszulAction e i) (a : ι) {v : W}
    (hv : v ∈ generatorPart e j) : e a v ∈ generatorPart e (j + 1) := by
  classical
  refine map_mem_of_generatorPart (fun B hB v hv => ?_) hv
  by_cases ha : a ∈ B
  · rw [hv a ha]
    exact Submodule.zero_mem _
  · refine mem_generatorPart (B := insert a B) (by rw [Finset.card_insert_of_notMem ha]; omega)
      fun b hb => ?_
    have h₁ : e b (e a v) = -e a (e b v) := LinearMap.congr_fun (he.ext_ext b a) v
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact LinearMap.congr_fun (he.ext_ext_self b) v
    · rw [h₁, hv b hb, map_zero, neg_zero]

theorem IsKoszulAction.int_ext_mem (he : IsKoszulAction e i) (a : ι) {v : W}
    (hv : v ∈ generatorPart e j) : i a (e a v) ∈ generatorPart e j := by
  refine map_mem_of_generatorPart (L := i a * e a) (fun B hB v hv => ?_) hv
  refine mem_generatorPart hB fun b hb => ?_
  have h₁ : e b (e a v) = -e a (e b v) := LinearMap.congr_fun (he.ext_ext b a) v
  have h₂ : i a (e a v) + e a (i a v) = v := LinearMap.congr_fun (he.int_ext_self a) v
  show e b (i a (e a v)) = 0
  by_cases hab : a = b
  · subst hab
    rw [hv a hb, map_zero, map_zero]
  · have h₃ : i a (e b (e a v)) = -e b (i a (e a v)) := LinearMap.congr_fun (he.int_ext a b hab) _
    rw [← neg_eq_zero, ← h₃, h₁, hv b hb, map_zero, neg_zero, map_zero]

end Generators

/-! ### The filtration of the cochains -/

section Filtration

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W] {e i : ι → Module.End ℂ W} {k : ℕ}

/-- The cochains where a part with `t` generators of forms has at least `k - t (N + 1)` generators
of the complex, `N` the number of all those. -/
def generatorFiltration (S : BorelSpace G R₀ n ℓ) (e : ι → Module.End ℂ W) (k : ℕ) :
    Submodule ℂ (S.cochains W) where
  carrier := {m | ∀ T z, m.1 T z ∈ generatorPart e (k - T.card * (Fintype.card ι + 1))}
  add_mem' {m m'} hm hm' T z := by
    show m.1 T z + m'.1 T z ∈ _
    exact Submodule.add_mem _ (hm T z) (hm' T z)
  zero_mem' _ _ := (generatorPart e _).zero_mem
  smul_mem' c m hm T z := by
    show c • m.1 T z ∈ _
    exact Submodule.smul_mem _ c (hm T z)

theorem generatorFiltration_zero : generatorFiltration S e 0 = ⊤ :=
  eq_top_iff.2 fun m _ T z => by
    rw [Nat.zero_sub, generatorPart_zero]
    trivial

theorem generatorFiltration_eq_bot :
    generatorFiltration S e ((Fintype.card (Root n ℓ) + 1) * (Fintype.card ι + 1)) = ⊥ :=
  eq_bot_iff.2 fun m hm => Subtype.ext (funext fun T => funext fun z => by
    have h := hm T z
    have hT := T.card_le_univ
    have hT' : T.card * (Fintype.card ι + 1) + (Fintype.card ι + 1) ≤
        (Fintype.card (Root n ℓ) + 1) * (Fintype.card ι + 1) := by nlinarith
    rw [generatorPart_eq_bot (by omega)] at h
    exact h)

/-- Below the first part where the filtration asks for something a cochain vanishes. -/
theorem eq_zero_of_mem_generatorFiltration {m : S.cochains W} (hm : m ∈ generatorFiltration S e k)
    {T U : Finset (Root n ℓ)} (hT : T.card * (Fintype.card ι + 1) < k) (hU : U.card < T.card) :
    m.1 U = 0 :=
  funext fun z => by
    have h := hm U z
    have : U.card * (Fintype.card ι + 1) + (Fintype.card ι + 1) ≤
        T.card * (Fintype.card ι + 1) := by nlinarith
    rw [generatorPart_eq_bot (by omega)] at h
    exact h

theorem extC_mem_generatorFiltration (a : Root n ℓ) {m : S.cochains W}
    (hm : m ∈ generatorFiltration S e k) : extC a m ∈ generatorFiltration S e k := fun T z => by
  rw [coe_extC, ext_coeff]
  split_ifs with ha
  · exact Submodule.smul_mem _ _ (generatorPart_anti (Nat.sub_le_sub_left
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset a T))) k) (hm _ z))
  · exact Submodule.zero_mem _

theorem mulC_mem_generatorFiltration (g : S.ring) {m : S.cochains W}
    (hm : m ∈ generatorFiltration S e k) : mulC g m ∈ generatorFiltration S e k := fun T z =>
  (generatorPart e _).smul_mem _ (hm T z)

variable {c : ι → S.Point → ℂ} {τ : ι → S.Point → ℂ → S.Point}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} (h : ∀ a, IsWeightedTranslation S (c a) (τ a) (χ a))

/-- The contraction adds a generator. -/
theorem contractC_mem_generatorFiltration (he : IsKoszulAction e i) (l : List ι) {m : S.cochains W}
    (hm : m ∈ generatorFiltration S e k) :
    contractC h e i l m ∈ generatorFiltration S e (k + 1) := fun T z =>
  generatorPart_anti (by omega) (contractC_mem h m (fun a _ => he.ext_mem a)
    (fun a _ => he.int_ext_mem a) (hm T) z)

omit [Fintype ι] in
theorem koszulC_apply (l : List ι) (m : S.cochains W) (T : Finset (Root n ℓ)) (z : S.Point) :
    (koszulC h i l m).1 T z =
      (-1 : ℂ) ^ T.card • (l.map fun a => c a z • i a (m.1 T z)).sum := by
  induction l with
  | nil => exact (smul_zero _).symm
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, smul_add, ← ih, smul_comm]
    rfl

/-- Apart from the Koszul differential the total operator preserves the filtration. -/
theorem cochainTotal_sub_mem {F : S.Point → ℂ} {P : MixedFactorization S F}
    {e i : ι → Module.End ℂ P.carrier} (hd : ∀ z j, ∀ v ∈ generatorPart e j,
      P.diff ∅ z v - ∑ a, c a z • i a v ∈ generatorPart e j) {m : S.cochains P.carrier}
    (hm : m ∈ generatorFiltration S e k) :
    cochainTotal P m - koszulC h i Finset.univ.toList m ∈ generatorFiltration S e k := fun T z => by
  by_cases hT : T.card * (Fintype.card ι + 1) < k
  · have h₁ := cochainTotal_apply P (fun U => eq_zero_of_mem_generatorFiltration hm hT) z
    have h₂ := koszulC_apply h (i := i) Finset.univ.toList m T z
    rw [Finset.sum_map_toList] at h₂
    rw [AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, h₁, h₂, ← smul_sub]
    exact Submodule.smul_mem _ _ (hd z _ _ (hm T z))
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hT), generatorPart_zero]
    trivial

end Filtration

end FurtherNotions.KnorrerPush

end
