import Canon.Lemmas.Checks.IdealPointModel
import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass

/-!
# Automorphisms of a function field that fix a place

Let `f` be an element with its only pole at a place, of the least possible order.  An automorphism
that fixes the place sends `f` to `a f + b` with constants `a` and `b`, and permutes the values that
`f` takes at marked places or at least twice at one place.  There are at least two such values if
there are three marked places in genus zero or one in genus one, by the degree of the differential
of `f`.

## Main definitions

* `FurtherNotions.StableMap.specialValues`: the values at marked places and the branch values.

## Main results

* `FurtherNotions.StableMap.formOrder_D`: the order of the differential of an element.
* `FurtherNotions.StableMap.exists_mem_specialValues_ne`: there are two special values.
* `FurtherNotions.StableMap.finite_setOf_placeMap_eq`: finitely many automorphisms fix a place.
-/

open AlgebraicSet Module IntermediateField KaehlerDifferential CurveField Checks.IdealPointModel

namespace FurtherNotions.StableMap

universe u

section Places

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- An isomorphism of fields over the constants keeps the orders. -/
theorem ord_placeMap (σ : K ≃ₐ[k] L) (x : Place k K) (f : K) :
    ord (placeMap σ x) (σ f) = ord x f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hσ : ∀ {g : K}, g ≠ 0 → σ g ≠ 0 := fun h => (map_ne_zero_iff σ σ.injective).2 h
  have key : ∀ g : K, g ≠ 0 → ord (placeMap σ x) (σ g) = ord x g * ord (placeMap σ x) (σ π) :=
    fun g hg => by
      have h0 := ord_mul_zpow_neg x hg hπ0 hπ
      set u := g * π ^ (-ord x g) with hu
      have hu0 : u ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ hπ0)
      have h1 := (mem_ring_iff x hu0).2 h0.ge
      have h2 := (mem_ring_iff x (inv_ne_zero hu0)).2 (by rw [ord_inv]; omega)
      rw [← apply_mem_placeMap_ring_iff σ, mem_ring_iff _ (hσ hu0)] at h1
      rw [← apply_mem_placeMap_ring_iff σ, mem_ring_iff _ (hσ (inv_ne_zero hu0)), map_inv₀,
        ord_inv] at h2
      have h3 : ord (placeMap σ x) (σ u) = 0 := by omega
      rw [hu, map_mul, map_zpow₀, ord_mul _ (hσ hg) (zpow_ne_zero _ (hσ hπ0)), ord_zpow] at h3
      linarith
  obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (placeMap σ x)
  have h1 := key (σ.symm ϖ) ((map_ne_zero_iff _ σ.symm.injective).2 hϖ0)
  rw [AlgEquiv.apply_symm_apply, hϖ] at h1
  have h2 : 0 ≤ ord (placeMap σ x) (σ π) := (mem_ring_iff _ (hσ hπ0)).1
    ((apply_mem_placeMap_ring_iff σ x π).2 ((mem_ring_iff x hπ0).2 (by omega)))
  have h3 : ord (placeMap σ x) (σ π) = 1 :=
    Int.eq_one_of_dvd_one h2 ⟨_, by rw [mul_comm]; exact h1⟩
  rw [key f hf, h3, mul_one]

end Places

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

/-- The order of a multiple of the differential of a uniformiser. -/
theorem formOrder_smul_D_uniformiser (x : Place k K) {π f : K} (hπ : ord x π = 1) (hf : f ≠ 0) :
    formOrder x (f • D k K π) = ord x f := by
  have hD := D_ne_zero_of_ord_eq_one x hπ
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have h0 : formOrder x (D k K π) = 0 := by
    have h (n : ℤ) : -formOrder x (D k K π) ≤ n ↔ 0 ≤ n := by
      have h := (smul_mem_regularForms_iff x hD (π ^ n)).symm.trans
        (smul_D_mem_regularForms_iff x hπ (π ^ n))
      rwa [mem_ordGE, or_iff_right (zpow_ne_zero _ hπ0), mem_ring_iff _ (zpow_ne_zero _ hπ0),
        ord_zpow, hπ, mul_one] at h
    have h1 := (h _).1 le_rfl
    have h2 := (h 0).2 le_rfl
    omega
  rw [← formDivisor_apply, formDivisor_smul hf hD, Finsupp.add_apply, principal_apply,
    formDivisor_apply, h0, add_zero]

/-- **The differential lowers a nonzero order by one.** -/
theorem formOrder_D (x : Place k K) {f : K} (hf : ord x f ≠ 0) :
    D k K f ≠ 0 ∧ formOrder x (D k K f) = ord x f - 1 := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have hf0 : f ≠ 0 := fun h => hf (by simp [h])
  set n := ord x f with hn
  set u := f * π ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hf0 (zpow_ne_zero _ hπ0)
  have hordu : ord x u = 0 := ord_mul_zpow_neg x hf0 hπ0 hπ
  have hfu : f = π ^ n * u := by
    rw [hu, mul_comm f, ← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
  have hDπ := D_ne_zero_of_ord_eq_one x hπ
  obtain ⟨g, hg⟩ := exists_smul_eq_of_ne_zero hDπ (D k K u)
  have hgx : g ∈ x.ring := (smul_D_mem_regularForms_iff x hπ g).1 <| by
    rw [hg]
    exact D_mem_regularForms (mem_ring_of_ord_nonneg x hordu.ge)
  have hD : D k K f = (π ^ (n - 1) * (n * u + π * g)) • D k K π := by
    rw [hfu, Derivation.leibniz, Derivation.leibniz_zpow, ← hg, smul_smul,
      ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul, ← add_smul, zpow_sub_one₀ hπ0]
    congr 1
    field_simp
    ring
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hn0 : (n : K) ≠ 0 := Int.cast_ne_zero.2 hf
  have hnu : ord x (n * u) = 0 := by
    rw [ord_mul x hn0 hu0, hordu, ← map_intCast (algebraMap k K), ord_algebraMap, add_zero]
  have hv : n * u + π * g ≠ 0 ∧ ord x (n * u + π * g) = 0 := by
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [hn0, hu0, hnu]
    · have h := ord_add_eq_of_lt x (mul_ne_zero hn0 hu0) (mul_ne_zero hπ0 hg0) <| by
        have := (mem_ring_iff x hg0).1 hgx
        rw [hnu, ord_mul x hπ0 hg0, hπ]
        omega
      rwa [hnu] at h
  have hne : π ^ (n - 1) * (n * u + π * g) ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ0) hv.1
  rw [hD]
  refine ⟨smul_ne_zero hne hDπ, ?_⟩
  rw [formOrder_smul_D_uniformiser x hπ hne, ord_mul x (zpow_ne_zero _ hπ0) hv.1, ord_zpow, hπ,
    hv.2]
  omega

omit [IsAlgClosed k] [IsCurveField k K] [CharZero k] in
/-- An element has at most one value at a place. -/
private theorem eq_of_ord_sub_pos (x : Place k K) {f : K} {a b : k}
    (ha : 0 < ord x (f - algebraMap k K a)) (hb : 0 < ord x (f - algebraMap k K b)) : a = b := by
  by_contra hab
  have h : (f - algebraMap k K b) - (f - algebraMap k K a) = algebraMap k K (a - b) := by
    rw [map_sub]; ring
  have hne : (f - algebraMap k K b) + -(f - algebraMap k K a) ≠ 0 := by
    rw [← sub_eq_add_neg, h]
    exact (_root_.map_ne_zero _).2 (sub_ne_zero.2 hab)
  have h1 := le_ord_add x hne
  rw [← sub_eq_add_neg, h, ord_algebraMap, ord_neg] at h1
  omega

/-- The values that an element takes at a marked place or at least twice at one place. -/
def specialValues (B : Set (Place k K)) (f : K) : Set k :=
  {a | ∃ x : Place k K, 0 < ord x (f - algebraMap k K a) ∧
    (x ∈ B ∨ 2 ≤ ord x (f - algebraMap k K a))}

/-- There are finitely many special values. -/
theorem finite_specialValues {B : Set (Place k K)} (hB : B.Finite) (f : K) :
    (specialValues B f).Finite := by
  choose x hx using fun a : specialValues B f => a.2
  have hmem (a) : x a ∈ {y : Place k K | formOrder y (D k K f) ≠ 0} ∪ B := by
    refine (hx a).2.symm.imp_left fun h2 => ?_
    have h := (formOrder_D (x a) (hx a).1.ne').2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at h
    rw [Set.mem_ofPred_eq, h]
    omega
  have := ((finite_setOf_formOrder_ne_zero (D k K f)).union hB).to_subtype
  refine Finite.of_injective (fun a => (⟨x a, hmem a⟩ :
    ↥({y : Place k K | formOrder y (D k K f) ≠ 0} ∪ B))) fun a b hab => ?_
  have hab' : x a = x b := congrArg Subtype.val hab
  exact Subtype.ext (eq_of_ord_sub_pos (x a) (hx a).1 (by rw [hab']; exact (hx b).1))

/-- **An element that is not constant has special values other than a given one** if there are three
marked places in genus zero and one in genus one. -/
theorem exists_mem_specialValues_ne {B : Set (Place k K)}
    (hg : 2 < 2 * genus k K + B.ncard) {f : K} (hf : ∀ c : k, f ≠ algebraMap k K c) (c : k) :
    ∃ a ∈ specialValues B f, a ≠ c := by
  by_contra! hc
  set h := f - algebraMap k K c with hh
  have h0 : h ≠ 0 := sub_ne_zero.2 (hf c)
  obtain ⟨p, hp⟩ : ∃ p : Place k K, h ∉ p.ring := by
    by_contra! hall
    obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_forall_mem hall
    exact hf (a + c) (by rw [map_add, ← ha, hh]; ring)
  have hD0 : D k K h ≠ 0 := (formOrder_D p (ord_neg_of_notMem p hp).ne).1
  have hvalue (x : Place k K) (hx : ord x h = 0) : x ∉ B ∧ formOrder x (D k K h) = 0 := by
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos x (mem_ring_of_ord_nonneg x hx.ge)
    have hne : h ≠ algebraMap k K a := fun h' => hf (a + c) (by rw [map_add, ← h', hh]; ring)
    have hpos := ha.resolve_left hne
    have hsub : h - algebraMap k K a = f - algebraMap k K (a + c) := by rw [hh, map_add]; ring
    have h1 : a ≠ 0 := fun h' => by simp [h', hx] at hpos
    have h2 := not_imp_not.2 (hc (a + c)) (by simpa using h1)
    rw [specialValues, Set.mem_ofPred_eq, ← hsub] at h2
    push Not at h2
    have h3 := h2 x hpos
    have h4 := (formOrder_D x hpos.ne').2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at h4
    exact ⟨h3.1, by omega⟩
  have hdeg := degree_formDivisor (smul_ne_zero (inv_ne_zero h0) hD0)
  have hfin := finite_setOf_ord_ne_zero (k := k) h
  have hform (x : Place k K) :
      formDivisor (h⁻¹ • D k K h) x = -ord x h + formOrder x (D k K h) := by
    rw [formDivisor_smul (inv_ne_zero h0) hD0, Finsupp.add_apply, principal_apply, ord_inv,
      formDivisor_apply]
  have hcard : degree (formDivisor (h⁻¹ • D k K h)) = -hfin.toFinset.card := by
    rw [degree, Finsupp.sum_of_support_subset (s := hfin.toFinset) _ (fun x hx => by
      by_contra hx'
      have hx' : ord x h = 0 := by simpa using hx'
      exact Finsupp.mem_support_iff.1 hx (by rw [hform, hx', (hvalue x hx').2]; rfl)) _
        fun _ _ => rfl, Finset.sum_congr rfl fun x hx => show _ = (-1 : ℤ) by
          rw [hform, (formOrder_D x (hfin.mem_toFinset.1 hx)).2]; ring]
    simp
  have hle : B.ncard ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact Set.ncard_le_ncard (fun x hx h' => (hvalue x h').1 hx) hfin
  omega

omit [CharZero k] in
/-- Only finitely many automorphisms have a given value at an element that is not constant. -/
theorem finite_setOf_apply_eq {f : K} (hf : ∀ c : k, f ≠ algebraMap k K c) (h : K) :
    {σ : K ≃ₐ[k] K | σ f = h}.Finite := by
  have := finiteDimensional_adjoin
    (exists_eq_algebraMap_of_forall_mem.transcendental_of_forall_ne hf)
  have hfin : Finite (fixingSubgroup k⟮f⟯) :=
    Finite.of_equiv _ (fixingSubgroupEquiv k⟮f⟯).symm.toEquiv
  rcases Set.eq_empty_or_nonempty {σ : K ≃ₐ[k] K | σ f = h} with h0 | ⟨τ, hτ⟩
  · exact h0 ▸ Set.finite_empty
  refine ((Set.toFinite (fixingSubgroup k⟮f⟯ : Set (K ≃ₐ[k] K))).image (τ * ·)).subset
    fun σ hσ => ⟨τ⁻¹ * σ, ?_, by simp⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 <|
    (forall_mem_adjoin_smul_eq_self_iff k (E := K) (S := {f}) (τ⁻¹ * σ)).2 fun x hx => ?_
  rw [Set.mem_singleton_iff.1 hx, AlgEquiv.smul_def, AlgEquiv.mul_apply, show σ f = h from hσ,
    ← show τ f = h from hτ]
  exact τ.symm_apply_apply f

omit [CharZero k] in
/-- The sections of a divisor at one place that are not constant. -/
theorem exists_ne_algebraMap_iff (p : Place k K) (n : ℕ) :
    (∃ f : K, (∀ c : k, f ≠ algebraMap k K c) ∧ (∀ x ≠ p, f ∈ x.ring) ∧ -(n : ℤ) ≤ ord p f) ↔
      2 ≤ finrank k (H0 (divisorLattice (Finsupp.single p (n : ℤ)))) := by
  have hmem (f : K) : f ∈ H0 (divisorLattice (Finsupp.single p (n : ℤ))) ↔
      (∀ x ≠ p, f ∈ x.ring) ∧ f ∈ ordGE p (-n) := by
    rw [mem_H0]
    refine ⟨fun h => ⟨fun x hx => ?_, by simpa [divisorLattice] using h p⟩, fun h x => ?_⟩
    · have := h x
      rwa [divisorLattice, Finsupp.single_eq_of_ne hx, neg_zero, ordGE_zero, mem_regular] at this
    · rcases eq_or_ne x p with rfl | hx
      · simpa [divisorLattice] using h.2
      · rw [divisorLattice, Finsupp.single_eq_of_ne hx, neg_zero, ordGE_zero, mem_regular]
        exact h.1 x hx
  have hone : Submodule.span k {1} ≤ H0 (divisorLattice (Finsupp.single p (n : ℤ))) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 <| (hmem 1).2
      ⟨fun x _ => one_mem x.ring, Or.inr (by rw [ord_one]; omega)⟩
  constructor
  · rintro ⟨f, hf, hfp, hfn⟩
    by_contra! hlt
    have := (isLatticeFamily_divisorLattice (k := k) (Finsupp.single p (n : ℤ))).isFiniteFamily.1
    have h := Submodule.eq_of_le_of_finrank_le hone
      (by rw [finrank_span_singleton one_ne_zero]; omega)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ (hmem f).2 ⟨hfp, Or.inr hfn⟩)
    exact hf c (by rw [← hc, Algebra.algebraMap_eq_smul_one])
  · intro h
    by_contra! hcon
    have hle : H0 (divisorLattice (Finsupp.single p (n : ℤ))) ≤ Submodule.span k {1} :=
      fun f hf => by
        by_contra hf1
        have hne : ∀ c : k, f ≠ algebraMap k K c := fun c hc => hf1 <| by
          rw [hc, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
        have h1 := (hmem f).1 hf
        have h2 := hcon f hne h1.1
        rcases h1.2 with h0 | h3
        · exact hne 0 (by rw [h0, map_zero])
        · omega
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at h1
    omega

omit [CharZero k] in
/-- There is an element that is not constant and regular away from a given place. -/
theorem exists_regular_away (p : Place k K) :
    ∃ f : K, (∀ c : k, f ≠ algebraMap k K c) ∧ ∀ x ≠ p, f ∈ x.ring := by
  set D : Place k K →₀ ℤ := Finsupp.single p ((genus k K + 1 : ℕ) : ℤ) with hD
  have hdeg : degree D = (genus k K + 1 : ℕ) := by rw [degree, hD, Finsupp.sum_single_index rfl]
  have hchi := chi_divisorLattice D
  rw [hdeg, chi] at hchi
  obtain ⟨f, hf, hfp, -⟩ := (exists_ne_algebraMap_iff p (genus k K + 1)).2 (by
    rw [← hD]
    omega)
  exact ⟨f, hf, hfp⟩

/-- **Only finitely many automorphisms fix a given place and preserve the marked ones.** -/
theorem finite_setOf_placeMap_eq {B : Set (Place k K)} (hB : B.Finite)
    (hg : 2 < 2 * genus k K + B.ncard) (p : Place k K) :
    {σ : K ≃ₐ[k] K | placeMap σ p = p ∧ ∀ v ∈ B, placeMap σ v ∈ B}.Finite := by
  classical
  obtain ⟨n, hn, ⟨f, hf, hfp, hfn⟩, hmin⟩ : ∃ n : ℕ, 0 < n ∧ (∃ f : K,
      (∀ c : k, f ≠ algebraMap k K c) ∧ (∀ x ≠ p, f ∈ x.ring) ∧ ord p f = -n) ∧
      ∀ m < n, ∀ f : K, (∀ x ≠ p, f ∈ x.ring) → -(m : ℤ) ≤ ord p f →
        ∃ c : k, f = algebraMap k K c := by
    obtain ⟨f, hf, hfp⟩ := exists_regular_away (k := k) p
    have hneg : ∀ f : K, (∀ c : k, f ≠ algebraMap k K c) → (∀ x ≠ p, f ∈ x.ring) → ord p f < 0 :=
      fun f hf hfp => ord_neg_of_notMem p fun h => by
        obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem (k := k) fun x => by
          rcases eq_or_ne x p with rfl | hx
          exacts [h, hfp x hx]
        exact hf c hc
    have hex : ∃ n : ℕ, ∃ f : K, (∀ c : k, f ≠ algebraMap k K c) ∧ (∀ x ≠ p, f ∈ x.ring) ∧
        ord p f = -n := ⟨(-ord p f).toNat, f, hf, hfp, by have := hneg f hf hfp; omega⟩
    obtain ⟨f', hf', hfp', hfn'⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, by have := hneg f' hf' hfp'; omega, ⟨f', hf', hfp', hfn'⟩,
      fun m hm g hgp hgm => ?_⟩
    by_contra! hg'
    have := hneg g hg' hgp
    exact Nat.find_min hex (m := (-ord p g).toNat) (by omega) ⟨g, hg', hgp, by omega⟩
  obtain ⟨s, hs, -⟩ := exists_mem_specialValues_ne hg hf 0
  obtain ⟨t, ht, hts⟩ := exists_mem_specialValues_ne hg hf s
  refine Set.Finite.of_finite_fibers (fun σ : K ≃ₐ[k] K => σ f) ?_ fun h _ =>
    (finite_setOf_apply_eq hf h).subset fun σ hσ => hσ.2
  have hS := finite_specialValues hB f
  let F : k × k → K := fun u =>
    algebraMap k K ((t - s) / (u.2 - u.1)) * (f - algebraMap k K u.1) + algebraMap k K s
  refine ((hS.prod hS).image F).subset ?_
  rintro _ ⟨σ, ⟨hσ, hσB⟩, rfl⟩
  have hf0 : f ≠ 0 := fun h => hf 0 (by simp [h])
  have hσf0 : σ f ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hf0
  have hσp : ∀ x ≠ p, σ f ∈ x.ring := fun x hx => by
    obtain ⟨y, rfl⟩ := (placeMap_bijective σ).2 x
    exact (apply_mem_placeMap_ring_iff σ y f).2 (hfp y fun h => hx (by rw [h, hσ]))
  have hσn : ord p (σ f) = ord p f := by
    conv_lhs => rw [← hσ]
    exact ord_placeMap σ p f
  have hq0 : σ f / f ≠ 0 := div_ne_zero hσf0 hf0
  have hq : ord p (σ f / f) = 0 := by
    rw [div_eq_mul_inv, ord_mul p hσf0 (inv_ne_zero hf0), ord_inv, hσn, add_neg_cancel]
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos p (mem_ring_of_ord_nonneg p hq.ge)
  have ha0 : a ≠ 0 := fun h => by
    rw [h, map_zero, sub_zero, hq] at ha
    exact ha.elim hq0 (lt_irrefl 0)
  obtain ⟨b, hb⟩ : ∃ b : k, σ f - algebraMap k K a * f = algebraMap k K b := by
    rcases ha with ha | ha
    · exact ⟨0, by rw [map_zero, ← ha, div_mul_cancel₀ _ hf0, sub_self]⟩
    have hsub : σ f - algebraMap k K a * f = f * (σ f / f - algebraMap k K a) := by
      field_simp
    have h0 : σ f / f - algebraMap k K a ≠ 0 := fun h => by simp [h] at ha
    refine hmin (n - 1) (by omega) _ (fun x hx => sub_mem (hσp x hx)
      (mul_mem (x.algebraMap_mem a) (hfp x hx))) ?_
    rw [hsub, ord_mul p hf0 h0, hfn]
    omega
  have hab : σ f = algebraMap k K a * f + algebraMap k K b := by rw [← hb]; ring
  have hmem : ∀ u ∈ specialValues B f, (u - b) / a ∈ specialValues B f := by
    rintro u ⟨x, hx⟩
    have h0 : f - algebraMap k K ((u - b) / a) ≠ 0 := sub_ne_zero.2 (hf _)
    have hord : ord (placeMap σ x) (f - algebraMap k K ((u - b) / a)) =
        ord x (f - algebraMap k K u) := by
      rw [← ord_placeMap σ x, map_sub, hab, AlgEquiv.commutes,
        show algebraMap k K a * f + algebraMap k K b - algebraMap k K u =
          algebraMap k K a * (f - algebraMap k K ((u - b) / a)) by
            have := (_root_.map_ne_zero (algebraMap k K)).2 ha0
            rw [map_div₀, map_sub]; field_simp; ring,
        ord_mul _ ((_root_.map_ne_zero _).2 ha0) h0, ord_algebraMap, zero_add]
    exact ⟨placeMap σ x, hord ▸ hx.1, hord ▸ hx.2.imp_left (hσB x)⟩
  refine ⟨((s - b) / a, (t - b) / a), ⟨hmem s hs, hmem t ht⟩, ?_⟩
  have h0 : t - s ≠ 0 := sub_ne_zero.2 hts
  have h1 : (t - s) / ((t - b) / a - (s - b) / a) = a := by
    rw [← sub_div, sub_sub_sub_cancel_right, div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
  have h2 : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha0
  change algebraMap k K ((t - s) / ((t - b) / a - (s - b) / a)) *
    (f - algebraMap k K ((s - b) / a)) + algebraMap k K s = σ f
  rw [h1, hab, map_div₀, map_sub]
  field_simp
  ring

end FurtherNotions.StableMap
