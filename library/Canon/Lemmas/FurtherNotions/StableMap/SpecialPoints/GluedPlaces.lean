import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# The genus of rings that identify places

Let the places of a function field lie over the points of a curve, at most two over each point, and
let a function be regular at a point if it has the same value at the places there. The first
cohomology of these rings is the quotient of the families of functions, regular at almost all
points, by the regular families and the constant ones. Its dimension is the genus of the field plus
the number of points with two places.

## Main results

* `FurtherNotions.StableMap.exists_sub_smul_mem`: at a point with two places the functions that are
  regular at both are spanned by one function modulo the regular ones.
* `FurtherNotions.StableMap.finrank_eq_genus_add_ncard`: the dimension of the first cohomology.
-/

open AlgebraicSet Module CurveField RestrictedProduct

namespace FurtherNotions.StableMap

variable {k K P H : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {c : Place k K → P} {R : P → Submodule k K}

/-- A function that is regular at a place has a value there. -/
theorem exists_sub_algebraMap_mem_ordGE (v : Place k K) {z : K} (hz : z ∈ v.ring) :
    ∃ a : k, z - algebraMap k K a ∈ ordGE v 1 := by
  obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos v hz
  exact ⟨a, ha.imp_left fun h => by rw [h, sub_self]⟩

omit [IsAlgClosed k] [IsCurveField k K] in
/-- A constant that vanishes at a place is zero. -/
theorem algebraMap_mem_ordGE_one_iff (v : Place k K) {a : k} :
    algebraMap k K a ∈ ordGE v 1 ↔ a = 0 := by
  rw [mem_ordGE, ord_algebraMap, or_iff_left (by norm_num), map_eq_zero]

omit [IsAlgClosed k] [IsCurveField k K] in
/-- A function that vanishes at a place is regular there. -/
theorem mem_ring_of_mem_ordGE_one {v : Place k K} {z : K} (hz : z ∈ ordGE v 1) : z ∈ v.ring := by
  rcases hz with rfl | h
  · exact zero_mem _
  · exact mem_ring_of_ord_nonneg v (by omega)

/-- At a point with two places the functions that are regular at both places are the regular ones
and the multiples of one further function. -/
theorem exists_sub_smul_mem
    (hR : ∀ x z, z ∈ R x ↔ ∃ a : k, ∀ v, c v = x → z - algebraMap k K a ∈ ordGE v 1) {x : P}
    (hx : (c ⁻¹' {x}).encard = 2) : ∃ e : K, e ∉ R x ∧ (∀ v, c v = x → e ∈ v.ring) ∧
      ∀ z, (∀ v, c v = x → z ∈ v.ring) → ∃ s : k, z - s • e ∈ R x := by
  classical
  obtain ⟨p, q, hpq, hx⟩ := Set.encard_eq_two.1 hx
  have hmem (v : Place k K) : c v = x ↔ v = p ∨ v = q := Set.ext_iff.1 hx v
  obtain ⟨e, hp, hq⟩ := exists_near_one p {q} (by simpa using hpq) 1
  replace hp : e - 1 ∈ ordGE p 1 := by simpa [mem_ordGE] using hp
  replace hq : e ∈ ordGE q 1 := by simpa [mem_ordGE] using hq
  have hRx := hR x
  simp only [hmem, forall_eq_or_imp, forall_eq] at hRx ⊢
  refine ⟨e, fun he => ?_, ⟨?_, mem_ring_of_mem_ordGE_one hq⟩, fun z hz => ?_⟩
  · obtain ⟨a, hap, haq⟩ := (hRx e).1 he
    have h1 : algebraMap k K (a - 1) ∈ ordGE p 1 := by
      have := sub_mem hp hap
      rwa [sub_sub_sub_cancel_left, ← map_one (algebraMap k K), ← map_sub] at this
    have h2 : algebraMap k K a ∈ ordGE q 1 := by
      have := sub_mem hq haq
      rwa [sub_sub_cancel] at this
    rw [algebraMap_mem_ordGE_one_iff] at h1 h2
    simp [h2] at h1
  · simpa using add_mem (mem_ring_of_mem_ordGE_one hp) (one_mem p.ring)
  · obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem_ordGE p hz.1
    obtain ⟨b, hb⟩ := exists_sub_algebraMap_mem_ordGE q hz.2
    refine ⟨a - b, (hRx _).2 ⟨b, ?_, ?_⟩⟩
    · have := sub_mem ha (Submodule.smul_mem _ (a - b) hp)
      convert this using 1
      rw [smul_sub, ← Algebra.algebraMap_eq_smul_one, map_sub]
      ring
    · have := sub_mem hb (Submodule.smul_mem _ (a - b) hq)
      convert this using 1
      ring

/-- The dimensions of two quotients, one by a subspace that has the image of an injective map more
than the other. -/
theorem finrank_eq_add_of_ker_eq {k A H Q S : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup H] [Module k H] [AddCommGroup Q] [Module k Q] [AddCommGroup S] [Module k S]
    [Module.Finite k Q] [Module.Finite k S] {α : A →ₗ[k] H} {β : A →ₗ[k] Q} {γ : S →ₗ[k] A}
    (hα : Function.Surjective α) (hβ : Function.Surjective β)
    (hγ : Function.Injective (α ∘ₗ γ)) (h : LinearMap.ker β = LinearMap.ker α ⊔ γ.range) :
    finrank k H = finrank k Q + finrank k S := by
  set T := (α ∘ₗ γ).range
  have hT : LinearMap.ker (T.mkQ ∘ₗ α) = LinearMap.ker β := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, h, sup_comm, ← Submodule.comap_map_eq,
      ← LinearMap.range_comp]
  let e : (H ⧸ T) ≃ₗ[k] Q :=
    ((T.mkQ ∘ₗ α).quotKerEquivOfSurjective (T.mkQ_surjective.comp hα)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hT).trans (β.quotKerEquivOfSurjective hβ))
  have : Module.Finite k (H ⧸ T) := Module.Finite.equiv e.symm
  have : Module.Finite k H := Module.Finite.of_submodule_quotient T
  rw [← T.finrank_quotient_add_finrank, e.finrank_eq,
    (LinearEquiv.ofInjective (α ∘ₗ γ) hγ).finrank_eq]

variable [AddCommGroup H] [Module k H]

/-- **The dimension of the first cohomology of rings that identify places** is the genus of the
field plus the number of points with two places. -/
theorem finrank_eq_genus_add_ncard
    (hR : ∀ x z, z ∈ R x ↔ ∃ a : k, ∀ v, c v = x → z - algebraMap k K a ∈ ordGE v 1)
    (hc : ∀ x, (c ⁻¹' {x}).encard = 1 ∨ (c ⁻¹' {x}).encard = 2)
    (hN : {x | (c ⁻¹' {x}).encard = 2}.Finite)
    (α : (Πʳ x, [K, R x]) →ₗ[k] H) (hα : Function.Surjective α)
    (hker : ∀ a, α a = 0 ↔ ∃ w, ∀ x, a x - w ∈ R x) :
    finrank k H = genus k K + {x | (c ⁻¹' {x}).encard = 2}.ncard := by
  classical
  set N := {x | (c ⁻¹' {x}).encard = 2}
  have hle {z : K} {v : Place k K} (hz : z ∈ R (c v)) : z ∈ v.ring := by
    obtain ⟨a, ha⟩ := (hR _ z).1 hz
    simpa using add_mem (mem_ring_of_mem_ordGE_one (ha v rfl)) (v.algebraMap_mem a)
  have hfin (x : P) : (c ⁻¹' {x}).Finite := by
    rcases hc x with h | h <;> exact Set.finite_of_encard_eq_coe h
  choose! e he0 he hes using fun x (hx : x ∈ N) => exists_sub_smul_mem hR hx
  let β : (Πʳ x, [K, R x]) →ₗ[k] H1 (regular : Place k K → Submodule k K) :=
    Submodule.mkQ _ ∘ₗ
      { toFun a := ⟨fun v => a (c v), (Set.Finite.preimage' (Filter.eventually_cofinite.1 a.2)
          fun x _ => hfin x).subset fun v hv h => hv (hle h)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  let E := Function.ExtendByZero.linearMap k (Subtype.val : N → P)
  have hE0 (s : N → k) {x : P} (hx : x ∉ N) : E s x = 0 :=
    Function.extend_apply' s (0 : P → k) x fun ⟨y, hy⟩ => hx (hy ▸ y.2)
  have hE (s : N → k) (x : N) : E s x = s x := Subtype.val_injective.extend_apply s 0 x
  let γ : (N → k) →ₗ[k] Πʳ x, [K, R x] :=
    { toFun s := ⟨fun x => E s x • e x, Filter.eventually_cofinite.2 <| hN.subset fun x hx =>
        not_not.1 fun h => hx (by simp [hE0 s h])⟩
      map_add' s t := RestrictedProduct.ext _ _ fun x =>
        (congrArg (· x • e x) (map_add E s t)).trans (add_smul _ _ _)
      map_smul' a s := RestrictedProduct.ext _ _ fun x =>
        (congrArg (· x • e x) (map_smul E a s)).trans (mul_smul _ _ _) }
  have hγr (s : N → k) (v : Place k K) : γ s (c v) ∈ v.ring := by
    by_cases hv : c v ∈ N
    · exact (regular v).smul_mem _ (he _ hv v rfl)
    · exact (congrArg (· • e (c v) ∈ v.ring) (hE0 s hv)).mpr (by simp)
  have hβ (a) : β a = 0 ↔ ∃ w, ∀ v, a (c v) - w ∈ v.ring := by
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    rw [Submodule.mem_comap, principalPart, Submodule.mem_sup]
    constructor
    · rintro ⟨b, hb, _, ⟨w, rfl⟩, h⟩
      exact ⟨w, fun v => sub_eq_of_eq_add (congrFun h v).symm ▸ mem_boundedAdeles.1 hb v⟩
    · rintro ⟨w, hw⟩
      exact ⟨fun v => a (c v) - w, mem_boundedAdeles.2 hw, _, ⟨w, rfl⟩,
        funext fun v => sub_add_cancel _ _⟩
  have hβs : Function.Surjective β := fun z => by
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    choose f hf using fun x => exists_forall_sub_mem (hfin x).toFinset b
    let a (x : P) : K := if ∀ v, c v = x → b v ∈ v.ring then 0 else f x
    have ha : ∀ᶠ x in Filter.cofinite, a x ∈ R x :=
      Filter.eventually_cofinite.2 <| (hb.image c).subset fun x hx => by
        by_contra h
        refine hx ((congrArg (· ∈ R x) (if_pos fun v hv => ?_)).mpr (zero_mem _))
        exact not_not.1 fun hbv => h ⟨v, hbv, hv⟩
    refine ⟨⟨a, ha⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left
      (mem_boundedAdeles.2 fun v => ?_))⟩
    change a (c v) - b v ∈ v.ring
    by_cases h : ∀ w, c w = c v → b w ∈ w.ring
    · rw [show a (c v) = 0 from if_pos h, zero_sub]
      exact neg_mem (h v rfl)
    · rw [show a (c v) = f (c v) from if_neg h]
      exact hf (c v) v ((hfin _).mem_toFinset.2 rfl)
  have hγ : Function.Injective (α ∘ₗ γ) := by
    refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    obtain ⟨w, hw⟩ := (hker _).1 hs
    obtain ⟨a, rfl⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := w) fun v => by
      simpa using sub_mem (hγr s v) (hle (hw (c v)))
    have hs' (x : P) : γ s x ∈ R x := by
      simpa using add_mem (hw x) ((hR x (algebraMap k K a)).2 ⟨a, fun v _ => by simp⟩)
    funext x
    by_contra hx
    refine he0 x x.2 (((R x).smul_mem_iff hx).1 ?_)
    rw [← hE s x]
    exact hs' x
  have hsup : LinearMap.ker β = LinearMap.ker α ⊔ γ.range := by
    refine le_antisymm (fun a ha => ?_) (sup_le (fun a ha => ?_) ?_)
    · obtain ⟨w, hw⟩ := (hβ a).1 ha
      choose s hs using fun x : N => hes x x.2 (a x - w) fun v hv => hv ▸ hw v
      refine Submodule.mem_sup.2 ⟨a - γ s, (hker _).2 ⟨w, fun x => ?_⟩, γ s, ⟨s, rfl⟩,
        sub_add_cancel _ _⟩
      change a x - E s x • e x - w ∈ R x
      rw [sub_right_comm]
      by_cases hx : x ∈ N
      · rw [hE s ⟨x, hx⟩]
        exact hs ⟨x, hx⟩
      · rw [hE0 s hx, zero_smul, sub_zero]
        obtain ⟨v, hv⟩ := Set.encard_eq_one.1 ((hc x).resolve_right hx)
        obtain rfl : c v = x := hv.ge rfl
        obtain ⟨b, hb⟩ := exists_sub_algebraMap_mem_ordGE v (hw v)
        exact (hR _ _).2 ⟨b, fun u hu => (show u = v from hv.le hu) ▸ hb⟩
    · obtain ⟨w, hw⟩ := (hker a).1 ha
      exact (hβ a).2 ⟨w, fun v => hle (hw (c v))⟩
    · rintro _ ⟨s, rfl⟩
      exact (hβ _).2 ⟨0, fun v => by rw [sub_zero]; exact hγr s v⟩
  have := finiteDimensional_H1_regular (k := k) (K := K)
  have := hN.fintype
  rw [finrank_eq_add_of_ker_eq hα hβs hγ hsup, finrank_fintype_fun_eq_card, genus,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

end FurtherNotions.StableMap
