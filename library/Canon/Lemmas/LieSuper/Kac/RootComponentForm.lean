/-
The pairing on the span of a component of the even roots of a root datum.
-/
import Canon.Lemmas.LieSuper.Kac.RootComponents
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoots

/-!
# The pairing on the span of a component

Let `Φ` be a component of the even roots of a root datum of a Lie superalgebra.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.evenSum_apply_of_mem_span`: the map `v ↦ ∑ (v, α) α`, the sum
  over `Φ`, is a non-zero scalar on the span of `Φ`.
* `LieSuperalgebraB.SuperRootDatum.eq_zero_of_mem_span_of_forall_form`: the pairing is
  non-degenerate on the span of `Φ`.
* `LieSuperalgebraB.SuperRootDatum.isRootSet_componentFinset`: `Φ` is a reduced irreducible
  root set.
* `LieSuperalgebraB.SuperRootDatum.proj_apply_of_mem_span`, `form_proj`: `D.proj e` is the
  orthogonal projection to the span of `Φ`.
* `LieSuperalgebraB.SuperRootDatum.mem_component_of_mem_span`: an even root in the span of `Φ`
  is in `Φ`.
* `LieSuperalgebraB.SuperRootDatum.form_self_ne_zero_of_integral`: a non-zero vector of the span
  of `Φ` with integral Cartan numbers has non-zero length.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

/-! ### Reflections -/

/-- A reflection is an involution. -/
theorem reflect_reflect {e : V} (he : D.form e e ≠ 0) (v : V) :
    D.reflect e (D.reflect e v) = v := by
  rw [reflect_apply, reflect_apply, D.cartan_sub, D.cartan_smul, D.cartan_self he]
  module

/-- A reflection is self-adjoint for the pairing. -/
theorem form_reflect_left {e : V} (he : D.form e e ≠ 0) (u v : V) :
    D.form (D.reflect e u) v = D.form u (D.reflect e v) := by
  simp only [reflect_apply, cartan, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [D.form_symm e v]
  field_simp

/-- A reflection preserves the pairing. -/
theorem form_reflect_reflect {e : V} (he : D.form e e ≠ 0) (u v : V) :
    D.form (D.reflect e u) (D.reflect e v) = D.form u v := by
  rw [D.form_reflect_left he, D.reflect_reflect he]

/-- The Cartan number of `b` with respect to `e` is `x` when `2 (b, e) = x (e, e)`. -/
theorem cartan_eq_of_two_mul_form_eq {e b : V} (he : D.form e e ≠ 0) {x : K}
    (h : 2 * D.form b e = x * D.form e e) : D.cartan b e = x := by
  rw [cartan, h, mul_div_assoc, div_self he, mul_one]

/-- The Cartan number of an even root with respect to an even root is an integer. -/
theorem exists_int_cartan_even {e b : V} (he : e ∈ D.even) (hb : b ∈ D.even) :
    ∃ n : ℤ, D.cartan b e = n := by
  obtain ⟨n, hn, -⟩ := D.exists_int_even he hb
  exact ⟨n, D.cartan_eq_of_two_mul_form_eq (D.form_self_ne_zero e he) hn⟩

/-- The reflection in an even root maps even roots to even roots. -/
theorem reflect_mem_even {e b : V} (he : e ∈ D.even) (hb : b ∈ D.even) :
    D.reflect e b ∈ D.even := by
  obtain ⟨n, hn, hmem⟩ := D.exists_int_even he hb
  rwa [reflect_apply, D.cartan_eq_of_two_mul_form_eq (D.form_self_ne_zero e he) hn,
    Int.cast_smul_eq_zsmul]

/-- The Cartan number of an odd root with respect to an even root is an integer. -/
theorem exists_int_cartan_odd {e b : V} (he : e ∈ D.even) (hb : b ∈ D.odd) :
    ∃ n : ℤ, D.cartan b e = n := by
  obtain ⟨n, hn, -⟩ := D.exists_int_odd he hb
  exact ⟨n, D.cartan_eq_of_two_mul_form_eq (D.form_self_ne_zero e he) hn⟩

/-- The reflection in an even root maps odd roots to odd roots. -/
theorem reflect_mem_odd {e b : V} (he : e ∈ D.even) (hb : b ∈ D.odd) :
    D.reflect e b ∈ D.odd := by
  obtain ⟨n, hn, hmem⟩ := D.exists_int_odd he hb
  rwa [reflect_apply, D.cartan_eq_of_two_mul_form_eq (D.form_self_ne_zero e he) hn,
    Int.cast_smul_eq_zsmul]

/-! ### Components -/

/-- Being linked is symmetric. -/
theorem Linked.symm {a b : V} (h : D.Linked a b) : D.Linked b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih =>
    exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, by rw [D.form_symm]; exact huv.2.2⟩ ih

/-- The component of a member of a component is this component. -/
theorem component_eq_of_mem {e b : V} (hb : b ∈ D.component e) :
    D.component b = D.component e := by
  ext g
  exact ⟨fun hg => ⟨hg.1, hb.2.trans hg.2⟩, fun hg => ⟨hg.1, (Linked.symm D hb.2).trans hg.2⟩⟩

/-- An even root that is not orthogonal to a member of a component is in the component. -/
theorem mem_component_of_form_ne_zero {e b g : V} (hb : b ∈ D.component e) (hg : g ∈ D.even)
    (h : D.form b g ≠ 0) : g ∈ D.component e :=
  ⟨hg, hb.2.tail ⟨hb.1, hg, h⟩⟩

/-- An even root outside a component is orthogonal to the component. -/
theorem form_eq_zero_of_notMem_component {e b g : V} (hb : b ∈ D.component e) (hg : g ∈ D.even)
    (hg' : g ∉ D.component e) : D.form b g = 0 := by
  by_contra h
  exact hg' (D.mem_component_of_form_ne_zero hb hg h)

/-- The reflections in the members of a component preserve the component. -/
theorem reflect_mem_component {e b g : V} (hb : b ∈ D.component e) (hg : g ∈ D.component e) :
    D.reflect g b ∈ D.component e := by
  have hg0 := D.form_self_ne_zero g hg.1
  by_cases h : D.form b g = 0
  · have h1 : D.reflect g b = b := by
      rw [reflect_apply, cartan, h, mul_zero, zero_div, zero_smul, sub_zero]
    rw [h1]
    exact hb
  · refine D.mem_component_of_form_ne_zero hg (D.reflect_mem_even hg.1 hb.1) ?_
    rw [D.form_symm, D.form_reflect_left hg0, D.reflect_self hg0, map_neg, neg_ne_zero]
    exact h

/-! ### Invariant sums over a component -/

/-- The map `v ↦ ∑ (v, α) α` over a component, as a sum over the finite set of its members. -/
theorem evenSum_component_apply (e v : V) :
    D.evenSum (D.component e) v = ∑ α ∈ D.componentFinset e, D.form v α • α := by
  classical
  rw [evenSum_apply]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext g
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, mem_componentFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A component of the even roots is not the union of two non-empty mutually orthogonal
parts. -/
private theorem component_connected (e : V) (S : Set V)
    (hS : ∃ g ∈ D.componentFinset e, g ∈ S)
    (h : ∀ g ∈ D.componentFinset e, g ∈ S → ∀ b ∈ D.componentFinset e, b ∉ S →
      D.form g b = 0) : ∀ b ∈ D.componentFinset e, b ∈ S := by
  obtain ⟨g, hg, hgS⟩ := hS
  intro b hb
  rw [mem_componentFinset] at hg hb
  rw [← D.component_eq_of_mem hg] at hb
  obtain ⟨-, hl⟩ := hb
  have key : b ∈ D.component e ∧ b ∈ S := by
    induction hl with
    | refl => exact ⟨hg, hgS⟩
    | @tail u v _ huv ih =>
      have hv : v ∈ D.component e := D.mem_component_of_form_ne_zero ih.1 huv.2.1 huv.2.2
      refine ⟨hv, ?_⟩
      by_contra hvS
      exact huv.2.2 (h u (D.mem_componentFinset.2 ih.1) ih.2 v (D.mem_componentFinset.2 hv) hvS)
  exact key.2

/-- The component of a vector that is not an even root is empty. -/
private theorem component_eq_empty {e : V} (he : e ∉ D.even) : D.component e = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hb, hl⟩
  rcases Relation.ReflTransGen.cases_head hl with h1 | ⟨c, hc, -⟩
  · exact he (h1 ▸ hb)
  · exact he hc.1

/-- The pairing with the image of a vector under `v ↦ ∑ (v, α) α` is the sum of the products
of the pairings with the members of the component. -/
private theorem form_evenSum (e v w : V) :
    D.form (D.evenSum (D.component e) v) w =
      ∑ g ∈ D.componentFinset e, D.form v g * D.form w g := by
  rw [evenSum_component_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, D.form_symm g w]

variable [CharZero K]

/-- On the span of the component of an even root `e` the sum over the component of the products
of the pairings is the multiple `D.casimir e` of the pairing. -/
private theorem sum_component_form_mul_form {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e)) (w : V) :
    ∑ g ∈ D.componentFinset e, D.form w g * D.form v g = D.casimir e * D.form w v := by
  have h1 := SmallOrbit.sum_mul_form_mul_form_of_mem_span (Phi := D.componentFinset e)
    D.form_symm (fun g hg => D.form_self_ne_zero g (D.mem_componentFinset.1 hg).1)
    (fun b hb g hg => D.mem_componentFinset.2
      (D.reflect_mem_component (D.mem_componentFinset.1 hb) (D.mem_componentFinset.1 hg)))
    (D.component_connected e) (c := fun _ => 1) (fun _ _ _ => rfl)
    (D.mem_componentFinset.2 (D.self_mem_component he)) (by rwa [coe_componentFinset]) w
  simp only [one_mul] at h1
  rw [h1, casimir, form_evenSum]

/-- On the span of the component of an even root `e` the sum over the component of the products
of the Cartan numbers is a multiple of the pairing. -/
private theorem sum_component_cartan_mul_cartan {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e)) (w : V) :
    ∑ g ∈ D.componentFinset e, D.cartan w g * D.cartan v g =
      (∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g) / D.form e e * D.form w v :=
  SmallOrbit.sum_coef_mul_coef_of_mem_span (Phi := D.componentFinset e)
    D.form_symm (fun g hg => D.form_self_ne_zero g (D.mem_componentFinset.1 hg).1)
    (fun b hb g hg => D.mem_componentFinset.2
      (D.reflect_mem_component (D.mem_componentFinset.1 hb) (D.mem_componentFinset.1 hg)))
    (D.component_connected e) (D.mem_componentFinset.2 (D.self_mem_component he))
    (by rwa [coe_componentFinset]) w

/-- The sum of the squares of the Cartan numbers of an even root with respect to its component
is not zero. -/
private theorem sum_component_cartan_self_ne_zero {e : V} (he : e ∈ D.even) :
    ∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g ≠ 0 :=
  SmallOrbit.sum_coef_mul_self_ne_zero (D.mem_componentFinset.2 (D.self_mem_component he))
    (D.form_self_ne_zero e he)
    fun _ hg => D.exists_int_cartan_even (D.mem_componentFinset.1 hg).1 he

/-! ### The pairing on the span of a component -/

/-- The pairing is non-degenerate on the span of a component: a vector of the span that is
orthogonal to the component is zero. -/
theorem eq_zero_of_mem_span_of_forall_form {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e)) (h : ∀ g ∈ D.component e, D.form v g = 0) :
    v = 0 := by
  refine D.eq_zero_of_forall_form v fun b _ => ?_
  have h1 := D.sum_component_cartan_mul_cartan he hv b
  have h2 : ∑ g ∈ D.componentFinset e, D.cartan b g * D.cartan v g = 0 :=
    Finset.sum_eq_zero fun g hg => by
      rw [cartan, cartan, h g (D.mem_componentFinset.1 hg), mul_zero, zero_div, mul_zero]
  rw [h2] at h1
  rw [D.form_symm v b]
  exact (mul_eq_zero.1 h1.symm).resolve_left
    (div_ne_zero (D.sum_component_cartan_self_ne_zero he) (D.form_self_ne_zero e he))

/-- On the span of the component of an even root `e` the map `v ↦ ∑ (v, α) α` is the scalar
`D.casimir e`. -/
theorem evenSum_apply_of_mem_span {e v : V}
    (hv : v ∈ Submodule.span K (D.component e)) :
    D.evenSum (D.component e) v = D.casimir e • v := by
  by_cases he : e ∈ D.even
  · refine sub_eq_zero.1 (D.eq_zero_of_forall_form _ fun b _ => ?_)
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, form_evenSum,
      D.form_symm v b, ← D.sum_component_form_mul_form he hv b, sub_eq_zero]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  · rw [D.component_eq_empty he, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv, map_zero, smul_zero]

/-- The scalar by which `v ↦ ∑ (v, α) α` acts on the span of a component is not zero. -/
theorem casimir_ne_zero {e : V} (he : e ∈ D.even) : D.casimir e ≠ 0 := by
  have he0 := D.form_self_ne_zero e he
  have hmem : ∀ g ∈ D.componentFinset e, g ∈ D.component e := fun g hg =>
    D.mem_componentFinset.1 hg
  intro h0
  -- the integers `μ (e, α)`
  have h2 : ∀ α ∈ D.componentFinset e, ∃ n : ℤ,
      (∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g) / D.form e e * D.form e α = n :=
    fun α hα => by
      rw [← D.sum_component_cartan_mul_cartan he (Submodule.subset_span (hmem α hα)) e]
      exact Finset.exists_intCast_sum_mul
        (fun g hg => D.exists_int_cartan_even (hmem g hg).1 he)
        (fun g hg => D.exists_int_cartan_even (hmem g hg).1 (hmem α hα).1)
  have h3 : ∑ α ∈ D.componentFinset e,
      (∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g) / D.form e e * D.form e α *
        ((∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g) / D.form e e *
          D.form e α) = 0 := by
    have h4 := D.sum_component_form_mul_form he
      (Submodule.subset_span (D.self_mem_component he)) e
    rw [h0, zero_mul] at h4
    have h5 : ((∑ g ∈ D.componentFinset e, D.cartan e g * D.cartan e g) / D.form e e) ^ 2 *
        ∑ α ∈ D.componentFinset e, D.form e α * D.form e α = 0 := by rw [h4, mul_zero]
    rw [← h5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have h5 := Finset.eq_zero_of_sum_mul_self_eq_zero_of_intCast h2 h3 e
    (D.mem_componentFinset.2 (D.self_mem_component he))
  rw [div_mul_cancel₀ _ he0] at h5
  exact D.sum_component_cartan_self_ne_zero he h5

/-- **A component of the even roots is a root set**: reduced, stable under its reflections,
with integral Cartan numbers, not a union of two orthogonal parts, and with a non-degenerate
pairing on its span. -/
theorem isRootSet_componentFinset {e : V} (he : e ∈ D.even) :
    SmallOrbit.IsRootSet D.form (D.componentFinset e) where
  symm := D.form_symm
  ne_zero g hg := D.form_self_ne_zero g (D.component_subset e (D.mem_componentFinset.mp hg))
  integral b hb g hg :=
    D.exists_int_cartan_even (D.component_subset e (D.mem_componentFinset.mp hg))
      (D.component_subset e (D.mem_componentFinset.mp hb))
  refl_mem b hb g hg :=
    D.mem_componentFinset.mpr
      (D.reflect_mem_component (D.mem_componentFinset.mp hb) (D.mem_componentFinset.mp hg))
  reduced g hg c hc :=
    D.smul_mem_even g (D.component_subset e (D.mem_componentFinset.mp hg)) c
      (D.component_subset e (D.mem_componentFinset.mp hc))
  connected := D.component_connected e
  nondegenerate v hv h := by
    rw [coe_componentFinset] at hv
    exact D.eq_zero_of_mem_span_of_forall_form he hv fun g hg =>
      h g (D.mem_componentFinset.mpr hg)

omit [CharZero K] in
/-- The projection to the span of a component takes its values in this span. -/
theorem proj_mem_span (e v : V) : D.proj e v ∈ Submodule.span K (D.component e) := by
  rw [proj_apply, evenSum_component_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span (D.mem_componentFinset.1 hg)

/-- The projection to the span of a component is the identity on this span. -/
theorem proj_apply_of_mem_span {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e)) : D.proj e v = v := by
  rw [proj_apply, D.evenSum_apply_of_mem_span hv, smul_smul,
    inv_mul_cancel₀ (D.casimir_ne_zero he), one_smul]

omit [CharZero K] in
/-- The projection to the span of a component is self-adjoint for the pairing. -/
theorem form_proj_left (e v w : V) : D.form (D.proj e v) w = D.form v (D.proj e w) := by
  rw [proj_apply, proj_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, form_evenSum, D.form_symm v, form_evenSum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => mul_comm _ _)

/-- A vector and its projection to the span of a component have the same pairings with the
component. -/
theorem form_proj {e : V} (he : e ∈ D.even) (v : V) {g : V} (hg : g ∈ D.component e) :
    D.form (D.proj e v) g = D.form v g := by
  rw [D.form_proj_left, D.proj_apply_of_mem_span he (Submodule.subset_span hg)]

/-- A vector and its projection to the span of a component have the same Cartan numbers with
respect to the component. -/
theorem cartan_proj {e : V} (he : e ∈ D.even) (v : V) {g : V} (hg : g ∈ D.component e) :
    D.cartan (D.proj e v) g = D.cartan v g := by
  rw [cartan, cartan, D.form_proj he v hg]

/-- The projection to the span of a component commutes with the reflections of the component. -/
theorem reflect_proj {e : V} (he : e ∈ D.even) {g : V} (hg : g ∈ D.component e) (v : V) :
    D.reflect g (D.proj e v) = D.proj e (D.reflect g v) := by
  rw [reflect_apply, reflect_apply, map_sub, map_smul, D.cartan_proj he v hg,
    D.proj_apply_of_mem_span he (Submodule.subset_span hg)]

omit [CharZero K] in
/-- The projection to the span of a component kills the vectors orthogonal to the component. -/
theorem proj_eq_zero_of_forall_form {e v : V} (h : ∀ g ∈ D.component e, D.form v g = 0) :
    D.proj e v = 0 := by
  rw [proj_apply, evenSum_component_apply, Finset.sum_eq_zero, smul_zero]
  intro g hg
  rw [h g (D.mem_componentFinset.1 hg), zero_smul]

omit [CharZero K] in
/-- The projection to the span of a component kills the even roots outside the component. -/
theorem proj_eq_zero_of_notMem_component {e g : V} (hg : g ∈ D.even)
    (hg' : g ∉ D.component e) : D.proj e g = 0 :=
  D.proj_eq_zero_of_forall_form fun b hb => by
    rw [D.form_symm, D.form_eq_zero_of_notMem_component hb hg hg']

/-- An even root in the span of a component is in the component. -/
theorem mem_component_of_mem_span {e g : V} (he : e ∈ D.even) (hg : g ∈ D.even)
    (hgs : g ∈ Submodule.span K (D.component e)) : g ∈ D.component e := by
  by_contra hg'
  refine D.zero_notMem_even ?_
  rw [← D.eq_zero_of_mem_span_of_forall_form he hgs fun b hb => by
    rw [D.form_symm, D.form_eq_zero_of_notMem_component hb hg hg']]
  exact hg

/-- For a non-zero vector `v` of the span of the component of an even root `e` with integral
Cartan numbers, the quotient `(v, v) / (e, e)` is a positive rational number. -/
theorem exists_pos_rat_of_integral {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e))
    (hint : ∀ g ∈ D.component e, ∃ n : ℤ, D.cartan v g = n) (hv0 : v ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ D.form v v = q * D.form e e :=
  (D.isRootSet_componentFinset he).exists_pos_rat_of_integral
    (D.mem_componentFinset.2 (D.self_mem_component he)) (by rwa [coe_componentFinset])
    (fun g hg => hint g (D.mem_componentFinset.1 hg)) hv0

/-- A non-zero vector of the span of a component with integral Cartan numbers has non-zero
length. -/
theorem form_self_ne_zero_of_integral {e v : V} (he : e ∈ D.even)
    (hv : v ∈ Submodule.span K (D.component e))
    (hint : ∀ g ∈ D.component e, ∃ n : ℤ, D.cartan v g = n) (hv0 : v ≠ 0) :
    D.form v v ≠ 0 := by
  obtain ⟨q, hq, h1⟩ := D.exists_pos_rat_of_integral he hv hint hv0
  rw [h1]
  exact mul_ne_zero (Rat.cast_ne_zero.2 hq.ne') (D.form_self_ne_zero e he)

end SuperRootDatum

end LieSuperalgebraB
