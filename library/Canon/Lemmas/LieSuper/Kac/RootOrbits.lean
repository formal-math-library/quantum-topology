/-
Orbits of the odd roots of length zero under the reflections of a component of the even roots.
-/
import Canon.Lemmas.LieSuper.Kac.RootComponentForm

/-!
# Orbits of odd roots of length zero

Let `a` be an odd root of length zero of a root datum of a Lie superalgebra and let `Φ` be a
component of the even roots.  The reflections in the members of `Φ` move `a` inside the odd roots
of length zero, and every member of the orbit of the projection `x` of `a` to the span of `Φ` is
the projection of a member of the orbit of `a`.  This file proves the rules that tie two members
of such an orbit:

* two different members `a`, `b` of the orbit differ by a member of `Φ`, or their sum is an even
  root outside `Φ` and their projections are opposite;
* hence two different members of the orbit of `x` differ by a member of `Φ` or are opposite.

It ends with the orthogonality of the spans of two different components of the even roots.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.sub_mem_component_or_add_mem_even`: the rule for one
  component.
* `LieSuperalgebraB.SuperRootDatum.sub_mem_component_or_add_eq_zero`: two members of the orbit
  of a projection differ by a root of the component or are opposite.
* `LieSuperalgebraB.SuperRootDatum.form_eq_zero_of_mem_span_of_mem_span`: the spans of two
  different components of the even roots are orthogonal.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

section Orbit

variable {Φ : Set V} {a b c : V}

/-- A member of the orbit of a member of the orbit of `a` is in the orbit of `a`. -/
theorem mem_orbit_trans (hb : b ∈ D.orbit Φ a) (hc : c ∈ D.orbit Φ b) : c ∈ D.orbit Φ a :=
  Relation.ReflTransGen.trans hb hc

/-- The reflections in even roots keep the odd roots. -/
theorem mem_odd_of_mem_orbit (hΦ : Φ ⊆ D.even) (ha : a ∈ D.odd) (hb : b ∈ D.orbit Φ a) :
    b ∈ D.odd := by
  have hb' : Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) a b := hb
  induction hb' with
  | refl => exact ha
  | tail h₁ h₂ ih =>
    obtain ⟨g, hg, rfl⟩ := h₂
    exact D.reflect_mem_odd (hΦ hg) (ih h₁)

/-- The reflections in even roots keep the length. -/
theorem form_self_of_mem_orbit (hΦ : Φ ⊆ D.even) (hb : b ∈ D.orbit Φ a) :
    D.form b b = D.form a a := by
  have hb' : Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) a b := hb
  induction hb' with
  | refl => rfl
  | tail h₁ h₂ ih =>
    obtain ⟨g, hg, rfl⟩ := h₂
    rw [D.form_reflect_reflect (D.form_self_ne_zero g (hΦ hg)), ih h₁]

/-- A member of the orbit of `a` under the reflections in `Φ` differs from `a` by a member of
the span of `Φ`. -/
theorem sub_mem_span_of_mem_orbit (hb : b ∈ D.orbit Φ a) : b - a ∈ Submodule.span K Φ := by
  have hb' : Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) a b := hb
  induction hb' with
  | refl =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @tail u v h₁ h₂ ih =>
    obtain ⟨g, hg, rfl⟩ := h₂
    have h : D.reflect g u - a = u - a - D.cartan u g • g := by
      rw [reflect_apply]
      abel
    rw [h]
    exact Submodule.sub_mem _ (ih h₁) (Submodule.smul_mem _ _ (Submodule.subset_span hg))

/-- Orbits under reflections in even roots are symmetric. -/
theorem mem_orbit_symm (hΦ : Φ ⊆ D.even) (hb : b ∈ D.orbit Φ a) : a ∈ D.orbit Φ b := by
  have hb' : Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) a b := hb
  induction hb' with
  | refl => exact D.self_mem_orbit Φ a
  | @tail u v h₁ h₂ ih =>
    obtain ⟨g, hg, rfl⟩ := h₂
    refine Relation.ReflTransGen.head ⟨g, hg, ?_⟩ (ih h₁)
    rw [D.reflect_reflect (D.form_self_ne_zero g (hΦ hg))]

/-- The orbit of a non-zero vector under reflections in even roots does not contain zero. -/
theorem ne_zero_of_mem_orbit (hΦ : Φ ⊆ D.even) (ha : a ≠ 0) (hb : b ∈ D.orbit Φ a) : b ≠ 0 := by
  rintro rfl
  have h : ∀ v, Relation.ReflTransGen (fun u v => ∃ e ∈ Φ, v = D.reflect e u) 0 v → v = 0 := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ h₂ ih =>
      obtain ⟨g, -, rfl⟩ := h₂
      rw [ih, reflect_apply, cartan, map_zero, LinearMap.zero_apply, mul_zero, zero_div,
        zero_smul, sub_zero]
  exact ha (h a (D.mem_orbit_symm hΦ hb))

end Orbit

section Projection

variable [CharZero K] {e a b : V}

/-- Every member of the orbit of the projection of `a` is the projection of a member of the
orbit of `a`. -/
theorem exists_mem_orbit_proj_eq (he : e ∈ D.even) {y : V}
    (hy : y ∈ D.orbit (D.component e) (D.proj e a)) :
    ∃ b ∈ D.orbit (D.component e) a, D.proj e b = y := by
  have hy' : Relation.ReflTransGen (fun u v => ∃ g ∈ D.component e, v = D.reflect g u)
      (D.proj e a) y := hy
  induction hy' with
  | refl => exact ⟨a, D.self_mem_orbit _ _, rfl⟩
  | @tail u v h₁ h₂ ih =>
    obtain ⟨g, hg, rfl⟩ := h₂
    obtain ⟨b, hb, rfl⟩ := ih h₁
    exact ⟨D.reflect g b, D.reflect_mem_orbit hb hg, (D.reflect_proj he hg b).symm⟩

/-- The members of the orbit of the projection of a root lie in the span of the component. -/
theorem mem_span_of_mem_orbit_proj (he : e ∈ D.even) {y : V}
    (hy : y ∈ D.orbit (D.component e) (D.proj e a)) :
    y ∈ Submodule.span K (D.component e) := by
  obtain ⟨b, -, rfl⟩ := D.exists_mem_orbit_proj_eq he hy
  exact D.proj_mem_span e b

/-- The members of the orbit of the projection of an odd root have integral Cartan numbers with
the roots of the component. -/
theorem exists_int_cartan_of_mem_orbit_proj (he : e ∈ D.even) (ha : a ∈ D.odd) {y g : V}
    (hy : y ∈ D.orbit (D.component e) (D.proj e a)) (hg : g ∈ D.component e) :
    ∃ n : ℤ, D.cartan y g = n := by
  obtain ⟨b, hb, rfl⟩ := D.exists_mem_orbit_proj_eq he hy
  rw [D.cartan_proj he b hg]
  exact D.exists_int_cartan_odd (D.component_subset e hg)
    (D.mem_odd_of_mem_orbit (D.component_subset e) ha hb)

/-- **The rule for one component.** Let `a` be an odd root of length zero and `b ≠ a` a member
of its orbit under the reflections of a component of the even roots.  Then `a - b` is a root of
the component, or `a + b` is an even root outside the component and the projections of `a` and
`b` to the span of the component are opposite. -/
theorem sub_mem_component_or_add_mem_even (he : e ∈ D.even) (ha : a ∈ D.odd)
    (haa : D.form a a = 0) (hb : b ∈ D.orbit (D.component e) a) (hne : b ≠ a) :
    a - b ∈ D.component e ∨
      (a + b ∈ D.even ∧ a + b ∉ D.component e ∧ D.proj e b = -D.proj e a) := by
  have hΦ := D.component_subset e
  have hbo : b ∈ D.odd := D.mem_odd_of_mem_orbit hΦ ha hb
  have hbb : D.form b b = 0 := by rw [D.form_self_of_mem_orbit hΦ hb, haa]
  have hu := D.sub_mem_span_of_mem_orbit hb
  have hint : ∀ g ∈ D.component e, ∃ n : ℤ, D.cartan (b - a) g = n := fun g hg => by
    obtain ⟨m, hm⟩ := D.exists_int_cartan_odd (hΦ hg) hbo
    obtain ⟨n, hn⟩ := D.exists_int_cartan_odd (hΦ hg) ha
    exact ⟨m - n, by rw [cartan_sub, hm, hn, Int.cast_sub]⟩
  have huu := D.form_self_ne_zero_of_integral he hu hint (sub_ne_zero.mpr hne)
  have hab : D.form a b ≠ 0 := by
    intro h0
    apply huu
    have h1 : D.form (b - a) (b - a) = D.form b b - D.form b a - D.form a b + D.form a a := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [h1, hbb, haa, D.form_symm b a, h0]
    ring
  rcases D.isotropic_odd a ha haa b hbo hab with ⟨h1, -⟩ | ⟨h1, -⟩
  · right
    have hg : a + b ∈ D.even := by rwa [add_comm]
    have hnot : a + b ∉ D.component e := by
      intro hc
      have h2 : (2 : K) • a ∈ Submodule.span K (D.component e) := by
        have h3 : (2 : K) • a = a + b - (b - a) := by
          rw [two_smul]
          abel
        rw [h3]
        exact Submodule.sub_mem _ (Submodule.subset_span hc) hu
      have h3 : a ∈ Submodule.span K (D.component e) := by
        have h4 := Submodule.smul_mem _ (2⁻¹ : K) h2
        rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h4
      exact D.form_self_ne_zero_of_integral he h3
        (fun g hg => D.exists_int_cartan_odd (hΦ hg) ha)
        (fun h => D.zero_notMem_odd (h ▸ ha)) haa
    refine ⟨hg, hnot, ?_⟩
    have h2 := D.proj_eq_zero_of_notMem_component hg hnot
    rw [map_add] at h2
    exact eq_neg_of_add_eq_zero_right h2
  · left
    have hc : b - a ∈ D.component e := D.mem_component_of_mem_span he h1 hu
    have h2 := D.reflect_mem_component hc hc
    rwa [D.reflect_self (D.form_self_ne_zero _ h1), neg_sub] at h2

/-- **Two members of the orbit of the projection of an odd root of length zero** to the span of
a component of the even roots differ by a root of the component or are opposite. -/
theorem sub_mem_component_or_add_eq_zero (he : e ∈ D.even) (ha : a ∈ D.odd)
    (haa : D.form a a = 0) {y z : V} (hy : y ∈ D.orbit (D.component e) (D.proj e a))
    (hz : z ∈ D.orbit (D.component e) (D.proj e a)) (hne : y ≠ z) :
    y - z ∈ D.component e ∨ y + z = 0 := by
  have hΦ := D.component_subset e
  obtain ⟨b, hb, rfl⟩ := D.exists_mem_orbit_proj_eq he hy
  obtain ⟨b', hb', rfl⟩ := D.exists_mem_orbit_proj_eq he hz
  have hbb' : b' ∈ D.orbit (D.component e) b := D.mem_orbit_trans (D.mem_orbit_symm hΦ hb) hb'
  have hne' : b' ≠ b := by
    rintro rfl
    exact hne rfl
  rcases D.sub_mem_component_or_add_mem_even he (D.mem_odd_of_mem_orbit hΦ ha hb)
    (by rw [D.form_self_of_mem_orbit hΦ hb, haa]) hbb' hne' with h | ⟨-, -, h⟩
  · left
    rwa [← map_sub, D.proj_apply_of_mem_span he (Submodule.subset_span h)]
  · right
    rw [h, add_neg_cancel]

end Projection

section TwoComponents

variable {e e' a b b' : V}

/-- Two different components of the even roots have no common member. -/
theorem notMem_component_of_mem_component (he' : e' ∈ D.even) (hee' : e' ∉ D.component e)
    {g : V} (hg : g ∈ D.component e') : g ∉ D.component e := by
  intro hc
  apply hee'
  rw [← D.component_eq_of_mem hc, D.component_eq_of_mem hg]
  exact D.self_mem_component he'

/-- If `e'` is not in the component of `e`, then `e` is not in the component of `e'`. -/
theorem notMem_component_symm (he' : e' ∈ D.even) (hee' : e' ∉ D.component e) :
    e ∉ D.component e' := fun h =>
  hee' (by rw [D.component_eq_of_mem h]; exact D.self_mem_component he')

/-- The spans of two different components of the even roots are orthogonal. -/
theorem form_eq_zero_of_mem_span_of_mem_span (he' : e' ∈ D.even) (hee' : e' ∉ D.component e)
    {u u' : V} (hu : u ∈ Submodule.span K (D.component e))
    (hu' : u' ∈ Submodule.span K (D.component e')) : D.form u u' = 0 := by
  have h1 : ∀ g ∈ D.component e, D.form g u' = 0 := by
    intro g hg
    refine Submodule.span_induction (p := fun v _ => D.form g v = 0) ?_ ?_ ?_ ?_ hu'
    · intro g' hg'
      exact D.form_eq_zero_of_notMem_component hg (D.component_subset e' hg')
        (D.notMem_component_of_mem_component he' hee' hg')
    · exact map_zero _
    · intro v w _ _ hv hw
      rw [map_add, hv, hw, add_zero]
    · intro c v _ hv
      rw [map_smul, hv, smul_zero]
  refine Submodule.span_induction (p := fun v _ => D.form v u' = 0) h1 ?_ ?_ ?_ hu
  · rw [map_zero, LinearMap.zero_apply]
  · intro v w _ _ hv hw
    rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
  · intro c v _ hv
    rw [map_smul, LinearMap.smul_apply, hv, smul_zero]

/-- The projection to the span of a component vanishes on the span of another component. -/
theorem proj_eq_zero_of_mem_span (he' : e' ∈ D.even) (hee' : e' ∉ D.component e) {u' : V}
    (hu' : u' ∈ Submodule.span K (D.component e')) : D.proj e u' = 0 :=
  D.proj_eq_zero_of_forall_form fun g hg => by
    rw [D.form_symm]
    exact D.form_eq_zero_of_mem_span_of_mem_span he' hee' (Submodule.subset_span hg) hu'

end TwoComponents

end SuperRootDatum

end LieSuperalgebraB
