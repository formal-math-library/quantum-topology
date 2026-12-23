/-
Root data all of whose odd roots have length zero and lie in the span of the even roots.
-/
import Canon.Lemmas.LieSuper.Kac.RootSmallOrbit
import Canon.Lemmas.LieSuper.Kac.RootDatumIsotropic
import Canon.Lemmas.LieSuper.Kac.RootDatumFrame
import Canon.Lemmas.LieSuper.Kac.RootDatumCube
import Canon.Lemmas.LieSuper.Kac.RootDatumBlocks
import Canon.Lemmas.LieSuper.Kac.SmallOrbitSimplex
import Canon.Lemmas.LieSuper.Kac.SmallOrbitFrame
import Canon.Lemmas.LieSuper.Kac.SmallOrbitHalf

/-!
# Root data whose odd roots have length zero and lie in the span of the even roots

Let a root datum have an odd root, and let every odd root have length zero and lie in the span
of the even roots.  Then the even roots fall into components, every odd root is the sum of its
projections to the spans of the components, and the odd roots are, up to sign, all the sums of
one member of each of the orbits of these projections.  The classification of the small orbits
turns this into the roots of `osp(2m | 2n)` with `m ≥ 2`, of `F(4)`, of `D(2, 1; α)`, or of
`sl(n | n)` with `n ≥ 3`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.exists_blocks`: the decomposition into blocks.
* `LieSuperalgebraB.SuperRootDatum.exists_isType_of_forall_mem_span`: the roots are those of
  `osp(2m | 2n)` with `m ≥ 2`, of `F(4)`, of `D(2, 1; α)`, or of `sl(n | n)` with `n ≥ 3`.
-/

universe v

namespace SmallOrbit

variable {k : Type*} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
  {B : LinearMap.BilinForm k V} {Phi X : Finset V}

omit [CharZero k] in
/-- If a small orbit contains the opposite of one of its members, it contains the opposite of
every member. -/
theorem IsSmallOrbit.neg_mem_of_neg_mem (hX : IsSmallOrbit B Phi X) {x₀ : V} (hx₀ : x₀ ∈ X)
    (hneg : -x₀ ∈ X) {x : V} (hx : x ∈ X) : -x ∈ X := by
  refine hX.transitive {y | -y ∈ X} ⟨x₀, hx₀, hneg⟩ (fun y _ hy g hg => ?_) x hx
  have h1 : refl B g (-y) = -refl B g y := by
    simp only [refl, coef, map_neg, LinearMap.neg_apply, mul_neg, neg_div, neg_smul]
    abel
  change -refl B g y ∈ X
  rw [← h1]
  exact hX.refl_mem _ hy g hg

/-- **Small orbits with Cartan numbers `0`, `1`, `-1`**: the orbit is the set of vertices of a
simplex, a frame with the roots of type `D` or of type `C`, or the set of vertices of a cube. -/
theorem IsSmallOrbit.shape_of_minuscule (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    (hmin : ∀ x ∈ X, ∀ g ∈ Phi, coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1) :
    IsSimplexShape B Phi X ∨ IsFrameShapeD B Phi X ∨ IsFrameShapeC B Phi X ∨
      IsCubeShape B Phi X := by
  by_cases hneg : ∃ x ∈ X, -x ∈ X
  · obtain ⟨x₀, hx₀, hneg⟩ := hneg
    by_cases h2 : ∃ x ∈ X, (2 : k) • x ∈ Phi
    · obtain ⟨x, hx, h2⟩ := h2
      exact Or.inr (Or.inr (Or.inl (hX.isFrameShapeC h hx h2)))
    · rcases hX.isFrameShapeD_or_isCubeShape h hmin (fun x hx => hX.neg_mem_of_neg_mem hx₀ hneg hx)
        (fun x hx hx2 => h2 ⟨x, hx, hx2⟩) with h3 | h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inl (hX.isSimplexShape h hmin fun x hx hx' => hneg ⟨x, hx, hx'⟩)

end SmallOrbit

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

/-! ### Representatives of the components -/

/-- The components of the even roots have representatives: a finite family of even roots, no two
in the same component, such that every even root is in the component of a member. -/
theorem exists_representatives :
    ∃ (ι : Type v) (_ : Fintype ι) (e : ι → V), (∀ i, e i ∈ D.even) ∧
      (∀ i j, i ≠ j → e j ∉ D.component (e i)) ∧ ∀ g ∈ D.even, ∃ i, g ∈ D.component (e i) := by
  classical
  set C : Finset (Finset V) := D.finite_even.toFinset.image D.componentFinset with hC
  have hex : ∀ i : C, ∃ e, e ∈ D.even ∧ D.componentFinset e = i.1 := by
    intro i
    obtain ⟨e, he, hei⟩ := Finset.mem_image.1 i.2
    exact ⟨e, (Set.Finite.mem_toFinset _).1 he, hei⟩
  choose e he hei using hex
  refine ⟨C, inferInstance, e, he, fun i j hij hj => hij ?_, fun g hg => ?_⟩
  · have h1 : D.componentFinset (e j) = D.componentFinset (e i) := by
      ext b
      rw [mem_componentFinset, mem_componentFinset, D.component_eq_of_mem hj]
    exact Subtype.ext ((hei i).symm.trans (h1.symm.trans (hei j)))
  · have hmem : D.componentFinset g ∈ C :=
      Finset.mem_image.2 ⟨g, (Set.Finite.mem_toFinset _).2 hg, rfl⟩
    refine ⟨⟨_, hmem⟩, ?_⟩
    rw [← mem_componentFinset, hei ⟨_, hmem⟩, mem_componentFinset]
    exact D.self_mem_component hg

/-- The orbit of a vector under the reflections of a set of vectors grows with the set. -/
theorem orbit_mono {Φ Ψ : Set V} (hΦ : Φ ⊆ Ψ) (x : V) : D.orbit Φ x ⊆ D.orbit Ψ x := by
  intro y hy
  induction hy with
  | refl => exact D.self_mem_orbit _ _
  | tail _ huv ih =>
    obtain ⟨g, hg, rfl⟩ := huv
    exact D.reflect_mem_orbit ih (hΦ hg)

variable [CharZero K]

/-- The projection to the span of a component takes the orbit of a vector under the reflections
in all the even roots into the orbit of its projection under the reflections of the
component. -/
theorem proj_mem_orbit_of_mem_orbit_even {e a b : V} (he : e ∈ D.even)
    (hb : b ∈ D.orbit D.even a) : D.proj e b ∈ D.orbit (D.component e) (D.proj e a) := by
  induction hb with
  | refl => exact D.self_mem_orbit _ _
  | tail _ huv ih =>
    obtain ⟨g, hg, rfl⟩ := huv
    by_cases hgc : g ∈ D.component e
    · rw [← D.reflect_proj he hgc]
      exact D.reflect_mem_orbit ih hgc
    · rw [reflect_apply, map_sub, map_smul, D.proj_eq_zero_of_notMem_component hg hgc, smul_zero,
        sub_zero]
      exact ih

section Representatives

variable {ι : Type*} [Fintype ι] {e : ι → V}

/-- A vector of the span of the even roots is the sum of its projections to the spans of the
components. -/
theorem sum_proj_eq_of_mem_span (he : ∀ i, e i ∈ D.even)
    (hsep : ∀ i j, i ≠ j → e j ∉ D.component (e i))
    (hcov : ∀ g ∈ D.even, ∃ i, g ∈ D.component (e i)) {v : V}
    (hv : v ∈ Submodule.span K D.even) : ∑ i, D.proj (e i) v = v := by
  classical
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i₀, hi₀⟩ := hcov g hg
    rw [Finset.sum_eq_single i₀]
    · exact D.proj_apply_of_mem_span (he i₀) (Submodule.subset_span hi₀)
    · intro i _ hi
      refine D.proj_eq_zero_of_notMem_component hg fun hgi => hsep i i₀ hi ?_
      rw [← D.component_eq_of_mem hgi, D.component_eq_of_mem hi₀]
      exact D.self_mem_component (he i₀)
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  | zero => simp
  | add u w _ _ hu hw =>
    simp only [map_add, Finset.sum_add_distrib, hu, hw]
  | smul c u _ hu =>
    simp only [map_smul, ← Finset.smul_sum, hu]

/-- The sums of one member of each of the orbits of the projections of a vector `a` are the
projections of a member of the orbit of `a` under the reflections in the even roots. -/
theorem exists_mem_orbit_forall_proj_eq (he : ∀ i, e i ∈ D.even)
    (hsep : ∀ i j, i ≠ j → e j ∉ D.component (e i)) {a : V} {y : ι → V}
    (hy : ∀ i, y i ∈ D.orbit (D.component (e i)) (D.proj (e i) a)) :
    ∃ b ∈ D.orbit D.even a, ∀ i, D.proj (e i) b = y i := by
  classical
  have key : ∀ S : Finset ι, ∃ b ∈ D.orbit D.even a,
      (∀ i ∈ S, D.proj (e i) b = y i) ∧ ∀ i ∉ S, D.proj (e i) b = D.proj (e i) a := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨a, D.self_mem_orbit _ _, fun i hi => absurd hi (Finset.notMem_empty i),
        fun i _ => rfl⟩
    | insert j S hj ih =>
      obtain ⟨b, hb, hbS, hbS'⟩ := ih
      have hyj := hy j
      rw [← hbS' j hj] at hyj
      obtain ⟨b', hb', hb'j⟩ := D.exists_mem_orbit_proj_eq (he j) hyj
      have hother : ∀ i, i ≠ j → D.proj (e i) b' = D.proj (e i) b := by
        intro i hij
        have h1 := D.proj_eq_zero_of_mem_span (e := e i) (he j) (hsep i j hij)
          (D.sub_mem_span_of_mem_orbit hb')
        rw [map_sub, sub_eq_zero] at h1
        exact h1
      refine ⟨b', D.mem_orbit_trans hb (D.orbit_mono (D.component_subset _) _ hb'), ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hb'j
        · rw [hother i fun hij => hj (hij ▸ hi)]
          exact hbS i hi
      · intro i hi
        rw [Finset.mem_insert, not_or] at hi
        rw [hother i hi.1]
        exact hbS' i hi.2
  obtain ⟨b, hb, hbS, -⟩ := key Finset.univ
  exact ⟨b, hb, fun i => hbS i (Finset.mem_univ i)⟩

end Representatives

/-! ### The blocks -/

/-- An odd root is not orthogonal to any component, so none of its projections to the spans of
the components vanishes. -/
theorem proj_ne_zero_of_mem_odd (h : ∀ a ∈ D.odd, D.form a a = 0) {a e : V} (ha : a ∈ D.odd)
    (he : e ∈ D.even) : D.proj e a ≠ 0 := by
  obtain ⟨g, hg, hag⟩ := D.exists_mem_component_form_ne_zero h ha he
  intro h0
  rw [← D.form_proj he a hg, h0, map_zero, LinearMap.zero_apply] at hag
  exact hag rfl

/-- The projection of an odd root to the span of a component has Cartan numbers `0`, `1` or `-1`
with respect to the component, if all odd roots have length zero. -/
theorem coef_projOrbit (h : ∀ a ∈ D.odd, D.form a a = 0) {a e y g : V} (he : e ∈ D.even)
    (hy : y ∈ D.projOrbit e a) (hg : g ∈ D.componentFinset e) :
    SmallOrbit.coef D.form y g = 0 ∨ SmallOrbit.coef D.form y g = 1 ∨
      SmallOrbit.coef D.form y g = -1 := by
  obtain ⟨⟨b, hb, rfl⟩, -⟩ := D.mem_projOrbit.1 hy
  rw [mem_componentFinset] at hg
  have hg0 := D.form_self_ne_zero g hg.1
  rw [SmallOrbit.coef, D.form_proj he b hg]
  rcases D.two_mul_form_eq_of_forall_isotropic h hb hg.1 with h1 | h1 | h1
  · exact Or.inl (by rw [h1, mul_zero, zero_div])
  · exact Or.inr (Or.inl (by rw [h1, div_self hg0]))
  · exact Or.inr (Or.inr (by rw [h1, neg_div, div_self hg0]))

/-- **The blocks** of a root datum whose odd roots have length zero and lie in the span of the
even roots, seen from an odd root `a`: representatives `e i` of the components of the even
roots such that `a` is the sum of its projections to the spans of the components, the orbits of
these projections are mutually orthogonal, and the odd roots are the sums of one member of each
orbit, and their opposites. -/
theorem exists_blocks (h : ∀ a ∈ D.odd, D.form a a = 0)
    (hz : ∀ a ∈ D.odd, a ∈ Submodule.span K D.even) {a : V} (ha : a ∈ D.odd) :
    ∃ (ι : Type v) (_ : Fintype ι) (e : ι → V), (∀ i, e i ∈ D.even) ∧
      (∀ i j, i ≠ j → e j ∉ D.component (e i)) ∧
      (∀ v, v ∈ D.even ↔ ∃ i, v ∈ D.componentFinset (e i)) ∧
      (∑ i, D.proj (e i) a = a) ∧
      (∀ i j, i ≠ j → ∀ u ∈ D.projOrbit (e i) a, ∀ w ∈ D.projOrbit (e j) a, D.form u w = 0) ∧
      ∀ v, v ∈ D.odd ↔ ∃ y : ι → V, (∀ i, y i ∈ D.projOrbit (e i) a) ∧
        (v = ∑ i, y i ∨ v = -∑ i, y i) := by
  obtain ⟨ι, _, e, he, hsep, hcov⟩ := D.exists_representatives
  have hsum : ∀ b ∈ D.odd, ∑ i, D.proj (e i) b = b := fun b hb =>
    D.sum_proj_eq_of_mem_span he hsep hcov (hz b hb)
  refine ⟨ι, inferInstance, e, he, hsep, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, hsum a ha,
    fun i j hij u hu w hw => ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hcov v hv
    exact ⟨i, D.mem_componentFinset.2 hi⟩
  · obtain ⟨i, hi⟩ := hv
    exact D.component_subset _ (D.mem_componentFinset.1 hi)
  · exact D.form_eq_zero_of_mem_span_of_mem_span (he j) (hsep i j hij)
      (D.mem_span_of_mem_orbit_proj (he i) (D.mem_projOrbit.1 hu).2)
      (D.mem_span_of_mem_orbit_proj (he j) (D.mem_projOrbit.1 hw).2)
  · -- an odd root or its opposite is in the orbit of `a`
    have key : ∀ b ∈ D.odd, b ∈ D.orbit D.even a →
        (∀ i, D.proj (e i) b ∈ D.projOrbit (e i) a) := fun b hb hba i =>
      D.mem_projOrbit.2 ⟨⟨b, hb, rfl⟩, D.proj_mem_orbit_of_mem_orbit_even (he i) hba⟩
    rcases D.mem_orbit_or_neg_mem_orbit h ha hv with hva | hva
    · exact ⟨fun i => D.proj (e i) v, key v hv hva, Or.inl (hsum v hv).symm⟩
    · refine ⟨fun i => D.proj (e i) (-v), key _ (D.neg_mem_odd v hv) hva, Or.inr ?_⟩
      rw [hsum _ (D.neg_mem_odd v hv), neg_neg]
  · obtain ⟨y, hy, hvy⟩ := hv
    obtain ⟨b, hb, hby⟩ := D.exists_mem_orbit_forall_proj_eq he hsep
      fun i => (D.mem_projOrbit.1 (hy i)).2
    have hbodd : b ∈ D.odd := D.mem_odd_of_mem_orbit subset_rfl ha hb
    have hbsum : ∑ i, y i = b := by
      rw [← hsum b hbodd]
      exact Finset.sum_congr rfl fun i _ => (hby i).symm
    rcases hvy with rfl | rfl
    · rw [hbsum]
      exact hbodd
    · rw [hbsum]
      exact D.neg_mem_odd b hbodd

/-! ### One block of a given shape -/

/-- An even root that is not orthogonal to a vector of the span of a component is in the
component. -/
theorem mem_component_of_form_ne_zero_of_mem_span {e v w : V} (he : e ∈ D.even)
    (hv : v ∈ D.even) (hw : w ∈ Submodule.span K (D.component e)) (hvw : D.form v w ≠ 0) :
    v ∈ D.component e := by
  by_contra hvc
  refine hvw ?_
  rw [← D.proj_apply_of_mem_span he hw, ← D.form_proj_left,
    D.proj_eq_zero_of_notMem_component hv hvc, map_zero, LinearMap.zero_apply]

/-- An odd root and its projection to the span of a component have the same pairings with the
vectors of this span. -/
theorem form_proj_of_mem_span {e w : V} (he : e ∈ D.even) (a : V)
    (hw : w ∈ Submodule.span K (D.component e)) : D.form (D.proj e a) w = D.form a w := by
  rw [D.form_proj_left, D.proj_apply_of_mem_span he hw]

omit [CharZero K] in
/-- The projection of an odd root to the span of a component is a member of its orbit. -/
theorem proj_mem_projOrbit {a : V} (ha : a ∈ D.odd) (e : V) : D.proj e a ∈ D.projOrbit e a :=
  D.mem_projOrbit.2 ⟨⟨a, ha, rfl⟩, D.self_mem_orbit _ _⟩

/-- A component in which the orbit of the projection of an odd root is a frame with the roots
of type `D`: the roots are those of `osp(2m | 2n)` with `m ≥ 3`. -/
theorem exists_isTypeD_of_isFrameShapeD (h : ∀ a ∈ D.odd, D.form a a = 0) {a e : V}
    (ha : a ∈ D.odd) (he : e ∈ D.even)
    (hs : SmallOrbit.IsFrameShapeD D.form (D.componentFinset e) (D.projOrbit e a)) :
    ∃ m n ε δ c, 3 ≤ m ∧ 0 < n ∧ D.IsTypeD m n ε δ c := by
  obtain ⟨m, x, c, hm, ⟨hc, hxx, hxy, hX⟩, hΦ⟩ := hs
  have hxX : ∀ k, x k ∈ D.projOrbit e a := fun k => (hX _).2 ⟨k, Or.inl rfl⟩
  have hxspan : ∀ k, x k ∈ Submodule.span K (D.component e) := fun k =>
    D.mem_span_of_mem_orbit_proj he (D.mem_projOrbit.1 (hxX k)).2
  have hroot : ∀ v, SmallOrbit.IsFrameRoot x v → v ∈ D.even := fun v hv =>
    D.component_subset e (D.mem_componentFinset.1 ((hΦ v).2 hv))
  obtain ⟨i₀, hi₀⟩ := (hX _).1 (D.proj_mem_projOrbit ha e)
  have hform : ∀ i j, D.form (x i) (x j) = if i = j then c else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, hij, hxx]
    · rw [if_neg hij, hxy i j hij]
  obtain ⟨s₀, hs₀, hps₀⟩ : ∃ s₀ : K, IsSign s₀ ∧ D.proj e a = s₀ • x i₀ := by
    rcases hi₀ with hi₀ | hi₀
    · exact ⟨1, Or.inl rfl, by rw [hi₀, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [hi₀, neg_one_smul]⟩
  have hmem : ∀ i j, i ≠ j → ∀ s t : K, IsSign s → IsSign t → s • x i + t • x j ∈ D.even := by
    intro i j hij s t hs ht
    refine hroot _ ?_
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨i, j, hij, Or.inl (by rw [one_smul, one_smul])⟩
    · exact ⟨i, j, hij, Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg]))⟩
    · exact ⟨j, i, fun hji => hij hji.symm,
        Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg, add_comm]))⟩
    · exact ⟨i, j, hij, Or.inr (Or.inr (by rw [neg_one_smul, neg_one_smul, neg_add]))⟩
  have hPhi : ∀ v ∈ D.even, (∃ i, D.form v (x i) ≠ 0) →
      ∃ i j, ∃ s t : K, i ≠ j ∧ IsSign s ∧ IsSign t ∧ v = s • x i + t • x j := by
    intro v hv hvx
    obtain ⟨k, hk⟩ := hvx
    have hvc := D.mem_component_of_form_ne_zero_of_mem_span he hv (hxspan k) hk
    obtain ⟨i, j, hij, h3 | h3 | h3⟩ := (hΦ v).1 (D.mem_componentFinset.2 hvc)
    · exact ⟨i, j, 1, 1, hij, Or.inl rfl, Or.inl rfl, by rw [h3, one_smul, one_smul]⟩
    · exact ⟨i, j, 1, -1, hij, Or.inl rfl, Or.inr rfl,
        by rw [h3, one_smul, neg_one_smul, sub_eq_add_neg]⟩
    · exact ⟨i, j, -1, -1, hij, Or.inr rfl, Or.inr rfl,
        by rw [h3, neg_one_smul, neg_one_smul, neg_add]⟩
  have hax : ∀ i, D.form a (x i) = if i = i₀ then s₀ * c else 0 := by
    intro i
    rw [← D.form_proj_of_mem_span he a (hxspan i), hps₀, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hform]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi.symm]
    · rw [if_neg hi, if_neg fun hi' => hi hi'.symm, mul_zero]
  obtain ⟨n, δ, hn, hD⟩ := D.exists_isTypeD_of_frame h (by omega : 2 ≤ m) x c hc hform hmem hPhi
    ha i₀ s₀ hs₀ hax
  exact ⟨m, n, x, δ, c, hm, hn, hD⟩

/-- A component in which the orbit of the projection of an odd root is the set of vertices of a
cube: the roots are those of `F(4)`. -/
theorem exists_isTypeF_of_isCubeShape (h : ∀ a ∈ D.odd, D.form a a = 0) {a e : V}
    (ha : a ∈ D.odd) (he : e ∈ D.even)
    (hs : SmallOrbit.IsCubeShape D.form (D.componentFinset e) (D.projOrbit e a)) :
    ∃ d f s, D.IsTypeF d f s := by
  classical
  obtain ⟨f, s, hs0, hff, hfg, hX, hΦ⟩ := hs
  have hform : ∀ i j, D.form (f i) (f j) = if i = j then s else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, hij, hff]
    · rw [if_neg hij, hfg i j hij]
  have hfΦ : ∀ k, f k ∈ D.component e := by
    intro k
    refine D.mem_componentFinset.1 ((hΦ _).2 ⟨fun l => if l = k then 1 else 0, fun l => ?_,
      ⟨k + 1, ?_⟩, ⟨k, ?_⟩, ?_⟩)
    · by_cases hl : l = k
      · exact Or.inr (Or.inl (if_pos hl))
      · exact Or.inl (if_neg hl)
    · exact if_neg (by omega)
    · exact (if_pos rfl).trans_ne one_ne_zero
    · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hfspan : ∀ k, f k ∈ Submodule.span K (D.component e) := fun k =>
    Submodule.subset_span (hfΦ k)
  obtain ⟨u, hu, hpu⟩ := (hX _).1 (D.proj_mem_projOrbit ha e)
  have hPhi : ∀ v ∈ D.even, (∃ i, D.form v (f i) ≠ 0) →
      ∃ c : Fin 3 → K, (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ (∃ i, c i = 0) ∧ (∃ i, c i ≠ 0) ∧
        v = ∑ i, c i • f i := by
    intro v hv hvf
    obtain ⟨k, hk⟩ := hvf
    exact (hΦ v).1 (D.mem_componentFinset.2
      (D.mem_component_of_form_ne_zero_of_mem_span he hv (hfspan k) hk))
  have hae : ∀ k, 2 * D.form a (f k) = u k * s := by
    intro k
    rw [← D.form_proj_of_mem_span he a (hfspan k), ← smul_eq_mul, ← LinearMap.smul_apply,
      ← map_smul, hpu, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hform, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨d, hD⟩ := D.exists_isTypeF_of_cube h f s hs0 hform
    (fun c h1 h2 h3 =>
      D.component_subset e (D.mem_componentFinset.1 ((hΦ _).2 ⟨c, h1, h2, h3, rfl⟩)))
    hPhi ha u hu hae
  exact ⟨d, f, s, hD⟩

/-! ### The classification -/

/-- **Root data whose odd roots have length zero and lie in the span of the even roots.**  If a
root datum has an odd root, and every odd root has length zero and lies in the span of the even
roots, then the roots are those of `osp(2m | 2n)` with `m ≥ 2`, of `F(4)`, of `D(2, 1; α)`, or of
`sl(n + 1 | n + 1)` with `n ≥ 2`. -/
theorem exists_isType_of_forall_mem_span (hodd : D.odd.Nonempty)
    (h : ∀ a ∈ D.odd, D.form a a = 0) (hz : ∀ a ∈ D.odd, a ∈ Submodule.span K D.even) :
    (∃ m n ε δ c, 2 ≤ m ∧ 0 < n ∧ D.IsTypeD m n ε δ c) ∨ (∃ d e s, D.IsTypeF d e s) ∨
      (∃ x y z, D.IsTypeDTwoOne x y z) ∨ ∃ n ε δ c, 2 ≤ n ∧ D.IsTypeA n n ε δ c := by
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨ι, _, e, he, -, heven, -, horth, hoddX⟩ := D.exists_blocks h hz ha
  have hR := fun i => D.isRootSet_componentFinset (he i)
  have hS := fun i => D.isSmallOrbit_projOrbit (he i) ha (h a ha)
    (D.proj_ne_zero_of_mem_odd h ha (he i))
  have hshape := fun i => SmallOrbit.IsSmallOrbit.shape_of_minuscule (hR i) (hS i)
    fun y hy g hg => D.coef_projOrbit h (he i) hy hg
  by_cases hcase : ∃ i, SmallOrbit.IsFrameShapeD D.form (D.componentFinset (e i))
      (D.projOrbit (e i) a) ∨ SmallOrbit.IsCubeShape D.form (D.componentFinset (e i))
      (D.projOrbit (e i) a)
  · obtain ⟨i, hi | hi⟩ := hcase
    · obtain ⟨m, n, ε, δ, c, hm, hn, hD⟩ := D.exists_isTypeD_of_isFrameShapeD h ha (he i) hi
      exact Or.inl ⟨m, n, ε, δ, c, by omega, hn, hD⟩
    · exact Or.inr (Or.inl (D.exists_isTypeF_of_isCubeShape h ha (he i) hi))
  · rcases D.exists_isType_of_blocks h ⟨a, ha⟩
      (fun i => D.componentFinset (e i)) (fun i => D.projOrbit (e i) a) horth heven hoddX
      fun i => by
        rcases hshape i with h1 | h1 | h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact absurd ⟨i, Or.inl h1⟩ hcase
        · exact Or.inr (Or.inr h1)
        · exact absurd ⟨i, Or.inr h1⟩ hcase with ⟨n, ε, δ, c, hn, hD⟩ | hD | hA
    · exact Or.inl ⟨2, n, ε, δ, c, le_rfl, hn, hD⟩
    · exact Or.inr (Or.inr (Or.inl hD))
    · exact Or.inr (Or.inr (Or.inr hA))

end SuperRootDatum

end LieSuperalgebraB
