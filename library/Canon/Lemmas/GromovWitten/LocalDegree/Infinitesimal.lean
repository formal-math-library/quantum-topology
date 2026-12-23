/-
No variation of a function on a smooth curve fixes its critical values.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.Critical
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Variations that fix the critical values

Let `f` be a simple cover of the sphere by a smooth stable curve.  A function with the poles of `f`
at most that takes one value `a` at all critical points of `f` is constant: otherwise its difference
to `a` would have more zeros than poles.

## Main results

* `GromovWitten.connectedSpace_of_nodes_eq_zero`: smooth stable curves are connected.
* `GromovWitten.IsSimpleCover.eq_of_apply_crit`,
  `GromovWitten.IsSimpleCover.eq_of_apply_crit_curve`.
-/

open Set Metric Filter Topology Function
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n k : ℕ}
  {m : Fin n → X} {μ : Fin n → ℕ} {f u : X → ℂ} {c : Fin k → X}

/-- A function with poles at the marks is meromorphic. -/
theorem HasPolesLE.meromorphicOn (hu : HasPolesLE m μ u) :
    RiemannSurface.MeromorphicOn u univ := fun x _ => by
  by_cases hx : ∃ i, m i = x
  · obtain ⟨i, rfl⟩ := hx
    exact hu.meromorphicAt i
  · refine (analyticAt_chart (mem_chart_source ℂ x) ?_).meromorphicAt
    filter_upwards [(finite_range m).isClosed.isOpen_compl.mem_nhds fun ⟨i, hi⟩ => hx ⟨i, hi⟩]
      with y hy
    exact hu.mdifferentiableAt y fun i hi => hy ⟨i, hi⟩

/-- Constants do not matter for the poles. -/
theorem HasPolesLE.sub_const (hu : HasPolesLE m μ u) (a : ℂ) : HasPolesLE m μ fun x => u x - a where
  mdifferentiableAt x hx := (hu.mdifferentiableAt x hx).sub mdifferentiableAt_const
  meromorphicAt i := (hu.meromorphicAt i).sub (MeromorphicAt.const a _)
  le_order i := by
    have h := meromorphicOrderAt_add (hu.meromorphicAt i) (MeromorphicAt.const (-a) _)
    refine (le_min (hu.le_order i) ?_).trans (h.trans (le_of_eq ?_))
    · refine le_trans ?_ (analyticAt_const (v := -a)).meromorphicOrderAt_nonneg
      exact_mod_cast (by omega : -(μ i : ℤ) ≤ 0)
    · exact congrArg (meromorphicOrderAt · _) (funext fun w => (sub_eq_add_neg _ _).symm)

variable [CompactSpace X] [ConnectedSpace X]

/-- **No variation fixes the critical values**: a function with the poles of a simple cover at most
which takes one value at all its critical points is constant. -/
theorem IsSimpleCover.eq_of_apply_crit (h : IsSimpleCover m μ f c) (hm : Injective m)
    (hst : 2 < 2 * Surface.genus X + n) (hu : HasPolesLE m μ u) {a : ℂ} (ha : ∀ j, u (c j) = a)
    {x : X} (hx : ∀ i, m i ≠ x) : u x = a := by
  classical
  by_contra hxa
  have hv := hu.sub_const a
  set v : X → ℂ := fun y => u y - a
  have hvx : v x ≠ 0 := sub_ne_zero.2 hxa
  have hmer := hv.meromorphicOn
  have hana : ∀ y, (∀ i, m i ≠ y) → AnalyticAt ℂ (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    fun y hy => analyticAt_chart (mem_chart_source ℂ y) <| by
      filter_upwards [(finite_range m).isClosed.isOpen_compl.mem_nhds fun ⟨i, hi⟩ => hy i hi]
        with z hz
      exact hv.mdifferentiableAt z fun i hi => hz ⟨i, hi⟩
  have hvy : ∀ y, (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) = v y := fun y => by simp
  have hne : ∀ y, RiemannSurface.order v y ≠ ⊤ := fun y hy => by
    have h1 := order_eq_top_of_mem_connectedComponent hmer hy
      (PreconnectedSpace.connectedComponent_eq_univ y ▸ mem_univ x)
    have h2 : RiemannSurface.order v x = 0 := by
      have := hana x hx
      rw [RiemannSurface.order, this.meromorphicOrderAt_eq,
        this.analyticOrderAt_eq_zero.2 (by rwa [hvy])]
      rfl
    rw [h2] at h1
    exact WithTop.zero_ne_top h1
  have hsum := finsum_order_eq_zero hmer hne
  set T := (finite_setOf_order_ne_zero hmer hne).toFinset ∪
    (Finset.univ.image c ∪ Finset.univ.image m)
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun y hy => Finset.mem_coe.2 <|
    Finset.mem_union_left _ <| (Set.Finite.mem_toFinset _).2 fun h0 => hy (by simp [h0])] at hsum
  have hbound : ∀ y ∈ T, (if y ∈ Finset.univ.image c then (1 : ℤ) else 0) -
      ∑ i, (if m i = y then (μ i : ℤ) else 0) ≤ (RiemannSurface.order v y).untop₀ := by
    intro y _
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 (hne y)
    rw [← ho, WithTop.untop₀_coe]
    by_cases hy : ∃ i, m i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [if_neg fun hc => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hc
        exact h.mark_ne i j hj.symm,
        Finset.sum_eq_single i (fun j _ hj => if_neg fun he => hj (hm he))
          fun hi => absurd (Finset.mem_univ i) hi, if_pos rfl, zero_sub]
      have := hv.le_order i
      rw [← ho] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun hi => hy ⟨i, hi⟩, sub_zero]
      have ha' := hana y fun i hi => hy ⟨i, hi⟩
      have ho' := ho.trans ha'.meromorphicOrderAt_eq
      by_cases hyc : y ∈ Finset.univ.image c
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyc
        rw [if_pos hyc]
        have h0 := ha'.analyticOrderAt_ne_zero.2 (by rw [hvy]; exact sub_eq_zero.2 (ha j))
        revert ho' h0
        cases analyticOrderAt (v ∘ (chartAt ℂ (c j)).symm) (chartAt ℂ (c j) (c j)) with
        | top => simp
        | coe l =>
          rw [ENat.map_natCast]
          intro ho' h0
          have h1 : o = l := by exact_mod_cast ho'
          have h2 : l ≠ 0 := by exact_mod_cast h0
          omega
      · rw [if_neg hyc]
        have h0 : 0 ≤ RiemannSurface.order v y := ha'.meromorphicOrderAt_nonneg
        rw [← ho] at h0
        exact_mod_cast h0
  have hle := Finset.sum_le_sum hbound
  have hcT : Finset.univ.image c ⊆ T :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have hmT : ∀ i, m i ∈ T := fun i => Finset.mem_union_right _ <|
    Finset.mem_union_right _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hcT,
    Finset.sum_image fun i _ j _ hij => h.injective hij, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => (Finset.sum_ite_eq T (m i) _).trans (if_pos (hmT i))] at hle
  have hk := h.card_eq hm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib,
    nsmul_eq_mul, mul_one] at hle hk
  omega

variable {g : ℕ} {C : StableNodalCurve g n}

/-- A curve without nodes is connected, and its genus is the genus of its surface. -/
theorem connectedSpace_of_nodes_eq_zero (hC : C.nodes = 0) :
    ConnectedSpace C.carrier ∧ Surface.genus C.carrier = g := by
  obtain ⟨x⟩ := nonempty_carrier C
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  obtain ⟨h1, h2⟩ := genus_eq_of_component_closed C (x := x) fun z hz => by
    obtain ⟨k, -⟩ := hz
    exact isEmptyElim k
  refine ⟨connectedSpace_iff_univ.2 (h2 ▸ isConnected_connectedComponent), ?_⟩
  rw [hC, add_zero,
    genus_eq_of_homeomorph ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ C.carrier))] at h1
  exact h1.symm

/-- **No variation fixes the critical values** of a simple cover of a smooth stable curve. -/
theorem IsSimpleCover.eq_of_apply_crit_curve {f u : C.carrier → ℂ} {c : Fin k → C.carrier}
    (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0) (hu : HasPolesLE C.mark μ u) {a : ℂ}
    (ha : ∀ j, u (c j) = a) {x : C.carrier} (hx : ∀ i, C.mark i ≠ x) : u x = a := by
  have := C.compactSpace
  obtain ⟨hconn, hg⟩ := connectedSpace_of_nodes_eq_zero hC
  have h3 := three_le_genus_add_ncard C x
  have hK : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  rw [genus_eq_of_homeomorph ((Homeomorph.setCongr hK).trans (Homeomorph.Set.univ C.carrier)), hK,
    branchSet_eq_empty hC, union_empty, inter_univ, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective C.injective_mark, Nat.card_fin] at h3
  exact h.eq_of_apply_crit C.injective_mark h3 hu ha hx

end GromovWitten
