/-
Parallel sections of a flat structure given by local gauges exist along every path, and their
quotients depend on the homotopy class of the path alone.
-/
import Canon.Lemmas.Links2.LocalGauges.FlatSection
import Canon.Lemmas.Covering.LocalCocycleTransport

/-!
# Parallel sections along paths

The local gauges `g` of a flat structure give a local cocycle: the quotients `(g x)⁻¹ * g y` for
`y` near `x`.  Its covering space is the flat bundle, and the parallel sections along a path are
the lifts of the path.

* `Published2.LocalGauges.exists_isParallel`: along every path there is a parallel section.
* `Published2.LocalGauges.IsParallel.inv_mul_eq`: for homotopic paths and parallel sections `s`
  and `s'` along them, `(s 0)⁻¹ * s 1 = (s' 0)⁻¹ * s' 1`.
* `Published2.LocalGauges.IsParallel.inv_mul_trans`: for paths in a row the quotients multiply.
-/

open Filter Topology unitInterval

universe u v w

namespace Published2.LocalGauges

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The index of a member of the cover about a point. -/
noncomputable def indexAt (A : LocalGauges ι X G) (x : X) : ι := (A.exists_mem_baseSet x).choose

/-- The point lies in this member of the cover. -/
theorem mem_baseSet_indexAt (A : LocalGauges ι X G) (x : X) : x ∈ A.baseSet (A.indexAt x) :=
  (A.exists_mem_baseSet x).choose_spec

open Classical in
/-- The local cocycle of a flat structure: the quotient of the values at two nearby points of a
gauge near the first. -/
noncomputable def cocycle (A : LocalGauges ι X G) (x y : X) : G :=
  if h : y ∈ A.baseSet (A.indexAt x) then
    (A.gauge (A.indexAt x) ⟨x, A.mem_baseSet_indexAt x⟩)⁻¹ * A.gauge (A.indexAt x) ⟨y, h⟩ else 1

/-- Near a point the cocycle is the quotient of the values of any local gauge. -/
theorem eventually_cocycle_eq (A : LocalGauges ι X G) {i : ι} {x : X} (hx : x ∈ A.baseSet i) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ A.baseSet i,
      A.cocycle x y = (A.gauge i ⟨x, hx⟩)⁻¹ * A.gauge i ⟨y, hy⟩ := by
  have h := eventually_eq_of_isLocallyConstant
    ((A.isOpen_baseSet (A.indexAt x)).inter (A.isOpen_baseSet i))
    (A.isLocallyConstant (A.indexAt x) i) ⟨x, A.mem_baseSet_indexAt x, hx⟩
  filter_upwards [h] with y ⟨⟨hy, hy'⟩, e⟩
  refine ⟨hy', ?_⟩
  rw [cocycle, dif_pos hy]
  rw [mul_inv_eq_iff_eq_mul] at e
  rw [e, ← mul_assoc, inv_mul_cancel_left]

/-- The quotients of the gauges form a local cocycle. -/
theorem isLocalCocycle (A : LocalGauges ι X G) : IsLocalCocycle A.cocycle where
  self x := by rw [cocycle, dif_pos (A.mem_baseSet_indexAt x), inv_mul_cancel]
  trans x := by
    have hx := A.mem_baseSet_indexAt x
    filter_upwards [(A.isOpen_baseSet _).mem_nhds hx] with y hy
    filter_upwards [A.eventually_cocycle_eq hy] with z ⟨hz, e⟩
    rw [e, cocycle, cocycle, dif_pos hy, dif_pos hz, mul_assoc, mul_inv_cancel_left]

/-- A section along a path is parallel when it changes by the cocycle. -/
theorem isParallel_iff (A : LocalGauges ι X G) {x y : X} (γ : Path x y) (s : I → G) :
    A.IsParallel γ s ↔ ∀ t, ∀ᶠ t' in 𝓝 t, s t' = s t * A.cocycle (γ t) (γ t') := by
  constructor
  · intro h t
    have ht := A.mem_baseSet_indexAt (γ t)
    have h1 := eventually_eq_of_isLocallyConstant
      ((A.isOpen_baseSet (A.indexAt (γ t))).preimage γ.continuous) (h _) ⟨t, ht⟩
    filter_upwards [h1, (γ.continuous.tendsto t).eventually (A.eventually_cocycle_eq ht)]
      with t' ⟨h2, h3⟩ ⟨_, h4⟩
    change s t' * (A.gauge _ ⟨γ t', h2⟩)⁻¹ = s t * (A.gauge _ ⟨γ t, ht⟩)⁻¹ at h3
    rw [h4, ← mul_assoc, ← h3, inv_mul_cancel_right]
  · intro h
    refine (A.pullback γ.toContinuousMap).isFlatSection_of_eventually fun t => ?_
    have ht := A.mem_baseSet_indexAt (γ t)
    refine ⟨_, ht, ?_⟩
    filter_upwards [h t, (γ.continuous.tendsto t).eventually (A.eventually_cocycle_eq ht)]
      with t' h1 ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    change s t' * (A.gauge _ ⟨γ t', h2⟩)⁻¹ = s t * (A.gauge _ ⟨γ t, ht⟩)⁻¹
    rw [h1, h3, ← mul_assoc, mul_inv_cancel_right]

/-- Along every path there is a parallel section. -/
theorem exists_isParallel (A : LocalGauges ι X G) {x y : X} (γ : Path x y) :
    ∃ s : I → G, A.IsParallel γ s := by
  obtain ⟨ν, hν, -⟩ := A.isLocalCocycle.exists_follows γ.continuous (1 : G)
  refine ⟨fun t => (ν t)⁻¹, (A.isParallel_iff γ _).2 fun t => (hν t).mono fun t' h => ?_⟩
  rw [h, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]

/-- The quotient of the values of a parallel section at the ends of a path is given by the
monodromy of the covering space of the cocycle. -/
theorem IsParallel.inv_mul_eq_monodromy {A : LocalGauges ι X G} {x y : X} {γ : Path x y}
    {s : I → G} (hs : A.IsParallel γ s) : (s 0)⁻¹ * s 1 =
      (A.isLocalCocycle.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ)
        ⟨⟨x, 1⟩, rfl⟩).1.value := by
  have h1 := A.isLocalCocycle.monodromy_mk γ s ((A.isParallel_iff γ s).1 hs)
  have h2 := A.isLocalCocycle.monodromy_mul_left (Path.Homotopic.Quotient.mk γ) (s 0)
  rw [h1] at h2
  rw [show s 1 = s 0 * _ from h2, inv_mul_cancel_left]

/-- For homotopic paths and parallel sections along them, the quotients of the values at the two
ends agree. -/
theorem IsParallel.inv_mul_eq {A : LocalGauges ι X G} {x y : X} {γ γ' : Path x y}
    {s s' : I → G} (hs : A.IsParallel γ s) (hs' : A.IsParallel γ' s') (h : γ.Homotopic γ') :
    (s 0)⁻¹ * s 1 = (s' 0)⁻¹ * s' 1 := by
  rw [hs.inv_mul_eq_monodromy, hs'.inv_mul_eq_monodromy, Path.Homotopic.Quotient.eq.2 h]

/-- For two paths in a row, the quotients of the values of parallel sections multiply. -/
theorem IsParallel.inv_mul_trans {A : LocalGauges ι X G} {x y z : X} {γ : Path x y}
    {γ' : Path y z} {r s s' : I → G} (hr : A.IsParallel (γ.trans γ') r) (hs : A.IsParallel γ s)
    (hs' : A.IsParallel γ' s') : (r 0)⁻¹ * r 1 = (s 0)⁻¹ * s 1 * ((s' 0)⁻¹ * s' 1) := by
  rw [hr.inv_mul_eq_monodromy, hs.inv_mul_eq_monodromy, hs'.inv_mul_eq_monodromy,
    Path.Homotopic.Quotient.mk_trans, A.isLocalCocycle.isCoveringMap.monodromy_trans_apply]
  generalize A.isLocalCocycle.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ)
    ⟨⟨x, 1⟩, rfl⟩ = p
  obtain ⟨⟨q, g⟩, hq⟩ := p
  obtain rfl : q = y := hq
  exact A.isLocalCocycle.monodromy_mul_left _ g

end Published2.LocalGauges
