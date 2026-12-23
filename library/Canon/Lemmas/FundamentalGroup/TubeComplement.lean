/-
The fundamental group of the complement of a tube.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Topology.OpenUnionPathConnected

/-!
# The fundamental group of the complement of a tube

Let a simply connected space be the union of an open set `E` and of an open tube `P × D`, which
meets `E` in `P × A`.  A map on `E` that kills the loops of `A` kills the fundamental group of `E`.

## Main results

* `FundamentalGroup.map_eq_one_of_tube`: a map that kills the meridians of a tube kills the
  fundamental group of its complement.
-/

open Set Topology

namespace FundamentalGroup

variable {X Y P D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace D]

/-- Two factorisations of one map give one map of fundamental groups. -/
theorem mapOfEq_mapOfEq_eq {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    {f : C(X, Z)} {k : C(Z, Y)} {f' : C(X, Z')} {k' : C(Z', Y)} {x : X} {y : Y} {z : Z} {z' : Z'}
    (h : ∀ x, k (f x) = k' (f' x)) (hf : f x = z) (hk : k z = y) (hf' : f' x = z') (hk' : k' z' = y)
    (p : FundamentalGroup X x) :
    mapOfEq k hk (mapOfEq f hf p) = mapOfEq k' hk' (mapOfEq f' hf' p) := by
  subst hf hf' hk
  refine (DFunLike.congr_fun (mapOfEq_comp f k rfl rfl rfl) p).trans (Eq.trans ?_
    (DFunLike.congr_fun (mapOfEq_comp f' k' rfl hk' hk') p).symm)
  simp only [show k.comp f = k'.comp f' from ContinuousMap.ext h]

/-- A map on a product that is trivial on the loops of the second factor only sees the first
factor. -/
theorem mapOfEq_eq_of_forall_slice (q : C(P × D, Y)) (p : P) (d : D)
    (h : ∀ g : FundamentalGroup D d, map (q.comp (sliceRight p)) d g = 1) {y : Y}
    (hy : q (p, d) = y) (c : FundamentalGroup (P × D) (p, d)) :
    mapOfEq q hy c = mapOfEq ((q.comp (sliceLeft d)).comp ContinuousMap.fst) hy c := by
  subst hy
  refine (mapOfEq_rfl_apply q c).trans (Eq.trans ?_
    (mapOfEq_rfl_apply ((q.comp (sliceLeft d)).comp ContinuousMap.fst) (x := (p, d)) c).symm)
  let l : FundamentalGroup P p →* FundamentalGroup (P × D) (p, d) := map (sliceLeft d) p
  let r : FundamentalGroup D d →* FundamentalGroup (P × D) (p, d) := map (sliceRight p) d
  let s : FundamentalGroup P p →* FundamentalGroup Y (q (p, d)) := map (q.comp (sliceLeft d)) p
  let t : FundamentalGroup (P × D) (p, d) →* FundamentalGroup P p := map ContinuousMap.fst (p, d)
  obtain ⟨c₁, c₂, rfl⟩ : ∃ c₁ c₂, c = l c₁ * r c₂ := by
    refine ⟨(prodMulEquiv p d c).1, (prodMulEquiv p d c).2, (prodMulEquiv p d).injective ?_⟩
    rw [map_mul]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (prodMulEquiv_map_inl p d _)
      (prodMulEquiv_map_inr p d _)).symm
    simp
  have hr : t (r c₂) = 1 := congrArg Prod.fst (prodMulEquiv_map_inr p d c₂)
  have hl : t (l c₁) = c₁ := congrArg Prod.fst (prodMulEquiv_map_inl p d c₁)
  have h₂ : map q (p, d) (r c₂) = 1 := (map_comp_apply q (sliceRight p) d c₂).symm.trans (h c₂)
  have h₁ : map q (p, d) (l c₁) = s c₁ := (map_comp_apply q (sliceLeft d) p c₁).symm
  have h₃ : map q (p, d) (l c₁ * r c₂) = s (t (l c₁ * r c₂)) := by
    rw [map_mul, h₁, h₂, mul_one, map_mul t, hl, hr, mul_one]
  exact h₃.trans (map_comp_apply (q.comp (sliceLeft d)) ContinuousMap.fst (p, d) _).symm

/-- Let a map `j` and a map `r` agree over a product, up to the projection to one of its leaves.  If
`j` is trivial on the loops of the second factor, then `j` and `r` agree on the loops of the
product. -/
theorem map_eq_mapOfEq_of_forall_slice {E V W : Type*} [TopologicalSpace E] [TopologicalSpace V]
    [TopologicalSpace W] {l : C(W, E)} {l' : C(W, V)} {j : C(E, Y)} {r : C(V, Y)} {k : C(W, P × D)}
    {q : C(P × D, Y)} {p : P} {d : D} (h : ∀ g : FundamentalGroup D d,
      map (q.comp (sliceRight p)) d g = 1) (hj : ∀ w, j (l w) = q (k w))
    (hr : ∀ w, r (l' w) = q ((k w).1, d)) {w : W} (hk : k w = (p, d)) (hrj : r (l' w) = j (l w))
    (c : FundamentalGroup W w) : map j (l w) (map l w c) = mapOfEq r hrj (map l' w c) := by
  have h₀ : q (p, d) = j (l w) := by rw [hj, hk]
  have h₁ := mapOfEq_mapOfEq_eq hj rfl rfl hk h₀ c
  have h₂ := mapOfEq_mapOfEq_eq (k' := (q.comp (sliceLeft d)).comp ContinuousMap.fst) hr rfl hrj
    hk h₀ c
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply] at h₁
  rw [mapOfEq_rfl_apply] at h₂
  rw [h₁, h₂]
  exact mapOfEq_eq_of_forall_slice q p d h h₀ _

/-- The part of a tube over a path connected set is path connected. -/
theorem isPathConnected_inter_range [PathConnectedSpace P] {E : Set X} {h : C(P × D, X)} {A : Set D}
    (hA : IsPathConnected A) (hEA : ∀ p d, h (p, d) ∈ E ↔ d ∈ A) :
    IsPathConnected (E ∩ range h) := by
  have : E ∩ range h = h '' (univ ×ˢ A) := by
    ext y
    constructor
    · rintro ⟨hy, z, rfl⟩
      exact ⟨z, ⟨mem_univ _, (hEA _ _).1 hy⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hEA _ _).2 hz.2, z, rfl⟩
  rw [this]
  exact (isPathConnected_univ.prod hA).image h.continuous

/-- **The complement of a tube.**  Let the simply connected space `X` be the union of the open set
`E` and of an open tube `P × D`, which meets `E` in `P × A`.  A map from `E` to another space that
is trivial on the loops of one slice `p₀ × A` is trivial on all loops of `E`. -/
theorem map_eq_one_of_tube [SimplyConnectedSpace X] [PathConnectedSpace P] [PathConnectedSpace D]
    {E : Set X} (hE : IsOpen E) {h : C(P × D, X)} (hh : IsOpenEmbedding h)
    (hcover : E ∪ range h = univ) {A : Set D} (hA : IsPathConnected A)
    (hEA : ∀ p d, h (p, d) ∈ E ↔ d ∈ A) (j : C(E, Y)) (p₀ : P) {a₀ : D} (ha₀ : a₀ ∈ A)
    (hj : ∀ g : FundamentalGroup A ⟨a₀, ha₀⟩,
      map (j.comp ⟨fun a : A => ⟨h (p₀, a), (hEA _ _).2 a.2⟩, by fun_prop⟩) ⟨a₀, ha₀⟩ g = 1)
    (x : E) (g : FundamentalGroup E x) : map j x g = 1 := by
  have hEV : IsPathConnected (E ∩ range h) := isPathConnected_inter_range hA hEA
  have hEc : IsPathConnected E :=
    HandleCalculus.isPathConnected_left_of_union hE hh.isOpen_range hcover hEV
  have := isPathConnected_iff_pathConnectedSpace.1 hEc
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  -- the base point
  have hU : h (p₀, a₀) ∈ E := (hEA _ _).2 ha₀
  have hV : h (p₀, a₀) ∈ range h := mem_range_self _
  suffices H : map j ⟨h (p₀, a₀), hU⟩ = 1 by
    let p : Path (⟨h (p₀, a₀), hU⟩ : E) x := PathConnectedSpace.somePath _ x
    obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g
    rw [map_fundamentalGroupMulEquivOfPath, H, MonoidHom.one_apply, map_one]
  -- the tube without its core, and the retraction of the tube to one of its leaves
  let i : C(P × A, E) := ⟨fun z => ⟨h (z.1, z.2), (hEA _ _).2 z.2.2⟩, by fun_prop⟩
  let q : C(P × A, Y) := j.comp i
  let e : P × D ≃ₜ range h := hh.isEmbedding.toHomeomorph
  have he : ∀ z, e.symm ⟨h z, mem_range_self z⟩ = z := fun z => e.symm_apply_apply z
  let r : C(range h, Y) := (q.comp (sliceLeft ⟨a₀, ha₀⟩)).comp
    (ContinuousMap.fst.comp (e.symm : C(range h, P × D)))
  have hr : r ⟨h (p₀, a₀), hV⟩ = j ⟨h (p₀, a₀), hU⟩ := by
    change q ((e.symm ⟨h (p₀, a₀), hV⟩).1, ⟨a₀, ha₀⟩) = _
    rw [he]
    rfl
  have hmem : ∀ z : ↥(E ∩ range h), (e.symm ⟨z, z.2.2⟩).2 ∈ A := by
    rintro ⟨_, hz, y, rfl⟩
    rw [he]
    exact (hEA _ _).1 hz
  let k : C(↥(E ∩ range h), P × A) := ⟨fun z => ((e.symm ⟨z, z.2.2⟩).1, ⟨_, hmem z⟩), by fun_prop⟩
  have hk : k ⟨h (p₀, a₀), hU, hV⟩ = (p₀, ⟨a₀, ha₀⟩) := by
    have h₁ : e.symm ⟨h (p₀, a₀), hV⟩ = (p₀, a₀) := he _
    have h₂ := congrArg Prod.fst h₁
    have h₃ := congrArg Prod.snd h₁
    exact Prod.ext h₂ (Subtype.ext h₃)
  have hik : ∀ z, i (k z) = ⟨z, z.2.1⟩ := by
    rintro ⟨_, hz, y, rfl⟩
    exact Subtype.ext (congrArg h (he y))
  have hcompat : ∀ c : FundamentalGroup ↥(E ∩ range h) ⟨h (p₀, a₀), hU, hV⟩,
      map j ⟨h (p₀, a₀), hU⟩ (map (ContinuousMap.inclusion inter_subset_left) _ c) =
        mapOfEq r hr (map (ContinuousMap.inclusion inter_subset_right) _ c) := by
    intro c
    exact map_eq_mapOfEq_of_forall_slice (l := ContinuousMap.inclusion inter_subset_left)
      (l' := ContinuousMap.inclusion inter_subset_right) (q := q) hj
      (fun w => congrArg j (hik w).symm) (fun w => rfl) hk hr c
  have hVc : IsPathConnected (range h) := isPathConnected_range h.continuous
  obtain ⟨f, ⟨hf, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hE hh.isOpen_range hcover hEc
    hVc hEV hU hV (map j _) (mapOfEq r hr) hcompat
  rw [← hf]
  exact MonoidHom.ext fun c => (congrArg f (Subsingleton.elim _ _)).trans (map_one f)

end FundamentalGroup
