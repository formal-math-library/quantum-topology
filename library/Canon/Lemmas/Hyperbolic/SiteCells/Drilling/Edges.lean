/-
The tetrahedra on the boundary of the kept part of a drilling and the edges between them.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Mixed

/-!
# Boundary faces of the kept part

A tetrahedron is kept when its first site is outer. It is a boundary tetrahedron when also the
second site of its second vertex is not outer, so that its face opposite the first vertex
separates kept from other tetrahedra. Across each edge of such a face there is exactly one other
boundary face: for the edges at the second vertex by the two completions of a chain, for the edge
opposite to it because the mixed directions at the third vertex are two rays.

## Main results

* `Sites.Tetrahedron.exists_vertex_zero`, `Sites.Tetrahedron.vertex_one_eq`
* `Drilling.existsUnique_boundaryNeighbour`
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι}

namespace Tetrahedron

/-- The first vertex of a tetrahedron is a single site. -/
theorem exists_vertex_zero (C : S.Centres) (T : S.Tetrahedron) : ∃ a, T.vertex 0 = {a} := by
  obtain ⟨a, ha⟩ := (T.isCell_vertex 0).nonempty
  refine ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => by_contra fun hne => ?_⟩⟩
  have hlt := Submodule.finrank_lt_finrank_of_lt (C.cellSpace_lt (S.isCell_singleton a)
    (B := T.vertex 0) (Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 ha, fun h =>
      hne (Finset.mem_singleton.1 (h.symm ▸ hb : b ∈ ({a} : Finset ι)))⟩))
  have h4 := T.finrank_cellSpace C 0
  have h5 := (Submodule.finrank_le (S.cellSpace {a})).trans_eq finrank_space
  simp at h4
  omega

/-- A tetrahedron with its first vertex replaced by a site of its second. -/
def withFirst (T : S.Tetrahedron) (a : ι) (ha : a ∈ T.vertex 1) : S.Tetrahedron where
  vertex := Function.update T.vertex 0 {a}
  strictMono_vertex := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Fin.castSucc_zero, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 ha, fun h => ?_⟩
      have := T.one_lt_card_vertex (i := 1) (by decide)
      rw [show (Fin.succ (0 : Fin 3)) = (1 : Fin 4) from rfl] at h
      simp [← h] at this
    · rw [Function.update_of_ne (Fin.succ_ne_zero _),
        Function.update_of_ne (Fin.castSucc_ne_zero_iff.2 hi)]
      exact T.strictMono_vertex (Fin.castSucc_lt_succ)
  isCell_vertex i := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Function.update_self]
      exact S.isCell_singleton a
    · rw [Function.update_of_ne hi]
      exact T.isCell_vertex i

/-- The second vertex consists of the first site and the first site of the neighbour there. -/
theorem vertex_one_eq [DecidableEq ι] (C : S.Centres) (T : S.Tetrahedron) {a b : ι}
    (ha : T.vertex 0 = {a}) (hb : (neighbour C T 0).vertex 0 = {b}) : T.vertex 1 = {a, b} := by
  have hsub : ∀ {U : S.Tetrahedron} {c : ι}, U.vertex 0 = {c} → c ∈ U.vertex 1 := fun {U c} h =>
    Finset.singleton_subset_iff.1 (h ▸ (U.strictMono_vertex (show (0 : Fin 4) < 1 by decide)).le)
  refine Finset.Subset.antisymm (fun c hc => ?_) (Finset.insert_subset (hsub ha)
    (Finset.singleton_subset_iff.2 (neighbour_vertex C T (i := 0) (j := 1) (by decide) ▸ hsub hb)))
  have hU : (T.withFirst c hc).vertex 0 = {c} := by simp [withFirst]
  by_cases h : T.withFirst c hc = T
  · simp [Finset.singleton_injective (ha.symm.trans (h ▸ hU))]
  · have := eq_neighbour C h fun j hj => Function.update_of_ne hj _ _
    simp [Finset.singleton_injective (hb.symm.trans (this ▸ hU))]

end Tetrahedron

open Tetrahedron

namespace Action.Drilling

variable {G : Type*} [Group G] [MulAction G ι] {ρ : S.Action G} (D : Drilling ρ) (C : S.Centres)

/-- The first site of the tetrahedron is outer. -/
def IsKeptFlag (T : S.Tetrahedron) : Prop := ∃ a ∈ D.outer, T.vertex 0 = {a}

/-- The tetrahedron is kept and its second vertex is mixed. -/
def IsBoundaryFlag (T : S.Tetrahedron) : Prop := D.IsKeptFlag T ∧ D.IsMixed (T.vertex 1)

/-- A kept tetrahedron is a boundary one exactly when its neighbour opposite to the first vertex
is not kept. -/
theorem isBoundaryFlag_iff {T : S.Tetrahedron} :
    D.IsBoundaryFlag T ↔ D.IsKeptFlag T ∧ ¬ D.IsKeptFlag (neighbour C T 0) := by
  classical
  refine and_congr_right fun ⟨a, hao, ha⟩ => ?_
  obtain ⟨b, hb⟩ := exists_vertex_zero C (neighbour C T 0)
  rw [vertex_one_eq C T ha hb]
  refine ⟨fun ⟨_, w, hw, hwo⟩ ⟨b', hbo, hb'⟩ => ?_, fun h =>
    ⟨⟨a, Finset.mem_insert_self _ _, hao⟩, b, by simp, fun hbo => h ⟨b, hbo, hb⟩⟩⟩
  obtain rfl : b = b' := Finset.singleton_injective (hb.symm.trans hb')
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact hwo hao
  · exact hwo (Finset.mem_singleton.1 hw ▸ hbo)

include C in
/-- The first vertex of a boundary tetrahedron is determined by the second. -/
theorem vertex_zero_eq_of_vertex_one_eq {T T' : S.Tetrahedron} (hT : D.IsBoundaryFlag T)
    (hT' : D.IsBoundaryFlag T') (h : T'.vertex 1 = T.vertex 1) : T'.vertex 0 = T.vertex 0 := by
  classical
  obtain ⟨⟨a, hao, ha⟩, -⟩ := id hT
  obtain ⟨⟨a', hao', ha'⟩, -⟩ := hT'
  obtain ⟨b, hb⟩ := exists_vertex_zero C (neighbour C T 0)
  have hnb := ((D.isBoundaryFlag_iff C).1 hT).2
  have hmem : a' ∈ T.vertex 1 :=
    h ▸ Finset.singleton_subset_iff.1
      (ha' ▸ (T'.strictMono_vertex (show (0 : Fin 4) < 1 by decide)).le)
  rw [vertex_one_eq C T ha hb, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  exacts [ha'.trans ha.symm, absurd ⟨_, hao', hb⟩ hnb]

/-- The least members among the third vertex in the direction of the centre of the second are the
members of the second. -/
theorem minAt_vertex_two (T : S.Tetrahedron) :
    S.minAt (T.vertex 2) (C.centre (T.vertex 1)) = T.vertex 1 := by
  have hsub : T.vertex 1 ⊆ T.vertex 2 :=
    (T.strictMono_vertex (show (1 : Fin 4) < 2 by decide)).le
  obtain ⟨a, ha⟩ := (T.isCell_vertex 1).nonempty
  ext t
  refine ⟨fun ht => by_contra fun hn => ?_, fun ht => S.mem_minAt.2
    ⟨hsub ht, fun b _ => C.value_centre_le (T.isCell_vertex 1) ht b⟩⟩
  exact ((S.mem_minAt.1 ht).2 a (hsub ha)).not_gt (C.value_centre_lt (T.isCell_vertex 1) ha hn)

/-- A mixed second vertex makes the third mixed. -/
theorem IsBoundaryFlag.isMixed_two {D : Drilling ρ} {T : S.Tetrahedron}
    (h : D.IsBoundaryFlag T) : D.IsMixed (T.vertex 2) :=
  let ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := h.2
  have hsub : T.vertex 1 ⊆ T.vertex 2 :=
    (T.strictMono_vertex (show (1 : Fin 4) < 2 by decide)).le
  ⟨⟨q, hsub hq, hqo⟩, w, hsub hw, hwo⟩

/-- A functional on directions that vanishes exactly on agreement plus the line away from the
axis, at a boundary tetrahedron's third vertex. -/
theorem exists_functional {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) :
    ∃ φ : Space →ₗ[ℝ] ℝ, LinearMap.ker φ =
      S.cellSpace (T.vertex 2) ⊔ Submodule.span ℝ {D.away C (T.vertex 2)} ∧
      φ (C.centre (T.vertex 1)) ≠ 0 := by
  have hA := T.isCell_vertex 2
  have hm := hT.isMixed_two
  have hnot := D.away_notMem_cellSpace C hA hm
  set W := S.cellSpace (T.vertex 2) ⊔ Submodule.span ℝ {D.away C (T.vertex 2)} with hWdef
  have hlt : S.cellSpace (T.vertex 2) < W := lt_of_le_of_ne le_sup_left fun h => hnot
    (h.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have h2 : Module.finrank ℝ (S.cellSpace (T.vertex 2)) = 2 := T.finrank_cellSpace C 2
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : Module.finrank ℝ W ≤ 3 := by
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq (S.cellSpace (T.vertex 2))
      (Submodule.span ℝ {D.away C (T.vertex 2)})
    have e2 : Module.finrank ℝ (Submodule.span ℝ ({D.away C (T.vertex 2)} : Set Space)) ≤ 1 := by
      simpa using finrank_span_le_card ({D.away C (T.vertex 2)} : Set Space) (R := ℝ)
    rw [hWdef]
    omega
  obtain ⟨φ, hφ0, hφ⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun h => by
    rw [h, finrank_top, finrank_space] at hle
    omega)
  have hker : LinearMap.ker φ = W := (Submodule.eq_of_le_of_finrank_le hφ (by
    have := Submodule.finrank_lt (s := LinearMap.ker φ) fun h => hφ0 (LinearMap.ker_eq_top.1 h)
    rw [finrank_space] at this
    omega)).symm
  refine ⟨φ, hker, fun h0 => ?_⟩
  obtain ⟨e, he, n, hn, hen⟩ :=
    Submodule.mem_sup.1 (show C.centre (T.vertex 1) ∈ W from hker ▸ LinearMap.mem_ker.2 h0)
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hn
  have hz : S.minAt (T.vertex 2) 0 = T.vertex 2 := S.minAt_eq_self_iff.2 (Submodule.zero_mem _)
  have hmem := D.mem_cellSpace_of_isMixed_minAt C hA hm (ξ := 0) (η := C.centre (T.vertex 1))
    (by rwa [hz]) (by rw [minAt_vertex_two]; exact hT.2) he (by rw [sub_zero, hen])
  rw [sub_zero] at hmem
  exact (T.strictMono_vertex (show (1 : Fin 4) < 2 by decide)).ne
    ((minAt_vertex_two C T).symm.trans (S.minAt_eq_self_iff.2 hmem))

include C in
/-- **The partner across an edge of a boundary face exists and is unique.** -/
theorem existsUnique_boundaryNeighbour {T : S.Tetrahedron} (hT : D.IsBoundaryFlag T) {i : Fin 4}
    (hi : i ≠ 0) :
    ∃! T' : S.Tetrahedron, D.IsBoundaryFlag T' ∧ T' ≠ T ∧
      ∀ j, j ≠ 0 → j ≠ i → T'.vertex j = T.vertex j := by
  rcases eq_or_ne i 1 with rfl | hi1
  swap
  · have h1 : (neighbour C T i).vertex 1 = T.vertex 1 := neighbour_vertex C T (Ne.symm hi1)
    refine ⟨neighbour C T i, ⟨⟨?_, ?_⟩, neighbour_ne C T i, fun j _ hj => neighbour_vertex C T hj⟩,
      fun T' ⟨hT', hne, h⟩ => eq_neighbour C hne fun j hj => ?_⟩
    · obtain ⟨a, hao, ha⟩ := hT.1
      exact ⟨a, hao, (neighbour_vertex C T (Ne.symm hi)).trans ha⟩
    · rw [h1]
      exact hT.2
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact D.vertex_zero_eq_of_vertex_one_eq C hT hT' (h 1 (by decide) (Ne.symm hi1))
      · exact h j hj0 hj
  -- the mixed directions at the third vertex are two rays, one on each side
  have hA := T.isCell_vertex 2
  have hm := hT.isMixed_two
  obtain ⟨φ, hker, hφ⟩ := D.exists_functional C hT
  set ξ := C.centre (T.vertex 1)
  have hside : ∀ {η η' : Space}, D.IsMixed (S.minAt (T.vertex 2) η) →
      D.IsMixed (S.minAt (T.vertex 2) η') → 0 < φ η * φ η' →
      S.minAt (T.vertex 2) η' = S.minAt (T.vertex 2) η := by
    intro η η' hη hη' hpos
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hpos.ne'
    set r := φ η' / φ η with hr
    have hr0 : 0 < r := by
      rw [hr, show φ η' / φ η = φ η * φ η' / φ η ^ 2 by field_simp]
      positivity
    have hmem : η' - r • η ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ h1, sub_self]
    rw [hker] at hmem
    obtain ⟨e, he, n, hn, hen⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hn
    rw [← S.minAt_smul hr0 (ξ := η)] at hη ⊢
    exact S.minAt_congr (D.mem_cellSpace_of_isMixed_minAt C hA hm hη hη' he hen.symm)
  have hsign : ∀ {T' : S.Tetrahedron}, D.IsBoundaryFlag T' → T'.vertex 2 = T.vertex 2 →
      φ (C.centre (T'.vertex 1)) ≠ 0 ∧ D.IsMixed (S.minAt (T.vertex 2) (C.centre (T'.vertex 1))) ∧
        S.minAt (T.vertex 2) (C.centre (T'.vertex 1)) = T'.vertex 1 := by
    intro T' hT' h2
    obtain ⟨φ', hker', hφ'⟩ := D.exists_functional C hT'
    refine ⟨fun h0 => hφ' ?_, by rw [← h2, minAt_vertex_two]; exact hT'.2,
      by rw [← h2, minAt_vertex_two]⟩
    have : C.centre (T'.vertex 1) ∈ LinearMap.ker φ := LinearMap.mem_ker.2 h0
    rwa [hker, ← h2, ← hker', LinearMap.mem_ker] at this
  obtain ⟨s, hs⟩ := D.exists_isMixed_minAt C hA hm (-ξ)
  set η := -ξ + s • D.away C (T.vertex 2)
  have hφη : φ η = -φ ξ := by
    have : φ (D.away C (T.vertex 2)) = 0 := LinearMap.mem_ker.1
      (hker.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    simp [η, this]
  set B := S.minAt (T.vertex 2) η
  have hBA : B ⊂ T.vertex 2 := Finset.ssubset_iff_subset_ne.2 ⟨S.minAt_subset _ _, fun he => by
    have hη : η ∈ LinearMap.ker φ := hker.symm ▸ Submodule.mem_sup_left (S.minAt_eq_self_iff.1 he)
    rw [LinearMap.mem_ker, hφη, neg_eq_zero] at hη
    exact hφ hη⟩
  obtain ⟨⟨q, hqB, hqo⟩, w, hwB, hwo⟩ := id hs
  let T₁ : S.Tetrahedron :=
    { vertex := ![{q}, B, T.vertex 2, T.vertex 3]
      strictMono_vertex := by
        refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
        fin_cases j
        · exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hqB, fun h =>
            hwo (Finset.mem_singleton.1
            ((show ({q} : Finset ι) = B from h).symm ▸ hwB : w ∈ ({q} : Finset ι)) ▸ hqo)⟩
        · exact hBA
        · exact T.strictMono_vertex (show (2 : Fin 4) < 3 by decide)
      isCell_vertex := fun j => by
        fin_cases j
        exacts [S.isCell_singleton q, S.isCell_minAt C hA hm.one_lt_card η, hA, T.isCell_vertex 3] }
  have hT₁ : D.IsBoundaryFlag T₁ := ⟨⟨q, hqo, rfl⟩, hs⟩
  have hB : B ≠ T.vertex 1 := fun he => by
    -- otherwise both directions have the same least members, on opposite sides
    have h3 : Module.finrank ℝ (S.cellSpace (T.vertex 1)) = 3 := T.finrank_cellSpace C 1
    have hξmem : ξ ∈ S.cellSpace (T.vertex 1) := C.centre_mem_cellSpace (T.isCell_vertex 1)
    have hηmem : η ∈ S.cellSpace (T.vertex 1) := S.mem_cellSpace.2 fun a ha b hb => by
      rw [← he] at ha hb
      exact le_antisymm ((S.mem_minAt.1 ha).2 b (hBA.subset hb))
        ((S.mem_minAt.1 hb).2 a (hBA.subset ha))
    have hξE : ξ ∉ S.cellSpace (T.vertex 2) := fun h =>
      hφ (LinearMap.mem_ker.1 (hker.symm ▸ Submodule.mem_sup_left h))
    have hsub : S.cellSpace (T.vertex 2) ⊔ Submodule.span ℝ {ξ} = S.cellSpace (T.vertex 1) := by
      refine Submodule.eq_of_le_of_finrank_le (sup_le (fun x hx => S.mem_cellSpace.2
        fun a ha b hb => S.mem_cellSpace.1 hx a (he ▸ hBA.subset <| he.symm ▸ ha) b
          (hBA.subset <| he.symm ▸ hb)) ((Submodule.span_singleton_le_iff_mem _ _).2 hξmem)) ?_
      have hlt : S.cellSpace (T.vertex 2) < S.cellSpace (T.vertex 2) ⊔ Submodule.span ℝ {ξ} :=
        lt_of_le_of_ne le_sup_left fun h => hξE
          (h.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      have h2 : Module.finrank ℝ (S.cellSpace (T.vertex 2)) = 2 := T.finrank_cellSpace C 2
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨e, heE, n, hn, hen⟩ :=
      Submodule.mem_sup.1 (show η ∈ S.cellSpace (T.vertex 2) ⊔ Submodule.span ℝ {ξ} from
        hsub.symm ▸ hηmem)
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hn
    have he0 : φ e = 0 := LinearMap.mem_ker.1 (hker.symm ▸ Submodule.mem_sup_left heE)
    have hμ : μ = -1 := by
      have := congrArg φ hen
      rw [map_add, he0, zero_add, map_smul, smul_eq_mul, hφη] at this
      exact mul_right_cancel₀ hφ (by rw [this]; ring)
    obtain ⟨t, ht, htn⟩ := Finset.exists_of_ssubset hBA
    obtain ⟨a, ha⟩ := (T.isCell_vertex 1).nonempty
    have h1 := C.value_centre_lt (T.isCell_vertex 1) ha (fun h => htn (he.symm ▸ h))
    have h2 := (S.mem_minAt.1 (show a ∈ B from he.symm ▸ ha)).2 t ht
    have h4 := S.mem_cellSpace.1 heE a (hBA.subset (he.symm ▸ ha)) t ht
    rw [hμ] at hen
    simp only [value, ← hen, map_add, map_smul, smul_eq_mul] at h1 h2 h4
    linarith
  refine ⟨T₁, ⟨hT₁, fun h => hB (congrArg (fun U : S.Tetrahedron => U.vertex 1) h),
      fun j h0 h1 => ?_⟩,
    fun T' ⟨hT', hne, h⟩ => ?_⟩
  · fin_cases j <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl
  have h2 := h 2 (by decide) (by decide)
  obtain ⟨hne0, hmix, heq⟩ := hsign hT' h2
  have hagree : T'.vertex 1 = B := by
    rcases lt_or_gt_of_ne (mul_ne_zero hφ hne0) with hlt | hgt
    · rw [← heq]
      refine hside hs hmix ?_
      rw [hφη]
      linarith
    · refine absurd (Flag.ext (funext fun j => ?_)) hne
      have h1 : T'.vertex 1 = T.vertex 1 := by
        rw [← heq, hside (by rw [minAt_vertex_two]; exact hT.2) hmix hgt, minAt_vertex_two]
      fin_cases j
      exacts [D.vertex_zero_eq_of_vertex_one_eq C hT hT' h1, h1, h2,
        h 3 (by decide) (by decide)]
  refine Flag.ext (funext fun j => ?_)
  fin_cases j
  exacts [D.vertex_zero_eq_of_vertex_one_eq C hT₁ hT' hagree, hagree, h2,
    h 3 (by decide) (by decide)]

end Action.Drilling

end Hyperbolic.SiteCells.Sites
