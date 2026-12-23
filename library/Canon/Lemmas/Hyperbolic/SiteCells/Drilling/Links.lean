/-
Tetrahedra of the kept part of a drilling at a common point are linked.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Edges
import Canon.Lemmas.Hyperbolic.SiteCells.Linked

/-!
# Links in the kept part

Kept tetrahedra at a common point are joined through kept ones, except that at a point with both
kinds of minimisers the chain may have to run along the boundary. The boundary faces at such a
point are joined: seen along the direction away from the axis they cover a neighbourhood once, and
a segment in general position passes from each face to the next across an edge.

## Main results

* `Drilling.reflTransGen_boundaryStep`: boundary faces at a point are joined across edges.
* `Drilling.reflTransGen_step`: kept tetrahedra at a point are joined.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι}

open Centres

namespace Tetrahedron

/-- A vertex that is a cell of another tetrahedron is its vertex with that number. -/
theorem vertex_eq_of_mem_cells (C : S.Centres) {T T' : S.Tetrahedron} {j : Fin 4}
    (h : T.vertex j ∈ T'.cells) : T'.vertex j = T.vertex j := by
  obtain ⟨l, hl⟩ := T'.mem_cells.1 h
  have e := T'.finrank_cellSpace C l
  rw [hl, T.finrank_cellSpace C j] at e
  obtain rfl : j = l := Fin.ext (by omega)
  exact hl

/-- Finitely many tetrahedra contain the chain of a point. -/
theorem finite_setOf_subset_cells (C : S.Centres) {σ : Finset (Finset ι)} {w : Finset ι → ℝ}
    {y : Space} (hr : C.IsRep σ w y) (hy : y ∈ future) :
    {U : S.Tetrahedron | σ ⊆ U.cells}.Finite := by
  classical
  obtain ⟨𝒮, h𝒮, hev⟩ := exists_finite_eventually_mem C hy
  refine Finite.of_finite_image (f := Tetrahedron.cells) (h𝒮.subset ?_)
    fun _ _ _ _ => eq_of_cells_eq C
  rintro _ ⟨U, hU, rfl⟩
  have hyU : y ∈ C.coneOn U.cells := ⟨fun A => if A ∈ σ then w A else 0, fun A _ => by
      dsimp only
      split_ifs with h
      exacts [(hr.pos A h).le, le_rfl], by
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hU]
      exact hr.sum_eq⟩
  obtain ⟨x, hx, u, hu, rfl⟩ := exists_positive_mem C U hyU hev
  obtain ⟨-, w', hw'⟩ := U.isRep_positive C hu
  exact hx _ _ hw'

end Tetrahedron

namespace Action.Drilling

open Tetrahedron

variable {G : Type*} [Group G] [MulAction G ι] {ρ : S.Action G} (D : Drilling ρ) (C : S.Centres)

/-- A step between two kept tetrahedra at a chain. -/
def KeptStep (σ : Finset (Finset ι)) (U V : S.Tetrahedron) : Prop :=
  D.IsKeptFlag U ∧ D.IsKeptFlag V ∧ Adjacent σ U V

/-- A step between two boundary faces at a chain with a common edge. -/
def BoundaryStep (σ : Finset (Finset ι)) (U V : S.Tetrahedron) : Prop :=
  D.IsBoundaryFlag U ∧ D.IsBoundaryFlag V ∧ σ ⊆ U.cells ∧ σ ⊆ V.cells ∧
    ∃ i, i ≠ 0 ∧ ∀ j, j ≠ 0 → j ≠ i → V.vertex j = U.vertex j

/-- A step in the kept part at a chain. -/
def Step (σ : Finset (Finset ι)) (U V : S.Tetrahedron) : Prop :=
  D.KeptStep σ U V ∨ D.BoundaryStep σ U V

/-- A step between kept tetrahedra is symmetric. -/
theorem KeptStep.symm {D : Drilling ρ} {σ : Finset (Finset ι)} {U V : S.Tetrahedron}
    (h : D.KeptStep σ U V) : D.KeptStep σ V U :=
  let ⟨h1, h2, h3, h4, i, hi⟩ := h
  ⟨h2, h1, h4, h3, i, fun j hj => (hi j hj).symm⟩

/-- A set containing a mixed one is mixed. -/
theorem IsMixed.mono {D : Drilling ρ} {A B : Finset ι} (h : D.IsMixed A) (hAB : A ⊆ B) :
    D.IsMixed B :=
  let ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := h
  ⟨⟨q, hAB hq, hqo⟩, w, hAB hw, hwo⟩

/-- A tetrahedron at a chain whose least member has only outer sites is kept. -/
theorem isKeptFlag_of_subset {σ : Finset (Finset ι)} (C : S.Centres) {T : S.Tetrahedron}
    (h : σ ⊆ T.cells) {A : Finset ι} (hA : A ∈ σ) (hout : ∀ a ∈ A, a ∈ D.outer) :
    D.IsKeptFlag T := by
  obtain ⟨a, ha⟩ := exists_vertex_zero C T
  obtain ⟨l, rfl⟩ := T.mem_cells.1 (h hA)
  exact ⟨a, hout a (Finset.singleton_subset_iff.1
    (ha ▸ T.strictMono_vertex.monotone (Fin.zero_le l))), ha⟩

include C in
/-- **A chain with a mixed least member lies in a boundary tetrahedron.** -/
theorem exists_isBoundaryFlag_of_chain {τ : Finset (Finset ι)} (hτ : IsChainOfCells S τ)
    {A : Finset ι} (hA : A ∈ τ) (hle : ∀ B ∈ τ, A ⊆ B) (hm : D.IsMixed A) :
    ∃ U : S.Tetrahedron, D.IsBoundaryFlag U ∧ τ ⊆ U.cells := by
  classical
  obtain ⟨B, hBA, hB, hBm, h3⟩ := D.exists_isMixed_subset_finrank C (hτ.isCell A hA) hm
  obtain ⟨⟨q, hq, hqo⟩, -⟩ := id hBm
  have hqB : ∀ X ∈ insert B τ, ({q} : Finset ι) ⊆ X := fun X hX => by
    rcases Finset.mem_insert.1 hX with rfl | hX
    exacts [Finset.singleton_subset_iff.2 hq,
      Finset.singleton_subset_iff.2 (hle X hX (hBA hq))]
  have hchain : IsChainOfCells S (insert {q} (insert B τ)) := by
    refine ⟨Finset.insert_nonempty _ _, fun X hX => ?_, fun X hX Y hY => ?_⟩
    · rcases Finset.mem_insert.1 hX with rfl | hX
      · exact S.isCell_singleton q
      rcases Finset.mem_insert.1 hX with rfl | hX
      exacts [hB, hτ.isCell X hX]
    rcases Finset.mem_insert.1 hX with rfl | hX
    · rcases Finset.mem_insert.1 hY with rfl | hY
      exacts [Or.inl subset_rfl, Or.inl (hqB Y hY)]
    rcases Finset.mem_insert.1 hY with rfl | hY
    · exact Or.inr (hqB X hX)
    rcases Finset.mem_insert.1 hX with hX | hX <;> rcases Finset.mem_insert.1 hY with hY | hY
    exacts [Or.inl (hX.trans hY.symm).subset, Or.inl (hX ▸ hBA.trans (hle Y hY)),
      Or.inr (hY ▸ hBA.trans (hle X hX)), hτ.chain X hX Y hY]
  obtain ⟨U, hU⟩ := exists_tetrahedron_range_supset C hchain
  obtain ⟨l, hl⟩ := U.mem_cells.1 (hU (Finset.mem_insert_of_mem (Finset.mem_insert_self B τ)))
  obtain ⟨l', hl'⟩ := U.mem_cells.1 (hU (Finset.mem_insert_self {q} _))
  have hl0 : l' = 0 := by
    by_contra hne
    simpa [hl'] using U.one_lt_card_vertex hne
  have hl1 : l = 1 := by
    have e := U.finrank_cellSpace C l
    rw [hl, h3] at e
    exact Fin.ext (show (l : ℕ) = 1 by omega)
  subst hl0 hl1
  exact ⟨U, ⟨⟨q, hqo, hl'⟩, hl ▸ hBm⟩, fun X hX =>
    hU (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hX))⟩

include C in
/-- A linked tetrahedron is reached through kept ones, or a boundary one is. -/
theorem exit_of_linked {σ : Finset (Finset ι)} {T T' : S.Tetrahedron} (hT : D.IsKeptFlag T)
    (h : Linked σ T T') :
    (D.IsKeptFlag T' ∧ Relation.ReflTransGen (D.KeptStep σ) T T') ∨
      ∃ U, Relation.ReflTransGen (D.KeptStep σ) T U ∧ D.IsBoundaryFlag U ∧ σ ⊆ U.cells := by
  induction h with
  | refl => exact .inl ⟨hT, .refl⟩
  | @tail U V _ hUV ih =>
    rcases ih with ⟨hU, hp⟩ | h
    swap
    · exact .inr h
    by_cases hV : D.IsKeptFlag V
    · exact .inl ⟨hV, hp.tail ⟨hU, hV, hUV⟩⟩
    obtain ⟨hσ, -, i, hi⟩ := hUV
    refine .inr ⟨U, hp, (D.isBoundaryFlag_iff C).2 ⟨hU, ?_⟩, hσ⟩
    obtain ⟨a, hao, ha⟩ := hU
    obtain rfl : i = 0 := by_contra fun h0 => hV ⟨a, hao, (hi 0 (Ne.symm h0)).trans ha⟩
    rwa [← eq_neighbour C (fun e : V = U => hV (e ▸ ⟨a, hao, ha⟩)) hi]

section Boundary

variable {A : Finset ι} (hA : S.IsCell A) (hm : D.IsMixed A)

include hA hm in
/-- Small directions are moved only a little along the line away from the axis to a mixed set of
least members. -/
theorem eventually_abs_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : Space in 𝓝 0, ∀ t : ℝ, D.IsMixed (S.minAt A (η + t • D.away C A)) → |t| < ε := by
  classical
  let P := (A.filter (· ∈ D.outer)) ×ˢ (A.filter (· ∉ D.outer))
  have hgap : ∀ x ∈ P, 0 < S.value x.2 (D.away C A) - S.value x.1 (D.away C A) := fun x hx => by
    simp only [P, Finset.mem_product, Finset.mem_filter] at hx
    exact sub_pos.2 (D.value_away_lt C hA hm hx.1.1 hx.1.2 hx.2.1 hx.2.2)
  have h : ∀ x ∈ P, ∀ᶠ η : Space in 𝓝 0, |S.value x.1 η - S.value x.2 η| <
      ε * (S.value x.2 (D.away C A) - S.value x.1 (D.away C A)) := fun x hx =>
    ((((continuous_polar _).sub (continuous_polar _)).abs).continuousAt).eventually_lt_const
      (by simpa using mul_pos hε (hgap x hx))
  filter_upwards [(Finset.eventually_all P).2 h] with η hη t ht
  obtain ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := ht
  obtain ⟨hqA, hqle⟩ := S.mem_minAt.1 hq
  obtain ⟨hwA, hwle⟩ := S.mem_minAt.1 hw
  have he := le_antisymm (hqle w hwA) (hwle q hqA)
  simp only [map_add, map_smul, smul_eq_mul] at he
  have hx : (q, w) ∈ P := by simp [P, hqA, hqo, hwA, hwo]
  have hd : S.value q η - S.value w η =
      t * (S.value w (D.away C A) - S.value q (D.away C A)) := by linarith
  have hlt := hη _ hx
  simp only [hd, abs_mul, abs_of_pos (hgap _ hx)] at hlt
  exact lt_of_mul_lt_mul_right hlt (hgap _ hx).le

end Boundary

include C in
/-- **Boundary faces at a point are joined across edges.** -/
theorem reflTransGen_boundaryStep {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (hr : C.IsRep σ w y) (hy : y ∈ future) (hk : D.IsKept y) (hd : D.IsDeep y)
    {T T' : S.Tetrahedron} (hT : D.IsBoundaryFlag T) (hσT : σ ⊆ T.cells)
    (hT' : D.IsBoundaryFlag T') (hσT' : σ ⊆ T'.cells) :
    Relation.ReflTransGen (D.BoundaryStep σ) T T' := by
  classical
  set A := S.minimisers y with hAdef
  have hA : S.IsCell A := S.isCell_minimisers hy
  have hm : D.IsMixed A := D.isMixed_minimisers hy hk hd
  set N := D.away C A
  have hN : N ∉ S.cellSpace A := D.away_notMem_cellSpace C hA hm
  obtain ⟨A', hA', hle⟩ := exists_least hr.nonempty hr.chain
  obtain rfl : A' = A := (hr.minimisers_eq hy hA' hle).symm
  let near : S.Tetrahedron → Prop := fun U => D.IsBoundaryFlag U ∧ σ ⊆ U.cells
  -- the vertices after the first and the direction away from the axis form a basis
  have hmix : ∀ U, D.IsBoundaryFlag U → ∀ B ∈ U.cells.erase (U.vertex 0), D.IsMixed B :=
    fun U hU B hB => by
      obtain ⟨hne, hB⟩ := Finset.mem_erase.1 hB
      obtain ⟨j, rfl⟩ := U.mem_cells.1 hB
      exact hU.2.mono (U.strictMono_vertex.monotone
        (Fin.one_le_of_ne_zero fun e => hne (by rw [e])))
  have hli : ∀ U, near U → LinearIndependent ℝ
      (Fin.cons N fun j : Fin 3 => C.centre (U.vertex j.succ) : Fin 4 → Space) := by
    intro U hU
    refine linearIndependent_finCons.2
      ⟨(U.linearIndependent C).comp _ (Fin.succ_injective 3), fun hmem => ?_⟩
    have hspan : N ∈ S.cellSpace (U.vertex 1) := by
      refine Submodule.span_le.2 ?_ hmem
      rintro _ ⟨j, rfl⟩
      exact S.mem_cellSpace.2 fun a ha b hb =>
        S.mem_cellSpace.1 (C.centre_mem_cellSpace (U.isCell_vertex j.succ)) a
          (U.strictMono_vertex.monotone (Fin.one_le_of_ne_zero (Fin.succ_ne_zero j)) ha) b
          (U.strictMono_vertex.monotone (Fin.one_le_of_ne_zero (Fin.succ_ne_zero j)) hb)
    obtain ⟨⟨q, hq, hqo⟩, v, hv, hvo⟩ := hU.1.2
    obtain ⟨l, hl⟩ := U.mem_cells.1 (hU.2 hA')
    have hl0 : l ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha⟩ := exists_vertex_zero C U
      have := hm.one_lt_card
      rw [← hl, ha, Finset.card_singleton] at this
      omega
    have hsub : U.vertex 1 ⊆ A := hl ▸ U.strictMono_vertex.monotone (Fin.one_le_of_ne_zero hl0)
    exact (D.value_away_lt C hA hm (hsub hq) hqo (hsub hv) hvo).ne
      (S.mem_cellSpace.1 hspan q hq v hv)
  let b : {U // near U} → Module.Basis (Fin 4) ℝ Space := fun U =>
    basisOfLinearIndependentOfCardEqFinrank (hli U U.2) (by rw [Fintype.card_fin, finrank_space])
  have hb : ∀ (U : {U // near U}) (u : Fin 4 → ℝ), (b U).equivFun.symm u =
      u 0 • N + ∑ j : Fin 3, u j.succ • C.centre (U.1.vertex j.succ) := fun U u => by
    rw [(b U).equivFun_symm_apply, coe_basisOfLinearIndependentOfCardEqFinrank,
      Fin.sum_univ_succ]
    simp
  let coord : {U // near U} → Space →ₗ[ℝ] (Fin 4 → ℝ) := fun U => (b U).equivFun.toLinearMap
  let proj : {U // near U} → Space → Space := fun U x => x - coord U x 0 • N
  have hproj : ∀ U x, proj U x =
      ∑ j : Fin 3, coord U x j.succ • C.centre (U.1.vertex j.succ) := fun U x => by
    have h := hb U (coord U x)
    simp only [coord, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    show x - coord U x 0 • N = _
    rw [sub_eq_iff_eq_add']
    exact h
  -- a combination over mixed cells of the tetrahedron has these coordinates
  have hcoord : ∀ (U : {U // near U}) (τ : Finset (Finset ι)) (v : Finset ι → ℝ) (s : ℝ),
      τ ⊆ U.1.cells → (∀ B ∈ τ, D.IsMixed B) →
      coord U (s • N + ∑ B ∈ τ, v B • C.centre B) =
        Fin.cons s fun j : Fin 3 => if U.1.vertex j.succ ∈ τ then v (U.1.vertex j.succ) else 0 := by
    intro U τ v s hτ hτm
    refine (b U).equivFun.eq_symm_apply.1 ?_
    rw [hb, Fin.cons_zero]
    congr 1
    have h0 : U.1.vertex 0 ∉ τ := fun h => by
      have := (hτm _ h).one_lt_card
      obtain ⟨a, ha⟩ := exists_vertex_zero C U.1
      rw [ha, Finset.card_singleton] at this
      omega
    calc ∑ B ∈ τ, v B • C.centre B
        = ∑ B ∈ U.1.cells, if B ∈ τ then v B • C.centre B else 0 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hτ]
      _ = ∑ i, if U.1.vertex i ∈ τ then v (U.1.vertex i) • C.centre (U.1.vertex i) else 0 := by
          rw [Tetrahedron.cells, Finset.sum_image U.1.strictMono_vertex.injective.injOn]
      _ = _ := by
          rw [Fin.sum_univ_succ, if_neg h0, zero_add]
          simp only [Fin.cons_succ, ite_smul, zero_smul]
  have hσmix : ∀ B ∈ σ, D.IsMixed B := fun B hB => hm.mono (hle B hB)
  have hcy : ∀ U, coord U y = Fin.cons 0 fun j : Fin 3 =>
      if U.1.vertex j.succ ∈ σ then w (U.1.vertex j.succ) else 0 := fun U => by
    have h := hcoord U σ w 0 U.2.2 hσmix
    rwa [hr.sum_eq, zero_smul, zero_add] at h
  -- the good neighbourhood
  set Gd := {z | (z ∈ future ∧ S.minimisers z = S.minAt A (z - y)) ∧
    ∃ τ, IsChainOfCells S τ ∧ τ.card = 4 ∧ y ∈ C.coneOn τ ∧ z ∈ C.coneOn τ}
  have hGd : Gd ∈ 𝓝 y :=
    inter_mem (S.eventually_minimisers_eq_minAt hy) (eventually_exists_mem_coneOn C hy)
  have : Finite {U // near U} :=
    ((finite_setOf_subset_cells C hr hy).subset fun U hU => hU.2).to_subtype
  have hev₁ : ∀ᶠ x in 𝓝 y, ∀ U, proj U x ∈ Gd := eventually_all.2 fun U => by
    have hc : Continuous (proj U) := continuous_id.sub
      (((continuous_apply 0).comp (LinearMap.continuous_of_finiteDimensional (coord U))).smul
        continuous_const)
    refine hc.continuousAt.eventually_mem ?_
    simpa [proj, hcy] using hGd
  have hev₂ : ∀ᶠ x in 𝓝 y, ∀ t : ℝ, D.IsMixed (S.minAt A (x - y + t • N)) →
      x + t • N ∈ Gd := by
    have hc : Continuous fun p : Space × ℝ => p.1 + p.2 • N := by fun_prop
    have hpre : (fun p : Space × ℝ => p.1 + p.2 • N) ⁻¹' Gd ∈ 𝓝 (y, (0 : ℝ)) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hGd)
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU₂
    have ht : Tendsto (fun x : Space => x - y) (𝓝 y) (𝓝 0) := by
      simpa using (continuous_sub_right y).tendsto y
    filter_upwards [hU₁, ht.eventually (D.eventually_abs_lt C hA hm hε)] with x hx hxt t hmx
    exact hsub (mk_mem_prod hx (hball (by simpa [Real.dist_eq] using hxt t hmx)))
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hev₁ hev₂)
  let cyl : {U // near U} → Set Space := fun U => {x | ∀ j : Fin 3, 0 ≤ coord U x j.succ}
  have hclosed : ∀ U, IsClosed (cyl U) := fun U => by
    simp only [cyl, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_apply _).comp (LinearMap.continuous_of_finiteDimensional (coord U)))
  have hcone : ∀ U, ∀ x ∈ cyl U, proj U x ∈ C.coneOn (U.1.cells.erase (U.1.vertex 0)) := by
    intro U x hx
    refine ⟨fun B => ∑ j : Fin 3, if U.1.vertex j.succ = B then coord U x j.succ else 0,
      fun B _ => Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hx j; exact le_rfl], ?_⟩
    rw [hproj]
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (U.1.vertex j.succ) (fun B _ hB => if_neg (Ne.symm hB))
      (fun h => absurd (Finset.mem_erase.2 ⟨fun e => Fin.succ_ne_zero j
        (U.1.strictMono_vertex.injective e), U.1.vertex_mem_cells _⟩) h), if_pos rfl]
  -- the lift of a point over a cylinder
  have hlift : ∀ (U : {U // near U}) x, x ∈ cyl U → proj U x ∈ future → ∃ τ v,
      τ ⊆ U.1.cells.erase (U.1.vertex 0) ∧ C.IsRep τ v (proj U x) ∧
      D.IsMixed (S.minimisers (proj U x)) := by
    intro U x hx hf
    obtain ⟨τ, v, hτ, hrτ⟩ := exists_subset_isRep (U.1.isChainOfCells_cells.subset
      (Finset.erase_subset _ _) ⟨U.1.vertex 1, Finset.mem_erase.2
        ⟨fun e => absurd (U.1.strictMono_vertex.injective e) (by decide),
          U.1.vertex_mem_cells 1⟩⟩) hf (hcone U x hx)
    obtain ⟨B, hB, hBle⟩ := exists_least hrτ.nonempty hrτ.chain
    exact ⟨τ, v, hτ, hrτ, (hrτ.minimisers_eq hf hB hBle).symm ▸ hmix _ U.2.1 B (hτ hB)⟩
  have hcov : ∀ x ∈ Metric.ball y r, ∃ U, x ∈ cyl U := by
    intro x hx
    obtain ⟨t, ht⟩ := D.exists_isMixed_minAt C hA hm (x - y)
    obtain ⟨⟨hzf, hzmin⟩, τ, hτ, -, hyτ, hzτ⟩ := (hball hx).2 t ht
    obtain ⟨π, u, hπ, hrπ⟩ := exists_subset_isRep hτ hzf hzτ
    obtain ⟨π', u', hπ', hrπ'⟩ := exists_subset_isRep hτ hy hyτ
    obtain rfl : σ = π' := (hr.unique hrπ' hy).1
    obtain ⟨B, hB, hBle⟩ := exists_least hrπ.nonempty hrπ.chain
    have hBeq : B = S.minAt A (x + t • N - y) := (hrπ.minimisers_eq hzf hB hBle).symm.trans hzmin
    have hBm : D.IsMixed B := by rwa [hBeq, add_sub_right_comm]
    have hBA : B ⊆ A := hBeq ▸ S.minAt_subset A _
    obtain ⟨U, hU, hsub⟩ := D.exists_isBoundaryFlag_of_chain C
      (hτ.subset (Finset.union_subset hπ hπ') ⟨B, Finset.mem_union_left _ hB⟩)
      (Finset.mem_union_left _ hB) (fun X hX => (Finset.mem_union.1 hX).elim (hBle X)
        fun hX => hBA.trans (hle X hX)) hBm
    refine ⟨⟨U, hU, (Finset.subset_union_right).trans hsub⟩, fun j => ?_⟩
    have hc := hcoord ⟨U, hU, (Finset.subset_union_right).trans hsub⟩ π u (-t)
      ((Finset.subset_union_left).trans hsub) fun X hX => hBm.mono (hBle X hX)
    rw [hrπ.sum_eq, show -t • N + (x + t • N) = x by module] at hc
    rw [hc, Fin.cons_succ]
    split_ifs with h
    exacts [(hrπ.pos _ h).le, le_rfl]
  -- the small subspaces
  set small : Set (Submodule ℝ Space) :=
    (fun τ : Finset (Finset ι) => Submodule.span ℝ (C.centre '' τ) ⊔ Submodule.span ℝ {N}) ''
      {τ | τ.card ≤ 1 ∧ ∃ U : S.Tetrahedron, σ ⊆ U.cells ∧ τ ⊆ U.cells}
  have hsmall : small.Finite := by
    refine Finite.image _ (((finite_setOf_subset_cells C hr hy).biUnion
      fun U _ => U.cells.powerset.finite_toSet).subset ?_)
    rintro τ ⟨-, U, hσU, hτU⟩
    exact mem_biUnion hσU (Finset.mem_powerset.2 hτU)
  have hspan1 : ∀ v : Space, Module.finrank ℝ (Submodule.span ℝ ({v} : Set Space)) ≤ 1 :=
    fun v => by simpa using finrank_span_le_card ({v} : Set Space) (R := ℝ)
  have hdim : ∀ W ∈ small, Module.finrank ℝ W ≤ 2 := by
    rintro _ ⟨τ, ⟨hτ, -⟩, rfl⟩
    dsimp only
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (C.centre '' τ))
      (Submodule.span ℝ {N})
    have h2 : Module.finrank ℝ (Submodule.span ℝ (C.centre '' (τ : Set (Finset ι)))) ≤ 1 := by
      rw [← Finset.coe_image]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans hτ)
    have := hspan1 N
    omega
  have hproper : ∀ W : Submodule ℝ Space, Module.finrank ℝ W < 4 → W ≠ ⊤ := by
    rintro W hW rfl
    rw [finrank_top, finrank_space] at hW
    exact lt_irrefl _ hW
  -- two points over the open faces whose segment avoids the small subspaces
  have hopen : ∀ U, IsOpen (Metric.ball y r ∩ {x | ∀ j : Fin 3, 0 < coord U x j.succ}) ∧
      (Metric.ball y r ∩ {x | ∀ j : Fin 3, 0 < coord U x j.succ}).Nonempty := by
    intro U
    refine ⟨Metric.isOpen_ball.inter ?_, ?_⟩
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
        ((continuous_apply _).comp (LinearMap.continuous_of_finiteDimensional (coord U)))
    set e := (b U).equivFun.symm (Fin.cons 0 fun _ => 1)
    have hc : Continuous fun δ : ℝ => y + δ • e := by fun_prop
    have ht : Tendsto (fun δ : ℝ => y + δ • e) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ :=
      ((ht.eventually (Metric.ball_mem_nhds y hr0)).and self_mem_nhdsWithin).exists
    refine ⟨_, hδ, fun j => ?_⟩
    have he : coord U e = Fin.cons 0 fun _ => 1 := (b U).equivFun.apply_symm_apply _
    rw [map_add, map_smul, he, hcy]
    simp only [Pi.add_apply, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_one]
    split_ifs with h
    · exact add_pos (hr.pos _ h) hδ0
    · simpa using hδ0
  set UT : {U // near U} := ⟨T, hT, hσT⟩
  set UT' : {U // near U} := ⟨T', hT', hσT'⟩
  obtain ⟨p, ⟨hpball, hppos⟩, hp⟩ := exists_mem_forall_notMem hsmall
    (fun W hW => hproper W ((hdim W hW).trans_lt (by norm_num))) (hopen UT).1 (hopen UT).2
  obtain ⟨q, ⟨hqball, hqpos⟩, hq⟩ := exists_mem_forall_notMem
    (hsmall.image fun W => W ⊔ Submodule.span ℝ {p})
    (by
      rintro _ ⟨W, hW, rfl⟩
      refine hproper _ ?_
      dsimp only
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {p})
      have h2 := hdim W hW
      have h3 := hspan1 p
      omega)
    (hopen UT').1 (hopen UT').2
  let f : ℝ → Space := AffineMap.lineMap p q
  have hf : Continuous f := AffineMap.lineMap_continuous
  have hfball : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Metric.ball y r := fun s hs =>
    (convex_ball y r).segment_subset hpball hqball
      (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hs)
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ W ∈ small, f s ∉ W := by
    intro s _ W hW hmem
    rcases eq_or_ne s 0 with rfl | hs
    · exact hp W hW (by simpa [f] using hmem)
    refine hq _ (mem_image_of_mem _ hW) ?_
    have e : q = s⁻¹ • f s + (1 - s⁻¹) • p := by
      simp only [f, AffineMap.lineMap_apply_module, smul_add, smul_smul, inv_mul_cancel₀ hs]
      rw [mul_sub, inv_mul_cancel₀ hs]
      module
    rw [e]
    exact Submodule.add_mem_sup (W.smul_mem _ hmem)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p))
  set P := f ⁻¹' ⋃ U ∈ {U : {U // near U} | Relation.ReflTransGen (D.BoundaryStep σ) T U.1}, cyl U
  set Q := f ⁻¹' ⋃ U ∈ {U : {U // near U} | ¬ Relation.ReflTransGen (D.BoundaryStep σ) T U.1},
    cyl U
  have hclosed' : ∀ F : Set {U // near U}, IsClosed (f ⁻¹' ⋃ U ∈ F, cyl U) := fun F =>
    ((Set.toFinite F).isClosed_biUnion fun U _ => hclosed U).preimage hf
  have hcov' : Icc (0 : ℝ) 1 ⊆ P ∪ Q := fun s hs => by
    obtain ⟨U, hU⟩ := hcov _ (hfball s hs)
    by_cases hl : Relation.ReflTransGen (D.BoundaryStep σ) T U.1
    exacts [Or.inl (mem_biUnion hl hU), Or.inr (mem_biUnion hl hU)]
  have hdisj : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ P → s ∉ Q := by
    intro s hs hsP hsQ
    obtain ⟨U, hlU, hxU⟩ := mem_iUnion₂.1 hsP
    obtain ⟨V, hlV, hxV⟩ := mem_iUnion₂.1 hsQ
    obtain ⟨⟨hUf, hUmin⟩, -⟩ := (hball (hfball s hs)).1 U
    obtain ⟨⟨hVf, hVmin⟩, -⟩ := (hball (hfball s hs)).1 V
    obtain ⟨τ, v, hτ, hrτ, hmU⟩ := hlift U _ hxU hUf
    obtain ⟨τ', v', hτ', hrτ', hmV⟩ := hlift V _ hxV hVf
    have heq : proj V (f s) = proj U (f s) := by
      rw [hUmin] at hmU
      rw [hVmin] at hmV
      set c := coord U (f s) 0 - coord V (f s) 0
      have hd' : (proj V (f s) - y) - (proj U (f s) - y) = (0 : Space) + c • N := by
        simp only [proj, c]
        module
      have hmem := D.mem_cellSpace_of_isMixed_minAt C hA hm hmU hmV (Submodule.zero_mem _) hd'
      rw [hd', zero_add] at hmem
      have hc : c = 0 := by_contra fun hc => hN (by
        simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem)
      rw [hc, zero_smul, add_zero, sub_sub_sub_cancel_right, sub_eq_zero] at hd'
      exact hd'
    rw [heq] at hrτ'
    obtain ⟨rfl, -⟩ := hrτ.unique hrτ' hUf
    have hτU : τ ⊆ U.1.cells := hτ.trans (Finset.erase_subset _ _)
    have hτV : τ ⊆ V.1.cells := hτ'.trans (Finset.erase_subset _ _)
    by_cases hcard : τ.card ≤ 1
    · refine hgen s hs _ ⟨τ, ⟨hcard, U.1, U.2.2, hτU⟩, rfl⟩ ?_
      rw [show f s = proj U (f s) + coord U (f s) 0 • N from (sub_add_cancel _ _).symm,
        ← hrτ.sum_eq]
      exact Submodule.add_mem_sup (Submodule.sum_mem _ fun B hB =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, hB, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self N))
    refine hlV (hlU.tail ⟨U.2.1, V.2.1, U.2.2, V.2.2, ?_⟩)
    obtain ⟨i, hi0, hi⟩ : ∃ i, i ≠ 0 ∧ ∀ j, j ≠ 0 → j ≠ i → U.1.vertex j ∈ τ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j, hj0, -, hj⟩ := hcon 1 (by decide)
      obtain ⟨l, hl0, hlj, hl⟩ := hcon j hj0
      have hsub : τ ⊆ ((U.1.cells.erase (U.1.vertex 0)).erase (U.1.vertex j)).erase
          (U.1.vertex l) := fun B hB => Finset.mem_erase.2 ⟨fun e => hl (e ▸ hB),
            Finset.mem_erase.2 ⟨fun e => hj (e ▸ hB), hτ hB⟩⟩
      have hinj := U.1.strictMono_vertex.injective
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hlj (hinj e),
          Finset.mem_erase.2 ⟨fun e => hl0 (hinj e), U.1.vertex_mem_cells l⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hj0 (hinj e),
          U.1.vertex_mem_cells j⟩),
        Finset.card_erase_of_mem (U.1.vertex_mem_cells 0), U.1.card_cells] at this
      omega
    exact ⟨i, hi0, fun j hj hji => vertex_eq_of_mem_cells C (hτV (hi j hj hji))⟩
  by_contra hcon
  have h0 : (0 : ℝ) ∈ P := mem_biUnion (show UT ∈ {U : {U // near U} |
      Relation.ReflTransGen (D.BoundaryStep σ) T U.1} from Relation.ReflTransGen.refl)
    (show f 0 ∈ cyl UT by simpa [f, cyl] using fun j => (hppos j).le)
  have h1 : (1 : ℝ) ∈ Q := mem_biUnion (show UT' ∈ {U : {U // near U} |
      ¬ Relation.ReflTransGen (D.BoundaryStep σ) T U.1} from hcon)
    (show f 1 ∈ cyl UT' by simpa [f, cyl] using fun j => (hqpos j).le)
  obtain ⟨s, hs, hsP, hsQ⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc P Q (hclosed' _)
    (hclosed' _) hcov' ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
  exact hdisj s hs hsP hsQ

include C in
/-- **Kept tetrahedra at a point are joined.** -/
theorem reflTransGen_step {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (hr : C.IsRep σ w y) (hy : y ∈ future) {T T' : S.Tetrahedron} (hT : D.IsKeptFlag T)
    (hσT : σ ⊆ T.cells) (hT' : D.IsKeptFlag T') (hσT' : σ ⊆ T'.cells) :
    Relation.ReflTransGen (D.Step σ) T T' := by
  have hkept : ∀ {U V}, Relation.ReflTransGen (D.KeptStep σ) U V →
      Relation.ReflTransGen (D.Step σ) U V := fun h =>
    Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ h
  have hback : ∀ {U V}, Relation.ReflTransGen (D.KeptStep σ) U V →
      Relation.ReflTransGen (D.Step σ) V U := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact .head (Or.inl hab.symm) ih
  have hl := linked_of_isRep C hr hy hσT hσT'
  rcases D.exit_of_linked C hT hl with ⟨-, h⟩ | ⟨U, hTU, hU, hσU⟩
  · exact hkept h
  rcases D.exit_of_linked C hT' hl.symm with ⟨-, h⟩ | ⟨U', hTU', hU', hσU'⟩
  · exact hback h
  obtain ⟨A, hA, hle⟩ := exists_least hr.nonempty hr.chain
  obtain ⟨a, hao, ha⟩ := hT
  have haA : a ∈ A := by
    obtain ⟨l, hl'⟩ := T.mem_cells.1 (hσT hA)
    exact Finset.singleton_subset_iff.1
      (ha ▸ hl' ▸ T.strictMono_vertex.monotone (Fin.zero_le l))
  have hmin : ∀ t ∈ A, S.IsMin y t := fun t ht =>
    (S.mem_minimisers hy).1 ((hr.minimisers_eq hy hA hle).symm ▸ ht)
  by_cases hout : ∀ t ∈ A, t ∈ D.outer
  · have hall : ∀ {X : S.Tetrahedron}, σ ⊆ X.cells → D.IsKeptFlag X := fun hX =>
      D.isKeptFlag_of_subset C hX hA hout
    exact hkept (Relation.ReflTransGen.mono (fun X Y hXY => ⟨hall hXY.1, hall hXY.2.1, hXY⟩) _ _ hl)
  push Not at hout
  obtain ⟨v, hvA, hvo⟩ := hout
  exact (hkept hTU).trans ((Relation.ReflTransGen.mono (fun _ _ => Or.inr) _ _
    (D.reflTransGen_boundaryStep C hr hy ⟨a, hao, hmin a haA⟩ ⟨v, hvo, hmin v hvA⟩
      hU hσU hU' hσU')).trans (hback hTU'))

end Action.Drilling

end Hyperbolic.SiteCells.Sites
