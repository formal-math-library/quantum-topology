/-
The tetrahedra at a point of a system of sites are linked through their faces.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.OrderedTetrahedra
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Linked tetrahedra

Two tetrahedra that contain a chain of cells are linked if a sequence of tetrahedra containing it,
each a neighbour of the last, leads from one to the other. Two tetrahedra at a point of the open
cone are linked at its chain: a short segment between their interiors can avoid all their edges.
Those at a site are linked at the site, as the points where it alone minimises form a convex set.

## Main results

* `Hyperbolic.SiteCells.Sites.Tetrahedron.linked_of_isRep`
* `Hyperbolic.SiteCells.Sites.Tetrahedron.linked_singleton`
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} {S : Sites ι}

open Centres

namespace Tetrahedron

/-- Two tetrahedra containing a chain that agree away from one vertex. -/
def Adjacent (σ : Finset (Finset ι)) (T T' : S.Tetrahedron) : Prop :=
  σ ⊆ T.cells ∧ σ ⊆ T'.cells ∧ ∃ i, ∀ j, j ≠ i → T'.vertex j = T.vertex j

/-- Tetrahedra joined by a sequence of adjacent ones. -/
def Linked (σ : Finset (Finset ι)) (T T' : S.Tetrahedron) : Prop :=
  Relation.ReflTransGen (Adjacent σ) T T'

/-- Being linked is symmetric. -/
theorem Linked.symm {σ : Finset (Finset ι)} {T T' : S.Tetrahedron} (h : Linked σ T T') :
    Linked σ T' T := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨h₁, h₂, i, hi⟩ := hab
    exact .head ⟨h₂, h₁, i, fun j hj => (hi j hj).symm⟩ ih

/-- Links at a larger chain are links at a smaller one. -/
theorem Linked.mono {σ σ' : Finset (Finset ι)} (hσ : σ' ⊆ σ) {T T' : S.Tetrahedron}
    (h : Linked σ T T') : Linked σ' T T' := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ⟨hσ.trans hab.1, hσ.trans hab.2.1, hab.2.2⟩

variable {C : S.Centres}

/-- The cells with positive coefficient of a point of the cone of a tetrahedron are those of its
chain. -/
theorem subset_cells_of_mem_coneOn {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (hr : C.IsRep σ w y) (hy : y ∈ future) {T : S.Tetrahedron}
    (hT : y ∈ C.coneOn T.cells) : σ ⊆ T.cells := by
  obtain ⟨τ, u, hτ, hru⟩ := exists_subset_isRep T.isChainOfCells_cells hy hT
  exact (hr.unique hru hy).1 ▸ hτ

/-- Tetrahedra with a common point in whose chain there are at least three cells are equal or
agree away from one vertex. -/
theorem exists_agree {ρ : Finset (Finset ι)} (C : S.Centres) (h3 : 3 ≤ ρ.card)
    {T T' : S.Tetrahedron} (h : ρ ⊆ T.cells) (h' : ρ ⊆ T'.cells) :
    ∃ i, ∀ j, j ≠ i → T'.vertex j = T.vertex j := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → T.vertex j ∈ ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, -, hj⟩ := hcon 0
    obtain ⟨l, hlj, hl⟩ := hcon j
    have hsub : ρ ⊆ (T.cells.erase (T.vertex j)).erase (T.vertex l) := fun A hA =>
      Finset.mem_erase.2 ⟨fun e => hl (e ▸ hA), Finset.mem_erase.2 ⟨fun e => hj (e ▸ hA), h hA⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2
      ⟨fun e => hlj (T.strictMono_vertex.injective e), T.vertex_mem_cells l⟩),
      Finset.card_erase_of_mem (T.vertex_mem_cells j), T.card_cells] at this
    omega
  refine ⟨i, fun j hj => ?_⟩
  obtain ⟨l, hl⟩ := T'.mem_cells.1 (h' (hi j hj))
  have e := T'.finrank_cellSpace C l
  rw [hl, T.finrank_cellSpace C j] at e
  obtain rfl : j = l := Fin.ext (by omega)
  exact hl

/-- The positive combinations of the centres of a tetrahedron form an open set. -/
theorem isOpen_positive (C : S.Centres) (T : S.Tetrahedron) :
    IsOpen {x : Space | ∃ u : Fin 4 → ℝ, (∀ i, 0 < u i) ∧
      ∑ i, u i • C.centre (T.vertex i) = x} := by
  let b := basisOfLinearIndependentOfCardEqFinrank (T.linearIndependent C)
    (by rw [Fintype.card_fin, finrank_space])
  have hb : ∀ u : Fin 4 → ℝ, b.equivFun.symm u = ∑ i, u i • C.centre (T.vertex i) := fun u => by
    rw [b.equivFun_symm_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  have e : {x : Space | ∃ u : Fin 4 → ℝ, (∀ i, 0 < u i) ∧
      ∑ i, u i • C.centre (T.vertex i) = x} = b.equivFun ⁻¹' {u | ∀ i, 0 < u i} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_preimage, ← hb, LinearEquiv.apply_symm_apply]
      exact hu
    · exact fun hx => ⟨_, hx, by rw [← hb, LinearEquiv.symm_apply_apply]⟩
  rw [e]
  simp only [ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).preimage
    (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap)

/-- A positive combination is represented by all four cells. -/
theorem isRep_positive (C : S.Centres) (T : S.Tetrahedron) {u : Fin 4 → ℝ} (hu : ∀ i, 0 < u i) :
    ∑ i, u i • C.centre (T.vertex i) ∈ future ∧
      ∃ w, C.IsRep T.cells w (∑ i, u i • C.centre (T.vertex i)) := by
  classical
  set w : Finset ι → ℝ := fun A => ∑ j, if T.vertex j = A then u j else 0
  have hw : ∀ i, w (T.vertex i) = u i := fun i => by
    simp [w, T.strictMono_vertex.injective.eq_iff]
  have hpos : ∀ A ∈ T.cells, 0 < w A := fun A hA => by
    obtain ⟨i, rfl⟩ := T.mem_cells.1 hA
    rw [hw]
    exact hu i
  have hs : ∑ A ∈ T.cells, w A • C.centre A = ∑ i, u i • C.centre (T.vertex i) := by
    rw [cells, Finset.sum_image T.strictMono_vertex.injective.injOn]
    simp only [hw]
  have hf := T.isChainOfCells_cells.sum_mem_future (C := C) hpos
    (by rw [T.card_cells]; norm_num)
  exact ⟨hs ▸ hf, w, T.isChainOfCells_cells.nonempty, T.isChainOfCells_cells.isCell,
    T.isChainOfCells_cells.chain, hpos, hs⟩

/-- Near a point of a tetrahedron's cone there are positive combinations of its centres. -/
theorem exists_positive_mem (C : S.Centres) (T : S.Tetrahedron) {y : Space}
    (hy : y ∈ C.coneOn T.cells) {U : Set Space} (hU : U ∈ 𝓝 y) :
    ∃ x ∈ U, ∃ u : Fin 4 → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i • C.centre (T.vertex i) = x := by
  classical
  obtain ⟨w, hw, rfl⟩ := hy
  rw [cells, Finset.sum_image T.strictMono_vertex.injective.injOn] at hU
  have ht : Tendsto (fun δ : ℝ => ∑ i, (w (T.vertex i) + δ) • C.centre (T.vertex i)) (𝓝[>] 0)
      (𝓝 (∑ i, w (T.vertex i) • C.centre (T.vertex i))) := by
    have : Continuous fun δ : ℝ => ∑ i, (w (T.vertex i) + δ) • C.centre (T.vertex i) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := ((ht.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨_, hδ, _, fun i => add_pos_of_nonneg_of_pos (hw _ (T.vertex_mem_cells i)) hδ0, rfl⟩

/-- Finitely many proper subspaces leave points in every open set. -/
theorem exists_mem_forall_notMem {F : Set (Submodule ℝ Space)} (hF : F.Finite)
    (hne : ∀ W ∈ F, W ≠ ⊤) {V : Set Space} (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ x ∈ V, ∀ W ∈ F, x ∉ W := by
  induction F, hF using Set.Finite.induction_on generalizing V with
  | empty => exact ⟨hVne.some, hVne.some_mem, fun W hW => hW.elim⟩
  | @insert W F _ _ ih =>
    obtain ⟨x, hx, hxW⟩ : ∃ x ∈ V, x ∉ W := by
      by_contra! hsub
      exact hne W (mem_insert _ _) (Submodule.eq_top_of_nonempty_interior' W
        (hVne.mono (interior_maximal hsub hV)))
    obtain ⟨z, hz, hzF⟩ := ih (fun W' hW' => hne W' (mem_insert_of_mem _ hW'))
      (hV.sdiff W.closed_of_finiteDimensional) ⟨x, hx, hxW⟩
    exact ⟨z, hz.1, forall_mem_insert.2 ⟨hz.2, hzF⟩⟩

/-- **Tetrahedra at a point are linked at its chain.** -/
theorem linked_of_isRep (C : S.Centres) {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {y : Space}
    (hr : C.IsRep σ w y) (hy : y ∈ future) {T T' : S.Tetrahedron} (hT : σ ⊆ T.cells)
    (hT' : σ ⊆ T'.cells) : Linked σ T T' := by
  classical
  obtain ⟨𝒮, h𝒮, hev⟩ := exists_finite_eventually_mem C hy
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hev (eventually_exists_mem_coneOn C hy)) (isOpen_future.mem_nhds hy))
  have hymem : ∀ U : S.Tetrahedron, σ ⊆ U.cells → y ∈ C.coneOn U.cells := fun U hU =>
    ⟨fun A => if A ∈ σ then w A else 0, fun A _ => by
      dsimp only
      split_ifs with h
      exacts [(hr.pos A h).le, le_rfl], by
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hU]
      exact hr.sum_eq⟩
  have hfin : {U : S.Tetrahedron | σ ⊆ U.cells}.Finite := by
    refine Finite.of_finite_image (f := Tetrahedron.cells) (h𝒮.subset ?_)
      fun _ _ _ _ => eq_of_cells_eq C
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨x, hx, u, hu, rfl⟩ :=
      exists_positive_mem C U (hymem U hU) (Metric.ball_mem_nhds y hr0)
    obtain ⟨hxf, w', hw'⟩ := U.isRep_positive C hu
    exact (hball hx).1.1 _ _ hw'
  set small : Set (Submodule ℝ Space) :=
    (fun ρ : Finset (Finset ι) => Submodule.span ℝ (C.centre '' ρ)) ''
      {ρ | ρ.card ≤ 2 ∧ ∃ U : S.Tetrahedron, σ ⊆ U.cells ∧ ρ ⊆ U.cells}
  have hsmall : small.Finite := by
    refine Finite.image _ ((hfin.biUnion fun U _ => U.cells.powerset.finite_toSet).subset ?_)
    rintro ρ ⟨-, U, hσU, hρU⟩
    exact mem_biUnion hσU (Finset.mem_powerset.2 hρU)
  have hdim : ∀ W ∈ small, Module.finrank ℝ W ≤ 2 := by
    rintro W ⟨ρ, ⟨hρ, -⟩, hW⟩
    obtain rfl : W = Submodule.span ℝ (↑(ρ.image C.centre) : Set Space) := by
      rw [← hW, Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans hρ)
  have hproper : ∀ W : Submodule ℝ Space, Module.finrank ℝ W < 4 → W ≠ ⊤ := by
    rintro W hW rfl
    rw [finrank_top, finrank_space] at hW
    exact lt_irrefl _ hW
  -- two interior points whose segment avoids the small spans
  obtain ⟨a₀, ha₀⟩ : (Metric.ball y r ∩ {x | ∃ u : Fin 4 → ℝ, (∀ i, 0 < u i) ∧
      ∑ i, u i • C.centre (T.vertex i) = x}).Nonempty := by
    obtain ⟨x, hx, hu⟩ := exists_positive_mem C T (hymem T hT) (Metric.ball_mem_nhds y hr0)
    exact ⟨x, hx, hu⟩
  obtain ⟨a, ⟨haball, ua, hua, hae⟩, ha⟩ := exists_mem_forall_notMem hsmall
    (fun W hW => hproper W ((hdim W hW).trans_lt (by norm_num)))
    (Metric.isOpen_ball.inter (T.isOpen_positive C)) ⟨a₀, ha₀⟩
  obtain ⟨b, ⟨hbball, ub, hub, hbe⟩, hb⟩ := exists_mem_forall_notMem
    (hsmall.image fun W => W ⊔ Submodule.span ℝ {a})
    (by
      rintro _ ⟨W, hW, rfl⟩
      refine hproper _ ?_
      dsimp only
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {a})
      have h2 : Module.finrank ℝ (Submodule.span ℝ ({a} : Set Space)) ≤ 1 := by
        simpa using finrank_span_le_card ({a} : Set Space) (R := ℝ)
      have h3 := hdim W hW
      omega)
    (Metric.isOpen_ball.inter (T'.isOpen_positive C))
    (exists_positive_mem C T' (hymem T' hT') (Metric.ball_mem_nhds y hr0) |>.imp
      fun x hx => ⟨hx.1, hx.2⟩)
  let f : ℝ → Space := AffineMap.lineMap a b
  have hf : Continuous f := AffineMap.lineMap_continuous
  have hfball : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Metric.ball y r := fun s hs =>
    (convex_ball y r).segment_subset haball hbball
      (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hs)
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, ∀ W ∈ small, f s ∉ W := by
    intro s _ W hW hmem
    rcases eq_or_ne s 0 with rfl | hs
    · exact ha W hW (by simpa [f] using hmem)
    refine hb _ (mem_image_of_mem _ hW) ?_
    have e : b = s⁻¹ • f s + (1 - s⁻¹) • a := by
      simp only [f, AffineMap.lineMap_apply_module, smul_add, smul_smul, inv_mul_cancel₀ hs]
      rw [mul_sub, inv_mul_cancel₀ hs]
      module
    rw [e]
    exact Submodule.add_mem_sup (W.smul_mem _ hmem)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))
  let near : S.Tetrahedron → Prop := fun U => σ ⊆ U.cells
  set A := f ⁻¹' ⋃ U ∈ {U | near U ∧ Linked σ T U}, C.coneOn U.cells
  set B := f ⁻¹' ⋃ U ∈ {U | near U ∧ ¬Linked σ T U}, C.coneOn U.cells
  have hclosed : ∀ P : S.Tetrahedron → Prop,
      IsClosed (f ⁻¹' ⋃ U ∈ {U | near U ∧ P U}, C.coneOn U.cells) := fun P =>
    ((hfin.subset fun U hU => hU.1).isClosed_biUnion fun U _ =>
      isClosed_coneOn C U.isChainOfCells_cells).preimage hf
  have hcov : Icc (0 : ℝ) 1 ⊆ A ∪ B := fun s hs => by
    obtain ⟨τ, hτ, h4, hyτ, hxτ⟩ := (hball (hfball s hs)).1.2
    obtain ⟨U, rfl⟩ := exists_tetrahedron_cells_eq hτ h4
    have hσU := subset_cells_of_mem_coneOn hr hy hyτ
    by_cases hl : Linked σ T U
    exacts [Or.inl (mem_biUnion ⟨hσU, hl⟩ hxτ), Or.inr (mem_biUnion ⟨hσU, hl⟩ hxτ)]
  have hdisj : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ A → s ∉ B := by
    intro s hs hsA hsB
    obtain ⟨U, ⟨hσU, hlU⟩, hxU⟩ := mem_iUnion₂.1 hsA
    obtain ⟨V, ⟨hσV, hlV⟩, hxV⟩ := mem_iUnion₂.1 hsB
    have hxf : f s ∈ future := (hball (hfball s hs)).2
    obtain ⟨ρ, u, hρU, hru⟩ := exists_subset_isRep U.isChainOfCells_cells hxf hxU
    have hρV := subset_cells_of_mem_coneOn hru hxf hxV
    by_cases hρ : ρ.card ≤ 2
    · refine hgen s hs _ ⟨ρ, ⟨hρ, U, hσU, hρU⟩, rfl⟩ ?_
      rw [← hru.sum_eq]
      exact Submodule.sum_mem _ fun A hA =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, hA, rfl⟩)
    · exact hlV (hlU.tail ⟨hσU, hσV, exists_agree C (by omega) hρU hρV⟩)
  by_contra hcon
  have h0 : (0 : ℝ) ∈ A := mem_biUnion (show near T ∧ Linked σ T T from ⟨hT, .refl⟩) (by
    obtain ⟨-, u, hu⟩ := T.isRep_positive C hua
    show f 0 ∈ _
    simpa [f, ← hae] using hu.mem_coneOn)
  have h1 : (1 : ℝ) ∈ B := mem_biUnion (show near T' ∧ ¬Linked σ T T' from ⟨hT', hcon⟩) (by
    obtain ⟨-, u, hu⟩ := T'.isRep_positive C hub
    show f 1 ∈ _
    simpa [f, ← hbe] using hu.mem_coneOn)
  obtain ⟨s, hs, hsA, hsB⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc A B (hclosed _)
    (hclosed _) hcov ⟨0, left_mem_Icc.2 zero_le_one, h0⟩ ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
  exact hdisj s hs hsA hsB

/-- The points at which a site alone minimises form a convex set. -/
theorem convex_setOf_minimisers_eq (a : ι) :
    Convex ℝ {x | x ∈ future ∧ S.minimisers x = {a}} := by
  intro x hx z hz p q hp hq hpq
  rcases hp.lt_or_eq with hp' | rfl
  swap
  · simpa [show q = 1 by linarith] using hz
  rcases hq.lt_or_eq with hq' | rfl
  swap
  · simpa [show p = 1 by linarith] using hx
  have hf : p • x + q • z ∈ future :=
    add_mem_future (smul_mem_future hp' hx.1) (smul_mem_causal hq (future_subset_causal hz.1))
  refine ⟨hf, ?_⟩
  have hlt : ∀ x ∈ {x | x ∈ future ∧ S.minimisers x = {a}}, ∀ t, t ≠ a →
      S.value a x < S.value t x := fun x hx t ht => by
    have hmin := (S.mem_minimisers hx.1).1 (hx.2.symm ▸ Finset.mem_singleton_self a)
    refine lt_of_le_of_ne (hmin t) fun he => ht ?_
    have : t ∈ S.minimisers x := (S.mem_minimisers hx.1).2 fun u =>
      (he ▸ hmin u : polar (S.site t) x ≤ _)
    rwa [hx.2, Finset.mem_singleton] at this
  have hlt' : ∀ t, t ≠ a → S.value a (p • x + q • z) < S.value t (p • x + q • z) := fun t ht => by
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_lt_add (mul_lt_mul_of_pos_left (hlt x hx t ht) hp')
      (mul_lt_mul_of_pos_left (hlt z hz t ht) hq')
  ext t
  rw [S.mem_minimisers hf, Finset.mem_singleton]
  refine ⟨fun ht => by_contra fun hne => (ht a).not_gt (hlt' t hne), ?_⟩
  rintro rfl u
  rcases eq_or_ne u t with rfl | hu
  exacts [le_rfl, (hlt' u hu).le]

/-- **Tetrahedra at a site are linked at it.** -/
theorem linked_singleton (C : S.Centres) {a : ι} {T T' : S.Tetrahedron} (hT : T.vertex 0 = {a})
    (hT' : T'.vertex 0 = {a}) : Linked {{a}} T T' := by
  classical
  let O := {x | x ∈ future ∧ S.minimisers x = {a}}
  have : PreconnectedSpace O :=
    Subtype.preconnectedSpace (convex_setOf_minimisers_eq a).isPreconnected
  let P : O → Prop := fun x => ∃ U : S.Tetrahedron, x.1 ∈ C.coneOn U.cells ∧ Linked {{a}} T U
  have key : ∀ (x : O) (U V : S.Tetrahedron), x.1 ∈ C.coneOn U.cells → x.1 ∈ C.coneOn V.cells →
      Linked {{a}} U V := by
    intro x U V hU hV
    obtain ⟨σ, u, hr⟩ := C.exists_isRep x.2.1
    refine (linked_of_isRep C hr x.2.1 (subset_cells_of_mem_coneOn hr x.2.1 hU)
      (subset_cells_of_mem_coneOn hr x.2.1 hV)).mono ?_
    obtain ⟨A, hA, hle⟩ := exists_least hr.nonempty hr.chain
    rw [Finset.singleton_subset_iff, ← x.2.2, hr.minimisers_eq x.2.1 hA hle]
    exact hA
  have hconst : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_exists_mem_coneOn C x.2.1)] with z hz
    obtain ⟨τ, hτ, h4, hxτ, hzτ⟩ := hz
    obtain ⟨W, rfl⟩ := exists_tetrahedron_cells_eq hτ h4
    refine propext ⟨fun ⟨U, hU, hl⟩ => ⟨W, hxτ, hl.trans (key z U W hU hzτ)⟩,
      fun ⟨U, hU, hl⟩ => ⟨W, hzτ, hl.trans (key x U W hU hxτ)⟩⟩
  have hmem : ∀ U : S.Tetrahedron, U.vertex 0 = {a} → ∃ x : O, x.1 ∈ C.coneOn U.cells :=
      fun U hU => by
    obtain ⟨hf, u, hr⟩ := U.isRep_positive C (u := fun _ => 1) fun _ => one_pos
    refine ⟨⟨_, hf, ?_⟩, hr.mem_coneOn⟩
    rw [← hU]
    exact hr.minimisers_eq hf (U.vertex_mem_cells 0) fun B hB => by
      obtain ⟨i, rfl⟩ := U.mem_cells.1 hB
      exact U.strictMono_vertex.monotone (Fin.zero_le i)
  obtain ⟨x, hx⟩ := hmem T hT
  obtain ⟨x', hx'⟩ := hmem T' hT'
  have hP : P x' := hconst.apply_eq_of_preconnectedSpace x x' ▸ ⟨T, hx, .refl⟩
  obtain ⟨U, hU, hl⟩ := hP
  exact hl.trans (key x' U T' hU hx')

end Tetrahedron

end Hyperbolic.SiteCells.Sites
