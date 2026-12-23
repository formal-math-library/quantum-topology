/-
The tetrahedra of a system of sites cover almost every point once.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Compactification
import Canon.Lemmas.FurtherNotions.IdealDegree.Counting

/-!
# The tetrahedra of a system of sites

A vector of the open cone in general position lies in the cone of exactly one tetrahedron of a
system of sites. So the chosen tetrahedra of the orbits under a group contain, all together, exactly
one translate of almost every point of hyperbolic space.

## Main results

* `FurtherNotions.IdealDegree.existsUnique_mem_coneSpan`
* `FurtherNotions.IdealDegree.ae_sum_ncard_eq_one`
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites MeasureTheory
open scoped Pointwise

namespace FurtherNotions.IdealDegree

variable {ι : Type*} {T : Sites ι}

/-- The cone on the cells of a tetrahedron. -/
theorem coneOn_cells (C : T.Centres) (U : T.Tetrahedron) :
    C.coneOn U.cells = coneSpan fun i => C.centre (U.vertex i) := by
  classical
  have hinj := U.strictMono_vertex.injective
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun i => w (U.vertex i), fun i => hw _ (U.vertex_mem_cells i), ?_⟩
    rw [Tetrahedron.cells, sum_image hinj.injOn]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun A => ∑ i, if U.vertex i = A then c i else 0,
      fun A _ => sum_nonneg fun i _ => ?_, ?_⟩
    · split_ifs
      exacts [hc i, le_rfl]
    · rw [Tetrahedron.cells, sum_image hinj.injOn]
      simp [hinj.eq_iff]

/-- **A vector in general position lies in the cone of one tetrahedron.** -/
theorem existsUnique_mem_coneSpan (C : T.Centres) {y : Space} (hy : y ∈ future)
    (hgen : ∀ (U : T.Tetrahedron) i,
      y ∉ Submodule.span ℝ ((fun j => C.centre (U.vertex j)) '' {j | j ≠ i})) :
    ∃! U : T.Tetrahedron, y ∈ coneSpan fun i => C.centre (U.vertex i) := by
  classical
  obtain ⟨σ, w, hσ⟩ := C.exists_isRep hy
  obtain ⟨U, hU⟩ := exists_tetrahedron_range_supset C hσ.isChainOfCells
  have hσU : σ = U.cells := by
    by_contra hne
    obtain ⟨A, hA, hAσ⟩ := exists_of_ssubset (hU.ssubset_of_ne hne)
    obtain ⟨i, rfl⟩ := U.mem_cells.1 hA
    refine hgen U i (hσ.sum_eq ▸ Submodule.sum_mem _ fun B hB => Submodule.smul_mem _ _ ?_)
    obtain ⟨j, rfl⟩ := U.mem_cells.1 (hU hB)
    exact Submodule.subset_span ⟨j, fun e => hAσ (e ▸ hB), rfl⟩
  refine ⟨U, ?_, fun U' hU' => ?_⟩
  · beta_reduce
    rw [← coneOn_cells, ← hσU]
    exact hσ.mem_coneOn
  · beta_reduce at hU'
    rw [← coneOn_cells] at hU'
    obtain ⟨τ, w', hτ, hr⟩ := Centres.exists_subset_isRep U'.isChainOfCells_cells hy hU'
    rw [← (hσ.unique hr hy).1, hσU] at hτ
    exact (Tetrahedron.eq_of_cells_eq C (eq_of_subset_of_card_le hτ
      (by rw [Tetrahedron.card_cells, Tetrahedron.card_cells]))).symm

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} [MulAction S.Γ ι]
  [DecidableEq ι] {ρ : T.Action S.Γ} {C : T.Centres} (hC : ρ.IsEquivariant C)

/-- Every tetrahedron is the translate of one chosen tetrahedron by one element. -/
theorem existsUnique_smulFlag_gluingRep (hor : ∀ g, 0 < LinearMap.det (ρ.rep g))
    (U : T.Tetrahedron) :
    ∃! x : Fin (ρ.gluing C hC hor).numTet × S.Γ,
      ρ.smulFlag x.2 (ρ.gluingRep C hC hor x.1) = U := by
  obtain ⟨g, hg⟩ := ρ.exists_smulFlag_orbitRep U
  have hg' : ρ.smulFlag g (ρ.gluingRep C hC hor (ρ.orbitEquiv (ρ.tetrahedronOrbit U))) = U :=
    (congrArg (ρ.smulFlag g) (congrArg ρ.orbitRep (ρ.orbitEquiv.symm_apply_apply _))).trans hg
  refine ⟨(ρ.orbitEquiv (ρ.tetrahedronOrbit U), g), hg', ?_⟩
  rintro ⟨t, h⟩ (hU : ρ.smulFlag h (ρ.gluingRep C hC hor t) = U)
  obtain rfl : ρ.orbitEquiv (ρ.tetrahedronOrbit U) = t := by
    rw [← hU, ρ.tetrahedronOrbit_smulFlag]
    exact (congrArg _ (ρ.tetrahedronOrbit_orbitRep _)).trans (ρ.orbitEquiv.apply_symm_apply t)
  have e := congrArg (fun V : T.Tetrahedron => V.vertex 3) (hU.trans hg'.symm)
  simp only [Action.smulFlag_vertex] at e
  have e' : g⁻¹ * h = 1 := ρ.eq_one_of_smul_eq
    (Flag.one_lt_card_vertex (k := 3) _ (i := 3) (by decide)) (by rw [mul_smul, e, inv_smul_smul])
  exact Prod.ext rfl (inv_mul_eq_one.1 e').symm

omit [DecidableEq ι] in
/-- The group acts on the sites through its linear action. -/
theorem rep_eq_linearAction (hM : ρ.IsModelOf) (hΓ : S.IsOriented) (γ : S.Γ) :
    ρ.rep γ = S.linearAction hΓ γ :=
  ext_ofPoint fun p => (hM.rep_ofPoint γ p).trans (S.linearAction_ofPoint hΓ γ p).symm

/-- **The chosen tetrahedra contain one translate of almost every point.** -/
theorem ae_sum_ncard_eq_one (hM : ρ.IsModelOf) (hΓ : S.IsOriented) :
    ∀ᵐ p : UpperHalfSpace, ∑ t, {γ : S.Γ | γ • p ∈
      sector fun i => C.centre ((ρ.gluingRep C hC (hM.det_rep_pos hΓ) t).vertex i)}.ncard = 1 := by
  have := FiniteTypeFoundations.countable_group S
  set R := ρ.gluingRep C hC (hM.det_rep_pos hΓ)
  have hR := existsUnique_smulFlag_gluingRep hC (hM.det_rep_pos hΓ)
  have hgen : ∀ᵐ p : UpperHalfSpace, ∀ t (γ : S.Γ) (i : Fin 4), ofPoint p ∉ Submodule.span ℝ
      ((fun j => C.centre ((ρ.smulFlag γ (R t)).vertex j)) '' {j | j ≠ i}) := by
    refine ae_all_iff.2 fun t => ae_all_iff.2 fun γ => ae_all_iff.2 fun i =>
      measure_eq_zero_iff_ae_notMem.1 (volume_preimage_ofPoint_eq_zero fun h => ?_)
    have h1 := finrank_span_finset_le_card (R := ℝ) ((univ.filter fun j : Fin 4 => j ≠ i).image
      fun j => C.centre ((ρ.smulFlag γ (R t)).vertex j))
    rw [coe_image, coe_filter_univ, Set.finrank, h, finrank_top, finrank_space] at h1
    have h2 : ∀ i : Fin 4, (univ.filter fun j : Fin 4 => j ≠ i).card = 3 := by decide
    exact absurd (h1.trans (card_image_le.trans (h2 i).le)) (by norm_num)
  filter_upwards [hgen] with p hp
  obtain ⟨U, hU, hU'⟩ := existsUnique_mem_coneSpan C (ofPoint_mem_future p) fun U i => by
    obtain ⟨⟨t, γ⟩, rfl, -⟩ := hR U
    exact hp t γ i
  obtain ⟨⟨t, g⟩, htg, huniq⟩ := hR U
  have key : ∀ t' (γ : S.Γ), γ • p ∈ sector (fun i => C.centre ((R t').vertex i)) ↔
      t' = t ∧ γ = g⁻¹ := by
    intro t' γ
    rw [smul_mem_sector_iff hΓ γ (x := fun i => C.centre ((ρ.smulFlag γ⁻¹ (R t')).vertex i))
      (κ := fun _ => 1) (fun _ => one_pos) fun i => ?_]
    · constructor
      · intro h
        have h' := huniq (t', γ⁻¹) (hU' _ h)
        exact ⟨congrArg Prod.fst h', inv_eq_iff_eq_inv.1 (congrArg Prod.snd h')⟩
      · rintro ⟨rfl, rfl⟩
        rw [inv_inv, htg]
        exact hU
    · rw [one_smul, Action.smulFlag_vertex, hC _ _ ((R t').isCell_vertex i),
        ← rep_eq_linearAction hM hΓ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
  simp only [key]
  rw [sum_eq_single t (fun t' _ ht => ?_) fun h => (h (mem_univ t)).elim]
  · simp
  · simp [ht]

end FurtherNotions.IdealDegree

end
