/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.BackwardsSystem

/-!
# The chain of a system read backwards

The opposite order of the vertices of a tetrahedron is an even permutation, so a tetrahedron and
the one read backwards are homologous relative to the complement of an inner point.

## Main results

* `FurtherTheorems.GraphHQFT.homologousRel_chain_backwards`: the chains of a system and of the system
  read backwards are homologous at an inner point of a tetrahedron.
-/

open Set Function AlgebraicTopology Module DefectTQFT DefectTQFT.TetraSystem
open RibbonGraphB (spaceCoord)
open scoped Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The edges from the first vertex of the model tetrahedron and of the one read backwards form
bases of one orientation. -/
theorem exists_basis_rev : ∃ b b' : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ), b.orientation = b'.orientation ∧
    (∀ i, b i = DualModel.vertex i.succ - DualModel.vertex 0) ∧
    ∀ i, b' i = (DualModel.vertex ∘ Fin.rev) i.succ - (DualModel.vertex ∘ Fin.rev) 0 := by
  set e := Basis.ofEquivFun spaceCoord
  have key : ∀ v : Fin 3 → ℝ × ℝ × ℝ, e.det v = -8 →
      ∃ b : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ), b.orientation = -e.orientation ∧ ∀ i, b i = v i := by
    intro v hdet
    obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.2
      (hdet ▸ (isUnit_iff_ne_zero.2 (by norm_num) : IsUnit (-8 : ℝ)))
    refine ⟨Basis.mk hli hspan.ge, (e.orientation_eq_or_eq_neg _).resolve_left fun h => ?_,
      fun i => Basis.mk_apply _ _ _⟩
    have hpos := (e.orientation_eq_iff_det_pos (Basis.mk hli hspan.ge)).1 h.symm
    rw [Basis.coe_mk, hdet] at hpos
    norm_num at hpos
  obtain ⟨b, hb, hbv⟩ := key (fun i => DualModel.vertex i.succ - DualModel.vertex 0) (by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [e, Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, spaceCoord, DualModel.vertex]
    norm_num)
  obtain ⟨b', hb', hbv'⟩ := key (fun i => (DualModel.vertex ∘ Fin.rev) i.succ -
    (DualModel.vertex ∘ Fin.rev) 0) (by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [e, Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, spaceCoord, DualModel.vertex,
      Fin.rev]
    norm_num)
  exact ⟨b, b', hb.trans hb'.symm, hbv, hbv'⟩

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- **A tetrahedron and the one read backwards** are homologous at an inner point. -/
theorem homologousRel_cell_backwards (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) :
    HomologousRel {T.chart t p}ᶜ (Finsupp.single (SingularSimplex.ofMap (T.cell t)) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap (T.backwards.cell t)) 1) := by
  set D : Set (ℝ × ℝ × ℝ) := {q | DualModel.bary q ∈ stdSimplex ℝ (Fin 4)}
  have hD : D ∈ 𝓝 p := Filter.mem_of_superset (DualModel.isOpen_openTetrahedron.mem_nhds hp)
    fun q hq => openTetrahedron_mem_stdSimplex hq
  have hg : ContinuousOn (T.chart t) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((T.cell t).continuous.comp (Continuous.subtype_mk
      (f := fun q : D => DualModel.bary q.1) ?_ fun q => q.2)).congr fun q => ?_
    · exact continuous_pi fun i => by fin_cases i <;> simp [DualModel.bary] <;> fun_prop
    · exact (T.chart_of_mem q.2).symm
  have haff : ∀ s : stdSimplex ℝ (Fin 4),
      DualModel.bary (SingularSimplex.affine DualModel.vertex s) = s :=
    fun s => DualModel.bary_combination _ s.2.2
  have ha : ∀ s : stdSimplex ℝ (Fin 4), SingularSimplex.affine DualModel.vertex s ∈ D := fun s => by
    show DualModel.bary (SingularSimplex.affine DualModel.vertex s) ∈ stdSimplex ℝ (Fin 4)
    rw [haff]
    exact s.2
  have hcell : ∀ s, T.chart t (SingularSimplex.affine DualModel.vertex s) = T.cell t s :=
    fun s => (T.chart_of_mem (ha s)).trans (congrArg (T.cell t) (Subtype.ext (haff s)))
  have hrev : ∀ s : stdSimplex ℝ (Fin 4), SingularSimplex.affine (DualModel.vertex ∘ Fin.rev) s =
      SingularSimplex.affine DualModel.vertex (stdSimplex.map Fin.rev s) :=
    fun s => (SingularSimplex.affine_map _ _ s).symm
  obtain ⟨b, b', ho, hb, hb'⟩ := exists_basis_rev
  let t₀ : stdSimplex ℝ (Fin 4) := ⟨DualModel.bary p, openTetrahedron_mem_stdSimplex hp⟩
  have ht₀ : SingularSimplex.affine DualModel.vertex t₀ = p := DualModel.sum_bary_smul_vertex p
  have key := (homologousRel_affineSimplexOn hg (x := T.chart t p) hD (fun q hq he => ?_)
    DualModel.vertex (DualModel.vertex ∘ Fin.rev) ha (fun s => hrev s ▸ ha _) t₀
    (stdSimplex.map Fin.rev t₀) hp (fun i => by rw [map_rev_apply]; exact hp i.rev) ht₀
    (by rw [hrev, map_rev_map_rev, ht₀]) b b' hb hb').1 ho
  · refine Eq.mp (congrArg₂ (fun a a' => HomologousRel {T.chart t p}ᶜ (Finsupp.single a (1 : ℤ))
      (Finsupp.single a' 1)) ?_ ?_) key
    · exact congrArg SingularSimplex.ofMap (ContinuousMap.ext hcell)
    · exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s =>
        (congrArg (T.chart t) (hrev s)).trans (hcell _))
  · rw [T.chart_of_mem hq] at he
    rw [← DualModel.sum_bary_smul_vertex q, ← DualModel.sum_bary_smul_vertex p,
      show DualModel.bary q = DualModel.bary p from (T.eq_of_cell_eq_chart hp he).2]

/-- **The chain of a system and that of the system read backwards** are homologous at an inner
point of a tetrahedron. -/
theorem homologousRel_chain_backwards (t : Fin T.card) {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, 0 < y i) : HomologousRel {T.cell t y}ᶜ T.chain T.backwards.chain := by
  have h := FieldTheoryResults.CutOrientation.homologousRel_chain_cell T t hy
  have h' := FieldTheoryResults.CutOrientation.homologousRel_chain_cell T.backwards t
    (y := stdSimplex.map Fin.rev y) fun i => by rw [map_rev_apply]; exact hy _
  rw [show T.backwards.cell t (stdSimplex.map Fin.rev y) = T.cell t y from
    congrArg (T.cell t) (map_rev_map_rev y)] at h'
  refine h.trans (HomologousRel.trans ?_ h'.symm)
  have e := DualModel.bary_combination _ (stdSimplex.sum_eq_one y)
  have hp : T.chart t (∑ i, y i • DualModel.vertex i) = T.cell t y :=
    (T.chart_of_mem (by rw [e]; exact y.2)).trans (congrArg (T.cell t) (Subtype.ext e))
  have key := (homologousRel_cell_backwards T t (p := ∑ i, y i • DualModel.vertex i)
    fun i => by rw [e]; exact hy i).zsmul (if T.positive t then (-1 : ℤ) else 1)
  rw [hp] at key
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using key

end FurtherTheorems.GraphHQFT

end
