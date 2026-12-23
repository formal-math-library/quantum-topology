/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Closing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.InnerSheet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Side

/-!
# The tetrahedra of a plexus in the exterior of its graph

The triangulation of a plexus is cut open along the strips of the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.tetrahedra`: the tetrahedra as a system.
* `FurtherTheory.GraphHQFT.PlexusPresentation.cut`: their faces in strips.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.IsStripMap.exists_lift`: these faces are triangles of
  the sheets.
* `FurtherTheory.GraphHQFT.PlexusPresentation.IsStripMap.lift_eq`: the sheet of the last triangle.
-/

open Set Function RibbonGraphB AlgebraicTopology DefectTQFT
open FieldTheoryResults.CutOpen
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph

/-- Inner points of a triangle are inner points of the strip. -/
theorem RibbonGraph.Row.sum_corner_mem_inner {n : ℕ} {t : Fin n → Bool} (x : Row t) (i : Fin n)
    {q : stdSimplex ℝ (Fin 3)} (hq : q ∈ openSimplex 3) :
    ∑ j, q j • x.corner i j ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  have h₀ : 0 < q.1 0 := hq 0
  have h₁ : 0 < q.1 1 := hq 1
  have h₂ : 0 < q.1 2 := hq 2
  have h : q.1 0 + q.1 1 + q.1 2 = 1 := by
    rw [← Fin.sum_univ_three]
    exact q.2.2
  have e : ∀ i, q i = q.1 i := fun _ => rfl
  have hl := x.line_lt i
  have h₃ := x.line_mem i.castSucc false
  have h₄ := x.line_mem i.castSucc true
  have h₅ := x.line_mem i.succ (t i)
  have h₆ := mul_nonneg h₀.le h₃.1
  have h₇ := mul_nonneg h₂.le h₄.1
  have h₈ := mul_nonneg h₁.le h₅.1
  have h₉ := mul_nonneg h₀.le (sub_nonneg.2 h₃.2)
  have h₁₀ := mul_nonneg h₂.le (sub_nonneg.2 h₄.2)
  simp only [Fin.sum_univ_three, Row.corner, e, mem_prod, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h₁₁ : x.line i.succ (t i) < 1 := hl.trans_le (x.line_mem _ _).2
  have h₁₂ := mul_pos h₁ (sub_pos.2 h₁₁)
  cases ht : t i <;> rw [ht] at hl h₅ h₈ h₁₂ <;> simp only [outward_false, outward_true]
  · have h₁₃ := mul_pos h₀ (h₅.1.trans_lt hl)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have h₁₃ := mul_pos h₂ (h₅.1.trans_lt hl)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

namespace PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : PlexusPresentation P)

/-- The tetrahedra of a plexus as a system. -/
def tetrahedra : TetraSystem P.space.W ((𝓡∂ 3).boundary P.space.W) :=
  TetraSystem.ofTriangulation Q.T Q.sign Q.isFundamentalCycle.2.1

/-- The tetrahedra of the system in the triangulation. -/
def tet : Fin Q.tetrahedra.card ≃ Q.T.Simplex 3 :=
  (Fintype.equivFin (Q.T.Simplex 3)).symm

theorem cell_tetrahedra (t) : Q.tetrahedra.cell t = (Q.tet t).toSingular :=
  rfl

theorem positive_tetrahedra (t) : Q.tetrahedra.positive t ↔ Q.sign (Q.tet t) = -1 :=
  beq_iff_eq

theorem mate_eq_some_iff {a b : Fin Q.tetrahedra.card × Fin 4} : Q.tetrahedra.mate a = some b ↔
    Q.tet b.1 ≠ Q.tet a.1 ∧ (Q.tet b.1).face b.2 = (Q.tet a.1).face a.2 := by
  have h : Q.tetrahedra.mate a = (TetraSystem.partner Q.T (Q.tet a.1, a.2)).map fun b =>
      (Q.tet.symm b.1, b.2) := rfl
  rw [h, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa using (TetraSystem.partner_eq_some_iff Q.T _ _).1 hc
  · exact fun h => ⟨(Q.tet b.1, b.2), (TetraSystem.partner_eq_some_iff Q.T _ _).2 h, by simp⟩

theorem exists_mate (a : Fin Q.tetrahedra.card × Fin 4) : ∃ b, Q.tetrahedra.mate a = some b := by
  refine Option.ne_none_iff_exists'.1 fun h => ?_
  have h' : (TetraSystem.partner Q.T (Q.tet a.1, a.2)).map
      (fun b => (Q.tet.symm b.1, b.2)) = none := h
  rw [Option.map_eq_none_iff, TetraSystem.partner_eq_none_iff] at h'
  exact Q.boundary_eq.subset h'

/-- The faces in strips. -/
def cut : Set (Fin Q.tetrahedra.card × Fin 4) :=
  {a | (Q.tet a.1).face a.2 ∈ Q.switches}

theorem exists_mate_mem : ∀ a ∈ Q.cut, ∃ b ∈ Q.cut, Q.tetrahedra.mate a = some b := by
  rintro a ⟨l, i, ha⟩
  obtain ⟨b, hb⟩ := Q.exists_mate a
  exact ⟨b, ⟨l, i, ha.trans (Q.mate_eq_some_iff.1 hb).2.symm⟩, hb⟩

theorem faceMapping_tetrahedra (a : Fin Q.tetrahedra.card × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    faceMapping Q.tetrahedra a q = ((Q.tet a.1).face a.2).toSingular q :=
  (Q.tet a.1).toSingular_stdFace a.2 q

include Q in
/-- The slits of the exterior are the strips. -/
theorem core_eq : P.graph.core = ⋃ l : P.graph.Leg, l.strip := by
  refine subset_antisymm (iUnion_subset fun a => ?_) (iUnion_subset fun l => ?_)
  · obtain ⟨l, hl⟩ := Q.exists_tip a.1
    obtain ⟨h, o⟩ := a
    obtain rfl : l.tip = h := hl
    rintro _ ⟨⟨s, y, ζ⟩, ⟨hs, rfl : y = 0, hζ⟩, rfl⟩
    exact mem_iUnion.2 ⟨l, (l.strip_eq o).superset ⟨(s, ζ), ⟨hs, hζ⟩, rfl⟩⟩
  · rw [l.strip_eq true]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨(l.tip, true), (p.1, 0, p.2), ⟨hp.1, rfl, hp.2⟩, rfl⟩

/-- The cut faces cover the strips. -/
theorem slits_cut : slits Q.tetrahedra Q.cut = P.graph.core := by
  rw [Q.core_eq, slits]
  refine subset_antisymm (iUnion₂_subset fun a ha => ?_) (iUnion_subset fun l => ?_)
  · obtain ⟨l, i, ha⟩ := ha
    rintro _ ⟨q, rfl⟩
    rw [faceMapping_tetrahedra, ← ha]
    exact mem_iUnion.2 ⟨l, (Q.strip_eq_union l).superset (mem_iUnion.2 ⟨i, mem_range_self q⟩)⟩
  · rw [Q.strip_eq_union]
    rintro _ ⟨_, ⟨i, rfl⟩, q, rfl⟩
    obtain ⟨b, hb, -⟩ := existsUnique_side_eq (Q := Q) ((Q.strip l i).1, true)
    have hb : b.1.face b.2 = (Q.strip l i).1 := congrArg Prod.fst hb
    refine mem_iUnion₂.2 ⟨(Q.tet.symm b.1, b.2), ⟨l, i, ?_⟩, q, ?_⟩
    · rw [Q.tet.apply_symm_apply, hb]
    · rw [faceMapping_tetrahedra, Q.tet.apply_symm_apply, hb]

theorem exists_press (K : P.graph.Closing) (t : Q.T.Simplex 3) :
    ∃ f : C(stdSimplex ℝ (Fin 4), P.graph.exterior), ∀ y, K.press (1, f y) = t.toSingular y := by
  have : CompactSpace P.graph.exterior :=
    isCompact_iff_compactSpace.1 P.graph.isClosed_exterior.isCompact
  refine K.isClosing.exists_lift dense_openSimplex
    (fun y N hN => exists_preconnected_openSimplex y hN)
    t.toSingular fun y hy => ?_
  rw [← Q.slits_cut]
  have := cell_notMem_slits Q.exists_mate_mem (t := Q.tet.symm t) hy
  rwa [cell_tetrahedra, Equiv.apply_symm_apply] at this

variable {Q} {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap} (hA : Q.IsStripMap x A)
  (hΓ : ∀ c, ∃ top, P.graph.legs c top ≠ []) (K : P.graph.Closing) {t : Q.T.Simplex 3}
  {f : C(stdSimplex ℝ (Fin 4), P.graph.exterior)} (hf : ∀ y, K.press (1, f y) = t.toSingular y)
  {i : Fin 4} {l : P.graph.Leg} {j : Fin (Q.number l)}

include hA hΓ hf

/-- **The faces of the tetrahedra in strips** are triangles of the sheets. -/
theorem IsStripMap.exists_lift (h : t.face i = (Q.strip l j).1) :
    ∃ o, ∀ q : stdSimplex ℝ (Fin 3), (f (stdSimplex.map i.succAbove q) : P.space.W) =
      sheet (l.tip, o) (A.map l.tip (∑ k, q k • (x l).corner j k)) := by
  let p : stdSimplex ℝ (Fin 3) → ℝ × ℝ := fun q => A.map l.tip (∑ k, q k • (x l).corner j k)
  have hs := (x l).sum_corner_mem j
  have hp : ∀ q, p q ∈ stripBox := fun q => (A.bijOn _).mapsTo (hs q)
  have hpc : Continuous p := (A.continuousOn _).comp_continuous
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) hs
  have hin : ∀ q ∈ openSimplex 3, p q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun q hq =>
    A.map_mem_inner _ ((x l).sum_corner_mem_inner j hq)
  have hclose : ∀ q o, K.press (1, f (stdSimplex.map i.succAbove q)) =
      block (l.tip, o) ((p q).1, 0, (p q).2) := fun q o => by
    rw [hf, ← hA, ← h]
    exact t.toSingular_stdFace i q
  have hex : ∀ q ∈ openSimplex 3, ∃ o, (f (stdSimplex.map i.succAbove q) : P.space.W) =
      sheet (l.tip, o) (p q) := by
    intro q hq
    have hb : (f (stdSimplex.map i.succAbove q) : P.space.W) ∈ P.graph.body := by
      rw [← K.press_mem_core_iff, hclose q true]
      exact mem_iUnion.2 ⟨(l.tip, true), ((p q).1, 0, (p q).2), ⟨(hp q).1, rfl, (hp q).2⟩, rfl⟩
    obtain ⟨⟨h', o⟩, p', hp', he⟩ :=
      exists_sheet_eq hΓ (f (stdSimplex.map i.succAbove q)).2 hb
    obtain ⟨l', rfl⟩ := Q.exists_tip h'
    obtain ⟨hm, hK⟩ := K.press_sheet (l'.tip, o) p' hp'
    have he' : (⟨sheet (l'.tip, o) p', hm⟩ : P.graph.exterior) = f (stdSimplex.map i.succAbove q) :=
      Subtype.ext he
    rw [he', hclose q o] at hK
    obtain ⟨h₁, ⟨rfl, h₂⟩ | ⟨h₂, -⟩ | ⟨h₂, -⟩⟩ := strip_cases l l' o o (hp q) hp' hK
    · exact ⟨o, by rw [← he, Prod.ext h₂ h₁]⟩
    · exact ((hin q hq).1.1.ne' h₂).elim
    · exact ((hin q hq).1.2.ne h₂).elim
  -- they are all on one side
  have hcl : ∀ o, IsClosed {q | (f (stdSimplex.map i.succAbove q) : P.space.W) =
      sheet (l.tip, o) (p q)} := fun o =>
    isClosed_eq (continuous_subtype_val.comp (f.continuous.comp (stdSimplex.continuous_map _)))
      ((continuousOn_sheet _).comp_continuous hpc hp)
  obtain ⟨o, ho⟩ : ∃ o, openSimplex 3 ⊆ {q | (f (stdSimplex.map i.succAbove q) : P.space.W) =
      sheet (l.tip, o) (p q)} := by
    by_contra! H
    obtain ⟨q₁, hq₁, h₁⟩ := not_subset.1 (H true)
    obtain ⟨q₂, hq₂, h₂⟩ := not_subset.1 (H false)
    have hex' : ∀ {q}, q ∈ openSimplex 3 → _ ∨ _ := fun {q} hq =>
      (Bool.exists_bool' true).1 (hex q hq)
    obtain ⟨q, hq, h₃, h₄⟩ := isPreconnected_closed_iff.1 isPreconnected_openSimplex _ _ (hcl true)
      (hcl false) (fun q hq => hex' hq) ⟨q₂, hq₂, (hex' hq₂).resolve_right h₂⟩
        ⟨q₁, hq₁, (hex' hq₁).resolve_left h₁⟩
    have := (eq_of_block_eq (sheet_mem_box (hp q))
      (sheet_mem_box (hp q)) (h₃.symm.trans h₄)
        (edge_fst_pos (hin q hq).2) (hin q hq).1).2.1
    simp at this
  exact ⟨o, fun q => closure_minimal ho (hcl o) (dense_openSimplex q)⟩

/-- **The last triangle of a strip** is on the sheet that the sign of the tetrahedron gives. -/
theorem IsStripMap.lift_eq (hj : j.succ = Fin.last _) (h : t.face i = (Q.strip l j).1) {o : Bool}
    (ho : ∀ q : stdSimplex ℝ (Fin 3), (f (stdSimplex.map i.succAbove q) : P.space.W) =
      sheet (l.tip, o) (A.map l.tip (∑ k, q k • (x l).corner j k))) : o = !(Q.side t i).2 := by
  obtain ⟨q₀, hq₀, hfreq⟩ := hA.exists_side t i hj h
  set e₀ := f (stdSimplex.map i.succAbove q₀)
  have hp := (A.bijOn l.tip).mapsTo ((x l).sum_corner_mem j q₀)
  have hin := A.map_mem_inner l.tip ((x l).sum_corner_mem_inner j hq₀)
  have hbox := sheet_mem_box hp
  have hpos := edge_fst_pos hin.2
  have hb : (e₀ : P.space.W) ∈ P.graph.body := by
    rw [ho, ← iUnion_block hΓ]
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ hbox⟩
  have hc : (e₀ : P.space.W) ∉ P.graph.core := fun hc => by
    obtain ⟨b, u, ⟨hu₁, hu₂ : u.2.1 = 0, hu₃⟩, hu⟩ := mem_iUnion.1 hc
    rw [ho] at hu
    have := congrArg Prod.fst (block_eq_block (p := u) ⟨hu₁, by rw [hu₂]; norm_num, hu₃⟩ hbox hu).1
    exact hpos.ne (hu₂.symm.trans this)
  have hev := f.continuous.continuousAt.eventually (K.eventually_mem e₀ hb hc)
  obtain ⟨y, ⟨-, p₁, hp₁, he, hpos'⟩, ⟨h', o'⟩, ⟨u, hu, hu'⟩, u', hu₁, hu₂⟩ :=
    (hfreq.and_eventually hev).exists
  obtain ⟨l', rfl⟩ := Q.exists_tip h'
  rw [ho] at hu'
  obtain ⟨rfl, rfl, -⟩ := eq_of_block_eq hbox hu hu'.symm hpos hin.1
  rw [hf, ← he] at hu₂
  rw [fst_eq_of_arc_eq_block l o hp₁ hu₁ hu₂.symm] at hpos'
  have hy := hu₁.2.1.1
  revert hpos'
  cases o <;> cases (Q.side t i).2 <;> cases l.tip.2 <;> simp [outward] <;> linarith

end PlexusPresentation

end FurtherTheory.GraphHQFT

end
