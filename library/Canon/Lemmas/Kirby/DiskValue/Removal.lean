/-
A closed component of a ribbon diagram is left out.
-/
import Canon.Lemmas.Kirby.DiskValue.Threaded
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedValue

/-!
# Diagrams without a closed component

## Main results

* `Kirby.DiskValue.IsLoop.exists_diff`: a closed component is left out of a diagram.
* `Kirby.DiskValue.IsWindow.exists_diff`: the windows of disks stay windows.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute FurtherNotions.CubeReplace

noncomputable section

namespace Kirby.DiskValue

section Erased

variable {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] [IsStrict V]
  [KirbyValue.HasPrimeUnit V] {A B : Boundary V} {D : Diagram A B} {C : Set (ℝ × ℝ × ℝ)}

/-- **A closed component is left out** of a ribbon diagram without coupons. -/
theorem IsLoop.exists_diff (hC : IsLoop D.figure C) (h0 : D.graph.coupons = 0) {X : V}
    (hD : KirbyValue.IsColoured X D) (hX : X ≠ 𝟙_ V) :
    ∃ D' : Diagram A B, D'.figure = ({z ∈ D.figure.1 | z.1 ∉ C}, ∅) := by
  classical
  have hr : ∀ r, D.strand r '' Icc 0 1 ⊆ C ∨ Disjoint (D.strand r '' Icc 0 1) C := fun r =>
    hC.subset_or_disjoint (isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn)
      ((subset_iUnion (fun r => D.strand r '' Icc 0 1) r).trans D.image_fst_strandFigure.ge)
  let κ : D.graph.Colouring V := ⟨fun r => if D.strand r '' Icc 0 1 ⊆ C then 𝟙_ V else X,
    fun c => (h0 ▸ c).elim0⟩
  have hcol : ∀ r, D.colouring.ribbon r = X := fun r =>
    hD _ ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hκ : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1 := fun b hb => by
    rw [hcol]
    refine if_neg fun h => ?_
    obtain ⟨top, a, -, -, -, h1, -⟩ := D.free_end b hb
    have h2 := hC.height_mem _ (h ⟨_, Diagram.level_mem b.2, rfl⟩)
    rw [h1] at h2
    cases top <;> simp [level] at h2
  have hpt : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.2.2.1 ≠ 𝟙_ V := fun top a ha =>
    (hD.eq_of_mem top ha).trans_ne hX
  refine ⟨KirbyValue.erased (A := A) (B := B) (sep_eq_self_iff_mem_true.2 (hpt false)).symm
    (sep_eq_self_iff_mem_true.2 (hpt true)).symm (recoloured D κ hκ),
    (KirbyValue.figure_erased _ _ _).trans (Prod.ext (Set.ext fun z => ?_) ?_)⟩
  · constructor
    · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, h⟩
      have h1 : ¬D.strand r '' Icc 0 1 ⊆ C := fun h' => h (if_pos h')
      refine ⟨⟨r, s, hs, a, ha, b, hb, c, ?_⟩,
        disjoint_left.1 ((hr r).resolve_left h1) ⟨s, hs, rfl⟩⟩
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((if_neg h1).trans (hcol r).symm)))
    · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, h⟩
      have h1 : ¬D.strand r '' Icc 0 1 ⊆ C := fun h' => h (h' ⟨s, hs, rfl⟩)
      refine ⟨⟨r, s, hs, a, ha, b, hb, c, ?_⟩, (hcol r).trans_ne hX⟩
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((hcol r).trans (if_neg h1).symm)))
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨c, -⟩, -⟩
    exact (h0 ▸ c : Fin 0).elim0

end Erased

section Window

variable {V : Type*} [Category V] {T : Figure V} {C Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V}

/-- A window when a closed component is left out. -/
theorem IsWindow.exists_diff (h : IsWindow T Δ Ω X) (hC : IsLoop T C) :
    ∃ X' : Boundary V, X'.pts = {a ∈ X.pts | Ω (1 / 2, a.1.2, 1 / 2) ∉ C} ∧
      IsWindow (({z ∈ T.1 | z.1 ∉ C}, ∅) : Figure V) Δ Ω X' := by
  let X' : Boundary V :=
    { pts := {a ∈ X.pts | Ω (1 / 2, a.1.2, 1 / 2) ∉ C}
      finite := X.finite.subset (sep_subset ..)
      mem_openSquare := fun a ha => X.mem_openSquare a ha.1
      framing_ne_zero := fun a ha => X.framing_ne_zero a ha.1
      position_injective := fun a ha b hb => X.position_injective a ha.1 b hb.1 }
  refine ⟨X', rfl, h.of_meetsIn (fun a ha => h.isCentred a ha.1) ⟨?_, ?_⟩
    fun a ha => ⟨a, ha.1, rfl⟩⟩
  · have hl : ∀ a ∈ X.pts, ∀ t ∈ Icc (0 : ℝ) 1,
        Ω (a.1.1, a.1.2, t) ∈ C ↔ Ω (1 / 2, a.1.2, 1 / 2) ∈ C := fun a ha t ht => by
      rw [(h.isCentred a ha).1]
      exact hC.line_mem_iff h ha ht (by norm_num)
    ext z
    constructor
    · rintro ⟨⟨hz, hzC⟩, hz'⟩
      obtain ⟨_, ⟨a, ha, t, ht, h1⟩, rfl⟩ := h.meetsIn.1.le ⟨hz, hz'⟩
      obtain ⟨x, hx, y, hy, w, rfl⟩ := h1
      exact ⟨_, ⟨a, ⟨ha, mt (hl a ha t ht).2 hzC⟩, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := h.meetsIn.1.ge ⟨_, ⟨a, ha.1, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      exact ⟨⟨h1, mt (hl a ha.1 t ht).1 ha.2⟩, h2⟩
  · refine (eq_empty_of_forall_notMem fun w hw => hw.1).trans (image_empty _).symm

end Window

end Kirby.DiskValue

end
