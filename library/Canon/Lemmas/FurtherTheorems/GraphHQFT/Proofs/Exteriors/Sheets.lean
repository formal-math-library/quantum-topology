/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The sheets of a part of a ribbon graph

A ribbon graph in a part of a manifold is carried into a ribbon graph of the manifold, such that
their strips agree.  Then maps between their exteriors over the manifold carry sheets to sheets.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.apply_side`, `apply_sheet`
-/

open Set Filter Topology RibbonGraphB FieldTheoryResults.CutOpen
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Δ : RibbonGraph V}

/-- Blocks that meet between the ends of a strip are on both sides of it. -/
theorem half_eq_of_block_eq {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : block a p = block b q) (hs : p.1 ∈ Ioo (0 : ℝ) 1) : a.1 = b.1 ∧ p.1 = q.1 := by
  obtain ⟨h₁, h₂⟩ := block_eq_block hp hq h
  obtain ⟨ζ, hζ, e⟩ : ∃ ζ ∈ Icc (-1 : ℝ) 1, block a (p.1, 0, ζ) = block b (q.1, 0, ζ) := by
    rcases h₂ with h₂ | h₂
    · refine ⟨p.2.2, hp.2.2, ?_⟩
      have e : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext h₂ rfl)
      have e' : q = (q.1, 0, p.2.2) := Prod.ext rfl (h₁ ▸ Prod.ext h₂ rfl)
      rw [← e, ← e']
      exact h
    · exact ⟨0, by norm_num, h₂ 0 (by norm_num) 0 (by norm_num)⟩
  rcases strip_eq_cases (p := (p.1, ζ)) (q := (q.1, ζ)) ⟨hp.1, hζ⟩ ⟨hq.1, hζ⟩ e with h | ⟨k, h, -⟩
  · exact h
  · have h : p.1 = level k := h
    cases k
    exacts [(hs.1.ne' h).elim, (hs.2.ne h).elim]

/-- Blocks that meet off a strip between its ends are equal. -/
theorem flank_eq_of_block_eq {a b : Γ.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : block a p = block b q) (hs : p.1 ∈ Ioo (0 : ℝ) 1) (hy : p.2.1 ≠ 0) : a = b := by
  obtain ⟨h₁, h₂⟩ := half_eq_of_block_eq hp hq h hs
  obtain rfl : p = q := Prod.ext h₂ (block_eq_block hp hq h).1
  obtain ⟨a, o⟩ := a
  obtain ⟨b, o'⟩ := b
  obtain rfl : a = b := h₁
  exact congrArg (Prod.mk a) (side_eq_of_block_eq hp hs.2.ne hy h)

/-- The side of a point of the box of an arc in a block. -/
theorem fst_eq_of_arc_eq_flank (a : Γ.Flank) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : Γ.arc a.1.1 p = block a q) : p.1 = 1 / 2 + outward (a.2 == a.1.2) * (q.2.1 / 2) := by
  by_cases ha : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl⟩ := ha
    obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl
    exact fst_eq_of_arc_eq_block l o hp hq h
  · rw [block_free ha] at h
    exact congrArg Prod.fst (Γ.injOn_thick (.inl a.1.1) hp (arm_mem_box a hq) h)

/-- The blocks begin in the boxes of the arcs. -/
theorem exists_arc_eq_block (a : Γ.Flank) {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ p ∈ box, p.1 = 1 / 2 + outward (a.2 == a.1.2) * (u.1 / 2) ∧
      Γ.arc a.1.1 p = block a (1 / 4, u) := by
  rcases block_cases a (p := (1 / 4, u)) ⟨by norm_num, hu⟩ with ⟨s, hs, -, h⟩ | ⟨l, -, s, hs, h, -⟩
  · exact ⟨_, arm_mem_box a (p := (s, u)) ⟨hs, hu⟩, rfl, (h u).symm⟩
  · norm_num at h
    linarith [hs.1]

/-- The bijection of a strip. -/
def StripMap.slit (A : Γ.StripMap) (h : Fin Γ.arcs × Bool) : C(Slit, Slit) where
  toFun p := ⟨A.map h p, (A.bijOn h).mapsTo p.2⟩
  continuous_toFun := ((A.continuousOn h).comp_continuous continuous_subtype_val
    fun p => p.2).subtype_mk _

/-- It preserves inner points. -/
theorem StripMap.slit_mem_inner (A : Γ.StripMap) (h : Fin Γ.arcs × Bool) {p : Slit}
    (hp : p ∈ Slit.inner) : A.slit h p ∈ Slit.inner := by
  have := mapsTo_interior (A.continuousOn h) (A.bijOn h)
  rw [stripBox, interior_prod_eq, interior_Icc, interior_Icc] at this
  exact this hp

theorem StripMap.exists_slit_eq (A : Γ.StripMap) (h : Fin Γ.arcs × Bool) {p : Slit}
    (hp : p ∈ Slit.inner) : ∃ q ∈ Slit.inner, A.slit h q = p := by
  obtain ⟨β, hβ, hb, hi⟩ := exists_stripInverse (A.continuousOn h) (A.bijOn h)
  have := mapsTo_interior hβ hb
  rw [stripBox, interior_prod_eq, interior_Icc, interior_Icc] at this
  exact ⟨⟨β p, hb.mapsTo p.2⟩, this hp, Subtype.ext (hi.2 p.2)⟩

variable {j : W.W → V.W} {ι : Type*} [Finite ι] {T : Thickening V.W ι}
  {T' : Thickening V.W Δ.Flank}

/-- **Sheets are carried to sheets** on the same side of an arc.  The thickening `T` contains the
blocks of `Γ`, and `T'` is that of `Δ`.  The box of the arc of the second sheet is in that of the
arc of the first one. -/
theorem apply_side (hj : Function.Injective j) {σ : Γ.Flank → ι}
    (hσ : ∀ a p, T.block (σ a) p = j (block a p))
    (hσ' : ∀ a b, ∀ p ∈ box, ∀ q ∈ box, p.1 ∈ Ioo (0 : ℝ) 1 → T.block (σ a) p = T.block b q →
      ∃ o, b = σ (a.1, o)) (hT' : T'.block = block) {a : Γ.Flank} {b : Δ.Flank}
    (hab : (b.2 == b.1.2) = (a.2 == a.1.2)) (harc : ∀ p ∈ box, ∃ w > 0, ∃ q ∈ box,
      q.1 = 1 / 2 + w * (p.1 - 1 / 2) ∧ Δ.arc b.1.1 p = j (Γ.arc a.1.1 q)) (α β : C(Slit, Slit))
    (hα : MapsTo α Slit.inner Slit.inner) (hβ : MapsTo β Slit.inner Slit.inner)
    (hβ' : SurjOn β Slit.inner Slit.inner)
    (hAB : ∀ p, block b ((β p).1.1, 0, (β p).1.2) = j (block a ((α p).1.1, 0, (α p).1.2)))
    {Θ : T.exterior ≃ₜ T'.exterior} (hΘ : ∀ x, T'.close (Θ x) = T.close x) (p : Slit) :
    Θ (T.side (σ a) (α p)) = T'.side b (β p) := by
  have hblock : ∀ p : Slit, T.block (σ a) ((α p).1.1, 0, (α p).1.2) =
      T'.block b ((β p).1.1, 0, (β p).1.2) := fun p => by
    rw [hσ, hT', hAB]
  obtain ⟨p₀, hp₀, e₀⟩ := hβ' (a := ⟨(1 / 4, 0), by norm_num, by norm_num⟩)
    ⟨by norm_num, by norm_num⟩
  have hin := hα hp₀
  refine Thickening.apply_side ⟨Θ, Θ.continuous⟩ hΘ α β hblock (fun p hp b' hb' => ?_) hp₀ ?_ p
  · obtain ⟨q, hq, e⟩ := hb'
    have hi := hβ hp
    have hm := Thickening.edge_mem_box (β p).2.1 (β p).2.2
    have e : T'.block b' q = T'.block b (_, edge _) := e
    rw [hT'] at e
    exact (flank_eq_of_block_eq hm hq e.symm hi.1 (edge_fst_ne_zero hi.2)).symm
  have h₀ := hblock p₀
  rw [e₀] at h₀ ⊢
  refine Thickening.apply_side_of_eventually hΘ (abs_lt.2 hin.2) (s := 1 / 4) (by norm_num) h₀ ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu c q e ⟨q', hq', e₃⟩
  obtain ⟨o, rfl⟩ := hσ' a c _ (mem_box_of_mem_stripBox (α p₀).2) _
    (mem_box_of_mem_stripBox q.2) hin.1 e.symm
  -- both blocks are on the same side of the arc
  obtain ⟨p, hp, hp₁, e₄⟩ := exists_arc_eq_block b (u := (u, 0)) ⟨⟨hu.1.le, hu.2⟩, by norm_num⟩
  obtain ⟨w, hw, t, ht, ht₁, e₅⟩ := harc p hp
  have h := fst_eq_of_arc_eq_flank (a.1, o) ht hq'
    (hj (e₅.symm.trans (e₄.trans ((hT' ▸ e₃.symm).trans (hσ _ _)))))
  obtain rfl : o = a.2 := by
    have h₀ := mul_pos hw hu.1
    have h₁ := hq'.2.1.1
    rw [ht₁, hp₁, hab] at h
    revert h
    cases o <;> cases a.2 <;> cases a.1.2 <;> simp [outward] <;> intro h <;> nlinarith
  rfl

/-- The sheets of a graph that is carried into another one with its strips. -/
theorem apply_sheet (hj : Function.Injective j) {σ : Γ.Flank → ι}
    (hσ : ∀ a p, T.block (σ a) p = j (block a p))
    (hσ' : ∀ a b, ∀ p ∈ box, ∀ q ∈ box, p.1 ∈ Ioo (0 : ℝ) 1 → T.block (σ a) p = T.block b q →
      ∃ o, b = σ (a.1, o)) (hT' : T'.block = block) {arc : Fin Γ.arcs → Fin Δ.arcs}
    (harc : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, Δ.arc (arc r) p = j (Γ.arc r (p.1, t, p.2.2)))
    {A : Γ.StripMap} {B : Δ.StripMap} (hAB : ∀ h, ∀ p ∈ stripBox,
      block ((arc h.1, h.2), false) ((B.map (arc h.1, h.2) p).1, 0, (B.map (arc h.1, h.2) p).2) =
        j (block (h, false) ((A.map h p).1, 0, (A.map h p).2)))
    {Θ : T.exterior ≃ₜ T'.exterior} (hΘ : ∀ x, T'.close (Θ x) = T.close x) (a : Γ.Flank)
    (p : Slit) : Θ (T.side (σ a) (A.slit a.1 p)) =
      T'.side ((arc a.1.1, a.1.2), a.2) (B.slit (arc a.1.1, a.1.2) p) := by
  refine apply_side hj hσ hσ' hT' rfl (fun p hp => ?_) (A.slit a.1) (B.slit _)
    (fun _ => A.slit_mem_inner _) (fun _ => B.slit_mem_inner _) (fun _ => B.exists_slit_eq _)
    (fun p => ?_) hΘ p
  · obtain ⟨t, ht, e⟩ := harc a.1.1 p hp
    exact ⟨1, one_pos, (p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, by ring, e⟩
  · exact (block_zero_eq _ a.2 false (B.slit _ p).2).trans ((hAB a.1 p p.2).trans
      (congrArg j (block_zero_eq a.1 false a.2 (A.slit a.1 p).2)))

end FurtherTheory.GraphHQFT.RibbonGraph

end
