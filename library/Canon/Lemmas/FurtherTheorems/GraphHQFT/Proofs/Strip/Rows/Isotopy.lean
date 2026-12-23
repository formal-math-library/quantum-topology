/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Row

/-!
# Isotopies of rows of triangles

The triangles of rows on the sheets of a ribbon graph are moved by bijections of the strips.  The
inner vertices of the rows move along the front or the back of the strips, and carry the paths to
the base point along.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.rowTri`: the triangles of rows on all sheets.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.exists_rowIsotopy`: the isotopy.
-/

open Set Function RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open scoped unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {n : Γ.Leg → ℕ}
  {t : ∀ l, Fin (n l) → Bool} (x : ∀ l, Row (t l))

/-- **The triangles of the rows on the sheets**, on the right (`false`) or on the left (`true`) of
the strips, looking towards the coupon.  A `Flank` is named looking from the coupon, so its mark is
the other one. -/
def rowTri (a : (Σ l, Fin (n l)) × Bool) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (x a.1.1).face (a.1.1.tip, !a.2) a.1.2

/-- The same triangles, moved by a bijection of the strips. -/
def StripMap.rowTri (A : Γ.StripMap) (a : (Σ l, Fin (n l)) × Bool) : C(stdSimplex ℝ (Fin 3), W.W) :=
  A.rowFace (x a.1.1) (a.1.1.tip, !a.2) a.1.2

/-- The front and the back of a sheet are not on the graph. -/
theorem sheet_outward_notMem (a : Γ.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Bool) :
    sheet a (s, outward z) ∉ Γ.support := by
  have hz : outward z ≠ 0 := by cases z <;> norm_num [outward]
  have hm : ((0, outward z) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨by norm_num, outward_mem z⟩
  rw [sheet_outward]
  rcases block_mem_support a hs with h | h
  · exact fun h' => hz ((h _ hm).1 h')
  · exact fun h' => hz (congrArg Prod.snd ((h _ hm).1 h'))

/-- The corners of the triangles are on the back or on the front of the strip. -/
theorem Row.exists_sum_vertex {n : ℕ} {t : Fin n → Bool} (x : Row t) (i : Fin n) (j : Fin 3) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ z,
      ∑ j', stdSimplex.vertex (S := ℝ) j j' • x.corner i j' = (s, outward z) := by
  have h : ∑ j', stdSimplex.vertex (S := ℝ) j j' • x.corner i j' = x.corner i j := by
    rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj]) (by simp)]
    simp
  rw [h]
  fin_cases j
  exacts [⟨_, x.line_mem _ _, _, rfl⟩, ⟨_, x.line_mem _ _, _, rfl⟩, ⟨_, x.line_mem _ _, _, rfl⟩]

variable {X : Type v'} [TopologicalSpace X] {y : X}

/-- **The isotopy of the rows on the sheets.** -/
theorem StripMap.exists_rowIsotopy (A : Γ.StripMap)
    (hE : ∀ h : Fin Γ.arcs × Bool, ∃ l : Γ.Leg, l.tip = h) (g : C(↥Γ.supportᶜ, X))
    (η : ∀ q, Path (g q) y) : ∃ η' : ∀ q, Path (g q) y,
      (∀ (a : Γ.Flank) (e z : Bool) (w : ↥Γ.supportᶜ), (w : W.W) = sheet a (level e, outward z) →
        (η' w).Homotopic (η w)) ∧
      Nonempty ((Γ.region g η' (RibbonGraph.rowTri x)).RimIsotopy (A.rowTri x) η) := by
  classical
  obtain ⟨F, hc, hF, hF₀, hF₁, -⟩ := A.exists_isotopy
  let S : Set W.W := ⋃ i, range (RibbonGraph.rowTri x i)
  have hS : ∀ a : Γ.Flank, ∀ p ∈ stripBox, sheet a p ∈ S := fun a p hp => by
    obtain ⟨h, o⟩ := a
    obtain ⟨l, rfl⟩ := hE h
    obtain ⟨i, q, rfl⟩ := (x l).exists_corner_sum hp
    refine mem_iUnion.2 ⟨(⟨l, i⟩, !o), q, ?_⟩
    simp only [RibbonGraph.rowTri, Bool.not_not]
    rfl
  have hS' : ∀ q ∈ S, ∃ a : Γ.Flank, ∃ p ∈ stripBox, sheet a p = q := fun q hq => by
    obtain ⟨a, q', rfl⟩ := mem_iUnion.1 hq
    exact ⟨_, _, (x a.1.1).sum_corner_mem a.1.2 q', rfl⟩
  obtain ⟨m, hm, hs, -⟩ := exists_sheetIsotopy hc hF (fun h hh => (hh (hE h)).elim) hS
    fun q hq => .inl (hS' q hq)
  have hm₀ : ∀ q, m (0, q) = q := fun ⟨q, hq⟩ => by
    obtain ⟨a, p, hp, rfl⟩ := hS' q hq
    exact Subtype.ext ((hs 0 a p hp).trans (congrArg (sheet a) (hF₀ a.1 p)))
  let way (w : ↥Γ.supportᶜ) (hw : (w : W.W) ∈ S) (h : ∀ t, (m (t, ⟨w, hw⟩) : W.W) ∈ Γ.supportᶜ) :
      Path w ⟨_, h 1⟩ :=
    { toFun t := ⟨_, h t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (show (m (0, ⟨w, hw⟩) : W.W) = w by rw [hm₀])
      target' := rfl }
  let η' (w : ↥Γ.supportᶜ) : Path (g w) y :=
    if h : ∃ hw : (w : W.W) ∈ S, ∀ t, (m (t, ⟨w, hw⟩) : W.W) ∈ Γ.supportᶜ then
      ((way w h.1 h.2).map g.continuous).trans (η _) else η w
  have key : ∀ (w : ↥Γ.supportᶜ) (hw : (w : W.W) ∈ S),
      (∀ t, (m (t, ⟨w, hw⟩) : W.W) ∈ Γ.supportᶜ) → ∀ w' : ↥Γ.supportᶜ,
        (m (1, ⟨w, hw⟩) : W.W) = w' → ∃ p : Path w w', (∀ t, (p t : W.W) = m (t, ⟨w, hw⟩)) ∧
          (η' w).Homotopic ((p.map g.continuous).trans (η w')) := by
    rintro w hw h w' e
    obtain rfl : ⟨_, h 1⟩ = w' := Subtype.ext e
    refine ⟨way w hw h, fun t => rfl, ?_⟩
    rw [show η' w = ((way w hw h).map g.continuous).trans (η _) from dif_pos ⟨hw, h⟩]
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ z, (s, outward z) ∈ stripBox :=
    fun h z => ⟨h, outward_mem z⟩
  have hside : ∀ (a : Γ.Flank) (u : I) (z : Bool) (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1),
      (m (u, ⟨_, hS a _ (hmem h z)⟩) : W.W) ∈ Γ.supportᶜ := fun a u z s h => by
    have h₁ := (sides_of_corners ((hF u).continuousOn a.1) ((hF u).bijOn a.1)
      ((hF u).map_corner a.1)).1 z s h
    rw [hs u a _ (hmem h z), show F a.1 u (s, outward z) = ((F a.1 u (s, outward z)).1, outward z)
      from Prod.ext rfl h₁]
    exact sheet_outward_notMem a (((hF u).bijOn a.1).mapsTo (hmem h z)).1 z
  refine ⟨η', fun a e z w hw => ?_, ⟨⟨m, hm₀, hm, fun i q => ?_,
    fun i j => Region.RimIsotopy.exists_way_of_eq ?_⟩⟩⟩
  · have hp := hmem (level_mem e) z
    have hw' : (w : W.W) ∈ S := hw ▸ hS a _ hp
    have hfix : ∀ t, m (t, ⟨w, hw'⟩) = ⟨w, hw'⟩ := fun t => by
      have e₁ : (⟨w, hw'⟩ : S) = ⟨_, hS a _ hp⟩ := Subtype.ext hw
      rw [e₁]
      exact Subtype.ext ((hs t a _ hp).trans (congrArg (sheet a) ((hF t).map_corner _ _ _)))
    obtain ⟨p, hp₁, hp₂⟩ := key w hw' (fun t => by rw [hfix]; exact w.2) w (by rw [hfix])
    have hp₃ : p = .refl w :=
      Path.ext (funext fun t => Subtype.ext ((hp₁ t).trans (congrArg Subtype.val (hfix t))))
    rw [hp₃] at hp₂
    exact hp₂.trans (Path.Homotopic.refl_trans _)
  · have hp := (x i.1.1).sum_corner_mem i.1.2 q
    exact (congrArg (sheet _) (hF₁ _ hp).symm).trans (hs 1 _ _ hp).symm
  · obtain ⟨s, h, z, he⟩ := (x i.1.1).exists_sum_vertex i.1.2 j
    have h₁ : RibbonGraph.rowTri x i (stdSimplex.vertex j) =
        sheet (i.1.1.tip, !i.2) (s, outward z) := congrArg (sheet _) he
    have hm : ∀ t, (m (t, ⟨_, mem_iUnion.2 ⟨i, mem_range_self (stdSimplex.vertex j)⟩⟩) : W.W) ∈
        Γ.supportᶜ := fun t => by
      simpa only [h₁] using hside (i.1.1.tip, !i.2) t z s h
    have h₂ : A.rowTri x i (stdSimplex.vertex j) =
        m (1, ⟨_, mem_iUnion.2 ⟨i, mem_range_self (stdSimplex.vertex j)⟩⟩) := by
      have hp := (x i.1.1).sum_corner_mem i.1.2 (stdSimplex.vertex j)
      exact (congrArg (sheet _) (hF₁ _ hp).symm).trans (hs 1 _ _ hp).symm
    have h₃ : RibbonGraph.rowTri x i (stdSimplex.vertex j) ∉ Γ.support :=
      h₁ ▸ sheet_outward_notMem _ h z
    have h₄ : A.rowTri x i (stdSimplex.vertex j) ∉ Γ.support := h₂ ▸ hm 1
    exact ⟨h₃, h₄, key ⟨_, h₃⟩ _ hm ⟨_, h₄⟩ h₂.symm⟩

end FurtherTheory.GraphHQFT.RibbonGraph

end
