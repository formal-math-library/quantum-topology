/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Bordism

/-!
# The corners of the tiles of a graph between surfaces

The ends of the slit of a cut strand are those of the slit of a tile.  The way from there to the
base point of the strand through its box is the way through the tile, led along the strand.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.exists_cornerCurve_eq`: the way in the box.
* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.homotopic_cornerPath`: the two ways to the base point
  of `X` are homotopic.
-/

open Set RibbonGraphB FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior CategoryTheory TensorCat
open FurtherProofs.HQFTComparison
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The places of a box on the left (`b = false`) or on the right of its middle line, and higher the
farther they are from the level `e`. -/
def besideBox (b e : Bool) : Set (ℝ × ℝ × ℝ) :=
  box ∩ {q | (bif b then 1 / 2 else -1 / 2) < q.2.2 + (bif b then 1 else -1) * q.1} ∩
    {q | (bif e then 1 / 2 else -1 / 2) < q.2.2 + (bif e then 1 else -1) * q.2.1}

theorem convex_besideBox (b e : Bool) : Convex ℝ (besideBox b e) := by
  have h : ∀ c : ℝ, IsLinearMap ℝ fun q : ℝ × ℝ × ℝ => q.2.2 + c * q.1 := fun c =>
    ⟨fun p q => by simp only [Prod.snd_add, Prod.fst_add]; ring, fun a p => by
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring⟩
  have h' : ∀ c : ℝ, IsLinearMap ℝ fun q : ℝ × ℝ × ℝ => q.2.2 + c * q.2.1 := fun c =>
    ⟨fun p q => by simp only [Prod.snd_add, Prod.fst_add]; ring, fun a p => by
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring⟩
  exact (((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))).inter
    (convex_halfSpace_gt (h _) _)).inter (convex_halfSpace_gt (h' _) _)

theorem boxMix_mem_besideBox {b e : Bool} {p q : ℝ × ℝ × ℝ} (hp : p ∈ besideBox b e)
    (hq : q ∈ besideBox b e) (s : I) : boxMix p q s ∈ besideBox b e :=
  convex_besideBox b e hp hq (by linarith [s.2.2]) s.2.1 (by ring)

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) {r : Γ.Strand}

/-- These places are off the graph in a cut strand. -/
theorem thick_notMem_of_mem_besideBox (hr : r.1.1 ∈ Γ.cut) {b : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ besideBox b r.1.2) : Γ.thick r q ∈ Γ.supportᶜ := by
  obtain ⟨⟨hq, h₁⟩, h₂⟩ := hq
  by_cases hz : q.2.2 = 0
  · refine Γ.arc_notMem_beside r.1.1 r.1.2 hq (fun h => ?_) (fun h => ⟨hr, ?_⟩) fun h => ⟨hr, ?_⟩
    · simp only [mem_ofPred_eq, hz, h] at h₁
      cases b <;> norm_num at h₁
    all_goals
      simp only [mem_ofPred_eq, hz, h] at h₂
      rcases he : r.1.2 with _ | _ <;> simp only [he, cond_true, cond_false] at h₂ ⊢
      norm_num at h₂
  · exact Γ.arc_notMem r.1.1 r.1.2 hq hz

/-- **The curve from an end of the slit** of a cut strand to its base point runs beside the middle
line. -/
theorem exists_cornerCurve_eq (hr : r.1.1 ∈ Γ.cut) (b : Bool) : ∃ a : C(I, ℝ × ℝ × ℝ),
    a 0 = ((endBox b).1, level r.1.2, (endBox b).2.2) ∧ a 1 = (1 / 2, 1, 1) ∧
      ∀ s, a s ∈ besideBox b r.1.2 ∧ (Γ.cornerCurve (.inr (r, b)) s : W.W) = Γ.thick r (a s) := by
  have hl : Γ.slitLevel r = level r.1.2 := if_pos hr
  have h₀ : Γ.endPlace r b ∈ besideBox b r.1.2 := by
    refine ⟨⟨Γ.endPlace_mem r b, ?_⟩, ?_⟩
    · cases b <;> norm_num [endPlace, endBox]
    · rcases he : r.1.2 with _ | _ <;> cases b <;> norm_num [endPlace, endBox, hl, he, level]
  have h₁ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ besideBox b r.1.2 := by
    refine ⟨⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · cases b <;> norm_num
    · cases r.1.2 <;> norm_num
  cases b
  · exact ⟨⟨boxMix (Γ.endPlace r false) (1 / 2, 1, 1) ∘ Subtype.val, by unfold boxMix; fun_prop⟩,
      by simp [boxMix, endPlace, hl], by simp [boxMix],
      fun s => ⟨boxMix_mem_besideBox h₀ h₁ s, rfl⟩⟩
  · have h₂ : ((1 : ℝ), Γ.slitLevel r, (1 : ℝ)) ∈ besideBox true r.1.2 := by
      refine ⟨⟨⟨by norm_num, Γ.slitLevel_mem r, by norm_num⟩, by norm_num⟩, ?_⟩
      rcases he : r.1.2 with _ | _ <;> norm_num [hl, he, level]
    let seg (p q : ℝ × ℝ × ℝ) : Path p q :=
      ⟨⟨fun s => boxMix p q s, by unfold boxMix; fun_prop⟩, by simp [boxMix], by simp [boxMix]⟩
    let p := (seg (Γ.endPlace r true) (1, Γ.slitLevel r, 1)).trans (seg _ (1 / 2, 1, 1))
    refine ⟨p.toContinuousMap, p.source.trans (by simp [endPlace, hl]), p.target, fun s => ?_⟩
    have hp : p s = _ := Path.trans_apply _ _ s
    have hc : (Γ.rightCurve r s : W.W) = _ := congrArg Subtype.val (Path.trans_apply _ _ s)
    change p s ∈ _ ∧ (Γ.rightCurve r s : W.W) = Γ.thick r (p s)
    rw [hp, hc]
    split_ifs
    exacts [⟨boxMix_mem_besideBox h₀ h₂ _, rfl⟩, ⟨boxMix_mem_besideBox h₂ h₁ _, rfl⟩]

/-- **The way to the base point from an end of the slit of a tile** is that of the strand there. -/
theorem Colouring.homotopic_cornerPath {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w}
    [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
    {Γ : CutGraph W} {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g) {r : Γ.Strand}
    (hr : r.1.1 ∈ Γ.cut) {L : TiledSurface X x} {i : L.M → W.W} {a : Fin L.marks}
    (ht : ∀ q ∈ unitTile, i (L.tile a q) = Γ.tile r.1.1 r.1.2 q)
    (hi : ∀ (m : L.Off) h, g ⟨i m.1, h⟩ = L.charMap.1 m)
    {T : Path.Homotopic.Quotient x (L.charMap.1 (L.pushed a))}
    {p : Path (L.charMap.1 (L.pushed a)) (g (Γ.strandBase r))}
    (hp : LiesAlong g (fun s => Γ.thick r (1 / 2, (1 - s) * level r.1.2 + s, 1)) p)
    (hT : T.trans (.mk p) = .mk (u.strandTrack r)) {b : Bool}
    {ξ : Path (L.charMap.1 (L.corner a b)) x}
    (hξ : .mk ξ = ((Path.Homotopic.Quotient.mk (L.cornerCurve a b)).map L.charMap.1).trans T.symm)
    (h : g ⟨Γ.corner (.inr (r, b)), Γ.corner_mem _⟩ = L.charMap.1 (L.corner a b)) :
    (ξ.cast h rfl).Homotopic (u.cornerPath (.inr (r, b))) := by
  classical
  have aux : ∀ {y y' z : X} (h : y = y') (ξ : Path y' x) (c : Path y z) (t : Path x z),
      .mk ξ = (Path.Homotopic.Quotient.mk (c.cast h.symm rfl)).trans (.mk t.symm) →
        (ξ.cast h rfl).Homotopic (c.trans t.symm) := by
    rintro y _ z rfl ξ c t hc
    exact Path.Homotopic.Quotient.eq.1 hc
  refine aux h ξ _ (u.strandTrack r) (hξ.trans ?_)
  let f (q : ℝ × ℝ × ℝ) : X := if h : Γ.thick r q ∈ Γ.supportᶜ then g ⟨_, h⟩ else x
  have hf : ∀ {q}, q ∈ besideBox b r.1.2 → ∀ h, f q = g ⟨Γ.thick r q, h⟩ := fun _ h => dif_pos h
  obtain ⟨c, h₀, h₁, hc⟩ := Γ.exists_cornerCurve_eq hr b
  have hK : ((1 / 2 : ℝ), level r.1.2, (1 : ℝ)) ∈ besideBox b r.1.2 := by
    refine ⟨⟨⟨by norm_num, by cases r.1.2 <;> norm_num [level], by norm_num⟩, ?_⟩, ?_⟩
    · cases b <;> norm_num
    · cases r.1.2 <;> norm_num [level]
  have hK' : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ besideBox b r.1.2 := h₁ ▸ (hc 1).1
  have m₁ (s : I) : ((TiledSurface.slitMix b s).1, level r.1.2, (TiledSurface.slitMix b s).2) ∈
      besideBox b r.1.2 := by
    convert boxMix_mem_besideBox (h₀ ▸ (hc 0).1) hK s using 1
    simp [boxMix, TiledSurface.slitMix, TiledSurface.slitEnd, ← add_mul]
  have m₂ (s : I) : ((1 / 2 : ℝ), (1 - s) * level r.1.2 + s, (1 : ℝ)) ∈ besideBox b r.1.2 := by
    convert boxMix_mem_besideBox hK hK' s using 1
    simp [boxMix, ← add_mul]
  have key := DiscEmbedding.homotopic_trans_of_convex (g := f) (convex_besideBox b r.1.2) ?_
    (γ₁ := (L.cornerCurve a b).map L.charMap.1.continuous) (γ₂ := p)
    (γ := ((Γ.cornerCurve (.inr (r, b))).map g.continuous).cast h.symm rfl)
    (fun s => ((TiledSurface.slitMix b s).1, level r.1.2, (TiledSurface.slitMix b s).2))
    (fun s => (1 / 2, (1 - s) * level r.1.2 + s, 1)) c (by unfold TiledSurface.slitMix; fun_prop)
    (by fun_prop) c.continuous ?_ ?_ (fun s => (hc s).1) ?_ ?_ ?_ ?_ ?_ ?_
  · have hT' : T.symm = (Path.Homotopic.Quotient.mk p).trans (.mk (u.strandTrack r).symm) := by
      obtain ⟨T, rfl⟩ := Path.Homotopic.Quotient.mk_surjective T
      have e : Path.Homotopic.Quotient.mk (u.strandTrack r).symm =
          (Path.Homotopic.Quotient.mk p).symm.trans (.mk T.symm) :=
        (congrArg Path.Homotopic.Quotient.symm hT).symm.trans
          (congrArg Path.Homotopic.Quotient.mk (Path.trans_symm T p))
      rw [e, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
      rfl
    rw [hT', ← Path.Homotopic.Quotient.trans_assoc]
    exact congrArg (fun q => Path.Homotopic.Quotient.trans q (.mk (u.strandTrack r).symm))
      (Path.Homotopic.Quotient.eq.2 key)
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h₀ : Continuous fun q : besideBox b r.1.2 => g ⟨Γ.thick r q,
        Γ.thick_notMem_of_mem_besideBox hr q.2⟩ :=
      g.continuous.comp (((Γ.continuousOn_arc r.1.1 r.1.2).comp_continuous continuous_subtype_val
        fun q => q.2.1.1).subtype_mk _)
    exact h₀.congr fun q => (hf q.2 _).symm
  · exact m₁
  · exact m₂
  · intro s
    have e := ht _ (TiledSurface.slitMix_mem b s)
    have hm : i (L.cornerCurve a b s).1 ∈ Γ.supportᶜ := by
      rw [show i (L.cornerCurve a b s).1 = _ from e]
      exact Γ.thick_notMem_of_mem_besideBox hr (m₁ s)
    refine (hi (L.cornerCurve a b s) hm).symm.trans ?_
    rw [hf (m₁ s) (Γ.thick_notMem_of_mem_besideBox hr (m₁ s))]
    exact congrArg g (Subtype.ext e)
  · intro s
    obtain ⟨h, e⟩ := hp s
    exact e.trans (hf (m₂ s) h).symm
  · intro s
    rw [hf (hc s).1 (Γ.thick_notMem_of_mem_besideBox hr (hc s).1)]
    exact congrArg g (Subtype.ext (hc s).2)
  · simp [TiledSurface.slitMix]
  · simp [TiledSurface.slitMix, h₀, TiledSurface.slitEnd]
  · simp [h₁]

end CutGraph

end FurtherTheorems.GraphHQFT

end
