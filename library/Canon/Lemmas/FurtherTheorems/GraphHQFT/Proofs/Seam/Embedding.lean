/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Halves

/-!
# Cut graphs glued along parts of the boundary

Two cut graphs are embedded in a third one, and their manifolds make up that of the third and meet
in their boundaries only.  Where a cut arc of the one ends and the third graph goes on, a cut arc of
the other begins.  So the halves of the arcs of both are halves of the arcs of the third, on the
same lines.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding`: embeddings of cut graphs.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsGlued`: a cut graph is glued from two.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsGlued.halves`: the halves of its arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsOver`: halves that are those of an embedded graph.
-/

open Set Function RibbonGraphB AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {V V' W : HQFT.Cobordism.{0} 2}

/-- **An embedding of a cut graph** into a larger one: an embedding of the manifolds that preserves
orientation, which is read in local homology.  Coupons go to coupons and arcs into arcs, on the same
lines, and an end on the boundary goes to an end if the arc is cut there. -/
structure Embedding (Γ : CutGraph V) (Δ : CutGraph W) extends Part Γ Δ where
  /-- The embedding of the manifolds. -/
  map : C(V.W, W.W)
  injective_map : Injective map
  isLocalCycleAt : ∀ v, (𝓡∂ (2 + 1)).IsInteriorPoint v → ∀ c : singularChain V.W 3,
    Manifold.IsLocalCycleAt V.orientation.toOrientation c v →
      Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 map c) (map v)
  map_coupon : ∀ c, ∀ p ∈ box, map (Γ.coupon c p) = Δ.coupon (coupon c) p
  exists_map_arc : ∀ a e, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    map (Γ.arc a e p) = Δ.arc (toPart.arc a e) e (p.1, t, p.2.2)
  map_tile : ∀ a e, toPart.arc a e ∈ Δ.cut → ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    map (Γ.tile a e (s, z)) = Δ.tile (toPart.arc a e) e (s, z)

namespace Embedding

variable {Γ : CutGraph V} {Γ' : CutGraph V'} {Δ : CutGraph W} (F : Embedding Γ Δ)
  (F' : Embedding Γ' Δ)

theorem arc_notMem {a : Γ.Arc} (ha : a ∉ Γ.cut) (e : Bool) : F.arc a e ∉ Δ.cut := by
  rw [F.arc_of_notMem ha]
  exact F.notMem_cut a ha

theorem exists_map_half (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) :
    ∃ t ∈ Icc (0 : ℝ) 1, F.map (Γ.half a e p) = Δ.arc (F.arc a e) e (p.1, t, p.2.2) := by
  obtain ⟨t, ht, h, -⟩ := Γ.exists_half_eq a e hp
  rw [h]
  exact F.exists_map_arc a e (p.1, t, p.2.2) ⟨hp.1.1, ht, hp.1.2.2⟩

/-- The feet of the halves go to feet. -/
theorem map_half_foot (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (h : p.2.1 = cond e 0 1) : F.map (Γ.half a e p) = Δ.arc (F.arc a e) e p := by
  obtain ⟨s, t, z⟩ := p
  obtain rfl : t = level (!e) := h.trans (by cases e <;> rfl)
  obtain ⟨⟨hs, -, hz⟩, -⟩ := hp
  obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a e
  obtain ⟨δ', hδ', H'⟩ := Δ.arc_foot (F.arc a e) e
  have H := H s hs z hz 0 (by simpa using hδ)
  have H' := H' s hs z hz 0 (by simpa using hδ')
  rw [add_zero, mul_zero, add_zero] at H H'
  have e₁ : Γ.half a e (s, level (!e), z) = Γ.arc a e (s, level (!e), z) := by
    by_cases ha : a ∈ Γ.cut
    · rw [Γ.half_of_mem ha]
      cases e <;> norm_num [level]
    · exact Γ.half_of_notMem ha e _
  have hp : (portPlace (Γ.size (Γ.foot a e).1) (Γ.foot a e).2 s, level e, z) ∈ box :=
    ⟨FurtherTheory.GraphHQFT.RibbonGraph.portPlace_mem _ hs, by cases e <;> norm_num [level], hz⟩
  rw [e₁, H, H', F.map_coupon _ _ hp]
  refine Eq.trans ?_ (congrArg (fun i : Δ.Arc =>
    Δ.coupon i.1 (portPlace (Δ.size i.1) i.2 s, level e, z)) (F.foot_arc a e)).symm
  simp only [Part.slot, portPlace, Fin.val_cast, F.size_eq]

/-- Other halves of the arcs of the larger graph are **over the embedded graph** if they are the
images of its halves. -/
def IsOver (H : Δ.Halves) : Prop :=
  ∀ a e p, H.half (F.arc a e) e p = F.map (Γ.half a e p)

/-- **Where the one graph ends in the other**: a cut arc that goes on does so in a cut arc of the
other graph, from tile to tile. -/
def GoesOn : Prop :=
  ∀ a ∈ Γ.cut, ∀ e, F.arc a e ∉ Δ.cut → ∃ a' ∈ Γ'.cut, F'.arc a' (!e) = F.arc a e ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F'.map (Γ'.tile a' (!e) (s, z)) = F.map (Γ.tile a e (s, z))

/-- **A cut graph glued from two**: together they have all coupons, their manifolds make up the
whole manifold and meet in parts of their boundaries that are inside, and their arcs go on in one
another. -/
structure IsGlued : Prop where
  bijective_coupon : Bijective (Sum.elim F.coupon F'.coupon)
  range_union : range F.map ∪ range F'.map = univ
  mem_boundary : ∀ v v', F.map v = F'.map v' → v ∈ (𝓡∂ (2 + 1)).boundary V.W ∧
    v' ∈ (𝓡∂ (2 + 1)).boundary V'.W ∧ F.map v ∉ (𝓡∂ (2 + 1)).boundary W.W
  goesOn : F.GoesOn F'
  goesOn' : F'.GoesOn F

namespace IsGlued

variable {F F'} (h : F.IsGlued F')

include h in
theorem symm : F'.IsGlued F where
  bijective_coupon := by
    convert h.bijective_coupon.comp (Equiv.sumComm _ _).bijective using 1
    exact funext fun c => by cases c <;> rfl
  range_union := (union_comm _ _).trans h.range_union
  mem_boundary v v' e := by
    obtain ⟨h₁, h₂, h₃⟩ := h.mem_boundary v' v e.symm
    exact ⟨h₂, h₁, e.symm ▸ h₃⟩
  goesOn := h.goesOn'
  goesOn' := h.goesOn

include h in
theorem arc_ne (a : Γ.Arc) (a' : Γ'.Arc) (e : Bool) : F.arc a e ≠ F'.arc a' e := fun e' =>
  Sum.inl_ne_inr ((F.bijective_arc h.bijective_coupon e).1 (a₁ := .inl a) (a₂ := .inr a') e')

include h in
theorem injective_arc (e : Bool) : Injective (F.arc · e) :=
  (F.bijective_arc h.bijective_coupon e).1.comp Sum.inl_injective

include h in
/-- The two halves of an arc in the same part. -/
theorem map_half_eq_iff {a a' : Γ.Arc} {e : Bool} (ha : F.arc a' (!e) = F.arc a e)
    {p p' : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) (hp' : p' ∈ halfBox (!e)) :
    F.map (Γ.half a e p) = F.map (Γ.half a' (!e) p') ↔ p = p' ∧ F.arc a e ∉ Δ.cut := by
  rw [F.injective_map.eq_iff, Γ.half_eq_half_iff hp hp']
  constructor
  · rintro ⟨rfl, rfl, he | he⟩
    · cases e <;> simp at he
    · exact ⟨rfl, F.arc_notMem he e⟩
  · rintro ⟨rfl, hc⟩
    have hcut : a ∉ Γ.cut := fun hm => by
      obtain ⟨b, -, hb, -⟩ := h.goesOn a hm e hc
      exact h.arc_ne a' b (!e) (ha.trans hb.symm)
    exact ⟨h.injective_arc (!e) ((F.arc_of_notMem hcut _).trans
      ((F.arc_of_notMem hcut _).symm.trans ha.symm)), rfl, .inr hcut⟩

include h in
/-- The two halves of an arc in different parts. -/
theorem map_half_eq_map_half_iff {a : Γ.Arc} {a' : Γ'.Arc} {e : Bool}
    (ha : F'.arc a' (!e) = F.arc a e) {p p' : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e)
    (hp' : p' ∈ halfBox (!e)) :
    F.map (Γ.half a e p) = F'.map (Γ'.half a' (!e) p') ↔ p = p' ∧ F.arc a e ∉ Δ.cut := by
  have hcut : F.arc a e ∉ Δ.cut → a ∈ Γ.cut := fun hc => by
    by_contra hm
    exact h.arc_ne a a' (!e) ((F.arc_of_notMem hm _).trans ((F.arc_of_notMem hm e).symm.trans
      ha.symm))
  have tile : F.arc a e ∉ Δ.cut → ∀ {p : ℝ × ℝ × ℝ}, p ∈ box → p.2.1 = 1 / 2 →
      F.map (Γ.half a e p) = F'.map (Γ'.half a' (!e) p) := fun hc {p} hp ht => by
    obtain ⟨b, hb, hba, H⟩ := h.goesOn a (hcut hc) e hc
    obtain rfl : b = a' := h.symm.injective_arc (!e) (hba.trans ha.symm)
    obtain ⟨s, t, z⟩ := p
    obtain rfl : t = 1 / 2 := ht
    rw [Γ.half_middle (hcut hc), Γ'.half_middle hb, H s hp.1 z hp.2.2]
  constructor
  · intro e'
    obtain ⟨hb, hb', -⟩ := h.mem_boundary _ _ e'
    have h₁ := ((Γ.half_mem_boundary_iff a e hp).1 hb).2
    have h₂ := ((Γ'.half_mem_boundary_iff a' (!e) hp').1 hb').2
    have hc : F.arc a e ∉ Δ.cut := fun hc => by
      obtain ⟨t, ht, h₃⟩ := F.exists_map_half a e hp
      obtain ⟨t', ht', h₄⟩ := F'.exists_map_half a' (!e) hp'
      rw [h₃, h₄, ha] at e'
      have hd := Δ.cut_disjoint _ hc
      have m₁ := mem_image_of_mem (Δ.arc (F.arc a e) e)
        (show (p.1, t, p.2.2) ∈ box from ⟨hp.1.1, ht, hp.1.2.2⟩)
      have m₂ := mem_image_of_mem (Δ.arc (F.arc a e) (!e))
        (show (p'.1, t', p'.2.2) ∈ box from ⟨hp'.1.1, ht', hp'.1.2.2⟩)
      cases e
      · exact hd.ne_of_mem m₁ m₂ e'
      · exact hd.ne_of_mem m₂ m₁ e'.symm
    refine ⟨?_, hc⟩
    rw [tile hc hp.1 h₁, F'.injective_map.eq_iff, Γ'.half_eq_half_iff _ hp'] at e'
    · exact e'.2.1
    · exact ⟨hp.1, by cases e; exacts [h₁.le, h₁.ge]⟩
  · rintro ⟨rfl, hc⟩
    refine tile hc hp.1 (le_antisymm ?_ ?_) <;> have := hp.2 <;> have := hp'.2 <;> cases e <;>
      assumption

/-- The half of an arc of the glued graph: the image of a half in one of the parts. -/
def half (b : Δ.Arc) (e : Bool) (p : ℝ × ℝ × ℝ) : W.W :=
  Sum.elim (fun a => F.map (Γ.half a e p)) (fun a => F'.map (Γ'.half a e p))
    ((Equiv.ofBijective _ (F.bijective_arc h.bijective_coupon e)).symm b)

theorem half_arc (a : Γ.Arc) (e : Bool) (p : ℝ × ℝ × ℝ) :
    h.half (F.arc a e) e p = F.map (Γ.half a e p) :=
  congrArg (Sum.elim (fun a => F.map (Γ.half a e p)) fun a => F'.map (Γ'.half a e p))
    ((Equiv.ofBijective _ (F.bijective_arc h.bijective_coupon e)).symm_apply_apply (.inl a))

theorem half_arc' (a : Γ'.Arc) (e : Bool) (p : ℝ × ℝ × ℝ) :
    h.half (F'.arc a e) e p = F'.map (Γ'.half a e p) :=
  congrArg (Sum.elim (fun a => F.map (Γ.half a e p)) fun a => F'.map (Γ'.half a e p))
    ((Equiv.ofBijective _ (F.bijective_arc h.bijective_coupon e)).symm_apply_apply (.inr a))

include h in
theorem exists_arc_eq (b : Δ.Arc) (e : Bool) : (∃ a, F.arc a e = b) ∨ ∃ a, F'.arc a e = b := by
  obtain ⟨a | a, rfl⟩ := (F.bijective_arc h.bijective_coupon e).2 b
  exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]

/-- **The halves of the arcs of the glued graph.** -/
def halves : Δ.Halves where
  half := h.half
  continuousOn b e := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e
    · exact (F.map.continuous.comp_continuousOn (Γ.continuousOn_half a e)).congr fun p _ =>
        h.half_arc a e p
    · exact (F'.map.continuous.comp_continuousOn (Γ'.continuousOn_half a e)).congr fun p _ =>
        h.half_arc' a e p
  exists_eq b e p hp := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e
    · rw [h.half_arc]
      exact F.exists_map_half a e hp
    · rw [h.half_arc']
      exact F'.exists_map_half a e hp
  foot_eq b e p hp hf := by
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e
    · exact (h.half_arc a e p).trans (F.map_half_foot a e hp hf)
    · exact (h.half_arc' a e p).trans (F'.map_half_foot a e hp hf)
  tile_eq b hb e p hp ht := by
    obtain ⟨s, t, z⟩ := p
    obtain rfl : t = 1 / 2 := ht
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e
    · have ha : a ∈ Γ.cut := by_contra fun ha => F.arc_notMem ha e hb
      rw [h.half_arc, Γ.half_middle ha, F.map_tile a e hb s hp.1.1 z hp.1.2.2]
    · have ha : a ∈ Γ'.cut := by_contra fun ha => F'.arc_notMem ha e hb
      rw [h.half_arc', Γ'.half_middle ha, F'.map_tile a e hb s hp.1.1 z hp.1.2.2]
  half_eq_iff b {e e' p p'} hp hp' := by
    by_cases he : e' = e
    · subst he
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e'
      · simp [h.half_arc, F.injective_map.eq_iff, Γ.half_eq_half_iff hp hp']
      · simp [h.half_arc', F'.injective_map.eq_iff, Γ'.half_eq_half_iff hp hp']
    · obtain rfl : e' = !e := by cases e <;> cases e' <;> simp at he ⊢
      have hor : (e = (!e) ∨ b ∉ Δ.cut) ↔ b ∉ Δ.cut := by simp
      rw [hor]
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e
      · rw [h.half_arc]
        obtain ⟨a', ha⟩ | ⟨a', ha⟩ := h.exists_arc_eq (F.arc a e) (!e)
        · rw [← h.map_half_eq_iff ha hp hp', ← ha, h.half_arc]
        · rw [← h.map_half_eq_map_half_iff ha hp hp', ← ha, h.half_arc']
      · rw [h.half_arc']
        obtain ⟨a', ha⟩ | ⟨a', ha⟩ := h.exists_arc_eq (F'.arc a e) (!e)
        · rw [← h.symm.map_half_eq_map_half_iff ha hp hp', ← ha, h.half_arc]
        · rw [← h.symm.map_half_eq_iff ha hp hp', ← ha, h.half_arc']

theorem isOver : F.IsOver h.halves :=
  h.half_arc

theorem isOver' : F'.IsOver h.halves :=
  h.half_arc'

end IsGlued

end Embedding

end FurtherTheorems.GraphHQFT.CutGraph

end
