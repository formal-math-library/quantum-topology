/-
Colour matrices of subdivisions against gauges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairing

/-!
# Gauges under subdivision

A coloured straight foam of a subdivision has the open weight one with the same data at both
ends: its surfaces are annuli and its positive arcs are upright.  So the straight foam
takes the factors of the coloured webs to each other.

* `GlFoam.IsSubdivision.openWeight_downFoam`: the weight.
* `GlFoam.IsSubdivision.colourMatrix_downFoam_mul_levelGauge`: the transport.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

/-- Upright paths over reference points and the references at both ends form one circle for each
reference. -/
theorem arcCircleCount_upright {R : Finset ((ℝ × ℝ) × (ℝ × ℝ))}
    (h₁ : Set.InjOn Prod.fst (R : Set ((ℝ × ℝ) × (ℝ × ℝ))))
    (h₂ : Set.InjOn Prod.snd (R : Set ((ℝ × ℝ) × (ℝ × ℝ))))
    (hd : ∀ r ∈ R, ∀ r' ∈ R, r.1 ≠ r'.2) :
    arcCircleCount (V := (ℝ × ℝ) × ℝ)
        (Sum.elim (Sum.elim (fun r : ↥R => (r.1.1, (0 : ℝ))) fun r : ↥R => (r.1.2, 1))
          (Sum.elim (fun r : ↥R => (r.1.2, 0)) fun r : ↥R => (r.1.1, 1)))
        (Sum.elim (Sum.elim (fun r : ↥R => (r.1.1, (1 : ℝ))) fun r : ↥R => (r.1.2, 0))
          (Sum.elim (fun r : ↥R => (r.1.1, 0)) fun r : ↥R => (r.1.2, 1))) = R.card := by
  classical
  refine (arcCircleCount_eq_card_cycles _ _ (Sum.elim (Sum.elim id id) (Sum.elim id id)) 1
    (fun r => .inl (.inl r)) ?_ ?_ (fun _ => rfl) fun _ => .refl _).trans ?_
  · intro e e' he
    have key : ∀ r r' : ↥R, r.1.1 = r'.1.1 ∨ r.1.2 = r'.1.2 ∨ r.1.1 = r'.1.2 ∨ r.1.2 = r'.1.1 →
        (1 : Equiv.Perm ↥R).SameCycle r r' := by
      rintro r r' (h | h | h | h)
      · rw [Subtype.ext (h₁ r.2 r'.2 h)]
      · rw [Subtype.ext (h₂ r.2 r'.2 h)]
      · exact absurd h (hd _ r.2 _ r'.2)
      · exact absurd h.symm (hd _ r'.2 _ r.2)
    rcases e with (r | r) | (r | r) <;> rcases e' with (r' | r') | (r' | r') <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
        and_true] at he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, id] <;>
      first
        | exact key r r' (.inl he) | exact key r r' (.inr (.inl he))
        | exact key r r' (.inr (.inr (.inl he))) | exact key r r' (.inr (.inr (.inr he)))
  · rintro ((r | r) | (r | r))
    · exact .refl _
    · exact (Relation.EqvGen.rel (Sum.inl (Sum.inr r)) (Sum.inr (Sum.inl r)) rfl).trans _ _ _
        (.rel _ _ rfl)
    · exact .rel _ _ rfl
    · exact (Relation.EqvGen.rel (Sum.inl (Sum.inl r)) (Sum.inr (Sum.inr r)) rfl).symm _ _
  · rw [Equiv.Perm.card_cycles_one, Nat.card_eq_fintype_card, Fintype.card_coe]

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- **A straight foam weighs one.** -/
theorem openWeight_downFoam (c : Colouring N h.downFoam.toSlab.toFoam) {L : LevelData N}
    (hf₀ : FoamBetween.IsFillable (h.downFoam.toSlab.bottomPigments c))
    (hf₁ : FoamBetween.IsFillable (h.downFoam.toSlab.topPigments c))
    (h₀ : L.Fits (h.downFoam.toSlab.bottomPigments c))
    (h₁ : L.Fits (h.downFoam.toSlab.topPigments c)) :
    c.openWeight L L = 1 := by
  classical
  have hγ : Γ.IsColouring (h.downFoam.bottomPigments c) := hf₀.isColouring
  have hc := (h.downFoam_pigments c).1
  have hbi : ∀ i j, eulerChar h.downFoam.toSlab.vertex (c.bichrome i j) = 0 :=
    h.carriesColourings_down.eulerChar_eq_zero c
  have hmono : ∀ i, eulerChar h.downFoam.toSlab.vertex (c.monochrome i) = 0 := fun i => by
    refine Eq.trans (congrArg (eulerChar _) (Finset.ext fun t => ?_))
      (h.eulerChar_straight_select c hγ hc (isCurveSelection_monochrome i))
    simp only [Colouring.monochrome, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => Finset.mem_filter.2 ⟨Finset.mem_univ t, hi⟩,
      fun hi => (Finset.mem_filter.1 hi).2⟩
  have hcount : ∀ i j, i < j →
      c.openCircleCount i j (L.refs i j) (L.refs i j) = (L.refs i j).card := by
    intro i j hij
    obtain ⟨a₀, a₁⟩ :=
      h.downFoam.toSlab.startsAt_endsAt_bottom c (i := i) (j := j)
    obtain ⟨b₁, b₀⟩ := h.downFoam.toSlab.endsAt_startsAt_top c (i := i) (j := j)
    have r₀ := h₀.refs i j hij
    have r₁ := h₁.refs i j hij
    rw [← a₀, ← a₁] at r₀
    rw [← b₁, ← b₀] at r₁
    let R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop := fun u v => ∃ (p : ℝ × ℝ) (l : Fin 3),
      Parted (Γ.coloursAt (h.downFoam.bottomPigments c) p) i j ∧
        u = (p, subdivisionLevel false l.castSucc) ∧ v = (p, subdivisionLevel false l.succ)
    have hiff := h.straight_circleEdge_iff c hc i j
    have hR : SlabFoam.HasArcs c i j R := by
      refine ⟨fun u hu => ?_, fun u v huv => ?_⟩
      · obtain ⟨p, l, hp, he⟩ := (hiff _).1 ⟨u, hu, rfl⟩
        exact ⟨_, _, ⟨p, l, hp, rfl, rfl⟩, he⟩
      · obtain ⟨p, l, hp, rfl, rfl⟩ := huv
        exact (hiff _).2 ⟨p, l, hp, rfl⟩
    have hchain : ∀ (p : ℝ × ℝ) (l : Fin 4),
        Parted (Γ.coloursAt (h.downFoam.bottomPigments c) p) i j →
          Relation.EqvGen R (p, 0) (p, subdivisionLevel false l) := by
      intro p l hp
      induction l using Fin.induction with
      | zero => simp [subdivisionLevel]; exact .refl _
      | succ l ih => exact ih.trans _ _ _ (.rel _ _ ⟨p, l, hp, rfl, rfl⟩)
    have hparted : ∀ p, p ∈ c.startsAt i j 0 ∨ p ∈ c.startsAt i j 1 →
        Parted (Γ.coloursAt (h.downFoam.bottomPigments c) p) i j := by
      intro p hp
      obtain ⟨x, z, hx⟩ : ∃ (x : c.PositiveSides i j) (z : ℝ),
          head h.downFoam.toSlab.vertex x.1 = (p, z) := by
        rcases hp with ⟨x, hx⟩ | ⟨x, hx⟩
        exacts [⟨x, _, hx⟩, ⟨x, _, hx⟩]
      obtain ⟨q, l, hq, he⟩ := (hiff _).1 ⟨x.1, x.2.1, rfl⟩
      have : (p, z) ∈ s((q, subdivisionLevel false l.castSucc), (q, subdivisionLevel false l.succ)) :=
        he ▸ hx ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 this with e | e <;> rw [(Prod.mk.inj e).1] <;> exact hq
    have hfull : ∀ p, p ∈ c.startsAt i j 0 ∨ p ∈ c.startsAt i j 1 →
        Relation.EqvGen R (p, 0) (p, 1) := fun p hp => by
      have := hchain p 3 (hparted p hp)
      simpa [subdivisionLevel] using this
    have hexit : ∀ u v, R u v → ∃ w, (w.2 = 0 ∨ w.2 = 1) ∧ Relation.EqvGen R u w := by
      rintro u v ⟨p, l, hp, rfl, -⟩
      exact ⟨(p, 0), .inl rfl, (hchain p _ hp).symm _ _⟩
    have dz : ∀ (z : ℝ), z = 0 ∨ z = 1 → ∀ p ∈ c.startsAt i j z, p ∉ c.endsAt i j z :=
      fun z hz p hp hp' => Set.disjoint_left.1
        (SlabFoam.disjoint_startsAt_endsAt h.downFoam.toSlab c i j hz) hp hp'
    have hd : ∀ r ∈ L.refs i j, ∀ r' ∈ L.refs i j, r.1 ≠ r'.2 := fun r hr r' hr' e =>
      dz 0 (.inl rfl) r.1 ((r₀.mem_up _).2 ⟨r, hr, rfl⟩)
        ((r₀.mem_down _).2 ⟨r', hr', e.symm⟩)
    rw [SlabFoam.openCircleCount_eq_paths hf₀ hf₁ r₀ r₁ hR hexit
      (sP := Sum.elim (fun r : ↥(L.refs i j) => (r.1.1, (0 : ℝ)))
        fun r : ↥(L.refs i j) => (r.1.2, 1))
      (tP := Sum.elim (fun r : ↥(L.refs i j) => (r.1.1, (1 : ℝ)))
        fun r : ↥(L.refs i j) => (r.1.2, 0))]
    · exact arcCircleCount_upright r₀.fst_injOn r₀.snd_injOn hd
    · refine Function.Injective.sumElim
        (fun r r' e => Subtype.ext (r₀.fst_injOn r.2 r'.2 (Prod.ext_iff.1 e).1))
        (fun r r' e => Subtype.ext (r₀.snd_injOn r.2 r'.2 (Prod.ext_iff.1 e).1))
        fun r r' e => zero_ne_one (congrArg Prod.snd e)
    · rintro (r | r)
      · exact hfull _ (.inl ((r₀.mem_up _).2 ⟨r.1, r.2, rfl⟩))
      · exact (hfull _ (.inr ((r₁.mem_down _).2 ⟨r.1, r.2, rfl⟩))).symm _ _
    · rintro ⟨p, z⟩
      simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, r₀.mem_up, r₁.mem_down]
      constructor
      · rintro (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
        exacts [.inl ⟨rfl, r.1, r.2, rfl⟩, .inr ⟨rfl, r.1, r.2, rfl⟩]
      · rintro (⟨rfl, r, hr, rfl⟩ | ⟨rfl, r, hr, rfl⟩)
        exacts [.inl ⟨⟨r, hr⟩, rfl, rfl⟩, .inr ⟨⟨r, hr⟩, rfl, rfl⟩]
    · rintro ⟨p, z⟩
      simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, r₀.mem_down, r₁.mem_up]
      constructor
      · rintro (⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩)
        exacts [.inr ⟨rfl, r.1, r.2, rfl⟩, .inl ⟨rfl, r.1, r.2, rfl⟩]
      · rintro (⟨rfl, r, hr, rfl⟩ | ⟨rfl, r, hr, rfl⟩)
        exacts [.inr ⟨⟨r, hr⟩, rfl, rfl⟩, .inl ⟨⟨r, hr⟩, rfl, rfl⟩]
  have hs : Even (c.openSign L L) := by
    unfold Colouring.openSign
    simp only [hmono, zero_add, sub_self, Int.zero_ediv, mul_zero, Finset.sum_const_zero]
    refine Finset.even_sum _ fun p hp => ⟨(L.refs p.1 p.2).card, ?_⟩
    rw [hcount _ _ (Finset.mem_filter.1 hp).2]
    push_cast
    rfl
  rw [Colouring.openWeight, Colouring.openDenominator, hs.neg_one_zpow]
  simp [hbi]

/-- **Transport.**  The straight foam takes the factor of a coloured web to that of the
subdivided one. -/
theorem colourMatrix_downFoam_mul_levelGauge {L : LevelData N}
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hf₀ : FoamBetween.IsFillable γ)
    (hf₁ : FoamBetween.IsFillable (γ ∘ parent)) (h₀ : L.Fits γ)
    (h₁ : L.Fits (γ ∘ parent)) :
    SlabFoam.levelGauge L γ * FoamBetween.colourMatrix N h.downFoam γ (γ ∘ parent) =
      SlabFoam.levelGauge L (γ ∘ parent) := by
  have hW := h.carriesColourings_down (N := N)
  obtain ⟨c, rfl⟩ := hW.exists_bottom γ hf₀.isColouring
  rw [← hW.top_eq c] at hf₁ h₁
  have k := SlabFoam.transferWeight_mul_levelGauge_of_fits h.downFoam.toSlab c hf₀ hf₁ h₀ h₁
  rw [h.openWeight_downFoam c hf₀ hf₁ h₀ h₁, mul_one] at k
  rw [hW.colourMatrix_bottom, ← SlabFoam.transferWeight_toSlab h.downFoam c hf₀ hf₁,
    mul_comm, ← hW.top_eq c]
  exact k

end IsSubdivision

end GlFoam
