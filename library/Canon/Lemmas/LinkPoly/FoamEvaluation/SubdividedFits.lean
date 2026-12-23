/-
Data fitted to a coloured web fit its subdivisions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdividedLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces

/-!
# Fitted data under subdivision

New points of a subdivision are on two segments only, so the splits and merges of a coloured web
are those of its subdivision; and as the straight foam over a subdivision has surfaces of Euler
characteristic zero, the circles of the pigments keep their parity.

* `GlFoam.IsSubdivision.crossings_pullback`: the crossings.
* `GlFoam.LevelData.Fits.subdivision`: fitted data stay fitted.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- A piece does not start at the head of its segment and does not end at its tail. -/
theorem tail_ne_head_parent (f : Fin Γ'.numEdges) :
    Γ'.tail f ≠ Γ.head (parent f) ∧ Γ'.head f ≠ Γ.tail (parent f) := by
  obtain ⟨h₀, h₁, h₂⟩ := h.along_lt f
  obtain ⟨e₀, e₁⟩ := Γ.along_ends (parent f)
  constructor <;> intro e <;> rw [e] at h₁ <;> linarith

/-- Where pieces of two segments meet, each has an end of its segment. -/
theorem end_eq_of_parent_ne {f g : Fin Γ'.numEdges} (hne : parent f ≠ parent g) :
    (∀ p, Γ'.tail f = p → (Γ'.tail g = p ∨ Γ'.head g = p) → Γ.tail (parent f) = p) ∧
      ∀ p, Γ'.head f = p → (Γ'.tail g = p ∨ Γ'.head g = p) → Γ.head (parent f) = p := by
  have hg : ∀ p, (Γ'.tail g = p ∨ Γ'.head g = p) → p ∈ segment ℝ (Γ'.tail g) (Γ'.head g) := by
    rintro p (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  constructor <;> intro p hp hgp
  · rcases (h.mem_ends_of_parent_ne hne (hp ▸ left_mem_segment ℝ _ _) (hg p hgp)).1 with e | e
    · exact e.symm
    · exact absurd (hp.trans e) (h.tail_ne_head_parent f).1
  · rcases (h.mem_ends_of_parent_ne hne (hp ▸ right_mem_segment ℝ _ _) (hg p hgp)).1 with e | e
    · exact absurd (hp.trans e) (h.tail_ne_head_parent f).2
    · exact (Set.mem_singleton_iff.1 e).symm

/-- Crossings of pieces are crossings of segments, in either direction along them. -/
theorem crossings_pullback {a b : Fin Γ.numEdges → ℝ × ℝ} {a' b' : Fin Γ'.numEdges → ℝ × ℝ}
    (hab : (a = Γ.tail ∧ b = Γ.head ∧ a' = Γ'.tail ∧ b' = Γ'.head) ∨
      (a = Γ.head ∧ b = Γ.tail ∧ a' = Γ'.head ∧ b' = Γ'.tail))
    (s : Bool) (γ : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Γ'.crossings a' b' s (γ ∘ parent) i j = Γ.crossings a b s γ i j := by
  have dir : ∀ f, ∃ t : ℝ, 0 < t ∧
      a' f - b' f = t • (a (parent f) - b (parent f)) := fun f => by
    obtain ⟨t, ht, e⟩ := h.forward f
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨t, ht, by rw [← neg_sub (Γ'.head f), e, ← smul_neg, neg_sub]⟩
    · exact ⟨t, ht, e⟩
  have dir' : ∀ f, ∃ t : ℝ, 0 < t ∧
      b' f - a' f = t • (b (parent f) - a (parent f)) := fun f => by
    obtain ⟨t, ht, e⟩ := dir f
    exact ⟨t, ht, by rw [← neg_sub (a' f), e, ← smul_neg, neg_sub]⟩
  have first : ∀ e, (∃ f, parent f = e ∧ a' f = a e) ∧ ∃ f, parent f = e ∧ b' f = b e :=
    fun e => by
      rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      exacts [⟨h.exists_first e, h.exists_last e⟩, ⟨h.exists_last e, h.exists_first e⟩]
  have uniq : ∀ {f g}, parent f = parent g → a' f = a' g → f = g := fun {f g} hp he => by
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    exacts [h.tail_unique hp he, h.head_unique hp he]
  have ends : ∀ {f g}, parent f ≠ parent g → ∀ p, (a' g = p ∨ b' g = p) →
      (a' f = p → a (parent f) = p) ∧ (b' f = p → b (parent f) = p) := fun {f g} hne p hg => by
    obtain ⟨h₁, h₂⟩ := h.end_eq_of_parent_ne hne
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    exacts [⟨fun e => h₁ p e hg, fun e => h₂ p e hg⟩,
      ⟨fun e => h₂ p e hg.symm, fun e => h₁ p e hg.symm⟩]
  have apart : ∀ f, a (parent f) ≠ b' f := fun f => by
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    exacts [(h.tail_ne_head_parent f).2.symm, (h.tail_ne_head_parent f).1.symm]
  have turn : ∀ {x y w : Fin Γ'.numEdges} {p : ℝ × ℝ}, b' x = p → a' y = p → a' w = p →
      b (parent x) = p → a (parent y) = p → a (parent w) = p →
      ((if s then TurnsLeft (a' x - p) (b' y - p) (b' w - p)
          else TurnsLeft (a' x - p) (b' w - p) (b' y - p)) ↔
        if s then TurnsLeft (a (parent x) - p) (b (parent y) - p) (b (parent w) - p)
          else TurnsLeft (a (parent x) - p) (b (parent w) - p) (b (parent y) - p)) := by
    intro x y w p hx hy hw hx' hy' hw'
    obtain ⟨r, hr, ex⟩ := dir x
    obtain ⟨u, hu, ey⟩ := dir' y
    obtain ⟨v, hv, ew⟩ := dir' w
    rw [hx, hx'] at ex
    rw [hy, hy'] at ey
    rw [hw, hw'] at ew
    rw [ex, ey, ew]
    cases s <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact turnsLeft_smul_each hr hv hu _ _ _
    · exact turnsLeft_smul_each hr hu hv _ _ _
  ext p
  constructor
  · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
    have hyw : parent y ≠ parent w := fun e => by
      obtain rfl := uniq e (hy.trans hw.symm)
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at ht <;>
        exact not_turnsLeft_self _ _ ht
    have hy' := (ends hyw p (.inl hw)).1 hy
    have hw' := (ends (Ne.symm hyw) p (.inl hy)).1 hw
    have hxy : parent x ≠ parent y := fun e => apart x (by rw [e, hy', hx])
    have hx' := (ends hxy p (.inl hy)).2 hx
    exact ⟨parent x, parent y, parent w, hx', hy', hw', hi, hj,
      (turn hx hy hw hx' hy' hw').1 ht⟩
  · rintro ⟨X, Y, W, hX, hY, hW, hi, hj, ht⟩
    obtain ⟨x, rfl, hx⟩ := (first X).2
    obtain ⟨y, rfl, hy⟩ := (first Y).1
    obtain ⟨w, rfl, hw⟩ := (first W).1
    exact ⟨x, y, w, hx.trans hX, hy.trans hY, hw.trans hW, hi, hj,
      (turn (hx.trans hX) (hy.trans hY) (hw.trans hW) hX hY hW).2 ht⟩

end IsSubdivision

/-- **Fitted data stay fitted.** -/
theorem LevelData.Fits.subdivision {L : LevelData N}
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hL : L.Fits γ) (h : IsSubdivision Γ Γ' parent)
    (hf : FoamBetween.IsFillable γ) (hf' : FoamBetween.IsFillable (γ ∘ parent)) :
    L.Fits (γ ∘ parent) := by
  classical
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [show Γ'.upCrossings (γ ∘ parent) i j = Γ.upCrossings γ i j from
        h.crossings_pullback (.inl ⟨rfl, rfl, rfl, rfl⟩) false γ i j,
      show Γ'.downCrossings (γ ∘ parent) i j = Γ.downCrossings γ i j from
        h.crossings_pullback (.inr ⟨rfl, rfl, rfl, rfl⟩) true γ i j]
    exact hL.refs i j hij
  obtain ⟨F, G, c₀, hc₀⟩ := id hf
  obtain ⟨x, hx⟩ : ∃ x : Colouring N F.toFoam, F.topPigments x = γ := ⟨_, hc₀⟩
  have hW := h.carriesColourings_down (N := N)
  obtain ⟨z, hz⟩ := hW.exists_bottom γ hf.isColouring
  have hgl : F.topPigments x = h.downFoam.bottomPigments z := hx.trans hz.symm
  obtain ⟨hl, hu⟩ := FoamBetween.restrict_glueColouring F h.downFoam x z hgl
  set c := F.glueColouring h.downFoam x z hgl
  have htop : (F.stack h.downFoam).topPigments c = γ ∘ parent := by
    rw [FoamBetween.topPigments_stack, hu, hW.top_eq, hz]
  have hγ : Γ.IsColouring (h.downFoam.bottomPigments z) := hz ▸ hf.isColouring
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hmono : eulerChar h.downFoam.vertex (z.monochrome i) = 0 := by
      refine Eq.trans (congrArg (eulerChar _) (Finset.ext fun t => ?_))
        (h.eulerChar_straight_select z hγ (h.downFoam_pigments z).1
          (isCurveSelection_monochrome i))
      simp only [Colouring.monochrome, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi => Finset.mem_filter.2 ⟨Finset.mem_univ t, hi⟩,
        fun hi => (Finset.mem_filter.1 hi).2⟩
    have k₀ := F.even_eulerChar_monochrome_add_circlesOf x hx hf i
    have k₁ := (F.stack h.downFoam).even_eulerChar_monochrome_add_circlesOf c htop hf' i
    rw [FoamBetween.eulerChar_monochrome_stack, hl, hu, hmono, hx,
      PlaneWeb.IsColouring.eulerOf_monochrome hf.isColouring, add_zero, sub_zero] at k₁
    obtain ⟨a, ha⟩ := k₀
    obtain ⟨b, hb⟩ := k₁
    obtain ⟨d, hd⟩ := hL.parity.mono i
    exact ⟨d + b - a, by linarith⟩
  · have k₀ := F.even_eulerChar_bichrome_add_circlesOf x hx hf i j
    have k₁ := (F.stack h.downFoam).even_eulerChar_bichrome_add_circlesOf c htop hf' i j
    rw [FoamBetween.eulerChar_bichrome_stack, hl, hu, hW.eulerChar_eq_zero, hx,
      PlaneWeb.eulerOf_bichrome hf.isColouring, add_zero, sub_zero] at k₁
    obtain ⟨a, ha⟩ := k₀
    obtain ⟨b, hb⟩ := k₁
    obtain ⟨d, hd⟩ := hL.parity.bi i j hij
    exact ⟨d + b - a, by linarith⟩

end GlFoam
