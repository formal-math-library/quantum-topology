/-
Flows of resolutions inside and outside a disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RenamedWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Flows inside and outside a disc

Between two points of a disc the flow of a web is read off its segments in the disc; between two
others the resolutions of diagrams that agree outside carry the same.  A flow along segments between
integer points is known from its values at those points.

* `FloerLinks.netFlow_eq_of_innerSegments`: inside.
* `FloerLinks.netFlow_resolution_outer`: outside.
* `FloerLinks.intFlow`: the flow along segments between integer points.
* `FloerLinks.intFlow_congr`: it is known from the integer points.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

open FoamCat

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ}

/-- Webs with the same segments between two points carry the same between them. -/
theorem netFlow_eq_of_segments
    (h : ∀ e, (Γ.tail e = p ∧ Γ.head e = q) ∨ (Γ.tail e = q ∧ Γ.head e = p) → ∃ e',
      Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e ∧ Γ'.thickness e' = Γ.thickness e)
    (h' : ∀ e', (Γ'.tail e' = p ∧ Γ'.head e' = q) ∨ (Γ'.tail e' = q ∧ Γ'.head e' = p) →
      ∃ e, Γ.tail e = Γ'.tail e' ∧ Γ.head e = Γ'.head e' ∧ Γ.thickness e = Γ'.thickness e') :
    Γ.netFlow p q = Γ'.netFlow p q := by
  classical
  have one : ∀ {u v : ℝ × ℝ}, ((u, v) = (p, q) ∨ (u, v) = (q, p)) →
      (∑ e ∈ Finset.univ.filter (fun e => Γ.tail e = u ∧ Γ.head e = v), (Γ.thickness e : ℤ)) =
        ∑ e ∈ Finset.univ.filter (fun e => Γ'.tail e = u ∧ Γ'.head e = v),
          (Γ'.thickness e : ℤ) := by
    intro u v huv
    have hyp : ∀ {Δ : PlaneWeb} {e : Fin Δ.numEdges}, Δ.tail e = u ∧ Δ.head e = v →
        (Δ.tail e = p ∧ Δ.head e = q) ∨ (Δ.tail e = q ∧ Δ.head e = p) := fun {Δ e} he => by
      rcases huv with k | k <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      exacts [.inl he, .inr he]
    choose f hf using fun e : {e // Γ.tail e = u ∧ Γ.head e = v} => h e.1 (hyp e.2)
    refine Finset.sum_bij (fun e he => f ⟨e, (Finset.mem_filter.1 he).2⟩) (fun e he => ?_)
      (fun e₁ h₁ e₂ h₂ _ => ?_) (fun e' he' => ?_) (fun e he => ?_)
    · obtain ⟨a, b, -⟩ := hf ⟨e, (Finset.mem_filter.1 he).2⟩
      obtain ⟨x, y⟩ := (Finset.mem_filter.1 he).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.trans x, b.trans y⟩
    · obtain ⟨x, y⟩ := (Finset.mem_filter.1 h₁).2
      obtain ⟨x', y'⟩ := (Finset.mem_filter.1 h₂).2
      exact edge_eq_of_ends (x.trans x'.symm) (y.trans y'.symm)
    · obtain ⟨x, y⟩ := (Finset.mem_filter.1 he').2
      obtain ⟨e, a, b, -⟩ := h' e' (hyp ⟨x, y⟩)
      have he : e ∈ Finset.univ.filter (fun e => Γ.tail e = u ∧ Γ.head e = v) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, a.trans x, b.trans y⟩
      obtain ⟨a', b', -⟩ := hf ⟨e, (Finset.mem_filter.1 he).2⟩
      exact ⟨e, he, edge_eq_of_ends (a'.trans a) (b'.trans b)⟩
    · rw [(hf ⟨e, (Finset.mem_filter.1 he).2⟩).2.2]
  rw [PlaneWeb.netFlow, PlaneWeb.netFlow, one (.inl rfl), one (.inr rfl)]

/-- **Between two points of a set** the flow is read off the segments in it. -/
theorem netFlow_eq_of_innerSegments (heq : innerSegments U Γ = innerSegments U Γ') (hp : p ∈ U)
    (hq : q ∈ U) : Γ.netFlow p q = Γ'.netFlow p q := by
  have key : ∀ {Γ Γ' : PlaneWeb}, innerSegments U Γ = innerSegments U Γ' → ∀ e,
      (Γ.tail e = p ∧ Γ.head e = q) ∨ (Γ.tail e = q ∧ Γ.head e = p) → ∃ e',
        Γ'.tail e' = Γ.tail e ∧ Γ'.head e' = Γ.head e ∧ Γ'.thickness e' = Γ.thickness e := by
    intro Γ Γ' h e he
    have hin : Γ.tail e ∈ U ∧ Γ.head e ∈ U := by
      rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exacts [⟨hp, hq⟩, ⟨hq, hp⟩]
    obtain ⟨e', -, -, he'⟩ : (Γ.tail e, Γ.head e, Γ.thickness e) ∈ innerSegments U Γ' :=
      h ▸ ⟨e, hin.1, hin.2, rfl⟩
    obtain ⟨a, b, c⟩ : Γ.tail e = Γ'.tail e' ∧ Γ.head e = Γ'.head e' ∧
        Γ.thickness e = Γ'.thickness e' := by simpa [Prod.ext_iff] using he'
    exact ⟨e', a.symm, b.symm, c.symm⟩
  exact netFlow_eq_of_segments (key heq) (key heq.symm)

/-- **Between points not both in the disc** resolutions with the same choices outside of diagrams
that agree outside carry the same. -/
theorem netFlow_resolution_outer {D E : DrawnDiagram} {m : ℕ} (hA : AgreeOutside D E U m)
    {r : D.State} {s : E.State} (hr : SameOuter D E m r s) (hpq : p ∉ U ∨ q ∉ U) :
    (D.resolution r).netFlow p q = (E.resolution s).netFlow p q := by
  have off : ∀ {Δ : PlaneWeb} e,
      (Δ.tail e = p ∧ Δ.head e = q) ∨ (Δ.tail e = q ∧ Δ.head e = p) →
        Δ.tail e ∉ U ∨ Δ.head e ∉ U := fun {Δ} e he => by
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exacts [hpq, hpq.symm]
  exact netFlow_eq_of_segments (fun e he => exists_outer_segment hA hr e (off e he))
    fun e he => exists_outer_segment hA.symm (fun c c' k hc => (hr c' c k.symm (k ▸ hc)).symm) e
      (off e he)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The flow from `p` to `q` along weighted segments between integer points. -/
noncomputable def intFlow (w : ι → ℤ) (a b : ι → ℤ × ℤ) (p q : ℝ × ℝ) : ℤ :=
  ∑ i, w i * ((if intPoint (a i) = p ∧ intPoint (b i) = q then 1 else 0) -
    if intPoint (a i) = q ∧ intPoint (b i) = p then 1 else 0)

/-- The flow from one integer point to another. -/
def intFlowAt (w : ι → ℤ) (a b : ι → ℤ × ℤ) (x y : ℤ × ℤ) : ℤ :=
  ∑ i, ((if a i = x ∧ b i = y then w i else 0) - if a i = y ∧ b i = x then w i else 0)

/-- At integer points the two agree. -/
theorem intFlow_intPoint (w : ι → ℤ) (a b : ι → ℤ × ℤ) (x y : ℤ × ℤ) :
    intFlow w a b (intPoint x) (intPoint y) = intFlowAt w a b x y := by
  classical
  simp only [intFlow, intFlowAt, intPoint_injective.eq_iff, mul_sub, mul_ite, mul_one, mul_zero]

/-- The flow the other way. -/
theorem intFlowAt_swap (w : ι → ℤ) (a b : ι → ℤ × ℤ) (x y : ℤ × ℤ) :
    intFlowAt w a b y x = -intFlowAt w a b x y := by
  simp only [intFlowAt, ← Finset.sum_neg_distrib, neg_sub]

/-- **The flow is known from its values along the segments.** -/
theorem intFlow_congr {w : ι → ℤ} {a b : ι → ℤ × ℤ} {w' : κ → ℤ} {a' b' : κ → ℤ × ℤ}
    (h : ∀ i, intFlowAt w a b (a i) (b i) = intFlowAt w' a' b' (a i) (b i))
    (h' : ∀ j, intFlowAt w a b (a' j) (b' j) = intFlowAt w' a' b' (a' j) (b' j)) :
    intFlow w a b p q = intFlow w' a' b' p q := by
  classical
  have zero : ∀ {ι : Type} [Fintype ι] (w : ι → ℤ) (a b : ι → ℤ × ℤ),
      (∀ i, ¬(intPoint (a i) = p ∧ intPoint (b i) = q) ∧
        ¬(intPoint (a i) = q ∧ intPoint (b i) = p)) → intFlow w a b p q = 0 := fun w a b hz =>
    Finset.sum_eq_zero fun i _ => by rw [if_neg (hz i).1, if_neg (hz i).2]; simp
  by_cases hi : ∃ i, intPoint (a i) = p ∧ intPoint (b i) = q ∨
      intPoint (a i) = q ∧ intPoint (b i) = p
  · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hi
    · rw [intFlow_intPoint, intFlow_intPoint, h]
    · rw [intFlow_intPoint, intFlow_intPoint, intFlowAt_swap, intFlowAt_swap w', h]
  by_cases hj : ∃ j, intPoint (a' j) = p ∧ intPoint (b' j) = q ∨
      intPoint (a' j) = q ∧ intPoint (b' j) = p
  · obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hj
    · rw [intFlow_intPoint, intFlow_intPoint, h']
    · rw [intFlow_intPoint, intFlow_intPoint, intFlowAt_swap, intFlowAt_swap w', h']
  push Not at hi hj
  rw [zero w a b fun i => ⟨fun k => (hi i).1 k.1 k.2, fun k => (hi i).2 k.1 k.2⟩,
    zero w' a' b' fun j => ⟨fun k => (hj j).1 k.1 k.2, fun k => (hj j).2 k.1 k.2⟩]

/-- The flow of a resolution between integer points. -/
theorem netFlow_resolution_intFlow (D : DrawnDiagram) (r : D.State) (a b : D.Piece → ℤ × ℤ)
    (ha : ∀ x, D.pieceTail x = intPoint (a x)) (hb : ∀ x, D.pieceHead x = intPoint (b x))
    (w : D.Piece → ℤ) (hw : ∀ x, (D.pieceThickness r x : ℤ) = w x) :
    (D.resolution r).netFlow p q = intFlow w a b p q := by
  classical
  rw [D.netFlow_resolution, intFlow]
  simp only [ha, hb, hw]

end FloerLinks
