/-
Webs that flow through a disc without returning.
-/
import Canon.Lemmas.FloerLinks.RootValue.DiscPieces
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# Webs without circuits in a disc

When the segments of a web inside a disc can be ordered along the flow, what holds at every
segment that leaves the disc and passes along the flow holds everywhere.  So every segment is
linked to one outside, and a colouring that has one pigment outside has it everywhere, so that
there is no thick segment.  A foam with walls outside carries pigments outside from one end to the
other, so its colour matrix reaches the monochrome colouring from no other one.

## Main definitions

* `FloerLinks.RootValue.LeavesDisc`: a segment with an end off the disc.
* `FloerLinks.RootValue.IsRankedInside`: the inside of a web has an order along the flow.

## Main results

* `FloerLinks.RootValue.IsRankedInside.exists_linked`.
* `FloerLinks.RootValue.IsRankedInside.eq_monochrome`.
* `FloerLinks.RootValue.monochrome_of_colourMatrix_into`,
  `FloerLinks.RootValue.monochrome_of_colourMatrix_from`.
-/

open GlFoam GlFoam.FoamBetween FoamCat Set

namespace FloerLinks.RootValue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The segment has an end off the set. -/
def LeavesDisc (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (e : Fin Γ.numEdges) : Prop :=
  Γ.tail e ∉ U ∨ Γ.head e ∉ U

/-- The segments in the set have numbers that grow along the flow. -/
def IsRankedInside (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Prop :=
  ∃ ρ : Fin Γ.numEdges → ℕ, ∀ e e', Γ.head e' = Γ.tail e → ¬ LeavesDisc U Γ e →
    ¬ LeavesDisc U Γ e' → ρ e' < ρ e

/-- What holds outside and passes along the flow holds everywhere. -/
theorem IsRankedInside.induction (h : IsRankedInside U Γ) {P : Fin Γ.numEdges → Prop}
    (hout : ∀ e, LeavesDisc U Γ e → P e)
    (hstep : ∀ e, (∀ e', Γ.head e' = Γ.tail e → P e') → P e) (e : Fin Γ.numEdges) : P e := by
  obtain ⟨ρ, hρ⟩ := h
  suffices ∀ n e, ρ e = n → P e from this _ e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e he
    by_cases hl : LeavesDisc U Γ e
    · exact hout e hl
    refine hstep e fun e' he' => ?_
    by_cases hl' : LeavesDisc U Γ e'
    · exact hout e' hl'
    · exact ih _ (he ▸ hρ e e' he' hl hl') e' rfl

/-- Some segment ends where a segment starts. -/
theorem exists_head_eq_tail (e : Fin Γ.numEdges) : ∃ e', Γ.head e' = Γ.tail e := by
  by_contra h
  push Not at h
  have hf := Γ.flow (Γ.tail e)
  rw [Finset.sum_eq_zero fun e' he' => absurd (Finset.mem_filter.1 he').2 (h e')] at hf
  have := Finset.single_le_sum (f := Γ.thickness) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ e, rfl⟩ :
      e ∈ Finset.univ.filter fun e' => Γ.tail e' = Γ.tail e)
  have := Γ.thickness_pos e
  omega

/-- **Every segment is linked to one outside.** -/
theorem IsRankedInside.exists_linked (h : IsRankedInside U Γ) (e : Fin Γ.numEdges) :
    ∃ e', Relation.ReflTransGen (Follows Γ) e e' ∧ (Γ.tail e' ∉ U ∨ Γ.head e' ∉ U) := by
  refine h.induction (P := fun e => ∃ e', Relation.ReflTransGen (Follows Γ) e e' ∧
    (Γ.tail e' ∉ U ∨ Γ.head e' ∉ U)) (fun e he => ⟨e, .refl, he⟩) (fun e he => ?_) e
  obtain ⟨e₁, he₁⟩ := exists_head_eq_tail e
  obtain ⟨e', hp, ho⟩ := he e₁ he₁
  exact ⟨e', Relation.ReflTransGen.head (Or.inr he₁) hp, ho⟩

/-- **One pigment outside is one pigment everywhere**, and no segment is thick. -/
theorem IsRankedInside.eq_monochrome (h : IsRankedInside U Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) {a : Fin N}
    (hout : ∀ e, LeavesDisc U Γ e → γ e = {a}) :
    γ = monochrome a ∧ ∀ e, Γ.thickness e = 1 := by
  obtain ⟨hcard, -, -, hflow⟩ := hγ
  have key : ∀ e, γ e ⊆ {a} := fun e => by
    refine h.induction (P := fun e => γ e ⊆ {a}) (fun e he => (hout e he).subset)
      (fun e he i hi => ?_) e
    obtain ⟨e', he', hi'⟩ := (hflow (Γ.tail e) i).2 ⟨e, rfl, hi⟩
    exact he e' he' hi'
  have eq : ∀ e, γ e = {a} := fun e =>
    Finset.eq_of_subset_of_card_le (key e) (by
      rw [Finset.card_singleton, hcard e]
      exact Γ.thickness_pos e)
  exact ⟨funext eq, fun e => by rw [← hcard e, eq e, Finset.card_singleton]⟩

/-- A segment with an end off a closed set has an inner point off it. -/
theorem exists_lineMap_notMem (hUc : IsClosed U) {e : Fin Γ.numEdges} (h : LeavesDisc U Γ e) :
    ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U := by
  have hopen : IsOpen {s : ℝ | AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U} :=
    hUc.isOpen_compl.preimage AffineMap.lineMap_continuous
  obtain ⟨c, hc, hcU⟩ : ∃ c ∈ closure (Ioo (0 : ℝ) 1),
      AffineMap.lineMap (Γ.tail e) (Γ.head e) c ∉ U := by
    rw [closure_Ioo zero_ne_one]
    rcases h with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h⟩
  obtain ⟨s, h₁, h₂⟩ := mem_closure_iff.1 hc _ hopen hcU
  exact ⟨s, h₂, h₁⟩

/-- The segments that leave the disc are the same on both webs. -/
theorem exists_sameSegment (hsame : outerSegments U Γ = outerSegments U Γ') {e : Fin Γ.numEdges}
    (h : LeavesDisc U Γ e) : ∃ e₁, Γ'.tail e₁ = Γ.tail e ∧ Γ'.head e₁ = Γ.head e := by
  obtain ⟨e₁, -, he⟩ := hsame.subset (⟨e, h, rfl⟩ : (Γ.tail e, Γ.head e) ∈ outerSegments U Γ)
  exact ⟨e₁, congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩

variable {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- The pigments outside are the same at both ends of a realised piece. -/
theorem bottomPigments_eq_topPigments (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) (y : Colouring N W.toFoam) {e : Fin Γ.numEdges}
    {e₁ : Fin Γ'.numEdges} (ht : Γ'.tail e₁ = Γ.tail e) (hh : Γ'.head e₁ = Γ.head e)
    (he : LeavesDisc U Γ e) : W.bottomPigments y e = W.topPigments y e₁ := by
  obtain ⟨s, hs, hout⟩ := exists_lineMap_notMem hUc he
  exact congrArg y.1 (facet_bottomSide_eq_topSide hU hUc hW ht hh hs hout)

/-- **Into one pigment only one colouring leads.** -/
theorem monochrome_of_colourMatrix_into (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) (hsame : outerSegments U Γ = outerSegments U Γ')
    (hr : IsRankedInside U Γ) {a : Fin N} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hne : colourMatrix N W γ (monochrome a) ≠ 0) :
    γ = monochrome a ∧ ∀ e, Γ.thickness e = 1 := by
  classical
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨-, rfl, ht⟩ := Finset.mem_filter.1 hy
  refine hr.eq_monochrome (W.isColouring_bottomPigments y) fun e he => ?_
  obtain ⟨e₁, h₁, h₂⟩ := exists_sameSegment hsame he
  rw [bottomPigments_eq_topPigments hU hUc hW y h₁ h₂ he, ht]
  rfl

/-- **Out of one pigment only one colouring is reached.** -/
theorem monochrome_of_colourMatrix_from (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hW : P.IsRealizedBy U W) (hsame : outerSegments U Γ = outerSegments U Γ')
    (hr : IsRankedInside U Γ') {a : Fin N} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    (hne : colourMatrix N W (monochrome a) γ' ≠ 0) :
    γ' = monochrome a ∧ ∀ e, Γ'.thickness e = 1 := by
  classical
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨-, hb, rfl⟩ := Finset.mem_filter.1 hy
  refine hr.eq_monochrome (W.isColouring_topPigments y) fun e he => ?_
  obtain ⟨e₀, h₁, h₂⟩ := exists_sameSegment hsame.symm he
  rw [← bottomPigments_eq_topPigments hU hUc hW y h₁.symm h₂.symm
    (by rw [LeavesDisc, h₁, h₂]; exact he), hb]
  rfl

/-- **Every facet reaches the top** over a web that flows through the disc. -/
theorem exists_topSide_of_ranked (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    (hP : ∀ x ∈ P.support,
      Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hW : P.IsRealizedBy U W) (hΓ : ∀ e, Γ.thickness e = 1)
    (hsame : outerSegments U Γ = outerSegments U Γ') (hr : IsRankedInside U Γ)
    (g : Triangulation.Facet W.vertex) : ∃ e, W.toFoam.facet (W.topSide e).1 = g :=
  exists_topSide_of_discs hU hUc hP hW hΓ (fun _ he => exists_sameSegment hsame he)
    (fun e => hr.exists_linked e) g

end FloerLinks.RootValue
