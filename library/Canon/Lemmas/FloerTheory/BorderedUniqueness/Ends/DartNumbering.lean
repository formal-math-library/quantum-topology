/-
Codes that number the darts of a pair of curve families with many marked points.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Admissible
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Numberings of darts

A reading of a code identifies its ends with the darts of a pair and its marked corners with the
region of one basepoint.  Here any set of points may be marked, as when only the faces in one part
of a surface count.  For a nice pair the code is one of darts with bigons and squares, functions
on it without jumps along one family vanish, and so it is admissible.  The crossings of a tuple on
both tori are a generator of the code, and the index sum is that of the pair.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsDartNumbering`: the ends as darts, the marked corners as marked.
* `FloerTheory.BorderedUniqueness.crossingsOf`: the crossings of a tuple in the numbering.

## Main results

* `FloerTheory.BorderedUniqueness.IsDartNumbering.isAdmissibleCode`: the code is admissible.
* `FloerTheory.BorderedUniqueness.IsDartNumbering.indexSum_code`: the index sums agree.
* `FloerTheory.BorderedUniqueness.IsDartNumbering.hasCorners`: corners from the values at the darts.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g m : ℕ}
  {P : FloerAnalysis.Cells.CurvePair S g} {M : Set S}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {B : Finset (Fin m × ZMod 4)} {σ : Fin m × ZMod 4 ≃ P.Dart}

variable (P M edge circ B σ) in
/-- An identification of the ends of a code with the darts of a pair: quarter turns, arcs,
families and curves correspond, and the marked corners are those in regions with a mark. -/
structure IsDartNumbering : Prop where
  /-- The ends at one crossing go to the darts at one crossing, in their cyclic order. -/
  rot : ∀ p j, σ (p, j + 1) = ((σ (p, j)).1, (σ (p, j)).2 + 1)
  /-- An arc goes to an edge. -/
  flip : ∀ d, σ (edge d) = P.flipDart (σ d)
  /-- The families correspond. -/
  family : ∀ d, P.family (σ d) = CodeDarts.endColour d
  /-- The curves correspond. -/
  curve : ∀ d, P.curveIndex (σ d) = circ (d.1, CodeDarts.endColour d)
  /-- The marked corners are those in the regions with a mark. -/
  base : ∀ d, d ∈ B ↔ P.IsMarked M (σ d)

variable (σ) in
open Classical in
/-- The crossings of a tuple in the numbering. -/
def crossingsOf (z : SymmetricProductSpace S g) : Finset (Fin m) :=
  Finset.univ.filter fun q => P.vertexSet z (σ (q, 0))

namespace IsDartNumbering

variable (h : IsDartNumbering P M edge circ B σ)
include h

/-- The ends at a crossing go to the darts there, turned as far. -/
theorem apply_eq_add (p : Fin m) (j : ZMod 4) :
    σ (p, j) = ((σ (p, 0)).1, (σ (p, 0)).2 + j) := by
  have key : ∀ n : ℕ, σ (p, (n : ZMod 4)) = ((σ (p, 0)).1, (σ (p, 0)).2 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, h.rot, ih, add_assoc]
  simpa using key j.val

/-- The crossing of an end is that of the first end there. -/
theorem fst_apply (d : Fin m × ZMod 4) : (σ d).1 = (σ (d.1, 0)).1 := by
  rw [← Prod.mk.eta (p := d), h.apply_eq_add]

/-- Different crossings are different points. -/
theorem injective_fst : Injective fun p => (σ (p, 0)).1 := fun p q e => by
  have : σ (q, (σ (p, 0)).2 - (σ (q, 0)).2) = σ (p, 0) := by
    rw [h.apply_eq_add q]
    exact Prod.ext e.symm (add_sub_cancel _ _)
  exact (congrArg Prod.fst (σ.injective this)).symm

/-- The next corner goes to the next corner. -/
theorem apply_next (d : Fin m × ZMod 4) : σ (faceNext edge d) = P.dartMap.next (σ d) := by
  rw [P.dartMap_next, ← h.flip, show faceNext edge d = ((edge d).1, (edge d).2 - 1) from rfl]
  have e := h.rot (edge d).1 ((edge d).2 - 1)
  rw [sub_add_cancel, Prod.mk.eta] at e
  rw [e, add_sub_cancel_right]

/-- **The code is a dart code.** -/
theorem isDartCode : CodeDarts.IsDartCode edge circ where
  edge_edge d := σ.injective (by rw [h.flip, h.flip, P.flipDart_flipDart])
  edge_ne d e := P.dartMap.flip_ne (σ d) (by rw [Cells.CurvePair.dartMap_flip, ← h.flip, e])
  colour_edge d := by rw [← h.family, h.flip, (P.flipDart_spec _).1, h.family]
  circ_edge d := by
    have hcol : CodeDarts.endColour (edge d) = CodeDarts.endColour d := by
      rw [← h.family, h.flip, (P.flipDart_spec _).1, h.family]
    rw [← hcol, ← h.curve, h.flip, (P.flipDart_spec _).2.2.1, h.curve, hcol]
  exists_iterate d q hq := by
    have hfam : P.family (σ (q, d.2)) = P.family (σ d) := by rw [h.family, h.family]; rfl
    have hcur : P.curveIndex (σ (q, d.2)) = P.curveIndex (σ d) := by
      rw [h.curve, show CodeDarts.endColour (q, d.2) = CodeDarts.endColour d from rfl, hq,
        ← h.curve]
    have hpt := P.path_angleOf (σ (q, d.2))
    rw [hfam, hcur] at hpt
    obtain ⟨k, hk⟩ := P.exists_east_iterate (σ d) (φ := P.angleOf (σ (q, d.2)))
      (hpt ▸ (σ (q, d.2)).1.2)
    have hstraight : ∀ a, σ ((edge a).1, (edge a).2 + 2) = P.dartMap.east (σ a) := fun a => by
      show _ = ((P.flipDart (σ a)).1, (P.flipDart (σ a)).2 + 1 + 1)
      rw [← h.flip, show (edge a).2 + 2 = (edge a).2 + 1 + 1 by ring, h.rot, h.rot]
    refine ⟨k, h.injective_fst ?_⟩
    show (σ (_, 0)).1 = (σ (q, 0)).1
    rw [← h.fst_apply, ← h.fst_apply (q, d.2),
      (show Semiconj σ (fun e => ((edge e).1, (edge e).2 + 2)) P.dartMap.east from
        hstraight).iterate_right k d]
    exact Subtype.ext (hk.trans hpt)

/-- The marked corners are unions of faces. -/
theorem faceNext_mem_iff (d : Fin m × ZMod 4) : faceNext edge d ∈ B ↔ d ∈ B := by
  rw [h.base, h.base, h.apply_next, P.isMarked_next_iff]

variable [CompactSpace S] (hn : P.IsNice M)
include hn

/-- The faces away from the marks are bigons and squares. -/
theorem hasBigonSquareFaces : HasBigonSquareFaces edge B := fun d hd => by
  have hc := h.isDartCode
  have hit : ∀ k : ℕ, σ ((faceNext edge)^[k] d) = P.dartMap.next^[k] (σ d) := fun k =>
    (show Semiconj σ (faceNext edge) P.dartMap.next from h.apply_next).iterate_right k d
  rcases hn.square_or_bigon (e := σ d) fun hm => hd ((h.base d).2 hm) with ⟨h4, h2⟩ | h2
  · refine .inr ?_
    rw [CodeDarts.card_faceOf hc.edge_edge]
    have h2' : ¬IsPeriodicPt (faceNext edge) 2 d := fun e =>
      h2 ((hit 2).symm.trans (congrArg σ e))
    have h4' : IsPeriodicPt (faceNext edge) 4 d := σ.injective ((hit 4).trans h4)
    exact minimalPeriod_eq_prime_pow (p := 2) (k := 1) h2' h4'
  · exact .inl ((CodeDarts.next_next_iff hc d).1 (σ.injective ((hit 2).trans h2)))

variable (hM : M ⊆ P.off)
  (hcomp : ∀ c, ∀ q ∉ P.union c, ∃ w ∈ M, w ∈ connectedComponentIn (P.union c)ᶜ q)
include hM hcomp

/-- **No jump along one family forces zero** on the corners. -/
theorem eq_zero_of_no_jump (e : Bool) (f : Fin m × ZMod 4 → ℤ)
    (hf : ∀ d, f (faceNext edge d) = f d) (hB : ∀ d ∈ B, f d = 0)
    (he : ∀ d, CodeDarts.endColour d = e → f (edge d) = f d) : f = 0 := by
  have key : f ∘ σ.symm = 0 := by
    refine hn.eq_zero_of_no_jump (c := e) hM (hcomp (!e)) (fun a => ?_) (fun a ha => ?_)
      fun a ha => ?_ <;>
    obtain ⟨d, rfl⟩ := σ.surjective a
    · simp [← h.apply_next, hf]
    · simpa using hB d ((h.base d).2 ha)
    · rw [h.family] at ha
      simp [← h.flip, he d ha]
  funext d
  simpa using congrFun key (σ d)

/-- **The code is admissible.** -/
theorem isAdmissibleCode : IsAdmissibleCode edge B := by
  classical
  have hc := h.isDartCode
  have hparity : ∀ d, ((edge d).2 = 0 ∨ (edge d).2 = 2) ↔ (d.2 = 0 ∨ d.2 = 2) := by
    have key : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
        ((i = 0 ∨ i = 2) ↔ (j = 0 ∨ j = 2)) := by decide
    exact fun d => key _ _ (hc.colour_edge d)
  have flag : ∀ (Q : Fin m × ZMod 4 → Prop) (e : Bool), (∀ d ∈ B, Q d) →
      (∀ d, Q d → Q (faceNext edge d)) →
      (∀ d, CodeDarts.endColour d = e → ((Q d → Q (d.1, d.2 - 1)) ∧
        (Q (d.1, d.2 - 1) → Q d))) →
      ∀ d, Q d := fun Q e hB hnext hside => by
    have hQn : ∀ d, Q (faceNext edge d) ↔ Q d := fun d => by
      refine ⟨fun hq => ?_, hnext d⟩
      have hs : ∀ a ∈ Finset.univ.filter Q, faceNext edge a ∈ Finset.univ.filter Q := fun a ha =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hnext a (Finset.mem_filter.1 ha).2⟩
      have hinj := faceNext_injective hc.edge_edge
      have he : (Finset.univ.filter Q).image (faceNext edge) = Finset.univ.filter Q :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hs)
          (Finset.card_image_of_injective _ hinj).ge
      obtain ⟨a, ha, e'⟩ := Finset.mem_image.1 (he.symm.subset
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩))
      exact hinj e' ▸ (Finset.mem_filter.1 ha).2
    have key : (fun d => if Q d then (0 : ℤ) else 1) = 0 := by
      refine h.eq_zero_of_no_jump hn hM hcomp e _ (fun d => if_congr (hQn d) rfl rfl)
        (fun d hd => if_pos (hB d hd)) fun d hd => if_congr ?_ rfl rfl
      have hb := hQn (edge d)
      rw [show faceNext edge (edge d) = (d.1, d.2 - 1) by rw [faceNext, hc.edge_edge]] at hb
      exact hb.symm.trans ⟨(hside d hd).2, (hside d hd).1⟩
    intro d
    by_contra hd
    simpa [hd] using congrFun key d
  refine BorderedFloer.CodeGluing.isAdmissibleCode_of_connected hc.edge_edge hparity
    h.faceNext_mem_iff (h.hasBigonSquareFaces hn) (fun Q hB hnext hac => ?_)
    fun Q hB hnext hac => ?_
  · refine flag Q true hB hnext fun d hd => ?_
    have hd' : ¬(d.2 = 0 ∨ d.2 = 2) ∧ (d.2 - 1 = 0 ∨ d.2 - 1 = 2) := by
      revert hd
      simp only [CodeDarts.endColour]
      generalize d.2 = j
      revert j
      decide
    constructor <;> intro hq
    · simpa [BorderedFloer.CodeGluing.acrossUpper, hd'.1] using hac d hq
    · simpa [BorderedFloer.CodeGluing.acrossUpper, hd'.2] using hac _ hq
  · refine flag Q false hB hnext fun d hd => ?_
    have hd' : (d.2 = 0 ∨ d.2 = 2) ∧ ¬(d.2 - 1 = 0 ∨ d.2 - 1 = 2) := by
      revert hd
      simp only [CodeDarts.endColour]
      generalize d.2 = j
      revert j
      decide
    constructor <;> intro hq
    · simpa [BorderedFloer.CodeGluing.acrossLower, hd'.1] using hac d hq
    · simpa [BorderedFloer.CodeGluing.acrossLower, hd'.2] using hac _ hq

omit hn hM hcomp

omit [CompactSpace S] in
/-- Membership in the crossings of a tuple, at any end. -/
theorem mem_crossingsOf (z : SymmetricProductSpace S g) (d : Fin m × ZMod 4) :
    d.1 ∈ crossingsOf σ z ↔ P.vertexSet z (σ d) := by
  classical
  rw [crossingsOf, Finset.mem_filter, Cells.CurvePair.vertexSet, Cells.CurvePair.vertexSet,
    ← h.fst_apply d]
  exact and_iff_right (Finset.mem_univ _)

omit [CompactSpace S] in
/-- **The crossings of a tuple on both tori are a generator.** -/
theorem isGenerator_crossingsOf {z : SymmetricProductSpace S g}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    IsGenerator circ (crossingsOf σ z) := fun s u => by
  classical
  have hzs : z ∈ torus (P.circles s) := by cases s; exacts [hz.1, hz.2]
  obtain ⟨t, ht, hton, -⟩ := Cells.CurvePair.exists_lift_of_mem_torus s hzs
  obtain ⟨j, hj⟩ : ∃ j : ZMod 4, ∀ q : Fin m, CodeDarts.endColour (q, j) = s :=
    ⟨if s then 1 else 0, fun q => by cases s <;> rfl⟩
  have hon : ∀ q, ((σ (q, j)).1 : S) ∈ range (P.curve s (circ (q, s))) := fun q => by
    have := P.path_angleOf (σ (q, j))
    rw [h.family, h.curve, hj] at this
    exact ⟨_, this⟩
  have hkey : ∀ q, q ∈ crossingsOf σ z → ((σ (q, j)).1 : S) = t (circ (q, s)) := fun q hq => by
    have hv : ((σ (q, j)).1 : S) ∈ SymmetricProductSpace.points z := (h.mem_crossingsOf z (q, j)).1 hq
    rw [← ht, SymmetricProductSpace.mem_points_mk] at hv
    obtain ⟨k, hk⟩ := hv
    obtain rfl : k = circ (q, s) := by
      by_contra hne
      exact Set.disjoint_left.1 ((P.isCurveFamily s).disjoint hne) (hk ▸ hton k) (hon q)
    exact hk.symm
  have htp : t u ∈ SymmetricProductSpace.points z := by
    rw [← ht, SymmetricProductSpace.mem_points_mk]; exact ⟨u, rfl⟩
  obtain ⟨d, hd⟩ := σ.surjective (⟨t u, Cells.CurvePair.mem_crossings_of_mem_points hz htp⟩, 0)
  have hd1 : ((σ (d.1, j)).1 : S) = t u := by
    rw [h.fst_apply (d.1, j), ← h.fst_apply d, hd]
  have hdz : d.1 ∈ crossingsOf σ z := (h.mem_crossingsOf z d).2 (by
    rw [Cells.CurvePair.vertexSet, hd]; exact htp)
  have hdu : circ (d.1, s) = u := by
    by_contra hne
    exact Set.disjoint_left.1 ((P.isCurveFamily s).disjoint hne) (hd1 ▸ hon d.1) (hton u)
  refine Finset.card_eq_one.2 ⟨d.1, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨hdz, hdu⟩, fun q hq => ?_⟩⟩
  obtain ⟨hq, hqu⟩ := Finset.mem_filter.1 hq
  refine h.injective_fst (Subtype.ext ?_)
  show ((σ (q, 0)).1 : S) = (σ (d.1, 0)).1
  rw [← h.fst_apply (q, j), ← h.fst_apply (d.1, j), hkey q hq, hqu, hd1]

omit [CompactSpace S] in
open Classical in
/-- The multiplicity of a tuple at a crossing. -/
theorem count_points_eq {z : SymmetricProductSpace S g}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) (d : Fin m × ZMod 4) :
    ((SymmetricProductSpace.points z).count ((σ d).1 : S) : ℤ) =
      if d.1 ∈ crossingsOf σ z then 1 else 0 :=
  (Cells.CurvePair.count_points hz.1 _).trans (if_congr (h.mem_crossingsOf z d).symm rfl rfl)

omit [CompactSpace S] in
/-- The alternating values of a function on darts at a crossing, at the ends or at the darts. -/
theorem defect_eq (f : P.Dart → ℤ) (q : Fin m) :
    f (σ (q, 1)) + f (σ (q, 3)) - f (σ (q, 0)) - f (σ (q, 2)) =
      f ((σ (q, 0)).1, 1) + f ((σ (q, 0)).1, 3) - f ((σ (q, 0)).1, 0) -
        f ((σ (q, 0)).1, 2) := by
  have hk := h.apply_eq_add q
  have hfam : FloerAnalysis.Cells.endFamily (σ (q, 0)).2 = false := h.family (q, 0)
  simp only [hk 1, hk 2, hk 3]
  rcases (show ∀ j : ZMod 4, FloerAnalysis.Cells.endFamily j = false → j = 0 ∨ j = 2 by decide) _
    hfam with e | e
  · rw [show σ (q, 0) = ((σ (q, 0)).1, 0) from Prod.ext rfl e]
    dsimp only
    simp only [zero_add]
  · rw [show σ (q, 0) = ((σ (q, 0)).1, 2) from Prod.ext rfl e]
    dsimp only
    rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
      show (2 : ZMod 4) + 3 = 1 from rfl]
    ring

omit [CompactSpace S] in
open Classical in
/-- **The index sum of the code is that of the pair.** -/
theorem indexSum_code [Fintype P.Dart] (x y : SymmetricProductSpace S g) (f : P.Dart → ℤ) :
    DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ crossingsOf σ x)
        (fun d => d.1 ∈ crossingsOf σ y) (f ∘ σ) =
      DartMap.indexSum P.dartMap (P.vertexSet x) (P.vertexSet y) f := by
  simp only [DartMap.indexSum, Finset.sum_filter]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv σ _ _ fun d => ?_
    have hiff : (CodeDarts.codeMap h.isDartCode).next ((CodeDarts.codeMap h.isDartCode).next d) = d
        ↔ P.dartMap.next (P.dartMap.next (σ d)) = σ d := by
      rw [CodeDarts.codeMap_next, CodeDarts.codeMap_next, ← h.apply_next, ← h.apply_next]
      exact σ.apply_eq_iff_eq.symm
    split_ifs <;> simp_all
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (h.mem_crossingsOf x d) rfl rfl
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (h.mem_crossingsOf y d) rfl rfl

omit [CompactSpace S] in
/-- **Corners from the values at the darts.**  A function constant on the regions whose values
at the ends have the defects of two tuples has their corners. -/
theorem hasCorners {x y : SymmetricProductSpace S g}
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hsmooth : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => P.curve c i (Circle.exp θ))
    {f : S → ℤ} (hf : P.IsRegionConstant f)
    (hdef : ∀ q, P.dartValue f (σ (q, 1)) + P.dartValue f (σ (q, 3)) - P.dartValue f (σ (q, 0)) -
      P.dartValue f (σ (q, 2)) =
        (if q ∈ crossingsOf σ y then 1 else 0) - (if q ∈ crossingsOf σ x then 1 else 0)) :
    DomainBoundary.HasCorners (P.union false) (P.union true) f x y := by
  classical
  intro p hp
  obtain ⟨i, θ, hθ⟩ := P.exists_path_eq (c := false) hp.1
  obtain ⟨j, ψ, hψ⟩ := P.exists_path_eq (c := true) hp.2
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
    one_ne_zero (P.isCurveFamily false) (P.isCurveFamily true) P.crosses (hsmooth false)
    (hsmooth true) (hθ.trans hψ.symm) (U := univ) Filter.univ_mem
  rw [show P.curve false i (Circle.exp θ) = p from hθ] at hΨ
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [CodeCells.alternatingSum_eq_dartValue hf ⟨p, hp⟩ hΨ hax]
  obtain ⟨d, hd⟩ := σ.surjective (⟨p, hp⟩, 0)
  have hpq : (σ (d.1, 0)).1 = ⟨p, hp⟩ := by rw [← h.fst_apply, hd]
  have h3 := hdef d.1
  rw [h.defect_eq (P.dartValue f) d.1, hpq] at h3
  have hcx := h.count_points_eq hx (d.1, 0)
  have hcy := h.count_points_eq hy (d.1, 0)
  simp only [hpq] at hcx hcy
  rw [hcx, hcy]
  omega

end IsDartNumbering

end FloerTheory.BorderedUniqueness

end
