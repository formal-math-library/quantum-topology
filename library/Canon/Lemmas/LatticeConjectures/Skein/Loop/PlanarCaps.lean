import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapsWord
import Canon.Lemmas.LatticeConjectures.Skein.Loop.DistinctHeights
import Canon.Lemmas.LatticeConjectures.Skein.Loop.EndChord
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# The value of planar caps beside legs

A diagram without coupons in the plane of the centres, with at most one maximum of the height on
each ribbon and no other critical point, joins some neighbours of its bottom row and carries the
other points to the top row. Its value is the row of these caps between straight strands.

## Main results

* `LatticeConjectures.Skein.exists_adjacentCaps_presentedVal`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open LatticeConjectures.Modular
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The value of planar caps beside legs.** Let a diagram without coupons and annular ribbons go
from a centred row `A` to a centred row `B`, in the plane of the centres, with at most one
critical point of the height on each ribbon, each a nondegenerate maximum. Let `l` label the
points of `A` and its sublist `l'` those of `B`, with one label at the two ends of a ribbon from
bottom to top. If a ribbon with both ends at the bottom joins neighbours `a, σ a` that are not in
`l'`, the value is the row of the caps `cap` of these neighbours between straight strands; by
`AdjacentCaps.unique` this row is determined by `l` and `l'`. -/
theorem exists_adjacentCaps_presentedVal (hθ : TensorCat.IsRibbon θ) {A B : Boundary V}
    (D : Diagram A B) (h0 : D.graph.coupons = 0) (hann : ∀ r, D.graph.annular r = false)
    (hA : A.IsCentred) (hB : B.IsCentred) (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (D.strand r s).2.2) s < 0)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r) s').2.2 = 0 → s = s')
    {α : Type w} (P P' : α → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) (σ : α → α) (l l' : List α)
    (hl : A.pointList = l.map P) (hl' : B.pointList = l'.map P') (hsub : l'.Sublist l)
    (hpt : ∀ a ∈ l', (P' a).2.2 = (P a).2.2)
    (hlegs : ∀ a ∈ l', ∃ r e e', D.strand r (level e) = ((P a).1.1, (P a).1.2, level false) ∧
      D.strand r (level e') = ((P' a).1.1, (P' a).1.2, level true))
    (hadj : ∀ x y, x ∉ l' → ¬[x, y, σ x].Sublist l)
    (hends : ∀ a b, [a, b].Sublist l → ∀ r e e',
      D.strand r (level e) = ((P a).1.1, (P a).1.2, level false) →
      D.strand r (level e') = ((P b).1.1, (P b).1.2, level false) → b = σ a ∧ a ∉ l' ∧ b ∉ l')
    (cap : ∀ a, signedObj ((P a).2.2.1, (P a).2.2.2) ⊗
      signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2) ⟶ 𝟙_ V)
    (hcap : ∀ a, [a, σ a].Sublist l → a ∉ l' → σ a ∉ l' →
      ∃ ha : ((P a).2.2.1, (P a).2.2.2) = ((P (σ a)).2.2.1, !(P (σ a)).2.2.2),
        eqToHom (congrArg signedObj ha) ▷ signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2) ≫
          (letterPairing θ ((P (σ a)).2.2.1, (P (σ a)).2.2.2)).evaluation' = cap a) :
    ∃ f, AdjacentCaps (obj := fun a => signedObj ((P a).2.2.1, (P a).2.2.2)) σ cap l l' f ∧
      D.presentedVal hθ hA hB =
        A.evalObjIso.hom ≫
          eqToHom ((congrArg (listObj signedObj)
            (show A.colWord = l.map (fun a => ((P a).2.2.1, (P a).2.2.2)) by
              rw [Boundary.colWord, hl, List.map_map]; rfl)).trans
            (wordObj_eq_listObj signedObj (fun a => ((P a).2.2.1, (P a).2.2.2)) l).symm) ≫ f ≫
          eqToHom ((wordObj_eq_listObj signedObj (fun a => ((P a).2.2.1, (P a).2.2.2)) l').trans
            (congrArg (listObj signedObj)
              (show l'.map (fun a => ((P a).2.2.1, (P a).2.2.2)) = B.colWord by
                rw [Boundary.colWord, hl', List.map_map]
                exact List.map_congr_left fun a ha => by
                  simp only [Function.comp_apply, hpt a ha]))) ≫
          B.evalObjIso.inv := by
  obtain ⟨D', hiso, h0', hann', hplane', hcrit', hheight', q, hsame⟩ :=
    exists_isotopicB_distinct_heights D h0 hann hplane (fun x => x < 0) hcrit hone
  obtain ⟨W, hW, hWcap⟩ := exists_isMorseWord_of_maxima h0' hA hB hann' hplane' hcrit' hheight'
  obtain ⟨hp, hcl⟩ := hplane'.exists_tangleClass_eq_wordClass h0' hA hB hann' hW
  obtain ⟨chord, hadm, hchord⟩ := exists_admits_chord D' h0' hA hB
    (fun t => if t = true then P' else P) l l' hl hl'
  have hcolA : l.map (fun a => ((P a).2.2.1, (P a).2.2.2)) = A.colWord := by
    rw [Boundary.colWord, hl, List.map_map]
    rfl
  have hcolB : l'.map (fun a => ((P a).2.2.1, (P a).2.2.2)) = B.colWord := by
    rw [Boundary.colWord, hl', List.map_map]
    exact List.map_congr_left fun a ha => by simp only [Function.comp_apply, hpt a ha]
  have hnd : l.Nodup := by
    have h : A.pointList.Nodup :=
      hA.pairwise_pointList.imp fun {a b} h e => by subst e; exact lt_irrefl _ h
    rw [hl] at h
    exact h.of_map P
  have hleg : l'.map (chord true) = l'.map (chord false) := List.map_congr_left fun a ha => by
    obtain ⟨r, e, e', h1, h2⟩ := hlegs a ha
    exact ((hchord false a (hsub.subset ha) true a ha).2
      ⟨q r, e, e', (hsame r e).trans h1, (hsame r e').trans h2⟩).symm
  have hpairs : ∀ a b, [a, b].Sublist l → chord false a = chord false b →
      b = σ a ∧ a ∉ l' ∧ b ∉ l' := fun a b hab h => by
    obtain ⟨r', e, e', h1, h2⟩ :=
      (hchord false a (hab.subset (by simp)) false b (hab.subset (by simp))).1 h
    obtain ⟨r, rfl⟩ := q.surjective r'
    exact hends a b hab r e e' ((hsame r e).symm.trans h1) ((hsame r e').symm.trans h2)
  have hc := D'.noCircles_tangleClass h0' hA hB hann'
  rw [hcl] at hc hadm
  rw [hleg] at hadm
  obtain ⟨f, hf, hval⟩ := exists_adjacentCaps_cval_wordClass (σ := σ) (cap := cap)
    (pt := fun a => ((P a).2.2.1, (P a).2.2.2)) hθ (chord false) W hWcap hp hc l l' hnd hsub hadj
    hpairs (fun a h h' => hcap a h (hpairs a _ h h').2.1 (hpairs a _ h h').2.2)
    (by rw [hA.signs_eq, ← hcolA, List.map_map]; rfl)
    (by rw [hB.signs_eq, ← hcolB, List.map_map]; rfl) hadm
  refine ⟨f, hf, ?_⟩
  rw [Diagram.presentedVal_eq_val hθ hA hB hann, Diagram.val_eq_freeVal hθ h0 hA hB,
    D.freeVal_eq_of_isotopicB hθ h0 hA hB hiso h0', Diagram.freeVal, hcl,
    TangleB.FramedHom.cval_castIso hθ _ hcolA.symm hcolB.symm, hval]
  simp only [Boundary.evalObjIso, Iso.trans_hom, eqToIso.hom, Autonomous.castIso, Category.assoc,
    eqToHom_trans_assoc]

end LatticeConjectures.Skein
