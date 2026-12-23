import Canon.Lemmas.LatticeConjectures.Skein.Loop.CupsWord
import Canon.Lemmas.LatticeConjectures.Skein.Loop.DistinctHeights
import Canon.Lemmas.LatticeConjectures.Skein.Loop.EndChord
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# The value of planar arches

A diagram without coupons from nothing to a row, lying in the plane of the centres, with one
minimum of the height on each ribbon, has as value the cups of the matching of the row by its
ribbons.

## Main results

* `LatticeConjectures.Skein.exists_isCups_presentedVal`: the value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open LatticeConjectures.Modular
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The value of planar arches.** Let a diagram without coupons and annular ribbons go from
nothing to a centred row `B`, in the plane of the centres, with at most one critical point of the
height on each ribbon, each a nondegenerate minimum. Let the points of the row be labelled by `l`,
let `σ` give the other end of each ribbon, and let `cup` be the pairing of each label. Then the
value of the diagram is the morphism of the cups of the matching. -/
theorem exists_isCups_presentedVal (hθ : TensorCat.IsRibbon θ) {B : Boundary V}
    (D : Diagram Boundary.empty B) (h0 : D.graph.coupons = 0)
    (hann : ∀ r, D.graph.annular r = false) (hB : B.IsCentred) (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      0 < iteratedDeriv 2 (fun s => (D.strand r s).2.2) s)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r) s').2.2 = 0 → s = s')
    {α : Type w} (P : α → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) (σ : α → α) (l : List α)
    (hl : B.pointList = l.map P)
    (hends : ∀ a ∈ l, ∀ b ∈ l, ∀ r e e', a ≠ b →
      D.strand r (level e) = ((P a).1.1, (P a).1.2, level true) →
      D.strand r (level e') = ((P b).1.1, (P b).1.2, level true) → b = σ a)
    (hflip : ∀ a ∈ l,
      ((P (σ a)).2.2.1, (P (σ a)).2.2.2) = ((P a).2.2.1, !(P a).2.2.2))
    (cup : ∀ a, 𝟙_ V ⟶ signedObj ((P a).2.2.1, (P a).2.2.2) ⊗
      signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2))
    (hcup : ∀ a (ha : a ∈ l), cup a ≫ signedObj ((P a).2.2.1, (P a).2.2.2) ◁
        eqToHom (congrArg signedObj (hflip a ha)) =
      (letterPairing θ ((P a).2.2.1, (P a).2.2.2)).coevaluation') :
    ∃ f, IsCups (obj := fun a => signedObj ((P a).2.2.1, (P a).2.2.2)) σ cup l f ∧
      D.presentedVal hθ Boundary.isCentred_empty hB =
        eqToHom Boundary.evalObj_empty ≫ f ≫
          eqToHom ((wordObj_eq_listObj signedObj (fun a => ((P a).2.2.1, (P a).2.2.2)) l).trans
            (congrArg (listObj signedObj)
              (show l.map (fun a => ((P a).2.2.1, (P a).2.2.2)) = B.colWord by
                rw [Boundary.colWord, hl, List.map_map]; rfl))) ≫
          B.evalObjIso.inv := by
  have hA : (Boundary.empty : Boundary V).IsCentred := Boundary.isCentred_empty
  obtain ⟨D', hiso, h0', hann', hplane', hcrit', hheight', q, hsame⟩ :=
    exists_isotopicB_distinct_heights D h0 hann hplane (fun x => 0 < x) hcrit hone
  obtain ⟨W, hW, hWcup⟩ := exists_isMorseWord_of_minima h0' hA hB hann' hplane' hcrit' hheight'
  obtain ⟨hp, hcl⟩ := hplane'.exists_tangleClass_eq_wordClass h0' hA hB hann' hW
  obtain ⟨chord, hadm, hchord⟩ :=
    exists_admits_chord D' h0' hA hB (fun _ => P) [] l Boundary.pointList_empty hl
  have hsA : (Boundary.empty : Boundary V).signs = [] := by
    rw [hA.signs_eq, Boundary.colWord_empty]
    rfl
  have hcol : l.map (fun a => ((P a).2.2.1, (P a).2.2.2)) = B.colWord := by
    rw [Boundary.colWord, hl, List.map_map]
    rfl
  have hnd : l.Nodup := by
    have h : B.pointList.Nodup :=
      hB.pairwise_pointList.imp fun {a b} h e => by subst e; exact lt_irrefl _ h
    rw [hl] at h
    exact h.of_map P
  have hσ : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → chord true a = chord true b → b = σ a :=
    fun a ha b hb hne h => by
      obtain ⟨r', e, e', h1, h2⟩ := (hchord true a ha true b hb).1 h
      obtain ⟨r, rfl⟩ := q.surjective r'
      exact hends a ha b hb r e e' hne ((hsame r e).symm.trans h1) ((hsame r e').symm.trans h2)
  have key : ∀ (v : List Bool) (h : IsPath v W B.signs), v = [] →
      (TangleB.FramedHom.stacking.wordClass W h).NoCircles →
      (TangleB.FramedHom.stacking.wordClass W h).Admits [] (l.map (chord true)) →
      ∃ f, IsCups (obj := fun a => signedObj ((P a).2.2.1, (P a).2.2.2)) σ cup l f ∧
        (TangleB.FramedHom.stacking.wordClass W h).cval hθ []
            (l.map fun a => ((P a).2.2.1, (P a).2.2.2)) =
          f ≫ eqToHom (wordObj_eq_listObj signedObj
            (fun a => ((P a).2.2.1, (P a).2.2.2)) l) := by
    intro v h hv hc hadm
    subst hv
    refine exists_isCups_cval_wordClass hθ (chord true) W hWcup h hc l hnd hσ hflip hcup ?_ hadm
    rw [hB.signs_eq, ← hcol, List.map_map]
    rfl
  have hc := D'.noCircles_tangleClass h0' hA hB hann'
  rw [hcl, List.map_nil] at hadm
  rw [hcl] at hc
  obtain ⟨f, hf, hval⟩ := key _ hp hsA hc hadm
  refine ⟨f, hf, ?_⟩
  rw [Diagram.presentedVal_eq_val hθ hA hB hann, Diagram.val_eq_freeVal hθ h0 hA hB,
    D.freeVal_eq_of_isotopicB hθ h0 hA hB hiso h0', Diagram.freeVal, hcl,
    TangleB.FramedHom.cval_castIso hθ _ Boundary.colWord_empty hcol.symm, hval]
  simp only [Boundary.evalObjIso, Iso.trans_hom, eqToIso.hom, Autonomous.castIso, Category.assoc,
    eqToHom_trans_assoc]
  have hnil : ∀ (L : List V) (l' : List (V × Bool)) (e : L = l'.map signedObj) (el : l' = []),
      eqToHom (congrArg tensorList e) ≫ (tensorListIso signedObj l').hom ≫
          eqToHom (congrArg (listObj signedObj) el) =
        eqToHom ((congrArg tensorList e).trans (by rw [el]; rfl)) := by
    intro L l' e el
    subst el e
    change 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) ≫ 𝟙 (𝟙_ V) = 𝟙 (𝟙_ V)
    simp
  have hh := hnil _ _ (Boundary.empty : Boundary V).map_ptObj_pointList
    (Boundary.colWord_empty : (Boundary.empty : Boundary V).colWord = [])
  rw [reassoc_of% hh]

end LatticeConjectures.Skein
