/-
Placements of drawings side by side.
-/
import Canon.Lemmas.FloerLinks.Moved.Foam
import Canon.Lemmas.FloerLinks.SameLink.Refinement
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Union

/-!
# Placements of drawings side by side

A drawing may be slid along the plane with its placement, and a placement may be changed off the
diagram.  So beside a link far to the left the placement of a drawing can be prescribed on a
compact set right of the axis.

## Main definitions

* `FurtherProofs.SplitProduct.shift`: a translation along the first axis.
* `FurtherProofs.SplitProduct.shiftedLink`: a drawn link slid along it.

## Main results

* `FurtherProofs.SplitProduct.exists_shift_pos`: some translation makes a compact set lie right
  of the axis.
* `FurtherProofs.SplitProduct.exists_far_chart`: one placement for the still drawing and the set.
* `FurtherProofs.SplitProduct.exists_isBeside_chart`: **the union placed by it.**
-/

open Set GlFoam FoamCat FloerLinks
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

/-- The translation along the first axis by `a`. -/
def shift (a : ℝ) : OrientedAffine where
  map := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (a, 0)
  scale := 1
  scale_pos := one_pos
  det2_linear u v := by simp

theorem shift_apply (a : ℝ) (p : ℝ × ℝ) : (shift a).map p = (a + p.1, p.2) := by
  simp [shift, Prod.ext_iff]

/-- A translation makes a compact set lie right of the axis. -/
theorem exists_shift_pos {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ a : ℝ, ∀ p ∈ K, 0 < ((shift a).map p).1 := by
  obtain ⟨c, hc⟩ := (hK.image continuous_fst).bddBelow
  refine ⟨1 - c, fun p hp => ?_⟩
  rw [shift_apply]
  have := hc (mem_image_of_mem Prod.fst hp)
  show 0 < 1 - c + p.1
  linarith

/-- A translation is the end of an isotopy. -/
theorem exists_planeIsotopy_shift (a : ℝ) :
    ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = (shift a).planeHomeo p := by
  refine ⟨⟨fun t => Homeomorph.addLeft (t • ((a, 0) : ℝ × ℝ)), ?_, fun p => ?_⟩, fun p => ?_⟩
  · show Continuous fun x : ℝ × (ℝ × ℝ) => x.1 • ((a, 0) : ℝ × ℝ) + x.2
    fun_prop
  · show (0 : ℝ) • ((a, 0) : ℝ × ℝ) + p = p
    simp
  · show (1 : ℝ) • ((a, 0) : ℝ × ℝ) + p = (shift a).map p
    rw [shift_apply, one_smul]
    simp [Prod.ext_iff]

/-- A drawing slid along the plane, its placement sliding back, is a drawing of the same link. -/
theorem draws_shift {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h) (a : ℝ) :
    Draws ((shift a).diagram D) L ((shift a).planeHomeo.symm.trans h) := by
  obtain ⟨hi, hP, comp, u, hu, hjoin, hall, hover⟩ := hd
  obtain ⟨θ, hθ⟩ := exists_planeIsotopy_shift a
  have hline : ∀ e s, AffineMap.lineMap (((shift a).diagram D).tail e)
      (((shift a).diagram D).head e) s =
        (shift a).map (AffineMap.lineMap (D.tail e) (D.head e) s) := fun e s =>
    ((shift a).map.toAffineMap.apply_lineMap _ _ _).symm
  refine ⟨?_, hP, comp, u, fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩,
    fun e e' he => hjoin e e' ((shift a).map.injective he), hall, fun c s hs s' hs' he => ?_⟩
  · obtain ⟨ψ, hψ⟩ := SameLink.exists_isotopy_trans_symm hi θ
    refine ⟨ψ, fun x => ?_⟩
    rw [hψ, show θ.toFun 1 = (shift a).planeHomeo from Homeomorph.ext hθ]
  · rw [hline, (hu e).2.2 s hs]
    exact congrArg h ((shift a).planeHomeo.symm_apply_apply _).symm
  · rw [hline, hline] at he
    exact hover c s hs s' hs' ((shift a).map.injective he)

/-- A drawn link slid along the plane. -/
abbrev shiftedLink (X : DrawnLink) (a : ℝ) : DrawnLink where
  diagram := (shift a).diagram X.diagram
  uncoloured := X.uncoloured
  apart e e' h := X.apart e e' ((shift a).map.injective h)
  numComponents := X.numComponents
  link := X.link
  chart := (shift a).planeHomeo.symm.trans X.chart
  draws := draws_shift X.draws a

/-- A placement may be changed off the diagram. -/
theorem draws_of_eqOn {D : DrawnDiagram} {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h)
    (hi : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h' x) (he : EqOn h' h (diagramSupport D)) :
    Draws D L h' := by
  obtain ⟨-, hP, comp, u, hu, hrest⟩ := hd
  refine ⟨hi, hP, comp, u, fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, hrest⟩
  rw [(hu e).2.2 s hs, he (mem_iUnion.2 ⟨e, by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs⟩)]

/-- The placement of a diagram far to the left and one given on a compact set right of the axis
are one placement. -/
theorem exists_far_chart (X : DrawnLink) {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hg : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hpos : ∀ p ∈ K, 0 < p.1) (hneg : ∀ p ∈ diagramSupport X.diagram, p.1 < 0) {b : ℝ}
    (hX : ∀ x ∈ X.link.carrier, x 0 < b) (hgK : ∀ p ∈ K, b < (g p).1) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧
      EqOn h X.chart (diagramSupport X.diagram) ∧ EqOn h g K := by
  obtain ⟨hi, -, comp, u, hu, -⟩ := X.draws
  refine exists_isotopic_eqOn_both _ _ hi hg (isCompact_iUnion fun e => by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)) hK (c := b) hneg hpos
    (fun p hp => ?_) hgK
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  rw [segment_eq_image_lineMap] at he
  obtain ⟨s, hs, rfl⟩ := he
  rw [← (hu e).2.2 s hs]
  exact hX _ (mem_iUnion.2 ⟨_, _, rfl⟩)

/-- **Separated links are drawn side by side under every placement that is theirs.** -/
theorem exists_isBeside_chart {X Y : DrawnLink} (hd : ∀ i j s t, X.link i s ≠ Y.link j t)
    (hsep : ∃ c : ℝ, (∀ x ∈ X.link.carrier, x 0 < c) ∧ ∀ x ∈ Y.link.carrier, c < x 0)
    (hX : ∀ e, (X.diagram.tail e).1 < 0) (hY : ∀ e, 0 < (Y.diagram.tail e).1)
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (hhX : EqOn h X.chart (diagramSupport X.diagram))
    (hhY : EqOn h Y.chart (diagramSupport Y.diagram)) :
    ∃ a : SameLink.Drawing (X.link.append Y.link hd),
      IsBeside X Y a.toDrawnLink ∧ a.chart = h := by
  obtain ⟨a, hc, hs, hl, hr⟩ := exists_isBeside (hsep.imp fun _ => Or.inl) hd hX hY
  refine ⟨⟨a.diagram, h, a.uncoloured, a.apart, draws_of_eqOn a.draws hh fun p hp => ?_⟩,
    ⟨hc, hs, hhX, hhY⟩, rfl⟩
  rw [diagramSupport_of_isSideBySide hs] at hp
  rcases hp with hp | hp
  · exact (hhX hp).trans (hl hp).symm
  · exact (hhY hp).trans (hr hp).symm

end FurtherProofs.SplitProduct

end
