/-
Curves of the piece carried by an isotopy in a disc, and their glued circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.PieceMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.AlphaImage
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy

/-!
# The slid curves in the plane of a slide

The curves after a slide differ from those before it in one disc off the avoided set, where one
of them is slid.  An isotopy of the plane supported off the circle slid over moves that curve
alone; the glued circle of the moved curve is that of the slid one with the part in the disc
replaced.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.curveIndex`: the places of the curves of the piece.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.right_mem_lowerCircle_iff`: glued circles off the chart.
* `FloerTheory.BorderedUniqueness.Lower.exists_carriedCurves`: the moved curves.
* `FloerTheory.BorderedUniqueness.Lower.range_slidLower_of_ranges`: their glued circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (AmbientIsotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue (fixedSide avoidSet)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The place of a curve of the piece among the glued lower circles. -/
def curveIndex : Fin H.alphaCount ⊕ Fin (2 * 1) →
    (Fin L.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * 1) :=
  Sum.map Sum.inr id

/-- **Off the closure of the chart** a glued lower circle of the piece is its curve. -/
theorem right_mem_lowerCircle_iff {y : H.Surface} (hy : y ∉ closure H.endChart.source)
    (i : Fin H.alphaCount ⊕ Fin (2 * 1)) :
    right L H y ∈ range (lowerCircle L H (curveIndex (L := L) (H := H) i)) ↔
      y ∈ range (Sum.elim H.alpha H.arc i) := by
  rcases i with i | i
  · show right L H y ∈ range (right L H ∘ H.alpha i) ↔ y ∈ range (H.alpha i)
    rw [range_comp]
    refine (right L H).injOn.mem_image_iff ?_ (Glue.mem_source_of_notMem_closure L H hy)
    exact range_subset_iff.2 fun s =>
      mem_piece' L H (notMem_disc H (alpha_notMem H i s) (ball_subset_ball (by norm_num)))
  · have hdisc : y ∉ H.endChart.symm '' ball 0 (1 / 2) :=
      notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num))
    show right L H y ∈ range (gluedArcCircle L H i) ↔ y ∈ range (H.arc i)
    rw [range_gluedArcCircle]
    exact ⟨mem_arc_of_right L H hdisc,
      fun h => (mem_gluedArc_iff L H i _).2 (.inr (.inl ⟨y, ⟨h, hdisc⟩, rfl⟩))⟩

/-- **The moved curves.**  An isotopy of the plane of a slide supported off the circle slid over
carries the curves after the slide to curves that differ from those before it in the slid one
alone. -/
theorem exists_carriedCurves {Q : Set (GluedSurface L H)} {A : AlphaCurves H 1}
    {χ : ℂ → H.Surface} {O : Set ℂ} (hχ : BP.IsDisc χ O)
    (hav : Disjoint (χ '' O) (avoidSet L H Q)) {s : Fin H.alphaCount ⊕ Fin (2 * 1)}
    {j : Fin H.alphaCount} {R' : Set H.Surface} {U S T : Set ℂ}
    (hj : χ '' S = range (H.alpha j)) (hSO : S ⊆ O) (hU : U ⊆ O \ S)
    (hothers : ∀ k, k ≠ s → k ≠ .inl j →
      Disjoint (χ '' O) (range (Sum.elim H.alpha H.arc k)))
    (hdiff : range (Sum.elim H.alpha H.arc s) \ χ '' O = R' \ χ '' O)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily U Θ)
    (hR' : ∀ z ∈ O, χ z ∈ R' ↔ Θ 1 z ∈ T)
    (harc : ∀ i, range (A.arc i) = if Sum.inr i = s then R' else range (H.arc i))
    (halpha : range (range ∘ A.alpha) =
      range fun i => if Sum.inl i = s then R' else range (H.alpha i)) :
    ∃ (A' : AlphaCurves H 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (avoidSet L H Q)),
      (∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i)) ∧
      range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha) ∧
      ∀ i, range (Sum.elim A'.alpha A'.arc i) =
        if i = s then (range (Sum.elim H.alpha H.arc s) \ χ '' O) ∪ χ '' (O ∩ T)
        else range (Sum.elim H.alpha H.arc i) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hUO : U ⊆ O := hU.trans sdiff_subset
  obtain ⟨Φ₀, hΦ₀⟩ := hχ.exists_ambientIsotopy hUO hΘ
  set Φ := Φ₀.restrict (fun x hx hxU => disjoint_right.1 hav hx (image_mono hUO hxU) :
    avoidSet L H Q ⊆ (χ '' U)ᶜ)
  have hmap : ∀ z ∈ O, Φ.map 1 (χ z) = χ (Θ 1 z) := hΦ₀ 1
  have hfix : ∀ x, x ∉ χ '' U → Φ.map 1 x = x := fun x hx => Φ₀.map_eq_self 1 x hx
  have hclosure : EqOn (Φ.map 1) id (closure H.endChart.source) := fun x hx =>
    Φ.map_eq_self 1 x (Or.inl hx)
  -- the numbering of the circles after the slide
  set F : Fin H.alphaCount → Set H.Surface := fun i =>
    if Sum.inl i = s then R' else range (H.alpha i)
  have hmem : ∀ p, ∃ i, F i = range (A.alpha p) := fun p => by
    have h : range (A.alpha p) ∈ range F := halpha ▸ mem_range_self p
    exact h
  choose ρ hρ using hmem
  have hρi : Injective ρ := fun p p' e => by
    by_contra hne
    have h := (hρ p).symm.trans (e ▸ hρ p')
    have hd : Disjoint (range (A.alpha p)) (range (A.alpha p')) := A.circle_spec.2 hne
    rw [h, disjoint_self] at hd
    exact (range_nonempty (A.alpha p')).ne_empty hd
  set π : Equiv.Perm (Fin H.alphaCount) :=
    (Equiv.ofBijective ρ hρi.bijective_of_finite).symm
  obtain ⟨A', hα', hc'⟩ := exists_alphaCurves_image A (Φ.map 1) hclosure π
  have hF : ∀ i, range (A.alpha (π i)) = F i := fun i => by
    rw [← hρ (π i)]
    exact congrArg F (Equiv.ofBijective_apply_symm_apply ρ _ i)
  refine ⟨A', Φ, fun i => by rw [hc', range_comp], ?_, fun i => ?_⟩
  · rw [show range ∘ A'.alpha = (range ∘ fun i => Φ.map 1 ∘ A.alpha i) ∘ π from
      funext fun i => congrArg range (hα' i), π.surjective.range_comp]
  have himg : range (Sum.elim A'.alpha A'.arc i) =
      Φ.map 1 '' if i = s then R' else range (Sum.elim H.alpha H.arc i) := by
    rcases i with i | i
    · simp only [Sum.elim_inl, hα', range_comp, hF, F]
    · simp only [Sum.elim_inr, hc', range_comp, harc]
  rw [himg]
  split_ifs with his
  · -- the slid curve moves in the disc
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxO : x ∈ χ '' O
      · obtain ⟨z, hz, rfl⟩ := hxO
        exact Or.inr ⟨Θ 1 z, ⟨(hΘ.mono hUO).mapsTo 1 hz, (hR' z hz).1 hx⟩, (hmap z hz).symm⟩
      · rw [hfix x fun h => hxO (image_mono hUO h)]
        exact Or.inl (hdiff.superset ⟨hx, hxO⟩)
    · rintro x (hx | ⟨w, ⟨hwO, hwT⟩, rfl⟩)
      · exact ⟨x, (hdiff.subset hx).1, hfix x fun h => hx.2 (image_mono hUO h)⟩
      · obtain ⟨z, rfl⟩ := (hΘ.bijective 1).surjective w
        have hz : z ∈ O := by
          by_contra hn
          exact hn (by rwa [(hΘ.mono hUO).eq_of_notMem 1 hn] at hwO)
        exact ⟨χ z, (hR' z hz).2 hwT, hmap z hz⟩
  · -- every other curve is fixed
    refine (EqOn.image_eq fun x hx => hfix x ?_).trans (image_id _)
    rintro ⟨z, hz, rfl⟩
    by_cases hij : i = .inl j
    · subst hij
      rw [Sum.elim_inl, ← hj] at hx
      exact (hU hz).2 ((hχ.injOn.mem_image_iff hSO (hU hz).1).1 hx)
    · exact disjoint_left.1 (hothers i his hij) (mem_image_of_mem χ (hU hz).1) hx

/-- **The glued circles of curves that differ in a disc.** -/
theorem range_slidLower_of_ranges {A' : AlphaCurves H 1} (hx : A'.Crosses (BetaCurves.self H))
    {χ : ℂ → H.Surface} {O T : Set ℂ}
    (hcl : Disjoint (χ '' O) (closure H.endChart.source)) {s : Fin H.alphaCount ⊕ Fin (2 * 1)}
    (h : ∀ i, range (Sum.elim A'.alpha A'.arc i) =
      if i = s then (range (Sum.elim H.alpha H.arc s) \ χ '' O) ∪ χ '' (O ∩ T)
      else range (Sum.elim H.alpha H.arc i)) (k : Fin (L.genus + H.genus)) :
    range (slidLower (L := L) A' hx k) =
      if lowerIndex L H k = curveIndex s then
        (range (lowerCircle L H (lowerIndex L H k)) \ (right L H ∘ χ) '' O) ∪
          (right L H ∘ χ) '' (O ∩ T)
      else range (lowerCircle L H (lowerIndex L H k)) := by
  have hsrc : χ '' O ⊆ (right L H).source := fun y hy =>
    Glue.mem_source_of_notMem_closure L H (disjoint_left.1 hcl hy)
  have hfixed : Disjoint ((right L H ∘ χ) '' O) (fixedSide L H) := by
    rw [image_comp]
    refine disjoint_left.2 (forall_mem_image.2 fun y hy => ?_)
    exact right_notMem_fixedSide (disjoint_left.1 hcl hy)
  have hcut : ∀ {R : Set H.Surface}, R ⊆ (right L H).source →
      right L H '' ((R \ χ '' O) ∪ χ '' (O ∩ T)) =
        (right L H '' R \ (right L H ∘ χ) '' O) ∪ (right L H ∘ χ) '' (O ∩ T) := fun {R} hR => by
    rw [image_union, image_comp, image_comp]
    refine congrArg (· ∪ _) (Subset.antisymm ?_ fun _ => ?_)
    · rintro _ ⟨y, ⟨hyR, hyO⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hyR,
        fun h => hyO (((right L H).injOn.mem_image_iff hsrc (hR hyR)).1 h)⟩
    · rintro ⟨⟨y, hyR, rfl⟩, hyO⟩
      exact mem_image_of_mem _ ⟨hyR, fun h => hyO (mem_image_of_mem _ h)⟩
  have hinj : Injective (curveIndex (L := L) (H := H)) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, injective_id⟩
  show range (lowerCircle L (Glue.alphaDiagram A' hx) (lowerIndex L H k)) = _
  rcases lowerIndex L H k with (i | i) | i
  · rw [if_neg (by rcases s with s | s <;> simp [curveIndex])]
    rfl
  · have hi := h (.inl i)
    rw [Sum.elim_inl] at hi
    show range (right L H ∘ A'.alpha i) = _
    rw [range_comp, hi]
    by_cases his : Sum.inl i = s
    · subst his
      rw [if_pos rfl, if_pos (show Sum.inl (Sum.inr i) = curveIndex (Sum.inl i) from rfl), hcut,
        Sum.elim_inl, ← range_comp]
      · rfl
      · exact range_subset_iff.2 fun t =>
          mem_piece' L H (notMem_disc H (alpha_notMem H i t) (ball_subset_ball (by norm_num)))
    · rw [if_neg fun (e : Sum.inl (Sum.inr i) = curveIndex s) => his (hinj e), if_neg his,
        Sum.elim_inl, ← range_comp]
      rfl
  · have hi := h (.inr i)
    rw [Sum.elim_inr] at hi
    set D : Set H.Surface := H.endChart.symm '' ball 0 (1 / 2)
    show range (gluedArcCircle L (Glue.alphaDiagram A' hx) i) = _
    refine (range_gluedArcCircle L (Glue.alphaDiagram A' hx) i).trans ?_
    show left L H '' _ ∪ right L H '' (range (A'.arc i) \ D) ∪ _ = _
    erw [range_gluedArcCircle L H i]
    rw [hi]
    by_cases his : Sum.inr i = s
    · subst his
      rw [if_pos rfl, if_pos (show Sum.inr i = curveIndex (Sum.inr i) from rfl)]
      have hD : Disjoint (χ '' O) D := hcl.mono_right (by
        rintro _ ⟨z, hz, rfl⟩
        exact subset_closure (H.endChart.map_target (mem_endChart_target H
          ((mem_ball_zero_iff.1 hz).trans (by norm_num)))))
      rw [Sum.elim_inr, show ((range (H.arc i) \ χ '' O) ∪ χ '' (O ∩ T)) \ D =
        ((range (H.arc i) \ D) \ χ '' O) ∪ χ '' (O ∩ T) by
          rw [union_sdiff_distrib, sdiff_sdiff_comm,
            (hD.mono_left (image_mono inter_subset_left)).sdiff_eq_left],
        hcut fun y hy => mem_piece' L H hy.2]
      have hleft : ∀ {X : Set (GluedSurface L H)}, X ⊆ fixedSide L H →
          X \ (right L H ∘ χ) '' O = X := fun hX => (hfixed.mono_right hX).symm.sdiff_eq_left
      show _ ∪ _ ∪ _ = ((left L H '' _ ∪ right L H '' (range (H.arc i) \ D) ∪ _) \ _) ∪ _
      have hX : left L H '' (range (L.arc i) \ L.endChart.symm '' ball 0 (1 / 2)) ⊆
          fixedSide L H := by
        rintro _ ⟨x, hx, rfl⟩
        exact Glue.left_mem_fixedSide_of_notMem hx.2
      have hN : {p | ∃ q, W.reverse.matching q = i ∧ ∃ r ∈ Icc (1 / 8 : ℝ) (1 / 2),
          neckPoint L H q r = p} ⊆ fixedSide L H := by
        rintro _ ⟨q, -, r, hr, rfl⟩
        exact Glue.neckPoint_mem_fixedSide hr
      rw [union_sdiff_distrib, union_sdiff_distrib, hleft hX, hleft hN]
      refine Set.ext fun p => ⟨?_, ?_⟩
      · rintro ((hp | hp | hp) | hp)
        exacts [.inl (.inl (.inl hp)), .inl (.inl (.inr hp)), .inr hp, .inl (.inr hp)]
      · rintro (((hp | hp) | hp) | hp)
        exacts [.inl (.inl hp), .inl (.inr (.inl hp)), .inr hp, .inl (.inr (.inr hp))]
    · rw [if_neg fun (e : Sum.inr i = curveIndex s) => his (hinj e), if_neg his]
      rfl

end FloerTheory.BorderedUniqueness.Lower

end
