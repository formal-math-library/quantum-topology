/-
The invariant at `r = 2` of the triples of the proofs is the official one.
-/
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.Torsion.Value
import Canon.Lemmas.Links3.Proofs.CGP.ColouredTriple
import Canon.Lemmas.Links3.Proofs.CGP.DepictedLink
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryPresentation

/-!
# The invariant at `r = 2`

At `r = 2` the renormalised invariant of a triple is computed from a presentation whose link has
the reduced Kirby colours.  A triple of the proofs has the same values as the official triple that
it describes.

## Main results

* `Published3.Links.isReducedValue_iff_of_isTripleReading`
* `Published3.Links.IsSameTriple.isReducedValue_iff`
-/

open CategoryTheory Set Function Canon AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

attribute [local instance] CGP.Bridge.weightRibbon

section Presentation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons} {D : SurgeryRibbonDiagram 2} {num : Fin n ≃ Fin D.numSurgery}

/-- A diagram of the link of the annuli of a presentation and of its rest does not depend on the
way in which the rest is read as a graph in space. -/
theorem depicts_readingGraph (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    {R : h.rest.Realisation} (R' : h.rest.Realisation)
    (hD : D.Depicts (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1) num (h.readingGraph R).1) :
    D.Depicts (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1) num (h.readingGraph R').1 := by
  refine depicts_of_motion hD .refl (Equiv.refl _) (fun _ _ => rfl) (fun i => ?_) ?_
    (h.readingGraph R').2 ?_
  · simpa [AmbientIsotopy.refl] using
      ((Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).isFraming i).homotopic_refl
  · exact RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq CGP.Bridge.toOtherObj
      (fun _ => rfl) (fun _ => rfl)
      (fun c c' he ha => (CGP.Bridge.transfer 2).labelling_lab_eq _ _ he ha) R R'
      RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) h.rest.not_isFree_empty
      (fun p _ => RibbonGraphB.preserves_ofCoords3 p) RibbonGraphB.isEmbeddingOn_ofCoords3
      (subset_univ _) h.rest.not_isFree_empty (fun p _ => RibbonGraphB.preserves_ofCoords3 p) rfl
  · exact (h.image_readingGraph R').symm ▸ h.disjoint_image_rest

/-- **The value of a presentation with reduced Kirby colours** is a product of modified dimensions
times the renormalised value of a diagram of it. -/
theorem eq_prod_mul_of_isColouredValue (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    {R : h.rest.Realisation}
    (hD : D.Depicts (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1) num (h.readingGraph R).1)
    {α : Fin n → ℂ} {x v : ℂ}
    (hx : UnrolledWeightModule.IsProjectiveRenormalizedValue 2
      (D.colour fun j => UnrolledWeightModule.highestWeightModule 2 (α (num.symm j) + 1)) x)
    (hv : CGP.IsColouredValue 2 Λ κ (fun j => CGP.reducedKirbyColor (α j)) v) :
    v = (∏ j, CGP.modifiedDim 2 (α j + 1) / 2) * x := by
  classical
  obtain ⟨R'⟩ := Λ.exists_realisation
  set F := Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  set G := h.readingGraph (R'.withoutAnnuli h.annular_of_mem)
  have hG := depicts_readingGraph h (R'.withoutAnnuli h.annular_of_mem) hD
  have hd : Disjoint F.toFramedLink.image G.1.image := F.toFramedLink_image_eq ▸ hG.disjoint
  let c : Fin n → UnrolledWeightModule 2 :=
    fun i => UnrolledWeightModule.highestWeightModule 2 (α i + 1)
  rw [CGP.eq_valueWithLoops_of_isColouredValue (CGP.figuresHaveValues_of_wordsAreDrawn
    (CGP.wordsAreDrawn 2)) h R' _ hv, SpaceRibbonGraph.valueWithLoops, dif_pos hd]
  simp only [CGP.reducedKirbyColor, Finsupp.mapDomain_single, CGP.Bridge.toOtherObj_typicalModule]
  refine (Finset.sum_subset (s₂ := {c}) (fun V hV => ?_) fun V hV hV' => ?_).trans ?_
  · exact Finset.mem_singleton.2 (funext fun i => Finset.mem_singleton.1
      (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i)))
  · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hV' (Fintype.mem_piFinset.2 h')
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ i) (by exact Finsupp.notMem_support_iff.1 hi)) _
  · rw [Finset.sum_singleton, show (G.withLoops F.toFramedLink c hd).value = x from
      (hG.hasValue_withLoops c hx hd).value_eq]
    simp only [c, Finsupp.single_eq_same]
    rfl

/-- A presentation that may be used at `r = 2` has a value with reduced Kirby colours. -/
theorem exists_isColouredValue (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {α : Fin n → ℂ}
    (hα : ∀ j, ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ j))
    (hg : (n ≠ 0 ∧ ∀ j, g (κ j) ≠ 0) ∨ (n = 0 ∧ ∃ ρ, Projective (Λ.colouring.ribbon ρ))) :
    ∃ v, CGP.IsColouredValue 2 Λ κ (fun j => CGP.reducedKirbyColor (α j)) v := by
  classical
  let V : Fin n → WeightModuleB 2 := fun i => typicalModule 2 (α i + 1)
  obtain ⟨Λ', hΛ'⟩ := Λ.exists_isRecolouring_of_annular κ h.2.1 (fun i => (h.2.2.1 i).1) V
  obtain ⟨ρ, W, hW, hρ⟩ : ∃ ρ W, Projective W ∧
      ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand ρ 0 ≠ Λ.strand (κ i) s) ∧ W = Λ.colouring.ribbon ρ ∨
        ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, Λ.strand ρ 0 = Λ.strand (κ i) s ∧ W = V i) := by
    rcases hg with ⟨hn, hg⟩ | ⟨rfl, ρ, hρ⟩
    · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      exact ⟨κ i, V i, CGP.projective_typicalModule_two_add_one ((hα i).trans_ne (hg i)),
        Or.inr ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl, rfl⟩⟩
    · exact ⟨ρ, _, hρ, Or.inl ⟨fun i => i.elim0, rfl⟩⟩
  have hz : (Λ.strand ρ 0, ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir ρ)) •
      deriv (Λ.strand ρ) 0, (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, W) ∈
        Λ'.figure.1 := by
    rw [hΛ'.2]
    exact ⟨_, ⟨ρ, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, hρ⟩
  obtain ⟨ρ', _, -, _, -, _, -, _, e⟩ := hz
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace 2
  obtain ⟨E, D, x, hDE, hdef, hx⟩ := CGP.exists_isRenormalizedValue_of_projective
    (CGP.wordsAreDrawn 2) ht Λ' ⟨ρ', by
      rw [← show W = Λ'.colouring.ribbon ρ' from congrArg (fun z => z.2.2.2) e]; exact hW⟩
  refine ⟨_, le_rfl, fun _ => x, fun V' hV => ⟨Λ', ?_, le_rfl, t, ht, E, ⟨D, hDE, hdef⟩, hx⟩, rfl⟩
  convert hΛ' using 1
  exact funext fun i => Finset.mem_singleton.1
    (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))

/-- The value of a presentation in its two versions. -/
theorem normalization_mul_eq (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) {R : h.rest.Realisation}
    (hD : D.Depicts (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1) num (h.readingGraph R).1)
    {L₀ : SpatialFramedLink} {num₀ : Fin L₀.numComponents ≃ Fin D.numSurgery}
    {T₀ : EmbeddedRibbonGraph (UnrolledWeightModule 2) (CouponColour (UnrolledWeightModule 2))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hD₀ : D.Depicts L₀ num₀ T₀) {α : Fin n → ℂ} {x v : ℂ}
    (hx : UnrolledWeightModule.IsProjectiveRenormalizedValue 2
      (D.colour fun j => UnrolledWeightModule.highestWeightModule 2 (α (num.symm j) + 1)) x)
    (hv : CGP.IsColouredValue 2 Λ κ (fun j => CGP.reducedKirbyColor (α j)) v) :
    CGP.IsReducedValue.normalization
        (L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1) * v =
      1 / 2 * Complex.I ^ ((L₀.sigmaNeg : ℤ) - L₀.sigmaPos) *
        (∏ j, UnrolledWeightModule.modifiedDim 2 (α (num.symm j) + 1) / 2) * x := by
  obtain ⟨hp, hn⟩ := sigma_eq_of_depicts hD hD₀
  rw [eq_prod_mul_of_isColouredValue h hD hx hv, CGP.IsReducedValue.normalization,
    Matrix.signature, h.inertia_eq.1, h.inertia_eq.2, neg_sub, hp, hn, ← mul_assoc]
  congr 2
  refine Fintype.prod_equiv num _ _ fun i => ?_
  rw [num.symm_apply_apply, CGP.Bridge.modifiedDim_eq]

end Presentation

variable {X : Canon.ColouredTriple 2}
  {T : RibbonGraphB.InManifold (WeightModuleB 2)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **The invariant at `r = 2`.**  Let the coloured triple `X` read the ribbon graph `T` with the
class `w`.  Then `X` and `T` with `w` have the same values of the invariant at `r = 2`. -/
theorem isReducedValue_iff_of_isTripleReading (hX : CGP.IsTripleReading X T w) (z : ℂ) :
    CGP.IsReducedValue T w z ↔ ∃ D g L, X.IsRenormalizedTwo D g L z := by
  constructor
  · rintro ⟨hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hg, hα, hv, rfl⟩
    obtain ⟨R⟩ := Λ.exists_realisation
    set G := h.1.readingGraph (R.withoutAnnuli h.1.annular_of_mem)
    obtain ⟨D, num, hD⟩ := SurgeryRibbonDiagram.exists_depicts
      (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1) G
      ((h.1.image_readingGraph _).symm ▸ h.1.disjoint_image_rest)
    obtain ⟨L₀, hP⟩ := (exists_presents_iff (D := D) (g := fun j => g (κ (num.symm j))) hX).2
      ⟨n, L, Tb, φ, Λ, κ, g, h, _, num, hD, fun i =>
        congrArg (fun i : Fin n => g (κ i)) (num.symm_apply_apply i)⟩
    have hn : n = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
    obtain ⟨x, hx⟩ : ∃ x, UnrolledWeightModule.IsProjectiveRenormalizedValue 2 (D.colour fun j =>
        UnrolledWeightModule.highestWeightModule 2 (α (num.symm j) + 1)) x := by
      refine exists_isProjectiveRenormalizedValue _ ?_
      rcases hg with ⟨hn, hg⟩ | ⟨hn, ρ, hρ⟩
      · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        exact hD.hasEdgeColouredIn_colour _ (k := .inl i) <|
          (congrArg (fun i : Fin n => Projective (UnrolledWeightModule.highestWeightModule 2
            (α i + 1))) (num.symm_apply_apply i)).mpr <|
              UnrolledWeightModule.projective_highestWeightModule_two ((hα i).trans_ne (hg i))
      · obtain ⟨e, he⟩ := h.1.hasProjectiveStrand (R.withoutAnnuli h.1.annular_of_mem) hn hρ
        exact hD.hasEdgeColouredIn_colour _ (k := .inr e) he
    obtain ⟨num₀, T₀, -, -, -, hD₀, -⟩ := id hP
    refine ⟨D, _, L₀, (isCompatible_iff_of_isTripleReading hX).2 hc, hP,
      hg.imp (fun hg => ⟨hn ▸ hg.1, fun j => hg.2 _⟩) fun hg => ⟨hn.symm.trans hg.1, ?_⟩,
      fun j => α (num.symm j), x, fun j => hα _, hx, normalization_mul_eq h.1 hD hD₀ hx hv⟩
    obtain rfl := hg.1
    exact (hasProjectiveEdge_iff_of_isTripleReading hX).2
      ((exists_strands_iff_of_isSurgeryPresentation h.1 _).2 hg.2)
  · rintro ⟨D, g, L₀, hc, hP, hg, a, x, ha, hx, rfl⟩
    obtain ⟨n, L, Tb, φ, Λ, κ, k, h, R, num, hD, hk⟩ := (exists_presents_iff hX).1 ⟨L₀, hP⟩
    have hn : n = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
    obtain ⟨num₀, T₀, -, -, -, hD₀, -⟩ := id hP
    have hα : ∀ j, ((a (num j) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = k (κ j) := fun j =>
      (ha _).trans (hk j)
    have hg' : (n ≠ 0 ∧ ∀ j, k (κ j) ≠ 0) ∨
        (n = 0 ∧ ∃ ρ, Projective (Λ.colouring.ribbon ρ)) := by
      refine hg.imp (fun hg => ⟨hn ▸ hg.1, fun j => hk j ▸ hg.2 _⟩) fun hg => ⟨hn.trans hg.1, ?_⟩
      obtain rfl : n = 0 := hn.trans hg.1
      exact (exists_strands_iff_of_isSurgeryPresentation h.1 _).1
        ((hasProjectiveEdge_iff_of_isTripleReading hX).1 hg.2)
    obtain ⟨v, hv⟩ := exists_isColouredValue h.1 hα hg'
    have hx' : UnrolledWeightModule.IsProjectiveRenormalizedValue 2 (D.colour fun j =>
        UnrolledWeightModule.highestWeightModule 2 (a (num (num.symm j)) + 1)) x := by
      simpa using hx
    refine ⟨(isCompatible_iff_of_isTripleReading hX).1 hc, n, L, Tb, φ, Λ, κ, k,
      fun j => a (num j), v, h, hg', hα, hv, ?_⟩
    rw [normalization_mul_eq h.1 hD hD₀ (α := fun j => a (num j)) hx' hv]
    simp

/-- **The invariant at `r = 2` is the same for a triple in its two versions.** -/
theorem IsSameTriple.isReducedValue_iff {Y : Published3.ColouredTriple 2} (h : IsSameTriple X Y)
    (z : ℂ) : CGP.IsReducedValue Y.graph Y.cohomologyClass z ↔
      ∃ D g L, X.IsRenormalizedTwo D g L z := by
  obtain ⟨T, w, rfl, hX⟩ := h
  by_cases h : Nonempty X.manifold.carrier
  · exact isReducedValue_iff_of_isTripleReading (hX h) z
  · refine iff_of_false ?_ ?_
    · rintro ⟨-, n, L, Tb, φ, -⟩
      exact h ⟨φ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    · rintro ⟨D, g, L, -, ⟨-, -, -, ψ, -⟩, -⟩
      exact h ⟨ψ SphereThree.northPole⟩

end Published3.Links

end
