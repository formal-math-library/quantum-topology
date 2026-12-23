/-
Diagrams of pairs of links in space.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Reading
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram

/-!
# Diagrams of pairs of links in space

A link `F` of framings zero in space with a link `G` apart from it is, in the sphere, a diagram
with dots on `F` as soon as `F` is an unlink there.  Every reading of a node is isotopic to such
a diagram, and adding components to the two links adds them to the diagram.

## Main definitions

* `HandleCalculus.pairLink`, `HandleCalculus.pairDiagram`: the framed link and the diagram.
* `HandleCalculus.sumEmbedding`: components of a pair among those of a larger pair.

## Main results

* `HandleCalculus.exists_discs_of_sublink_eq`: discs seen in a larger link.
* `HandleCalculus.exists_isIsotopic_pairDiagram`: a reading is isotopic to a diagram of a pair.
* `HandleCalculus.isReading_pairDiagram`: the diagram of a presentation is a reading.
* `HandleCalculus.sublink_sumEmbedding`: the smaller pair in the larger one.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ}

/-- Spanning discs follow isotopy, renumbering and reversal. -/
theorem exists_discs_of_isotopicB {L : Knot.Link (𝓡 3) S3 m} {L' : Knot.Link (𝓡 3) S3 n}
    {s : Set (Fin m)} (hs : ∃ Δ, IsSpanningDiscFamily L s Δ) (σ : Fin n ≃ Fin m)
    (ε : Fin n → Bool) (h : ((L.sublink σ.toEmbedding).reorient ε).IsotopicB L') :
    ∃ Δ, IsSpanningDiscFamily L' (σ ⁻¹' s) Δ := by
  obtain ⟨Δ, hΔ, hdis⟩ := hs
  obtain ⟨ψ, -, -, hψ⟩ := h.exists_diffeomorph_family_sphere
  let c : Bool → ℂ ≃L[ℝ] ℂ := fun b =>
    bif b then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ
  have hc : ∀ b z, ‖c b z‖ = ‖z‖ := fun b z => by
    cases b
    · rfl
    · exact Complex.norm_conj z
  have hce : ∀ b (t : ℝ), c b (Complex.exp (t * Complex.I)) =
      Complex.exp ((Knot.Link.flip b t : ℝ) * Complex.I) := fun b t => by
    cases b
    · rfl
    · refine (Complex.exp_conj _).symm.trans (congrArg Complex.exp ?_)
      simp [Knot.Link.flip]
  refine ⟨fun i => ψ 1 ∘ Δ (σ i) ∘ c (ε i), fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hΔ (σ i) hi
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, c (ε i) z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      simpa [hc] using hz
    refine ⟨(ψ 1).contMDiff.comp (h1.comp ((c (ε i)).contDiff (n := ∞)).contMDiff),
      (ψ 1).injective.comp_injOn (h2.comp (c (ε i)).injective.injOn hmem), fun z hz => ?_,
      fun t => ?_⟩
    · rw [mfderiv_comp z ((ψ 1).contMDiff.mdifferentiableAt (by simp))
          ((h1.comp ((c (ε i)).contDiff (n := ∞)).contMDiff).mdifferentiableAt (by simp)),
        mfderiv_comp z (h1.mdifferentiableAt (by simp))
          (((c (ε i)).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
        (c (ε i)).fderiv]
      exact (((ψ 1).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp ((h3 _ (hmem z hz)).comp (c (ε i)).injective)
    · show ψ 1 (Δ (σ i) (c (ε i) _)) = _
      rw [hce, h4]
      exact hψ i t
  · simp only [image_comp]
    refine ((hdis _ hi _ hj (σ.injective.ne hij)).mono ?_ ?_).image (ψ 1).injective.injOn
      (subset_univ _) (subset_univ _) <;>
    exact image_mono (image_subset_iff.2 fun z hz => by simpa [hc] using hz)

/-- Spanning discs of components are spanning discs of these components in a larger link. -/
theorem exists_discs_of_sublink_eq {L : Knot.Link (𝓡 3) S3 m} {L' : Knot.Link (𝓡 3) S3 n}
    {s : Set (Fin m)} (hs : ∃ Δ, IsSpanningDiscFamily L s Δ) (ι : Fin m ↪ Fin n)
    (h : L'.sublink ι = L) : ∃ Δ, IsSpanningDiscFamily L' (ι '' s) Δ := by
  obtain ⟨Δ, hΔ, hdis⟩ := hs
  refine ⟨Function.extend ι Δ fun _ _ => ⟨EuclideanSpace.single 0 1, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [ι.injective.extend_apply]
    exact ⟨(hΔ i hi).1, (hΔ i hi).2.1, (hΔ i hi).2.2.1, fun t =>
      ((hΔ i hi).2.2.2 t).trans (by rw [← h, Knot.Link.sublink_apply])⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    rw [ι.injective.extend_apply, ι.injective.extend_apply]
    exact hdis i hi j hj fun e => hij (e ▸ rfl)

variable {F G F' G' : SpatialFramedLink}

/-- The links `F` and `G` together in the sphere, with their framing numbers. -/
def pairLink (h : F.IsApart G) : Knot.IntFramedLink (𝓡 3) S3 (F.join G h).numComponents :=
  (Knot.IntFramedLink.ofPeriodOne (F.join G h) (Equiv.refl _)).toSphere

/-- The components of `F` among those of `F` and `G`. -/
def pairDots (h : F.IsApart G) : Set (Fin (F.join G h).numComponents) :=
  {i | i.val < F.numComponents}

/-- The diagram of `F` with dots and of `G` without. -/
def pairDiagram (h : F.IsApart G) (hF : ∀ i, F.framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ) : KirbyDiagram where
  numComponents := (F.join G h).numComponents
  link := pairLink h
  dotted := pairDots h
  framing_dotted i hi := by
    have e : i = Fin.castAdd G.numComponents ⟨i.val, hi⟩ := Fin.ext rfl
    rw [e]
    exact (SpatialFramedLink.framingNumber_join_left h _).trans (hF _)
  exists_discs := hd

/-- A link whose linking matrix vanishes has framing numbers zero. -/
theorem framingNumber_eq_zero_of_linkingMatrix (hF : F.linkingMatrix = 0)
    (i : Fin F.numComponents) : F.framingNumber i = 0 := by
  simpa [SpatialFramedLink.linkingMatrix] using congrFun (congrFun hF i) i

/-- A diagram with a model in space with the dots on the first link is isotopic to the diagram of
the two links. -/
theorem exists_isIsotopic_pairDiagram {D : KirbyDiagram} (h : F.IsApart G)
    (hF : ∀ i, F.framingNumber i = 0) {b : Fin D.numComponents → Bool}
    {q : Fin D.numComponents ≃ Fin (F.join G h).numComponents}
    (hm : SpatialModel ⟨D.link.toLink.reorient b, D.link.framing⟩ (F.join G h) q)
    (hq : ∀ i, i ∈ D.dotted ↔ (q i).val < F.numComponents) :
    ∃ hd, D.IsIsotopic (pairDiagram h hF hd) := by
  have hiso : ((D.link.toLink.sublink q.symm.toEmbedding).reorient
      fun i => b (q.symm i)).IsotopicB (pairLink h).toLink := by
    refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)).trans
      ((hm.isotopic.sublink q.symm.toEmbedding).trans
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)))
    · rfl
    · show Knot.stereoInv ((F.join G h).curve (q (q.symm i)) _) =
        Knot.stereoInv ((F.join G h).curve i _)
      rw [q.apply_symm_apply]
  have hs : q.symm ⁻¹' D.dotted = pairDots h := by
    ext i
    rw [mem_preimage, hq, q.apply_symm_apply]
    rfl
  refine ⟨hs ▸ exists_discs_of_isotopicB D.exists_discs q.symm _ hiso, q.symm, _, hiso,
    fun i => ?_, fun i => ?_⟩
  · exact (congrArg (F.join G h).framingNumber (q.apply_symm_apply i)).symm.trans
      (hm.framing (q.symm i)).symm
  · exact (iff_of_eq (congrArg (fun k => k.val < F.numComponents)
      (q.apply_symm_apply i))).symm.trans (hq (q.symm i)).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The diagram of a presentation of the oriented level with the cores of the tubes is read on
the node. -/
theorem isReading_pairDiagram {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
    {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {e : Fin N.count ≃ Fin G.numComponents} (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hp : IsPairPresentation Y T F G e) (hF : F.linkingMatrix = 0) (h : F.IsApart G)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ) :
    IsReading N o (pairDiagram h (framingNumber_eq_zero_of_linkingMatrix hF) hd) :=
  ⟨Y, j, T, F, G, e, h, fun _ => false, Equiv.refl _, hj, hT, hp, hF,
    ⟨Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl⟩, fun _ => Iff.rfl⟩

/-- Components of a pair sent to components of the parts of a larger pair. -/
def sumEmbedding {a b a' b' : ℕ} (f : Fin a ↪ Fin a') (g : Fin b ↪ Fin b') :
    Fin (a + b) ↪ Fin (a' + b') :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.sumMap f g).trans finSumFinEquiv.toEmbedding)

/-- A pair inside a larger pair: its link, its framings and its dots. -/
theorem sublink_sumEmbedding (h : F.IsApart G) (h' : F'.IsApart G')
    (f : Fin F.numComponents ↪ Fin F'.numComponents)
    (g : Fin G.numComponents ↪ Fin G'.numComponents)
    (hf : ∀ i, F'.curve (f i) = F.curve i ∧ F'.framingNumber (f i) = F.framingNumber i)
    (hg : ∀ i, G'.curve (g i) = G.curve i ∧ G'.framingNumber (g i) = G.framingNumber i) :
    (pairLink h').toLink.sublink (sumEmbedding f g) = (pairLink h).toLink ∧
      (∀ k, (pairLink h').framing (sumEmbedding f g k) = (pairLink h).framing k) ∧
      ∀ k, sumEmbedding f g k ∈ pairDots h' ↔ k ∈ pairDots h := by
  have hl : ∀ i, sumEmbedding f g (Fin.castAdd G.numComponents i) =
      Fin.castAdd G'.numComponents (f i) := fun i => by simp [sumEmbedding]
  have hr : ∀ i, sumEmbedding f g (Fin.natAdd F.numComponents i) =
      Fin.natAdd F'.numComponents (g i) := fun i => by simp [sumEmbedding]
  refine ⟨Knot.Link.ext fun k t => ?_, fun k => ?_, fun k => ?_⟩
  · show Knot.stereoInv ((F'.join G' h').curve (sumEmbedding f g k) _) =
      Knot.stereoInv ((F.join G h).curve k _)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [hl, SpatialFramedLink.join_curve_left, SpatialFramedLink.join_curve_left, (hf i).1]
    · rw [hr, SpatialFramedLink.join_curve_right, SpatialFramedLink.join_curve_right, (hg i).1]
  · show (F'.join G' h').framingNumber (sumEmbedding f g k) = (F.join G h).framingNumber k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [hl, SpatialFramedLink.framingNumber_join_left, SpatialFramedLink.framingNumber_join_left]
      exact (hf i).2
    · rw [hr, SpatialFramedLink.framingNumber_join_right,
        SpatialFramedLink.framingNumber_join_right]
      exact (hg i).2
  · show (sumEmbedding f g k).val < F'.numComponents ↔ k.val < F.numComponents
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [hl]
      simp
    · rw [hr]
      simp

end HandleCalculus

end
