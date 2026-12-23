/-
The discs of low index of a diagram and of a fixed long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.FittingDiscs
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.TransferDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscs

/-!
# The discs of a fixed neck

The map from the disjoint union of the surface and the torus to the model of a long neck carries the
discs of the diagram, with the crossing of the torus added, to discs of the model.  Where these
discs lie in its domain and in its image they correspond, in each class of multiplicities away from
the neck, and the discs of the model are regular when those of the diagram are.  Nothing is asked of
generators outside a given set.

## Main results

* `FurtherTheory.FloerNaturality.exists_class_neckImage`: the image of a disc.
* `FurtherTheory.FloerNaturality.exists_disc_of_mem_target`: a disc in the image.
* `FurtherTheory.FloerNaturality.nonempty_sigma_equiv_neckImage`: the unparametrised discs.
* `FurtherTheory.FloerNaturality.isRegularDisc_neckImage`: regularity.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Degeneration

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
include hM

/-- **The image of a disc of the diagram** is a disc of the model with its multiplicities away from
the neck. -/
theorem exists_class_neckImage {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) (hs : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) :
    ∃ ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
        (modelGenerator hc hdis x) (modelGenerator hc hdis y),
      neckImage Θ v ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ ∧
      ∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ := by
  obtain ⟨-, hW, rfl, hol⟩ := hv
  refine ⟨_, ⟨hM.isPath.1, hM.isWhitneyDisk_neckImage hs hW, rfl,
    hM.isHolomorphicDisk_neckImage hs hol⟩, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _
    ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hs hW⟩ :
      Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
        (modelGenerator hc hdis x) (modelGenerator hc hdis y))
  exact ⟨g, hg, fun q hq hqc => hM.domain_neckImage_oldMap hs hW hf hg hq hqc⟩

/-- **A disc of the model in the image comes from a disc of the diagram** with its multiplicities
away from the neck. -/
theorem exists_disc_of_mem_target {x y : D.Generator}
    (hgx : sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    (hgy : sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y)}
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ) (hmem : ∀ z, u z ∈ Θ.target) :
    ∃ (φ : Cls D.lower D.upper x y)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ ∧ (∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) ∧ neckImage Θ v = u ∧
      ∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ := by
  obtain ⟨-, hW', rfl, hol'⟩ := hu
  obtain ⟨v, hW, hol, hs, rfl⟩ := hM.exists_eq_neckImage hW' hol' hmem hgx hgy
  have hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (Quot.mk _ ⟨v, hW⟩) := ⟨S.good.1.1, hW, rfl, hol⟩
  obtain ⟨ψ, ⟨-, hW₁, rfl, -⟩, h⟩ := exists_class_neckImage hM hv hs
  exact ⟨_, v, hv, hs, rfl, h⟩

/-- **The unparametrised discs correspond**, in the classes of one domain, when the discs lie in the
domain and in the image of the map. -/
theorem nonempty_sigma_equiv_neckImage {x y : D.Generator}
    (hgx : sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    (hgy : sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source) {φ₀ : Cls D.lower D.upper x y}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ₀ f)
    (hsource : ∀ φ : Cls D.lower D.upper x y, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (htarget : ∀ ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
        (modelGenerator hc hdis x) (modelGenerator hc hdis y),
      IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ, ∀ z, u z ∈ Θ.target) :
    Nonempty ((Σ φ : {φ : Cls D.lower D.upper x y //
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f}, Orbits D.lower D.upper J φ.1) ≃
      Σ ψ : {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
          (modelGenerator hc hdis x) (modelGenerator hc hdis y) //
            IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ},
        Orbits (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper J' ψ.1) := by
  have ht : 4 * t ^ 20 ≤ 1 := by
    have := pow_le_pow_left₀ hM.pos.le hM.lt_half.le 20
    linarith [show (1 / 2 : ℝ) ^ 20 ≤ 1 / 4 by norm_num]
  refine nonempty_sigma_equiv_of_bijOn (F := neckImage Θ) ⟨?_, ?_, ?_⟩ fun φ hφ v hv τ hτ => ?_
  · rintro v ⟨φ, hφ, hv⟩
    obtain ⟨ψ, hu, h⟩ := exists_class_neckImage hM hv (hsource φ hφ v hv)
    exact ⟨ψ, h f hφ, hu⟩
  · rintro v ⟨φ, hφ, hv⟩ v' ⟨φ', hφ', hv'⟩ he
    exact neckImage_injective (hsource φ hφ v hv) (hsource φ' hφ' v' hv') he
  · rintro u ⟨ψ, hψ, hu⟩
    obtain ⟨φ, v, hv, -, rfl, h⟩ := exists_disc_of_mem_target hM hgx hgy hu (htarget ψ hψ u hu)
    exact ⟨v, ⟨φ, hψ.isDomain hM.shrunk ht S.disjoint hf h, hv⟩, rfl⟩
  · have h := hsource φ hφ v hv
    exact ContinuousMap.ext fun z => (neckImage_apply (v := v.comp (diskTranslation τ hτ))
      (fun _ => h _) z).trans (neckImage_apply h _).symm

/-- **The image of a regular disc is regular.** -/
theorem isRegularDisc_neckImage {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator} (hgx : sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    (hgy : sumTuple y.1 (AngleTorus.mk 1 1) ∈ Θ.source)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hs : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (hreg : TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v) :
    TR.IsRegularDisc p J' (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 (neckImage Θ v) := by
  obtain ⟨φ₁, hφ₁⟩ := exists_crossingCoord_sum (X := D.Surface)
  have hc' := torusCircles_subset_crossNbhd (η := 1) one_pos
  have hglue := isRegularDisc_glueDisk (J' := sumPath J) hp hp'
    (contMDiffOn_sumOld D.Surface).1 (contMDiffOn_sumOld D.Surface).2
    (IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1))
    ((disjoint_sumOld _).mono_right (image_subset_range _ _)) hφ₁
    (image_mono hc'.1) (image_mono hc'.2)
    (fun _ _ _ => mem_sumOld_source _) (fun _ _ _ => mem_sumOld_source _)
    (Tα := torus (sumCurves D D.lower torusLower))
    (Tβ := torus (sumCurves D D.upper torusUpper)) rfl rfl S.good.1.1
    (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData S.good.1 hz)
    (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData S.good.1 hz)
    (isSplit_sumPath (image_subset_range _ _))
    (fun s hs _ _ z _ => scaleToI_one_of_isPath S.good.1 hs z)
    (fun _ _ => mem_sumOld_source _) (fun _ _ => mem_sumOld_source _)
    (fun _ _ _ => mem_sumOld_source _) hreg
  have := TR.isRegularDisc_of_intertwines hp hp' hM.contMDiffOn hM.contMDiffOn_symm hM.intertwines
    hM.lower_iff hM.upper_iff
    (fun z => by
      rw [glueDisk_apply fun _ _ _ => mem_sumOld_source _]
      exact hs z) hgx hgy hglue
    (neckImage Θ v) fun z => by
      rw [glueDisk_apply fun _ _ _ => mem_sumOld_source _]
      exact neckImage_apply hs z
  rw [hM.map_generator x, hM.map_generator y] at this
  exact this

end FurtherTheory.FloerNaturality

end
