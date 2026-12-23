/-
Triples of families of circles placed at one side of a surgered manifold.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.CarriedProducts
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.RelatedFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ModelLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# Triples placed at one side

Two triples of families of circles that are placed at the same side of a surgered manifold lie on
the same embedded surface.  The circles of corresponding families bound discs on the same side of
one of the two manifolds, so they are related by isotopies and handleslides, and the products of the
two triples vanish together.

## Main results

* `FurtherProofs.ContactClass.exists_areFamilies_of_diffeomorph`: a multi-diagram on the surface
  of a diagram.
* `FurtherProofs.ContactClass.IsTurnedTriple.hasNonzeroProduct_of_same_side`: triples at one side.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality HeegaardFloer.CurveFamily
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A multi-diagram with one basepoint on the surface of a diagram** that is identified with its
own. -/
theorem exists_areFamilies_of_diffeomorph {Y : BasedThreeManifold}
    {B : AnalyticDiagram Y.orientation} {hd : 0 < B.genus + 1 - 1} {D : MultiDiagram 3}
    (Φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.Surface) (hΦ : IsOrientationPreservingOn Φ univ)
    (hk : D.k = 1) (hw : ∀ m, Φ (D.w m) = B.basepoint) (hA : D.IsAdmissible) :
    ∃ (c : Fin 3 → CircleFamily (pointed B hd)) (g : AreFamilies (pointed B hd) c)
      (r : B.genus + 1 - 1 = D.d), g.multi.IsAdmissible ∧
        ∀ i k, c i k = Φ ∘ D.curve i (Fin.cast r k) := by
  have hg : D.genus = B.genus :=
    (D.isOfType.of_homeomorph Φ.toHomeomorph).genus_unique (pointed B hd).isOfType
  obtain ⟨two, g, k, d, hdk, hd', S, hS, a, w, hemb, hdisj, htr, htri, hw', hwi, hcomp⟩ := D
  obtain rfl : g = B.genus := hg
  obtain rfl : k = 1 := hk
  obtain rfl : d = B.genus + 1 - 1 := by omega
  let D : MultiDiagram 3 := ⟨two, B.genus, 1, B.genus + 1 - 1, hdk, hd', S, hS, a, w, hemb, hdisj,
    htr, htri, hw', hwi, hcomp⟩
  let N := markedMulti D ⟨B.Surface, Φ, hΦ⟩
  have hN : N.w = fun _ => B.basepoint := funext hw
  have hoff : ∀ i, B.basepoint ∉ ⋃ c, range (N.curve i c) := fun i =>
    congrFun hN 0 ▸ N.w_notMem 0 i
  have hcomp : ∀ i, ∀ p ∉ ⋃ c, range (N.curve i c), ∃! m : Fin 1,
      (fun _ : Fin 1 => B.basepoint) m ∈ connectedComponentIn (⋃ c, range (N.curve i c))ᶜ p :=
    fun i => hN ▸ N.component i
  refine ⟨N.curve, ⟨two, fun i => ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun _ => hoff i,
    hcomp i⟩, N.transverse, fun _ _ _ => circleSet_inter_eq_empty N⟩, rfl, fun φ hφ =>
      isAdmissible_markedMulti hA ⟨B.Surface, Φ, hΦ⟩ φ fun i => ?_, fun _ _ => rfl⟩
  have h := hφ i
  show Manifold3.IsPeriodicDomain univ _ _ (range N.w) φ
  rw [hN]
  exact h

/-- Systems whose circles bound discs off a side are joined. -/
private theorem systemsJoined_of_boundsDiscIn_compl {M : Canon.ClosedOrientedManifold 3} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {f : S → M.carrier} {w : S}
    {V : Set M.carrier} (hV : MOV.IsSide (M := M) V) (hS : Surface.IsOfType S g 0 0)
    (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f x)) (hrange : range f = frontier V)
    {γ γ' : Fin g → Circle → S} (hγ : IsSystem {w} γ) (hγ' : IsSystem {w} γ')
    (h : ∀ i, BoundsDiscIn Vᶜ (f ∘ γ i)) (h' : ∀ i, BoundsDiscIn Vᶜ (f ∘ γ' i)) :
    SystemsJoined {w} γ γ' := by
  obtain ⟨hrev, hcl, hfr⟩ := hV.reverse
  have := hS.compactSpace
  have := hS.connectedSpace
  exact systemsJoined_of_boundsDiscIn (M := M.reverse) hrev hS hf hinj hd (hrange.trans hfr.symm)
    hγ hγ' (hcl.symm ▸ h) (hcl.symm ▸ h')

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

namespace IsTurnedTriple

/-- The generators of one structure are closed under classes of discs. -/
theorem isClassClosed (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U) (s : X₀.SpinClass) :
    IsClassClosed (D.pair 0 1 (by decide)) (placedGenerators U e s) :=
  h.spinSet_stage (BP.isOpen_of_isSide hU) s ▸
    Stage.isClassClosed_spinSet (A := h.stage (BP.isOpen_of_isSide hU)) hU s

/-- There is a diagram of the surgered manifold at the same side. -/
theorem exists_analyticDiagram (h : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U) :
    ∃ B : AnalyticDiagram (reversed X₀).orientation, B.genus = D.genus ∧ B.upperBody = Uᶜ ∧
      ∀ m, B.inclusion B.basepoint = e (D.w m) := by
  have key : ∀ {k : ℕ} (_ : k = 1) {a b : Fin (D.genus + k - 1) → Circle → X₀.carrier}
      {w : Fin k → X₀.carrier}, IsComplexHeegaardDiagram (reversed X₀).orientation D.genus k
        (closure U) Uᶜ a b w e → ∃ B : AnalyticDiagram (reversed X₀).orientation,
          B.genus = D.genus ∧ B.upperBody = Uᶜ ∧ ∀ m, B.inclusion B.basepoint = w m := by
    rintro _ rfl a b w h
    obtain ⟨B, h1, -, h2, h3, -⟩ := FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram
      (show IsComplexHeegaardDiagram _ _ 1 _ _ a b (fun _ => w 0) e from
        (funext fun m => congrArg w (Subsingleton.elim m 0) : w = fun _ => w 0) ▸ h)
    exact ⟨B, h1, h2, fun m => h3.trans (congrArg w (Subsingleton.elim 0 m))⟩
  exact key h.one (Stage.isComplexHeegaardDiagram (h.stage (BP.isOpen_of_isSide hU)) hU)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The triple on the surface of a diagram** at the same side: its product does not change, and
its circles bound the same discs. -/
theorem exists_areFamilies {B : AnalyticDiagram (reversed X₀).orientation}
    (h : IsTurnedTriple E D (interior B.lowerBody) e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) (interior B.lowerBody))
    (hd : 0 < B.genus + 1 - 1) (hw : ∀ m, B.inclusion B.basepoint = e (D.w m))
    {Φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.Surface} (hΦ : IsOrientationPreservingOn Φ univ)
    (hΦe : ∀ x, B.inclusion (Φ x) = e x) (s : X₀.SpinClass) :
    ∃ (c : Fin 3 → CircleFamily (pointed B hd)) (g : AreFamilies (pointed B hd) c),
      g.multi.IsAdmissible ∧
      (HasNonzeroProduct D 0 1 2 (placedGenerators (interior B.lowerBody) e s) ↔
        HasNonzeroProduct g.multi 0 1 2 (g.gens (spinTuples (X := reversed X₀) s B) 0 1)) ∧
      (∀ i, BoundsDiscIn (closure (interior B.lowerBody)) (B.inclusion ∘ c 0 i)) ∧
      (∀ i, BoundsDiscIn (interior B.lowerBody)ᶜ (B.inclusion ∘ c 1 i)) ∧
      ∀ i, BoundsDiscIn (E.toBase '' interior B.lowerBody)ᶜ (E.toBase ∘ B.inclusion ∘ c 2 i) := by
  have hinj : Injective B.inclusion := B.isDiagram.complexStructure.isEmbedding.injective
  have hΦw : ∀ m, Φ (D.w m) = B.basepoint := fun m => hinj ((hΦe _).trans (hw m).symm)
  have hΦe' : ∀ x, e (Φ.symm x) = B.inclusion x := fun x =>
    (hΦe _).symm.trans (congrArg B.inclusion (Φ.apply_symm_apply x))
  obtain ⟨c, g, r, hg, hc⟩ := exists_areFamilies_of_diffeomorph (hd := hd) Φ hΦ h.one hΦw
    h.isAdmissible
  have hcr : ∀ i k, range (c i k) = range (Φ ∘ D.curve i (finCongr r k)) := fun i k =>
    congrArg range (hc i k)
  have hcr' : ∀ i k, range (D.curve i k) = range (Φ.symm ∘ c i (finCongr r.symm k)) := fun i k =>
    congrArg range <| funext fun t => (Φ.symm_apply_apply _).symm.trans
      (congrArg Φ.symm (congrFun (hc i (Fin.cast r.symm k)) t).symm)
  have hmap : IsCarriedMulti D g.multi id Φ :=
    ⟨surjective_id,
      (pointed B hd).isOfType.genus_unique (D.isOfType.of_homeomorph Φ.toHomeomorph), h.one, rfl,
      fun i => ((finCongr r).surjective.range_comp fun k => range (Φ ∘ D.curve i k)).symm.trans
        (congrArg range (funext fun k => (hcr i k).symm)), fun m _ => hΦw m⟩
  have hlow : closure (interior B.lowerBody) = B.lowerBody :=
    (diagramStage_sides (X := reversed X₀) (B := B) (hd := hd)).1
  have hup : (interior B.lowerBody)ᶜ = B.upperBody :=
    (diagramStage_sides (X := reversed X₀) (B := B) (hd := hd)).2
  have hS : {y : g.multi.Generator 0 1 |
      ∃ x ∈ placedGenerators (interior B.lowerBody) e s, Carries Φ x.1 y.1} =
      g.gens (spinTuples (X := reversed X₀) s B) 0 1 := by
    ext y
    constructor
    · rintro ⟨x, ⟨m, hx⟩, hxy⟩
      obtain ⟨y', -, hy', hs⟩ := exists_carries_of_circles (ι' := B.inclusion) hΦe
        (π := finCongr r) (ρ := finCongr r) (hcr 0) (hcr 1) x.2 hx
      rw [hlow, hup, ← hw m, ← Carries.unique hxy hy'] at hs
      exact hs
    · intro hy
      obtain ⟨x, hx, hyx, hs⟩ := exists_carries_of_circles (ι' := e) hΦe'
        (π := finCongr r.symm) (ρ := finCongr r.symm) (hcr' 0) (hcr' 1) y.2 hy
      rw [← hlow, ← hup, hw (Fin.cast h.one.symm 0)] at hs
      exact ⟨⟨x, hx⟩, ⟨_, hs⟩, Carries.symm (h := Φ.symm.toHomeomorph) hyx⟩
  refine ⟨c, g, hg, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← hS]
    exact (hasNonzeroProduct_iff_of_isCarriedMulti (i := 0) (j := 1) (l := 2) injective_id hΦ hmap
      h.isAdmissible (by decide) (by decide) (by decide) (h.isClassClosed hU s)).symm
  · obtain ⟨F, hF, hFc⟩ := h.placed.lower_null (Fin.cast r i)
    exact ⟨F, hF.trans sdiff_subset, fun ζ u hu => (hFc ζ u hu).trans <|
      (hΦe _).symm.trans (congrArg B.inclusion (congrFun (hc 0 i) u).symm)⟩
  · obtain ⟨F, hF, hFc⟩ := h.placed.upper_null (Fin.cast r i)
    exact ⟨F, hF.trans sdiff_subset, fun ζ u hu => (hFc ζ u hu).trans <|
      (hΦe _).symm.trans (congrArg B.inclusion (congrFun (hc 1 i) u).symm)⟩
  · obtain ⟨F, hF, hFc⟩ := h.placed_base.upper_null (Fin.cast r i)
    exact ⟨F, hF.trans sdiff_subset, fun ζ u hu => (hFc ζ u hu).trans <| congrArg E.toBase <|
      (hΦe _).symm.trans (congrArg B.inclusion (congrFun (hc 2 i) u).symm)⟩

/-- **Triples placed at one side** of the surgered manifold: when the product of one of them on the
generators of a structure is not zero, then so is that of any other with the same basepoint. -/
theorem hasNonzeroProduct_of_same_side {D' : MultiDiagram 3} {e' : D'.Surface → X₀.carrier}
    {s : X₀.SpinClass} (h : IsTurnedTriple E D U e) (h' : IsTurnedTriple E D' U e')
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hw : ∀ m m', e (D.w m) = e' (D'.w m'))
    (hQ : HasNonzeroProduct D 0 1 2 (placedGenerators U e s)) :
    HasNonzeroProduct D' 0 1 2 (placedGenerators U e' s) := by
  obtain ⟨B, hBg, hB, hBw⟩ := h.exists_analyticDiagram hU
  have hd : 0 < B.genus + 1 - 1 := by
    have h1 := D.d_pos
    have h2 := D.d_add_one
    have h3 := h.one
    omega
  obtain rfl : interior B.lowerBody = U := by
    rw [interior_fst_eq B.isDiagram.complexStructure.isHeegaardSplitting, hB, compl_compl]
  have hA := (diagramStage (X := reversed X₀) B hd).placed
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_diffeomorph_of_isPlaced_isSide hU h.placed hA
  obtain ⟨Φ', hΦ', hΦe'⟩ := exists_diffeomorph_of_isPlaced_isSide hU h'.placed hA
  obtain ⟨c, g, hg, hc, h0, h1, h2⟩ := h.exists_areFamilies hU hd hBw hΦ hΦe s
  obtain ⟨c', g', hg', hc', h0', h1', h2'⟩ := h'.exists_areFamilies hU hd
    (fun m => (hBw (Fin.cast h.one.symm 0)).trans (hw _ m)) hΦ' hΦe' s
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion (X := reversed X₀) B s
  -- families whose circles bound discs on the same side are related
  have hS : Surface.IsOfType B.Surface (B.genus + 1 - 1) 0 0 := (pointed B hd).isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have hB₁ : range (pointed B hd).w = {B.basepoint} := range_const
  have hsys : ∀ {γ : CircleFamily (pointed B hd)}, Isotopy.IsDiagramFamily (pointed B hd) γ →
      IsSystem {B.basepoint} γ := fun hγ => hB₁ ▸ (isDiagramFamily_iff_isSystem rfl).1 hγ
  have hrel : ∀ {γ γ' : CircleFamily (pointed B hd)}, SystemsJoined {B.basepoint} γ γ' →
      AreEquivalentFamilies ((pointed B hd).w 0) γ γ' := fun hγ =>
    (areEquivalent_of_systemsJoined (A := diagramStage (X := reversed X₀) B hd) (hB₁.symm ▸ hγ)
      (0 : Fin 1)).1
  have he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ B.inclusion := hA.contMDiff
  have hinj : Injective B.inclusion := hA.isEmbedding.injective
  have hde : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion x) := hA.injective_mfderiv
  have hlow : ∀ i, BoundsDiscIn (closure (interior B.lowerBody)) (B.inclusion ∘ B.lower i) :=
    fun i => (hA.lower_null i).imp fun F hF => ⟨hF.1.trans sdiff_subset, hF.2⟩
  have hup : ∀ i, BoundsDiscIn (interior B.lowerBody)ᶜ (B.inclusion ∘ B.upper i) :=
    fun i => (hA.upper_null i).imp fun F hF => ⟨hF.1.trans sdiff_subset, hF.2⟩
  refine hc'.2 ((hc.1 hQ).of_areEquivalentFamilies rfl (isPairedSystem_spinTuples hχ) g g' hg hg'
    (hrel <| systemsJoined_of_boundsDiscIn hU hS he hinj hde hA.range_eq (isSystem_diagram hd).1
      (hsys (g.isDiagramFamily 0)) hlow h0)
    (hrel <| systemsJoined_of_boundsDiscIn_compl hU hS he hinj hde hA.range_eq
      (isSystem_diagram hd).2 (hsys (g.isDiagramFamily 1)) hup h1) fun i => ?_)
  fin_cases i
  · exact hrel <| systemsJoined_of_boundsDiscIn hU hS he hinj hde hA.range_eq
      (hsys (g.isDiagramFamily 0)) (hsys (g'.isDiagramFamily 0)) h0 h0'
  · exact hrel <| systemsJoined_of_boundsDiscIn_compl hU hS he hinj hde hA.range_eq
      (hsys (g.isDiagramFamily 1)) (hsys (g'.isDiagramFamily 1)) h1 h1'
  · let Ψ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface := Φ.symm
    have hΨ : E.toBase ∘ B.inclusion = (E.toBase ∘ e) ∘ Ψ := funext fun x => congrArg E.toBase <|
      (congrArg B.inclusion (Φ.apply_symm_apply x)).symm.trans (hΦe (Φ.symm x))
    have hf := h.placed_base.contMDiff
    refine hrel <| systemsJoined_of_boundsDiscIn_compl (M := (reversed X).toClosed)
      (f := E.toBase ∘ B.inclusion) hX hS (hΨ ▸ hf.comp Ψ.contMDiff)
      (E.toBase.injective.comp hinj) (fun x => ?_)
      (hΨ ▸ (Surjective.range_comp Ψ.surjective _).trans h.placed_base.range_eq)
      (hsys (g.isDiagramFamily 2)) (hsys (g'.isDiagramFamily 2)) h2 h2'
    rw [hΨ, mfderiv_comp x (hf.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x)]
    exact (h.placed_base.injective_mfderiv _).comp
      (Ψ.mfderivToContinuousLinearEquiv (by simp) x).injective

end IsTurnedTriple

end FurtherProofs.ContactClass

end
