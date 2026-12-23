/-
Lemmas only: systems of orientations of a diagram and of its stretched stabilisation.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.ModelPlacement
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.BiholomorphCounts
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PlacedModel
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedContinuation
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex

/-!
# Systems of orientations of stretched stabilisations

When the model of a neck has the signs of the diagram, every system of orientations of the diagram
induces one on the stretched stabilisation, and every system there is induced.  The signed counts
off the basepoint between the generators `x × {c}` are then those between the `x`.

## Main results

* `FurtherProofs.ContactClass.exists_tamedPartners`: the systems for all tamed paths.
* `FurtherProofs.ContactClass.exists_partners`: the systems of orientations of the two diagrams.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
open FurtherTheory.FloerNaturality.Placement FloerTheory.HFInvariance FloerAnalysis.FlavourLevels
open Supplements.ContactIndependence (OrientsImages)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.Stab (oldMap oldPiece)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
  {z : OpenPartialHomeomorph D.Surface ℂ}
  {hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface} {hz : closedBall (0 : ℂ) 1 ⊆ z.target}
  {hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})}
  {hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal}
  {hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
  {ε : Ioo (0 : ℝ) (1 / 4)} (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16))
  {h : (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε ≃ₜ D'.Surface}

/-- **Partners on a stretched stabilisation**: every system for all tamed paths of the one diagram
has a partner on the other, one induced by the other, with the same signed counts off the
basepoint. -/
theorem exists_tamedPartners (e : D'.genus = D.genus + 1)
    (hp : (steepDatum hzm hz hdisj hnear hJ).IsPlacedBy ε D' J' h)
    (hJ' : (data D' hd').IsPath J') (hsig : HasNeckSigns J hd hzm hz hdisj hε) :
    ∃ F : D.SymProduct → D'.SymProduct,
      (∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∉ z.symm '' closedBall 0 1) →
        (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h x (F x)) ∧
      Relator.BiTotal fun (õ : TamedOrientations (pointed D hd))
          (õ' : TamedOrientations (pointed D' hd')) =>
        OrientsImages F (complexStructurePath _) (complexStructurePath _) õ õ' ∧
        ∀ {S : Set D.Generator} {S' : Set D'.Generator} (x y : S) (x' y' : S'),
          (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h x.1.1 x'.1.1 →
          (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h y.1.1 y'.1.1 →
          tamedCount (D := pointed D' hd') õ' (0 : Fin 1) J' S' x' y' 0 =
            tamedCount (D := pointed D hd) õ (0 : Fin 1) J S x y 0 := by
  obtain ⟨H, hH, hH', hHJ, hHl, hHu, hHw, -, hcar⟩ := exists_placedModel hd hε e hp
  obtain ⟨⟨A, hA⟩, o, o', hoo, horb⟩ := hsig
  obtain ⟨F₀, hF₀, -⟩ := id hHJ
  let c := neckCoordinates hzm hz hε
  have hgen : ∀ x : D.Generator, ∀ q ∈ SymmetricProductSpace.points x.1,
      q ∉ z.symm '' closedBall 0 1 := fun x q hq hqz => FloerAnalysis.notMem_points_of_mem_torus
    (fun i hi => disjoint_left.1 hdisj hqz (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))) x.2.1 hq
  have hU := isRegionMap_oldPiece (D := pointed D hd) (c := c)
    (hc := neckCoordinates_target hzm hz hε) (hdis := disjoint_neckCoordinates hd hzm hz hdisj hε)
  -- the systems of the diagram and of the model
  have hcount : ∀ {õ : TamedOrientations (pointed D hd)}
      {õ' : TamedOrientations (neckModel hd hzm hz hdisj hε)},
      HaveEqualRatios (neckGenerator hd hzm hz hdisj hε) (oldPiece c)
        ((oldPiece c).source ∩ offCurves (range ∘ D.lower) (range ∘ D.upper)) o õ o' õ' →
      ∀ {S : Set D.Generator} (x y : S),
        tamedCount õ' (0 : Fin 1) (neckPath J hd hzm hz hdisj hε) univ
            ⟨neckGenerator hd hzm hz hdisj hε x.1, mem_univ _⟩
            ⟨neckGenerator hd hzm hz hdisj hε y.1, mem_univ _⟩ 0 =
          tamedCount (D := pointed D hd) õ (0 : Fin 1) J S x y 0 := fun {õ õ'} hr {S} x y => by
    obtain ⟨g, hg⟩ := horb x.1 y.1
    exact hr.tamedCount_eq rfl rfl ⟨g, fun O φ ψ hO hgO => ⟨(hg O φ ψ hO hgO).1,
      fun F G hF hG p hp => (hg O φ ψ hO hgO).2 F G hF hG p hp.2
        (Stab.oldPiece_source_subset _ hp.1)⟩⟩
  -- the systems of the model and of the stabilisation
  have hinv : ∀ {m m' : ℕ} {a : Fin m → Circle → (neckModel hd hzm hz hdisj hε).Surface}
      {b : Fin m' → Circle → D'.Surface}, range (fun i => range (H ∘ a i)) = range (range ∘ b) →
        range (fun i => range (H.symm ∘ b i)) = range (range ∘ a) := fun {m m' a b} h => by
    have key : ∀ i j, range (H ∘ a i) = range (b j) → range (H.symm ∘ b j) = range (a i) :=
      fun i j hij => by rw [range_comp, ← hij, ← range_comp]; exact congrArg range (by ext; simp)
    ext t
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h.ge (mem_range_self j)
      exact ⟨i, (key i j hi).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h.le (mem_range_self i)
      exact ⟨j, key i j hj.symm⟩
  have hw : range (pointed D' hd').w = {D'.basepoint} := range_const
  have hF : ∀ x, Carries H (neckCrossing hd hzm hz hdisj hε x)
      ((F₀ ∘ neckCrossing hd hzm hz hdisj hε) x) := fun x => hF₀ _
  refine ⟨F₀ ∘ neckCrossing hd hzm hz hdisj hε, fun x hx => ?_, fun õ => ?_, fun õ' => ?_⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    let σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1)) :=
      (finCongr (by omega)).trans (finSuccEquiv _)
    have h1 : (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h (SymmetricProductSpace.mk p)
        (SymmetricProductSpace.mk (h ∘ joinTuple _ _ σ (p, _))) := ⟨p, σ, rfl, rfl⟩
    exact (hF _).unique (hcar _ _ hx h1) ▸ h1
  · obtain ⟨q, hq⟩ := exists_haveEqualRatios_right hU exists_class_of_oldPiece o õ o'
    obtain ⟨õ', hm, hc⟩ := exists_isMatchedWith_of_intertwines (Q := neckModel hd hzm hz hdisj hε)
      (D := pointed D' hd') (h := H.symm) hH' hH (hinv hHl) (hinv hHu)
      (by rw [hw, ← hHw, ← image_comp]; simp) rfl hJ' hA
      (hHJ.symm (exists_diffeomorph_carries_of_mdifferentiable hH hH'
        (show D'.genus + 1 - 1 = D.genus + 1 - 1 + 1 by omega))) q
    refine ⟨õ', (hm _ _ _ _ _ _ _ _ _ fun x => (hF x).symm).2 (orientsImages_addCrossing hoo hq),
      fun {S S'} x y x' y' hx hy => ?_⟩
    exact (hc (0 : Fin 1) (0 : Fin 1) x' y' _ _ (hcar _ _ (hgen x.1) hx).symm
      (hcar _ _ (hgen y.1) hy).symm 0).symm.trans (hcount hq x y)
  · obtain ⟨q, hm, hc⟩ := exists_isMatchedWith_of_intertwines (D := neckModel hd hzm hz hdisj hε)
      (Q := pointed D' hd') (h := H) hH hH' hHl hHu (hHw.trans hw.symm) rfl hA hJ' hHJ õ'
    obtain ⟨õ, hq⟩ := exists_haveEqualRatios_left hU exists_class_oldPiece o o' q
    refine ⟨õ, (hm _ _ _ _ _ _ _ _ _ hF).1 (orientsImages_addCrossing hoo hq),
      fun {S S'} x y x' y' hx hy => ?_⟩
    exact (hc (0 : Fin 1) (0 : Fin 1) _ _ x' y' (hcar _ _ (hgen x.1) hx)
      (hcar _ _ (hgen y.1) hy) 0).trans (hcount hq x y)

/-- **Partners on a stretched stabilisation**: every system of orientations of the one diagram has a
partner on the other, one induced by the other, with the same signed counts off the basepoint. -/
theorem exists_partners {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (e : D'.genus = D.genus + 1)
    (hp : (steepDatum hzm hz hdisj hnear hJ).IsPlacedBy ε D' J' h)
    (hadm : D.IsAdmissibleFor f s) (hadm' : D'.IsAdmissibleFor f s) (hJr : IsRegular D hd J)
    (hJr' : IsRegular D' hd' J') (hsig : HasNeckSigns J hd hzm hz hdisj hε) :
    ∃ F : D.SymProduct → D'.SymProduct,
      (∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∉ z.symm '' closedBall 0 1) →
        (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h x (F x)) ∧
      Relator.BiTotal fun (or : D.Orientations) (or' : D'.Orientations) =>
        OrientsImages F (complexStructurePath D.SymProduct) (complexStructurePath D'.SymProduct)
          or or' ∧
        ∀ (x y : D.spinGenerators s) (x' y' : D'.spinGenerators s),
          (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h x.1.1 x'.1.1 →
          (steepDatum hzm hz hdisj hnear hJ).AppendsCrossing ε h y.1.1 y'.1.1 →
          orientedCount or' J' x' y' 0 = orientedCount or J x y 0 := by
  obtain ⟨F, hF, hl, hr⟩ := exists_tamedPartners hd hd' hε e hp hJr'.1 hsig
  have hT : {J | (data D hd).IsPath J} ⊆ {J | Orientation.IsTamedPath (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ
  have hT' : {J | (data D' hd').IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := data D' hd') hJ
  have hS := FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd hadm
  have hS' := FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd' hadm'
  have hi := (data D hd).toNearlySymmetricData.isPath_complexStructurePath
  have hi' := (data D' hd').toNearlySymmetricData.isPath_complexStructurePath
  refine ⟨F, hF, fun or => ?_, fun or' => ?_⟩
  · obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := data D hd) or
    obtain ⟨õ', hc, hn⟩ := hl õ
    refine ⟨FarFloer.Signs.restrictPaths õ' hT',
      fun x y x' y' hx hy φ φ' e r r' b hr hr' him hsp hb hb' => ?_, fun x y x' y' hx hy => ?_⟩
    · exact (hc x y x' y' hx hy φ φ' e r r' b hr hr' him hsp hb hb').trans (hõ φ _ r b hi hr hb)
    · rw [orientedCount_eq_tamedCount or õ hõ hJr hS, ← hn x y x' y' hx hy]
      exact congrFun (congrFun (congrFun (orientedCount_eq_tamedCount _ õ'
        (fun _ _ _ _ _ _ _ _ _ => rfl) hJr' hS') x') y') 0
  · obtain ⟨õ', hõ'⟩ := exists_tamedExtension (A := data D' hd') or'
    obtain ⟨õ, hc, hn⟩ := hr õ'
    refine ⟨FarFloer.Signs.restrictPaths õ hT,
      fun x y x' y' hx hy φ φ' e r r' b hr hr' him hsp hb hb' => ?_, fun x y x' y' hx hy => ?_⟩
    · exact (hõ' φ' _ r' _ hi' hr' hb').symm.trans
        (hc x y x' y' hx hy φ φ' e r r' b hr hr' him hsp hb hb')
    · rw [orientedCount_eq_tamedCount or' õ' hõ' hJr' hS', hn x y x' y' hx hy]
      exact (congrFun (congrFun (congrFun (orientedCount_eq_tamedCount _ õ
        (fun _ _ _ _ _ _ _ _ _ => rfl) hJr hS) x) y) 0).symm

end FurtherProofs.ContactClass

end
