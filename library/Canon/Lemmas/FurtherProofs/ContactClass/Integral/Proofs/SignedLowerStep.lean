/-
Lemmas only: a change of the lower circles by a signed triple joins the windows of a frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedUpperStep
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TurnedMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TurnedSystems
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.RelabelledMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.TransposedMap

/-!
# Signed triples of lower systems and the groups over the integers

Let three systems of circles on one surface make a signed triple, the first one upper and the two
others lower.  Near the complex structure there are paths for the two diagrams such that, for every
system of orientations at either end, signed triangles in the cyclic order give an isomorphism of
the Floer groups over the integers.  It restricts to the subcomplexes on the generators in the
windows of a frame.

## Main results

* `FurtherProofs.ContactClass.exists_joinsWindows_of_isSignedTriple_lower`: the vertices.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FloerTheory
  FloerTheory.Differences StatementNotions
open Complex (I)
open FarFloer.ContactIndependence (isImageOrientation_refl_of_sign_eq)
open FurtherTheory.FloerNaturality.OneSurface FurtherTheory.FloerNaturality.OneSurface.SystemTable
open FloerTheory.TriangleLevels (signedDiscs signedTriangles)
open Function (swap)
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {T : SystemTable X 3}
  {Δ : MultiAnalyticData T.multiDiagram} {s : X.SpinClass} (h0 : ¬T.IsLower 0) (h1 : T.IsLower 1)
  (h2 : T.IsLower 2) (heq : AreEquivalentFamilies T.basepoint (T.curve 2) (T.curve 1))
  (hadm : (record Δ h1 h0).IsAdmissibleFor Flavour.hat s)
  (hadm' : (record Δ h2 h0).IsAdmissibleFor Flavour.hat s)
  (htri : IsAdmissibleForPairings (T.lowerBody ∩ T.upperBody) (T.circles 1) (T.circles 2)
    (T.circles 0) (T.inclusion T.basepoint) (fun _ k => k = 0) (T.pairing s 2 0)
    (T.pairing s 1 0) Flavour.hat) {Q Z : Set T.Surface} {κ : Type*}
  {Ψ : κ → OpenPartialHomeomorph T.Surface ℂ}
include heq htri

/-- **Signed triples of two lower systems join the windows** of a frame at two vertices. -/
theorem exists_joinsWindows_of_isSignedTriple_lower
    (h : IsSignedTriple Δ 0 (swapGenerator ⁻¹' (record Δ h1 h0).spinGenerators s)
      (swapGenerator ⁻¹' (record Δ h2 h0).spinGenerators s) Q)
    (hΨ : IsFramedTriple T.multiDiagram 0 Q Z Ψ) :
    ∃ (J : _) (hJ : J ∈ GenericPaths (record Δ h1 h0)) (J' : _)
      (hJ' : J' ∈ GenericPaths (record Δ h2 h0)),
      JoinsWindows (windows (fun j => T.inclusion '' square (Ψ j)) (vertex Δ h1 h0 hadm hJ))
        (windows (fun j => T.inclusion '' square (Ψ j)) (vertex Δ h2 h0 hadm' hJ')) := by
  obtain ⟨-, hspan, θ, E, hE, e, ht, htop, oθ, hoθ⟩ := h
  let S : Set (T.multiDiagram.Generator 0 1) := swapGenerator ⁻¹' (record Δ h1 h0).spinGenerators s
  let S' : Set (T.multiDiagram.Generator 0 2) :=
    swapGenerator ⁻¹' (record Δ h2 h0).spinGenerators s
  obtain ⟨O, hO, hmatch⟩ := ht.exists_nhds_forall_isMatching_turned rfl
  obtain ⟨J, hJO, hJ, hJr⟩ := exists_mem_genericPaths_isRegularPath Δ h1 h0 hO
  obtain ⟨J', hJO', hJ', hJr'⟩ := exists_mem_genericPaths_isRegularPath Δ h2 h0 hO
  let n : FloerVertex X Flavour.hat s := vertex Δ h1 h0 hadm hJ
  let n' : FloerVertex X Flavour.hat s := vertex Δ h2 h0 hadm' hJ'
  let W : κ → Set X.carrier := fun j => T.inclusion '' square (Ψ j)
  let σ : LowerTriangleStep Flavour.hat s n'.diagram n'.path n.diagram n.path :=
    lowerStep Δ h2 h1 h0 (by decide) heq htri hJ'.1 hJ.1
  obtain ⟨_, ⟨G, hG, hGd, hφ⟩, -⟩ := exists_isLowerChainMap σ
  let A := Δ.pairData 1 2 (by decide)
  obtain ⟨J₂, hJ₂O, hJ₂, htop₂, hcyc⟩ := hoθ (fun J => ∃ θ, IsTopGenerator (range ∘ T.curve 1)
    (range ∘ T.curve 2) T.basepoint J θ) ⟨G, hG, hGd, fun J hJ => (hφ J hJ).1⟩ O hO
  let L : Fin 3 → Fin 3 → T.multiDiagram.PathOn := fun i j =>
    if j = 2 then J₂ else if i = 1 then J else J'
  obtain ⟨K, hK, hKm⟩ := hmatch L hJ₂O hJO' hJO hJ₂.toIsRegularPath hJr' hJr
  refine ⟨J, hJ, J', hJ', ?_⟩
  have : Finite (T.multiDiagram.Generator 1 0) :=
    (T.multiDiagram.pair 1 0 (by decide)).finite_generator
  have : Finite (T.multiDiagram.Generator 2 0) :=
    (T.multiDiagram.pair 2 0 (by decide)).finite_generator
  have hfin : ∀ {i j : Fin 3} {hij : i ≠ j} {P} {S : Set (T.multiDiagram.Generator i j)},
      Δ.IsRegularPath 3 i j hij P →
      FlavourLevels.HasDomainAntichain (T.multiDiagram.pair i j hij) S → ∀ {x y}, x ∈ S → y ∈ S →
        ∀ k, Finite (DiscLevels.LevelDisc (T.curve i) (T.curve j) T.basepoint P x y k) := by
    intro i j hij P S hP hS x y hx hy k
    obtain ⟨l, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
    exact (Δ.pairData i j hij).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hP.path
      hP.isMinusRegular rfl (0 : Fin 1) hw hS hx hy k
  have hgens : {q | ∃ k, (q, k) ∈ (Finsupp.single (θ, (⟨0, mem_Iic.2 le_rfl⟩ : Iic (0 : ℤ)))
      (1 : ℤ)).support} = {θ} := by
    ext q
    simp [eq_comm]
  -- the isomorphism for systems with tamed triangles
  have core : ∀ {p : TamedOrientations (T.multiDiagram.pair 1 2 (by decide))}
      {q : TamedOrientations (T.multiDiagram.pair 2 0 (by decide))}
      {õ : TamedOrientations (T.multiDiagram.pair 1 0 (by decide))}, HasTurnedTriangles θ p q õ →
      (∀ P, A.IsPath P → ∀ ⦃x y : T.multiDiagram.Generator 1 2⦄ (φ : Degeneration.Cls (T.curve 1)
        (T.curve 2) x y) (O), p.diskSign P φ O = oθ.diskSign P φ O) →
      ∀ (o' : n'.diagram.Orientations) (o : n.diagram.Orientations),
        IsTamedExtension (Δ.pairData 2 0 (by decide)) q o' →
        IsTamedExtension (Δ.pairData 1 0 (by decide)) õ o →
        ∃ e : n'.diagram.integralHomology o' n'.path Flavour.hat (n'.diagram.spinGenerators s)
            ≃ₗ[ℤ[X]]
            n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s),
          SignedFloerLimit.IsMoveComposite n' n o' o e ∧
            RestrictsTo (windows W n') (windows W n) e := by
    intro p q õ hpq hp o' o ho' ho
    let oα := FarFloer.Signs.restrictPaths p fun P (h : A.IsPath P) =>
      FarFloer.Signs.isTamedPath_of_isPath h
    have hτ := hpq.exists_triangleOrientation (Δ := Δ) (o := oα)
      (fun _ _ _ _ _ _ _ _ _ => rfl) ho' ho hJ₂.path hJr'.path hJr.path
    rw [← hgens] at hτ
    obtain ⟨τ⟩ := hτ
    obtain ⟨-, T', -, hfam⟩ := id hK
    have hcyc' : ∀ y k, signedDiscs (D := T.multiDiagram) (a := 1) (b := 2) oα J₂ T.basepoint θ y
        k = 0 := fun y k => (finsum_congr fun t => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := p)
          (o' := oα) (FarFloer.Signs.isTamedPath_of_isPath (A := A) hJ₂.path) hJ₂.path
          (fun _ _ _ _ => rfl) _).trans (hp J₂ hJ₂.path _ _)).trans (hcyc y k)
    have hm := hKm τ ⟨T', hfam⟩ (τ.degree_eq_zero θ (hgens ▸ mem_singleton θ)) hcyc'
    let ρ : n.diagram.spinGenerators s ≃ S := ⟨fun x => ⟨swapGenerator x.1, x.2⟩,
      fun x => ⟨swapGenerator x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    let ρ' : n'.diagram.spinGenerators s ≃ S' := ⟨fun x => ⟨swapGenerator x.1, x.2⟩,
      fun x => ⟨swapGenerator x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    replace hm := isMatching_relabel ρ ρ' hm
    have key : ∀ {e'} {c : n.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ℤ}
        {c' : n'.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ℤ}
        {f : n'.diagram.spinGenerators s → n.diagram.spinGenerators s → ℤ → ℤ},
        c = orientedCount o n.path → c' = orientedCount o' n'.path →
        IsMatching (Q := E) e' (swap c) (swap c') (swap f) Flavour.hat →
        (∀ I, KeepsMatching e' (swap c') (swap f) (windows W n I)ᶜ (windows W n' I)ᶜ) →
        ∃ F : n'.diagram.integralHomology o' n'.path Flavour.hat (n'.diagram.spinGenerators s)
            ≃ₗ[ℤ[X]]
            n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s),
          HasCoefficients f F.toLinearMap ∧ RestrictsTo (windows W n') (windows W n) F := by
      rintro _ _ _ f rfl rfl hm hk
      exact exists_equiv_of_isMatching_swap hm (monotone_windows W n) (monotone_windows W n') hk
    obtain ⟨F, hF, hR⟩ := key
      (c := fun x y => signedDiscs (D := T.multiDiagram) (a := 1) (b := 0) o J T.basepoint x.1 y.1)
      (c' := fun x y =>
        signedDiscs (D := T.multiDiagram) (a := 2) (b := 0) o' J' T.basepoint x.1 y.1)
      (f := fun x v => signedTriangles τ K T.basepoint θ x.1 v.1)
      (funext₃ fun x y k => (count_eq_weightCount
        (P := T.multiDiagram.pair 1 0 (by decide)) (A := Δ.pairData 1 0 (by decide)) o hJr.path 0
        x.1 y.1 k (hfin hJr (hasDomainAntichain_dual ht.antichain) x.2 y.2 k)).symm)
      (funext₃ fun x y k => (count_eq_weightCount (P := T.multiDiagram.pair 2 0 (by decide))
        (A := Δ.pairData 2 0 (by decide)) o' hJr'.path 0 x.1 y.1 k
        (hfin hJr' (hasDomainAntichain_dual (ht.guard.hasDomainAntichain fun p hp =>
          mem_offCurves_of_notMem (ht.notMem p hp 0) (ht.notMem p hp 2))) x.2 y.2 k)).symm)
      hm fun I => by
      let i := Subtype.val (p := (· ∈ (OrderDual.ofDual I : Set κ)))
      have h := ((hΨ.comp i).keepsMatching_turned ht (L := L) hJr'.path hK τ).relabel ρ ρ'
      have h₁ : windows W n I = {x | MeetsSquares (Ψ ∘ i) x.1.1} :=
        Set.ext fun x => mem_meeting_iff
      have h₂ : windows W n' I = {x | MeetsSquares (Ψ ∘ i) x.1.1} :=
        Set.ext fun x => mem_meeting_iff
      rw [h₁, h₂]
      exact h
    have hcoeff : (fun (x : n'.diagram.spinGenerators s) (y : n.diagram.spinGenerators s) =>
        FarFloer.ContactIndependence.firstCoefficient τ T.basepoint K id
          (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x.1 y.1.1) =
        fun x v => signedTriangles τ K T.basepoint θ x.1 v.1 := funext₃ fun x y k =>
      (firstCoefficient_single τ T.basepoint K θ x.1 y.1 k).trans
        (levelCount_eq_signedTriangles (D := T.multiDiagram) Δ (by decide) (by decide) (by decide)
          (by norm_num) ENNReal.ofNat_ne_top hJ₂.toIsRegularPath hJr' hJr hK τ rfl 0
          (hasTriangleAntichain_turn (by decide) (by decide) (by decide)
            (hasTriangleAntichain_turn (by decide) (by decide) (by decide)
              (ht.antichain_triangles (ρ y).1 (ρ y).2 θ (ρ' x).1 (ρ' x).2))) k)
    have htopθ := isIntegralTopGenerator_of_isPlusRegular (P := T.multiDiagram.pair 1 2 (by decide))
      (A := A) rfl ⟨hJ₂.path, hJ₂.isMinusRegular⟩ 0 ht.antichain_middle
        (ht.isTorsionGenerator rfl htop) htop hcyc' htop₂
    refine ⟨F, .single (.lower σ F ⟨J₂, oα, o,
      Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1, τ, K, .refl _ _ _,
      htopθ, ⟨T', hfam⟩, ?_, fun x => (carries_id_iff _ _).2 rfl, ?_, ?_⟩), hR⟩
    · exact hasRegularTriangles_of_isRegularFamily (D := T.multiDiagram) Δ (by decide) (by decide)
        (by decide) (by norm_num) ENNReal.ofNat_ne_top hJ₂.toIsRegularPath hJr' hJr hK
    · exact isImageOrientation_refl_of_sign_eq hJr.path hJr.path fun _ _ _ _ _ _ _ => rfl
    · exact (congrArg (HasCoefficients · F.toLinearMap) hcoeff).mpr hF
  have t₁ := fun P (h : (Δ.pairData 1 0 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData 2 0 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have hdeg : ∀ y, ∃ k, (T.multiDiagram.pair 1 2 (by decide)).HasDegreeDifference θ y k := fun y =>
    let ⟨φ, μ, hμ, hw, _⟩ := htop y
    ⟨_, φ, μ, 0, hμ, fun i => (hw i 0).2 rfl, rfl⟩
  have hjoined : ∀ y y' : T.multiDiagram.Generator 1 2, Nonempty (WhitneyClass
      (torus (range ∘ T.curve 1)) (torus (range ∘ T.curve 2)) y.1 y'.1) := fun y y' =>
    let ⟨φ, _⟩ := (hdeg y).choose_spec.symm.trans (hdeg y').choose_spec
    ⟨φ⟩
  refine ⟨fun o => ?_, fun o' => ?_⟩
  · obtain ⟨õ', ho'⟩ := exists_tamedExtension (A := Δ.pairData 1 0 (by decide)) o
    obtain ⟨o₀⟩ := n'.diagram.nonempty_orientations
    obtain ⟨q₀, -⟩ := exists_tamedExtension (A := Δ.pairData 2 0 (by decide)) o₀
    obtain ⟨p, õ, hpq, hp⟩ :=
      exists_hasTurnedTriangles (D := T.multiDiagram) rfl θ hspan hjoined oθ q₀
    let P := placedSet n.diagram T.circles_pos (n.diagram.spinGenerators s)
    have hc := n.diagram.isDiagram.complexStructure
    obtain ⟨δ, hδ⟩ : ∃ δ, HasTamedDifference P õ õ' δ := by
      rcases P.gens.eq_empty_or_nonempty with he | hne
      · exact ⟨1, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
      · exact (existsUnique_hasTamedDifference X.orientation rfl hc.isEmbedding hc.range_eq
          n.diagram.isDiagram.isPointed (fun x hx y hy =>
            SpinClass.joined_of_mem_spinGenerators n.diagram hx hy) hne õ õ').exists
    obtain ⟨q, õ₁, -, hõ₁, h⟩ := hpq.exists_twist X.orientation rfl hc.isEmbedding hc.range_eq
      rfl n'.diagram.isDiagram.isPointed ∅ P.gens δ
    obtain ⟨e, he, hR⟩ := core h hp (FarFloer.Signs.restrictPaths q t₂)
      (FarFloer.Signs.restrictPaths õ₁ t₁) (fun _ _ _ _ _ _ _ _ _ => rfl)
      fun _ _ _ _ _ _ _ _ _ => rfl
    obtain ⟨e', he', hR'⟩ := exists_equiv_of_difference_one (n := n) T.circles_pos
      (o := FarFloer.Signs.restrictPaths õ₁ t₁) (fun _ _ _ _ _ _ _ _ _ => rfl) ho'
      (hasTamedDifference_cancel hõ₁ (by rw [one_mul]; exact hδ)) (monotone_windows W n)
    exact ⟨_, (e.trans e').symm, .symm (he.trans he'), (hR.trans hR').symm⟩
  · obtain ⟨q, hq⟩ := exists_tamedExtension (A := Δ.pairData 2 0 (by decide)) o'
    obtain ⟨p, õ, hpq, hp⟩ :=
      exists_hasTurnedTriangles (D := T.multiDiagram) rfl θ hspan hjoined oθ q
    exact ⟨_, core hpq hp o' (FarFloer.Signs.restrictPaths õ t₁) hq fun _ _ _ _ _ _ _ _ _ => rfl⟩

end FurtherProofs.ContactClass

end
