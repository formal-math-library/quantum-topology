/-
Lemmas only: a change of the upper circles by a signed triple joins the windows that are kept.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FurtherTheory.FloerNaturality.OneSurface.Proofs.SystemSteps
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TorsionLabel
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Transversality
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenEquiv
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.DifferenceOne
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.FrameMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCorner
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCounts
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Windows
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.DataEdges
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps

/-!
# Signed triples and the groups over the integers

Let three systems of circles on one surface make a signed triple, the first one lower and the two
others upper.  Near the complex structure there are paths for the two diagrams such that, for every
system of orientations at either end, signed triangles give an isomorphism of the Floer groups over
the integers.  It restricts to the subcomplexes on the generators in windows that are kept off a set
which the upper systems avoid.

## Main results

* `FurtherProofs.ContactClass.exists_joinsWindows_of_isSignedTriple`: the vertices.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FloerTheory
  FloerTheory.Differences StatementNotions
open FurtherTheory.FloerNaturality (isTorsionAt_iff_isTorsionGenerator)
open FurtherTheory.FloerNaturality.OneSurface FurtherTheory.FloerNaturality.OneSurface.SystemTable
open FarFloer.ContactIndependence (isImageOrientation_refl_of_sign_eq)
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerTheory.TriangleLevels (signedDiscs signedTriangles)
open Manifold3 (circleSet)
open RefinedNotions (KeepsTuples)
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The generators of the middle pair of a thin triple have torsion.** -/
theorem IsThinTriple.isTorsionGenerator {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {m : Fin D.k}
    {θ : D.Generator 1 2} {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {E : Type*}
    {e : S ⊕ (E ⊕ E) ≃ S'} {Q : Set D.Surface} (h : IsThinTriple Δ m θ e Q) (hk : D.k = 1)
    (hjoined : ∀ y : D.Generator 1 2, ∃ (φ : WhitneyClass (torus (range ∘ D.curve 1))
        (torus (range ∘ D.curve 2)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.curve 1) (range ∘ D.curve 2) φ μ ∧
        IsWFree (range ∘ D.curve 1) (range ∘ D.curve 2) D.w φ ∧ 0 ≤ μ) (y : D.Generator 1 2) :
    IsTorsionGenerator (range ∘ D.curve 1) (range ∘ D.curve 2) (D.w m) y := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let P := D.pair 1 2 (by decide)
  have hθ : IsTorsionAt P θ := (isTorsionAt_iff_isTorsionGenerator (E := P) hk m θ).2
    fun φ μ n hμ hn => PointedDiagram.maslovIndex_loop_of_jumps (D := P) (fun n => by
      obtain ⟨π, g, hg, hπ, hgQ, hj⟩ := h.loops n
      exact ⟨π, g, hg, hπ, fun i => Subsingleton.elim m i ▸ hgQ _ h.basepoint_mem, hj⟩) m hμ hn
  refine (isTorsionAt_iff_isTorsionGenerator (E := P) hk m y).1
    (TorsionNonvanishing.isTorsionAt_of_mem_part hθ ?_)
  obtain ⟨φ, μ, hμ, hw, -⟩ := hjoined y
  exact ⟨_, φ, μ, 0, hμ, fun i => (hw i 0).2 rfl, rfl⟩

variable {X : BasedThreeManifold} {T : SystemTable X 3} (Δ : MultiAnalyticData T.multiDiagram)

/-- Near the complex structure a pair has a path of a vertex that is regular in the table. -/
theorem exists_mem_genericPaths_isRegularPath {i j : Fin 3} (hi : T.IsLower i) (hj : ¬T.IsLower j)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (T.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace T.Surface (T.genus + 1 - 1)))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace T.Surface (T.genus + 1 - 1)))) :
    ∃ J ∈ O, J ∈ GenericPaths (record Δ hi hj) ∧
      Δ.IsRegularPath 3 i j (ne_of_isLower hi hj) J := by
  let D := record Δ hi hj
  obtain ⟨O₁, hO₁, h₁⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D T.circles_pos
    (holdsForGenericPath_mem_genericPaths D)
  let A := Δ.pairData i j (ne_of_isLower hi hj)
  obtain ⟨J, hJ, -, h⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.holdsForGenericPath_forall (ι := Bool) (P := fun b => cond b
      (fun J => J ∈ O₁ → J ∈ GenericPaths D) (Δ.IsRegularPath 3 i j (ne_of_isLower hi hj)))
      (Bool.forall_bool.2 ⟨Δ.holdsForGenericPath_isRegularPath (by norm_num) ENNReal.ofNat_ne_top _,
        h₁⟩)) (inter_mem hO hO₁)
  exact ⟨J, hJ.1, h true hJ.2, h false⟩

variable {Δ} {s : X.SpinClass} (h0 : T.IsLower 0) (h1 : ¬T.IsLower 1) (h2 : ¬T.IsLower 2)
  (heq : AreEquivalentFamilies T.basepoint (T.curve 1) (T.curve 2))
  (hadm : (record Δ h0 h1).IsAdmissibleFor Flavour.hat s)
  (hadm' : (record Δ h0 h2).IsAdmissibleFor Flavour.hat s)
  (htri : IsAdmissibleForPairings (T.lowerBody ∩ T.upperBody) (T.circles 0) (T.circles 1)
    (T.circles 2) (T.inclusion T.basepoint) (T.pairing s 0 1) (fun _ k => k = 0)
    (T.pairing s 0 2) Flavour.hat) {Q Z C : Set T.Surface} {κ ι : Type*} [Preorder ι]
  {W : κ → Set T.Surface} {r : ι →o (Set κ)ᵒᵈ}
include heq htri

/-- **Signed triples join windows** that are kept, at two vertices. -/
theorem exists_joinsWindows_of_isSignedTriple
    (h : IsSignedTriple Δ 0 ((record Δ h0 h1).spinGenerators s)
      ((record Δ h0 h2).spinGenerators s) Q)
    (hR : ∀ i, KeepsTuples (T.curve 0) T.basepoint Z C {x | ∀ j : (OrderDual.ofDual (r i) : Set κ),
      ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j})
    (hZ : Disjoint Z (circleSet (T.curve 1) ∪ circleSet (T.curve 2))) (hC : C ⊆ Q) :
    ∃ (J : _) (hJ : J ∈ GenericPaths (record Δ h0 h1)) (J' : _)
      (hJ' : J' ∈ GenericPaths (record Δ h0 h2)),
      JoinsWindows (windows (fun j => T.inclusion '' W j) (vertex Δ h0 h1 hadm hJ) ∘ r)
        (windows (fun j => T.inclusion '' W j) (vertex Δ h0 h2 hadm' hJ') ∘ r) := by
  obtain ⟨hspan, -, θ, E, hE, e, ht, htop, obc, hobc⟩ := h
  obtain ⟨O, hO, hmatch⟩ := ht.exists_nhds_forall_isMatching rfl
  obtain ⟨J, hJO, hJ, hJr⟩ := exists_mem_genericPaths_isRegularPath Δ h0 h1 hO
  obtain ⟨J', hJO', hJ', hJr'⟩ := exists_mem_genericPaths_isRegularPath Δ h0 h2 hO
  let n : FloerVertex X Flavour.hat s := vertex Δ h0 h1 hadm hJ
  let n' : FloerVertex X Flavour.hat s := vertex Δ h0 h2 hadm' hJ'
  let T₁ : ι → Set (n.diagram.spinGenerators s) := windows (fun j => T.inclusion '' W j) n ∘ r
  let T₂ : ι → Set (n'.diagram.spinGenerators s) := windows (fun j => T.inclusion '' W j) n' ∘ r
  have hT₁ : Monotone T₁ := (monotone_windows _ n).comp r.monotone
  have hT₂ : Monotone T₂ := (monotone_windows _ n').comp r.monotone
  let σ : UpperTriangleStep Flavour.hat s n.diagram n.path n'.diagram n'.path :=
    upperStep Δ h0 h1 h2 (by decide) heq htri hJ.1 hJ'.1
  obtain ⟨_, ⟨G, hG, hGd, hφ⟩, -⟩ := exists_isUpperChainMap σ
  let A := Δ.pairData 1 2 (by decide)
  obtain ⟨J₂, hJ₂O, hJ₂, htop₂, hcyc⟩ := hobc (fun J => ∃ θ, IsTopGenerator (range ∘ T.curve 1)
    (range ∘ T.curve 2) T.basepoint J θ) ⟨G, hG, hGd, fun J hJ => (hφ J hJ).1⟩ O hO
  let L : Fin 3 → Fin 3 → T.multiDiagram.PathOn := fun i j =>
    if i = 1 then J₂ else if j = 1 then J else J'
  obtain ⟨K, hK, hKm⟩ := hmatch L hJO hJ₂O hJO' hJr hJ₂.toIsRegularPath hJr'
  refine ⟨J, hJ, J', hJ', ?_⟩
  have : Finite (T.multiDiagram.Generator 0 1) :=
    (T.multiDiagram.pair 0 1 (by decide)).finite_generator
  have : Finite (T.multiDiagram.Generator 0 2) :=
    (T.multiDiagram.pair 0 2 (by decide)).finite_generator
  have hfin : ∀ {i j : Fin 3} {hij : i ≠ j} {P} {S : Set (T.multiDiagram.Generator i j)},
      Δ.IsRegularPath 3 i j hij P →
      FlavourLevels.HasDomainAntichain (T.multiDiagram.pair i j hij) S → ∀ {x y}, x ∈ S → y ∈ S →
        ∀ k, Finite (DiscLevels.LevelDisc (T.curve i) (T.curve j) T.basepoint P x y k) := by
    intro i j hij P S hP hS x y hx hy k
    obtain ⟨l, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
    exact (Δ.pairData i j hij).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hP.path
      hP.isMinusRegular rfl (0 : Fin 1) hw hS hx hy k
  -- the isomorphism for systems with tamed triangles
  have core : ∀ {õ : TamedOrientations (T.multiDiagram.pair 0 1 (by decide))}
      {p : TamedOrientations (T.multiDiagram.pair 1 2 (by decide))}
      {q : TamedOrientations (T.multiDiagram.pair 0 2 (by decide))}, HasTamedTriangles õ p q →
      (∀ P, A.IsPath P → ∀ ⦃x y : T.multiDiagram.Generator 1 2⦄ (φ : Degeneration.Cls (T.curve 1)
        (T.curve 2) x y) (O), p.diskSign P φ O = obc.diskSign P φ O) →
      ∀ (o : n.diagram.Orientations) (o' : n'.diagram.Orientations),
        IsTamedExtension (Δ.pairData 0 1 (by decide)) õ o →
        IsTamedExtension (Δ.pairData 0 2 (by decide)) q o' →
        ∃ e : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
            n'.diagram.integralHomology o' n'.path Flavour.hat (n'.diagram.spinGenerators s),
          SignedFloerLimit.IsMoveComposite n n' o o' e ∧ RestrictsTo T₁ T₂ e := by
    intro õ p q hpq hp o o' ho ho'
    let oβ := FarFloer.Signs.restrictPaths p fun P (h : A.IsPath P) =>
      FarFloer.Signs.isTamedPath_of_isPath h
    obtain ⟨τ⟩ := hpq.exists_triangleOrientation (Δ := Δ) (p := oβ) ho
      (fun _ _ _ _ _ _ _ _ _ => rfl) ho' hJr.path hJ₂.path hJr'.path
    obtain ⟨-, T', -, hfam⟩ := id hK
    have hcyc' : ∀ y k, signedDiscs (D := T.multiDiagram) (a := 1) (b := 2) oβ J₂ T.basepoint θ y
        k = 0 := fun y k => (finsum_congr fun t => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := p)
          (o' := oβ) (FarFloer.Signs.isTamedPath_of_isPath (A := A) hJ₂.path) hJ₂.path
          (fun _ _ _ _ => rfl) _).trans (hp J₂ hJ₂.path _ _)).trans (hcyc y k)
    have hm := hKm τ ⟨T', hfam⟩ hcyc'
    have hk : ∀ i, KeepsMatching e (fun x y => signedDiscs (D := T.multiDiagram) (a := 0) (b := 2)
        o' J' T.basepoint x.1 y.1) (fun x v => signedTriangles τ K T.basepoint x.1 θ v.1)
          (T₁ i) (T₂ i) := fun i => by
      have h := keepsMatching_of_keepsTuples (D := T.multiDiagram) (m := 0) (hR i) hZ hC ht (L := L)
        hJ'.1 hK τ
      have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
      have h₁ : T₁ i = {x | x.1.1 ∈ {x | ∀ j : (OrderDual.ofDual (r i) : Set κ),
          ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j}} := Set.ext fun x => forall_congr' fun _ =>
        exists_congr fun _ => and_congr_right fun _ => hinj.mem_set_image
      have h₂ : T₂ i = {x | x.1.1 ∈ {x | ∀ j : (OrderDual.ofDual (r i) : Set κ),
          ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j}} := Set.ext fun x => forall_congr' fun _ =>
        exists_congr fun _ => and_congr_right fun _ => hinj.mem_set_image
      rwa [h₁, h₂]
    have key : ∀ {c c' f}, c = orientedCount o n.path → c' = orientedCount o' n'.path →
        IsMatching e c c' f Flavour.hat → (∀ i, KeepsMatching e c' f (T₁ i) (T₂ i)) →
          ∃ E : n.diagram.integralHomology o n.path Flavour.hat
            (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]] n'.diagram.integralHomology o' n'.path Flavour.hat
              (n'.diagram.spinGenerators s),
          HasCoefficients f E.toLinearMap ∧ RestrictsTo T₁ T₂ E := by
      rintro _ _ f rfl rfl hm hk
      obtain ⟨E, hE, -⟩ := exists_equiv_of_isMatching hm
      exact ⟨E, hE, restrictsTo_of_isMatching hm hE hT₁ hT₂ hk⟩
    obtain ⟨F, hF, hR⟩ := key (funext₃ fun x y k => (count_eq_weightCount
        (P := T.multiDiagram.pair 0 1 (by decide)) (A := Δ.pairData 0 1 (by decide)) o hJr.path 0
        x.1 y.1 k (hfin hJr ht.antichain x.2 y.2 k)).symm)
      (funext₃ fun x y k => (count_eq_weightCount (P := T.multiDiagram.pair 0 2 (by decide))
        (A := Δ.pairData 0 2 (by decide)) o' hJr'.path 0 x.1 y.1 k
        (hfin hJr' (ht.guard.hasDomainAntichain fun p hp => mem_offCurves_of_notMem
          (ht.notMem p hp 0) (ht.notMem p hp 2)) x.2 y.2 k)).symm) hm hk
    have hcoeff : (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
        FarFloer.ContactIndependence.middleCoefficient τ T.basepoint K id
          (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x.1 y.1.1) =
        fun x v => signedTriangles τ K T.basepoint x.1 θ v.1 := funext₃ fun x y k =>
      (middleCoefficient_single τ T.basepoint K x.1 θ y.1 k).trans
        (levelCount_eq_signedTriangles (D := T.multiDiagram) Δ (by decide) (by decide) (by decide)
          (by norm_num) ENNReal.ofNat_ne_top hJr hJ₂.toIsRegularPath hJr' hK τ rfl 0
          (ht.antichain_triangles x.1 x.2 θ y.1 y.2) k)
    have htopθ := isIntegralTopGenerator_of_isPlusRegular (P := T.multiDiagram.pair 1 2 (by decide))
      (A := A) rfl ⟨hJ₂.path, hJ₂.isMinusRegular⟩ 0 ht.antichain_middle
        (ht.isTorsionGenerator rfl htop) htop hcyc' htop₂
    refine ⟨F, .single (.upper σ F ⟨J₂, oβ, o',
      Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1, τ, K, .refl _ _ _,
      htopθ, ⟨T', hfam⟩, ?_, fun x => (carries_id_iff _ _).2 rfl, ?_, ?_⟩), hR⟩
    · exact hasRegularTriangles_of_isRegularFamily (D := T.multiDiagram) Δ (by decide) (by decide)
        (by decide) (by norm_num) ENNReal.ofNat_ne_top hJr hJ₂.toIsRegularPath hJr' hK
    · exact isImageOrientation_refl_of_sign_eq hJr'.path hJr'.path fun _ _ _ _ _ _ _ => rfl
    · exact (congrArg (HasCoefficients · F.toLinearMap) hcoeff).mpr hF
  have t₁ := fun P (h : (Δ.pairData 0 1 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData 0 2 (by decide)).IsPath P) =>
    FarFloer.Signs.isTamedPath_of_isPath h
  have hdeg : ∀ y, ∃ k, (T.multiDiagram.pair 1 2 (by decide)).HasDegreeDifference θ y k := fun y =>
    let ⟨φ, μ, hμ, hw, _⟩ := htop y
    ⟨_, φ, μ, 0, hμ, fun i => (hw i 0).2 rfl, rfl⟩
  have hjoined : ∀ y y' : T.multiDiagram.Generator 1 2, Nonempty (WhitneyClass
      (torus (range ∘ T.curve 1)) (torus (range ∘ T.curve 2)) y.1 y'.1) := fun y y' =>
    let ⟨φ, _⟩ := (hdeg y).choose_spec.symm.trans (hdeg y').choose_spec
    ⟨φ⟩
  refine ⟨fun o => ?_, fun o' => ?_⟩
  · obtain ⟨õ, ho⟩ := exists_tamedExtension (A := Δ.pairData 0 1 (by decide)) o
    obtain ⟨p, q, hpq, hp⟩ := exists_hasTamedTriangles (D := T.multiDiagram) rfl hspan hjoined õ obc
    exact ⟨_, core hpq hp o (FarFloer.Signs.restrictPaths q t₃) ho fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · obtain ⟨q', hq'⟩ := exists_tamedExtension (A := Δ.pairData 0 2 (by decide)) o'
    obtain ⟨o₀⟩ := n.diagram.nonempty_orientations
    obtain ⟨õ₀, -⟩ := exists_tamedExtension (A := Δ.pairData 0 1 (by decide)) o₀
    obtain ⟨p, q, hpq, hp⟩ :=
      exists_hasTamedTriangles (D := T.multiDiagram) rfl hspan hjoined õ₀ obc
    let P := placedSet n'.diagram T.circles_pos (n'.diagram.spinGenerators s)
    have hc := n'.diagram.isDiagram.complexStructure
    obtain ⟨δ, hδ⟩ : ∃ δ, HasTamedDifference P q q' δ := by
      rcases P.gens.eq_empty_or_nonempty with he | hne
      · exact ⟨1, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
      · exact (existsUnique_hasTamedDifference X.orientation rfl hc.isEmbedding hc.range_eq
          n'.diagram.isDiagram.isPointed (fun x hx y hy =>
            SpinClass.joined_of_mem_spinGenerators n'.diagram hx hy) hne q q').exists
    obtain ⟨õ, q₁, -, hq₁, h⟩ := hpq.exists_twist X.orientation rfl hc.isEmbedding hc.range_eq
      rfl n.diagram.isDiagram.isPointed ∅ P.gens δ
    obtain ⟨e, he, hR⟩ := core h hp (FarFloer.Signs.restrictPaths õ t₁)
      (FarFloer.Signs.restrictPaths q₁ t₃) (fun _ _ _ _ _ _ _ _ _ => rfl)
      fun _ _ _ _ _ _ _ _ _ => rfl
    obtain ⟨e', he', hR'⟩ := exists_equiv_of_difference_one (n := n') T.circles_pos
      (o := FarFloer.Signs.restrictPaths q₁ t₃) (fun _ _ _ _ _ _ _ _ _ => rfl) hq'
      (hasTamedDifference_cancel hq₁ (by rw [one_mul]; exact hδ)) hT₂
    exact ⟨_, (e.trans e').symm, .symm (he.trans he'), (hR.trans hR').symm⟩

end FurtherProofs.ContactClass

end
