/-
Lemmas only: the highest absolute degree of the homology of a connected sum of copies of `S² × S¹`.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.TotalRank
import Canon.Lemmas.Checks.HeegaardFloer.Proofs.TorsionGenerator
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RealisedPlus
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.SecondTop
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.WaveDegree

/-!
# The highest absolute degree on the knot of a link

A link with `m + 1` components in the three-sphere becomes a knot in the connected sum `Y` of `m`
copies of `S² × S¹`.  This manifold has one torsion structure, and the greatest absolute degree of
its hat homology is `m / 2`, on every admissible diagram.

## Main results

* `FurtherNotions.KnotFloer.exists_isGreatest_hasHat`: the highest degree.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.AbsoluteGrading
  FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality ComparisonTheorems.HatHomology
open FloerAnalysis.AnalyticBridge (pointed)
open FarFloer.Signs (toBasedData)
open FloerAnalysis.Isotopy (IsBandFamily IsPositiveAt lensHeight)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Without differential the degrees of the homology are those of the generators. -/
theorem hasCycle_zero_iff {α : Type*} {N : α → ℚ} {r : ℚ} :
    HasCycle N r (0 : Module.End (ZMod 2) (α →₀ ZMod 2)) ↔ r ∈ range N := by
  constructor
  · rintro ⟨z, hz, -, hr⟩
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 fun h : z = 0 => hr (h ▸ zero_mem _)
    exact ⟨x, (Finsupp.mem_supported _ _).1 hz hx⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Finsupp.single x 1, Finsupp.single_mem_supported _ _ rfl, rfl, fun ⟨v, hv⟩ => ?_⟩
    simpa using DFunLike.congr_fun hv x

/-- Joined torsion generators are graded. -/
theorem isGradedSet_of_joined {D : PointedDiagram} {S : Set D.Generator}
    (ht : ∀ x ∈ S, IsTorsionAt D x)
    (hj : ∀ x ∈ S, ∀ y ∈ S, ∃ m, D.HasDegreeDifference x y m) : IsGradedSet D S :=
  fun x hx y hy => by
    obtain ⟨m, hm⟩ := hj x hx y hy
    refine ⟨m, hm, fun m' hm' => ?_⟩
    have := ht y hy _ (hm'.symm.trans hm)
    omega

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- **Waves.**  The manifold of the knot of a link with `m + 1` components has a stage whose circles
are joined to a pair of systems of which the second has waves about all circles of the first but the
last. -/
theorem exists_waves_of_isKnotification
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (C : Stage ({ carrier := Y, orientation := o.toOther } : Canon.ClosedOrientedManifold 3))
      (a b : Fin (m + 1) → Circle → C.diagram.Surface) (G : Fin m → ℝ × ℝ → C.diagram.Surface),
      IsSide C.side ∧ C.IsSystemPair a b ∧
      (∃ q, range (a (Fin.last m)) ∩ range (b (Fin.last m)) = {q}) ∧
      IsBandFamily (range C.diagram.w ∪ (range (a (Fin.last m)) ∪ range (b (Fin.last m)))) G ∧
      (∀ i, IsPositiveAt (G i) 0) ∧
      (∀ i : Fin m, range (a i.castSucc) = range fun u => G i (u, 0)) ∧
      ∀ i : Fin m, range (b i.castSucc) = range fun u => G i (u, lensHeight u) := by
  obtain ⟨_, F, ⟨_, hk, H₁, H₂, ι, hE⟩, hc, hFd⟩ := exists_hasCrossedSystems_of_isKnotification hK
    (D := CliffordDiagram.diagram) ⟨Manifold.connectedSpace_sphere 3, rfl, _, _, _,
      CliffordDiagram.isComplexHeegaardDiagram⟩ hasCrossedSystems_clifford
  let N : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  obtain ⟨n, a, b, G, g, h⟩ := exists_isSystemPair_waves (Stage.ofDiagram (M := N) hk hE) hc
  obtain rfl : n = m := by
    have h₁ : n + 1 = F.d := g.card_eq
    have h₂ : F.d + 1 = 1 + (m + 1) := hFd
    omega
  exact ⟨_, a, b, G, Stage.isSide_ofDiagram (M := N) hk hE, g, h⟩

/-- **A diagram of waves.**  On some admissible diagram of the manifold of the knot of a link with
`m + 1` components all generators are joined, and the greatest absolute degree of the hat homology
is `m / 2`. -/
theorem exists_stage_isGreatest_hasHat {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ A : Stage ({ carrier := Y, orientation := o.toOther } : Canon.ClosedOrientedManifold 3),
      IsSide A.side ∧ A.diagram.IsAdmissible ∧ IsGradedSet A.diagram univ ∧
        IsGreatest {r | HasHat δ A.diagram univ r} (m / 2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨C, a, b, G, hs, g, hq, hG, hpos, hlow, hup⟩ := exists_waves_of_isKnotification hK
  obtain ⟨-, hA, ⟨gr, hgr⟩, hzero⟩ := exists_hatSigned_eq_zero_of_waves g hq hG hpos hlow hup
  have ht : ∀ x, IsTorsionAt g.diagram x := fun x k ⟨φ, μ, nw, hμ, hn, hk⟩ => by
    obtain ⟨P, hP⟩ := exists_isDomain φ
    obtain rfl : (fun i => P (g.diagram.w i)) = nw :=
      funext fun i => ((hP _ (g.diagram.w_notMem i) _).1 (hn i)).symm
    exact hk.trans ((hgr hμ hP).symm.trans (sub_self _))
  obtain ⟨hj, htop⟩ := isGreatest_degree_of_waves hδ g hq hG hlow hup ht
  obtain ⟨B⟩ := Diag.nonempty_analyticData g.diagram
  obtain ⟨J, hJ, hJG, or, hor⟩ := hzero B (B.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i (IsPlusRegular B) (g.diagram.IsHatRegular 3)) (Bool.forall_bool.2
      ⟨B.holdsForGenericPath_isHatRegular hp hp', holdsForGenericPath_isPlusRegular B⟩))
  have hJ0 : g.diagram.hatDifferential J = 0 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring
    (Finsupp.ext fun y => by
      refine (hatDifferential_single_eq_intCast hA hp hp' or hJ (hJG false) x y).trans ?_
      rw [hor]
      exact Int.cast_zero)
  have hH : {r | HasHat δ g.diagram univ r} = range (δ g.diagram) := ext fun r => by
    rw [mem_ofPred_eq, hasHat_iff (E := g.diagram) hδ C.k_eq_one hA ht (fun _ => mem_univ _)
      (hJG true), hJ0, hasCycle_zero_iff]
  exact ⟨g.stage, hs, hA, isGradedSet_of_joined (fun x _ => ht x) fun x _ y _ => hj x y,
    hH ▸ htop⟩

/-- **A pointed diffeomorphism** from an admissible diagram whose generators all have one relative
degree keeps the absolute degrees of the hat homology. -/
theorem hasHat_univ_iff_of_isPointedDiffeomorphism {δ : PointedDegree} (hδ : IsMoveDegree δ)
    {P Q : PointedDiagram} (hk : P.k = 1) (hk' : Q.k = 1) (hP : P.IsAdmissible)
    (hg : IsGradedSet P univ) {e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    (he : P.IsPointedDiffeomorphism Q e) :
    Q.IsAdmissible ∧ IsGradedSet Q univ ∧ ∀ r, HasHat δ P univ r ↔ HasHat δ Q univ r := by
  have himg : IsImageSet (D := P) (D' := Q) e univ univ :=
    fun _ _ _ _ _ _ => iff_of_true trivial trivial
  have hQ := INV.isAdmissible_of_areDiffeomorphic (z := ∅) (z' := ∅) ⟨e, he, image_empty _⟩ hP
  have hg' := hg.of_isPointedDiffeomorphism he himg
  exact ⟨hQ, hg', fun r => hasHat_iff_of_areDegreeKeptEquivalentOn hδ hk hk'
    (fun x hx => hg.isTorsionAt hx) (fun x hx => hg'.isTorsionAt hx)
    (areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ hk e he (isClassClosed_univ P)
      (isClassClosed_univ Q) (hasDomainAntichain_of_isAdmissible hP _)
      (hasDomainAntichain_of_isAdmissible hQ _) himg hg)⟩

/-- Every admissible stage whose generators all have one relative degree lies under such a diagram,
with the same absolute degrees of the hat homology. -/
theorem exists_diagram_hasHat_iff {δ : PointedDegree} (hδ : IsMoveDegree δ)
    {A : Stage ({ carrier := Y, orientation := o.toOther } : Canon.ClosedOrientedManifold 3)}
    (hs : IsSide A.side) (hA : A.diagram.IsAdmissible) (hg : IsGradedSet A.diagram univ) :
    ∃ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1), (pointed D hd).IsAdmissible ∧
      IsGradedSet (pointed D hd) univ ∧
        ∀ r, HasHat δ A.diagram univ r ↔ HasHat δ (pointed D hd) univ r := by
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A hs
  have hd : 0 < D.genus + 1 - 1 := by
    have := hD.genus_pos
    omega
  obtain ⟨φ, hφ, -⟩ := hD.exists_pointedDiffeomorphism hs hd
  exact ⟨D, hd, hasHat_univ_iff_of_isPointedDiffeomorphism hδ A.k_eq_one rfl hA hg
    (isPointedDiffeomorphism_symm hφ)⟩

/-- When all generators of an admissible diagram have one relative degree, every torsion structure
has them all. -/
theorem spinGenerators_eq_univ_of_isGradedSet {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (ht : HasTorsionChernClass o t) {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    (hD : (pointed D hd).IsAdmissible) (hg : IsGradedSet (pointed D hd) univ) :
    D.spinGenerators t = univ := by
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨J, h, hne⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (FloerTheory.TorsionNonvanishing.hasNonzeroPlus D t ht (by omega)
      (FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus hD t))
  obtain ⟨x, hx⟩ := nonempty_of_ne_zero hne
  exact eq_univ_of_forall fun y => ((isClassClosed_spinGenerators hd t) x y
    (let ⟨_, ⟨φ, _⟩, _⟩ := hg x trivial y trivial; ⟨φ⟩)).1 hx

/-- **The highest degree.**  The manifold of the knot of a link with `m + 1` components has exactly
one torsion structure, and on every admissible diagram the greatest absolute degree of the hat
homology of this structure is `m / 2`. -/
theorem exists_isGreatest_hasHat {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ t : Manifold.VectorFieldClass (𝓡 3) Y, (∀ s, HasTorsionChernClass o s ↔ s = t) ∧
      ∀ (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1), (pointed D hd).IsAdmissible →
        IsGreatest {r | HasHat δ (pointed D hd) (D.spinGenerators t) r} (m / 2) := by
  obtain ⟨A, hs, hA, hg, htop⟩ := exists_stage_isGreatest_hasHat hδ hK
  obtain ⟨E, he, hE, hgE, hiff⟩ := exists_diagram_hasHat_iff hδ hs hA hg
  have := E.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨x, -⟩ := ((hiff _).1 htop.1).exists_eq rfl
  obtain ⟨t, hx, hxt⟩ := SpinClass.existsUnique_mem_spinGenerators E x
  have ht : HasTorsionChernClass o t :=
    Checks.TorsionGenerator.hasTorsionChernClass_of_isTorsionAt E he hx (hgE.isTorsionAt trivial)
  refine ⟨t, fun s => ⟨fun h => hxt s
    ((spinGenerators_eq_univ_of_isGradedSet h he hE hgE).ge trivial), fun h => h ▸ ht⟩,
    fun D hd hD => ?_⟩
  have hplus : ∀ {F : AnalyticDiagram o} (hf : 0 < F.genus + 1 - 1), (pointed F hf).IsAdmissible →
      F.IsAdmissibleFor .plus t :=
    fun _ h => FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus h t
  have key : ∀ r, HasHat δ A.diagram univ r ↔ HasHat δ (pointed D hd) (D.spinGenerators t) r :=
    fun r => (hiff r).trans (by
      rw [← spinGenerators_eq_univ_of_isGradedSet ht he hE hgE]
      exact hasHat_iff_of_areDegreeKeptEquivalentOn hδ rfl rfl
        (fun _ => (isGradedSet_spinGenerators ht E he).isTorsionAt)
        (fun _ => (isGradedSet_spinGenerators ht D hd).isTorsionAt)
        (areDegreeKeptEquivalentOn_spinGenerators hδ ht E D he hd (hplus he hE) (hplus hd hD)))
  exact (ext key : {r | HasHat δ A.diagram univ r} = _) ▸ htop

end FurtherNotions.KnotFloer

end
