import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.FarAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.MiddleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.OddFamilies
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.WindingLargePlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.WindingMinusCounts

/-!
# The middle classes have the folded homology of the manifold

Let neither the winding diagrams of a frame nor the diagram of its cores have periodic domains, as
when the surgeries and the manifold are rational homology spheres.  Then every generic property of
the paths of the two diagrams is shared by two paths at which each middle class of the winding
diagram has the folded homology of the diagram of the cores.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_middle_folded`: the paths.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

/-- **The middle classes at `U = 1`**, at paths with any generic properties. -/
theorem exists_middle_folded {a b : ℕ}
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hnullY : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
      (range fun _ : Fin 1 => F.wPoint) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet F.core, f q = 0)
    {Hw : Fin d → ℝ → ℝ} (hHw : F.IsWindingLifts a b M Hw)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    {P₁ P₂ : (F.tripleW a b).PathOn → Prop}
    (hP₁ : (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).HoldsForGenericPath P₁)
    (hP₂ : (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).HoldsForGenericPath P₂) :
    ∃ J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      P₁ J₁ ∧ P₂ J₂ ∧
      let lab := fun x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      ∀ (t : ℤ) (l : ZMod (a + b + 1))
        (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
          {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))}),
        (∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
          v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
          t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
          (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
            (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        Nonempty (differentialHomology
            (foldedDifferential fun x y : {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))} =>
              levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
                F.wPoint J₁ x.1.1 y.1.1) ≃ₗ[ZMod 2]
          differentialHomology (foldedDifferential
            fun v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
              levelCount SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
                J₂ v.1 v'.1)) := by
  obtain ⟨Q, K', circ, lo, hi, ch, q, hfar, hwQ, hzQ, hband⟩ := hfd
  have hHK : Disjoint F.halfBands K' := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hband j p (abs_le.2 hp.2) hxK
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Subsingleton (Fin (F.tripleW a b).k) := inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Fin ((F.tripleW a b).pair 0 2 h02).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hadmZ : ((F.tripleZ a b).pair 0 1 h01).IsAdmissible := fun _ hφ _ y hy =>
    hnullY _ hφ y hy.2
  obtain ⟨O, hO, hfamily⟩ := exists_nhds_oddTriangles hW hadmZ Δ hz
  -- the three paths near the complex structure
  obtain ⟨J₁, hJ₁O, hJ₁, hJ₁P⟩ := (Δ.pairData 0 1 h01).exists_generic_near_complexStructure
    ((Δ.pairData 0 1 h01).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![P₁, Δ.IsRegularPath 3 0 1 h01]) (by
        intro i
        fin_cases i
        exacts [hP₁, Δ.holdsForGenericPath_isRegularPath h3 h3' h01])) hO
  obtain ⟨J₂, hJ₂O, hJ₂, hJ₂P⟩ := (Δ.pairData 0 2 h02).exists_generic_near_complexStructure
    ((Δ.pairData 0 2 h02).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![P₂, Δ.IsRegularPath 3 0 2 h02]) (by
        intro i
        fin_cases i
        exacts [hP₂, Δ.holdsForGenericPath_isRegularPath h3 h3' h02])) hO
  obtain ⟨J₃, hJ₃O, hJ₃, hJ₃P⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    ((Δ.pairData 1 2 h12).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![Δ.IsRegularPath 3 1 2 h12, fun J => CodeCells.CountsPolygons
        (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)) J]) (by
        intro i
        fin_cases i
        · exact Δ.holdsForGenericPath_isRegularPath h3 h3' h12
        · obtain ⟨G, h1, h2, hG⟩ := counts_in_nice_diagrams_polygonDomain
            (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num))
            (Δ.pairData 1 2 h12) (F.isNiceDiagram_winding_core a b _ _)
          exact ⟨G, h1, h2, fun J hJ x y φ hw hi =>
            ⟨fun f hf hp => ((hG J hJ x y φ hw hi).1 f hf hp).2, (hG J hJ x y φ hw hi).2⟩⟩))
    hO
  let J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn :=
    fun i j => if i = 0 then (if j = 1 then J₁ else J₂) else J₃
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm h01 h12 h02 hJ₁ hJ₃ hJ₂ h3 h3' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex h01 h12 h02 hJ₁ hJ₃ hJ₂ h3 h3' T
  obtain ⟨L, hK, hoW, hoZ⟩ := hfamily J₁ hJ₁O J₃ hJ₃O J₂ hJ₂O hJ₁ hJ₃ hJ₂
    (Δ.IsRegularFamily 3 J 0 1 2) fun T hT => by
      obtain ⟨hex, G, hG, hGd, h⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
        h02 hJ₁ hJ₃ hJ₂ h3 h3' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T) hfred T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨h L hL, T, hT, L.2⟩⟩
  refine ⟨J₁, J₂, hJ₁P 0, hJ₂P 0, fun t l E hE => ?_⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  have : CompactSpace (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric
    (M := SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)
    (E := Fin (F.tripleW a b).d → ℂ)
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily ⟨0, one_pos⟩ h01 h12 h02 h3 h3' (J := J)
    (hJ₁P 1) (hJ₃P 0) (hJ₂P 1) hindex hK g he le_rfl
  have hcnt := hasMinusCounts_of_regular Δ h3 h3' (J := J) (hJ₁P 1) (hJ₃P 0) (hJ₂P 1) hfred
    hindex hK g he hcharts hnullY hnullK (t := t) hW (hJ₃P 1)
  obtain ⟨M₀, hM₀⟩ := ((F.tripleW a b).pair 0 2 h02).exists_grading_of_periodic_null
    (⟨0, one_pos⟩ : Fin 1) hnullK
  exact nonempty_equiv_folded_middle_class Δ hz (J := J) hfam hW hcnt hnullY hoW hoZ hfar hHK
    hwQ hzQ (isAdmissibleDiagram_far hnullK)
    (lab := fun x => surgeryLabel (a + b + 1) (F.winding a b) Hw x.1)
    (surgeryLabel_eq_of_minusDifferential_ne_zero hW hHw J₁) E hE hM₀

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
