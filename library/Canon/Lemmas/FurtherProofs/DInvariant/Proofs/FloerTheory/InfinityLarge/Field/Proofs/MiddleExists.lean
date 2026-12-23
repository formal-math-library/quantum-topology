import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SystemGauge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.LensSpace.Integral.Proofs.SurgerySystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.LensSpace.Integral.Proofs.WindingDiagOne
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.MiddleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.ThetaCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.FarAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.WindingMinusCounts

/-!
# The middle classes over every field at paths with any generic properties

Let neither the winding diagrams of a frame nor the diagram of its cores have periodic domains.
Then every generic property of the paths of the two diagrams is shared by two paths, as near the
complex structure as desired, at which, for every two systems of orientations and every field, each
middle class of the winding diagram has the folded homology of the diagram of the cores: the system
of the third pair that goes with the given one and one in which the distinguished point is a cycle
differs from any other by signs of the generators (Ozsváth and Szabó, *Holomorphic disks and knot
invariants*, Theorem 4.4, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.finrank_folded_eq_of_signs`: a change by signs
  keeps the dimensions.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_middle_signed`: the paths.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real ENNReal

open Set Function Filter Module HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open FarFloer.ContactIndependence (TriangleOrientation)

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory _root_.FloerTheory.InfinityLarge

open FurtherProofs.DInvariant

/-- **A change of counts by signs of the generators keeps the dimensions** of the range and the
kernel of the folded differential. -/
theorem finrank_folded_eq_of_signs {K G : Type*} [Field K] [Finite G] {c c' : G → G → ℤ → K}
    (s : G → ℤˣ) (hc : ∀ x y n, c' x y n = (((s x * s y : ℤˣ) : ℤ) : K) * c x y n) :
    finrank K (LinearMap.range (foldedDifferential c')) =
        finrank K (LinearMap.range (foldedDifferential c)) ∧
      finrank K (LinearMap.ker (foldedDifferential c')) =
        finrank K (LinearMap.ker (foldedDifferential c)) := by
  classical
  have := Fintype.ofFinite G
  let g : (G →₀ K) →ₗ[K] (G →₀ K) :=
    Finsupp.linearCombination K fun x => Finsupp.single x ((s x : ℤ) : K)
  have hg : ∀ v y, g v y = ((s y : ℤ) : K) * v y := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv, mul_add]
    | single x r => rcases eq_or_ne x y with rfl | h <;> simp [g, mul_comm, *]
  have hsq : ∀ y, ((s y : ℤ) : K) * ((s y : ℤ) : K) = 1 := fun y => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hgg : ∀ v, g (g v) = v := fun v => Finsupp.ext fun y => by
    rw [hg, hg, ← mul_assoc, hsq, one_mul]
  refine finrank_folded_eq_of_bijective (g := g)
    (Function.bijective_iff_has_inverse.2 ⟨g, hgg, hgg⟩)
    (Finsupp.lhom_ext fun x r => Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, hg, foldedDifferential_single_apply]
  rw [show g (Finsupp.single x r) = Finsupp.single x (((s x : ℤ) : K) * r) from by
    simp [g, mul_comm], foldedDifferential_single_apply, show (fun n => c' x y n) = fun n =>
      (((s x * s y : ℤˣ) : ℤ) : K) * c x y n from funext (hc x y), ← mul_finsum]
  push_cast
  linear_combination (((s x : ℤ) : K) * r * ∑ᶠ n, c x y n) * hsq y

/-- **Systems that differ by signs** of the generators give signed counts of discs that do. -/
theorem signedDiscs_eq_mul_of_signs {N : ℕ} {D : MultiDiagram N} {i j : Fin N}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {os os' : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (s : D.Generator i j → ℤˣ)
    (hs : ∀ (x y : D.Generator i j)
      (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      os'.diskSign P φ O = ((s x * s y : ℤˣ) : ℤ) * os.diskSign P φ O)
    (p : D.Surface) (x y : D.Generator i j) (n : ℤ) :
    TriangleLevels.signedDiscs os' P p x y n =
      ((s x * s y : ℤˣ) : ℤ) * TriangleLevels.signedDiscs os P p x y n := by
  unfold TriangleLevels.signedDiscs DiscLevels.weightCount
  rw [mul_finsum]
  exact finsum_congr fun t => hs x y _ _

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

/-- **The middle classes at `U = 1` over every field**, at paths with any generic properties and
for all systems of orientations of the two diagrams. -/
theorem exists_middle_signed {a b : ℕ}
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
    (hP₂ : (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).HoldsForGenericPath P₂)
    {N : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hN : N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d))) :
    ∃ J₁ J₂ : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      J₁ ∈ N ∧ J₂ ∈ N ∧ P₁ J₁ ∧ P₂ J₂ ∧
      ∀ (oab : CoherentOrientation {P : (F.tripleW a b).PathOn |
          (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
          (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1)))
        (oac : CoherentOrientation {P : (F.tripleW a b).PathOn |
          (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
          (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2))),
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
        ∀ (k : Type) [Field k],
          finrank k (LinearMap.range (foldedDifferential
              fun (x y : {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))}) n =>
                (TriangleLevels.signedDiscs oab J₁ F.wPoint x.1 y.1 n : k))) =
            finrank k (LinearMap.range (foldedDifferential
              fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
                (TriangleLevels.signedDiscs oac J₂ F.wPoint v v' n : k))) ∧
          finrank k (LinearMap.ker (foldedDifferential
              fun (x y : {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))}) n =>
                (TriangleLevels.signedDiscs oab J₁ F.wPoint x.1 y.1 n : k))) =
            finrank k (LinearMap.ker (foldedDifferential
              fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
                (TriangleLevels.signedDiscs oac J₂ F.wPoint v v' n : k))) := by
  obtain ⟨Q, K', circ, lo, hi, ch, q, hfar, hwQ, hzQ, hband⟩ := hfd
  have hHK : Disjoint F.halfBands K' := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hband j p (abs_le.2 hp.2) hxK
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Subsingleton (Fin (F.tripleW a b).k) := inferInstanceAs (Subsingleton (Fin 1))
  let D₂ := (F.tripleW a b).pair 0 2 h02
  have : Subsingleton (Fin D₂.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hR : BP.IsRigid D₂ (∅ : Finset D₂.Surface) :=
    ⟨fun _ _ => Finset.sum_empty, fun f hf _ => hnullK f hf⟩
  have hadmZ : ((F.tripleZ a b).pair 0 1 h01).IsAdmissible := fun _ hφ _ y hy =>
    hnullY _ hφ y hy.2
  -- one triangle beside each generator for families near the constant one
  have hcount := fun {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
      (Δ' : MultiAnalyticData (F.tripleAt a b hr hr0)) =>
    FarFloer.LensSpace.eventually_forall_ncard_diag F hW hadmZ Δ' hp hp'
      (Δ'.hasTriangleFredholm h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
      (Δ'.hasTriangleFredholmIndex h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
  obtain ⟨_, hd⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, hfamily⟩ := exists_nhds_forall_generic (hd 0 1).1 (hd 1 2).1
    (Q := fun L => ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j => F.winding a b j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 L x.1 y.1 v.1
          (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
    fun J hJ hlim L hL hLlim => by
      filter_upwards [hcount (r := -(1 / 4)) (by norm_num) (by norm_num) Δ J hJ hlim L hL hLlim,
        hcount (r := 1 / 4) (by norm_num) (by norm_num) (F.zData Δ hz) J hJ hlim L hL hLlim]
        with n hw hz' r hr hr0 σ k hσ hk hb x y v hx hy hv
      rcases hb with ⟨rfl, hka⟩ | ⟨rfl, hka⟩
      · exact hw σ k hσ hk (Or.inl ⟨rfl, hka⟩) x y v hx hy hv
      · exact hz' σ k hσ hk (Or.inr ⟨rfl, hka⟩) x y v hx hy hv
  obtain ⟨O₁₂, hO₁₂, P₁₂, hP₁₂, hθ⟩ := FarFloer.LensSpace.exists_thetaSystems F a b Δ
  -- the three paths near the complex structure
  obtain ⟨J₁, hJ₁O, hJ₁, hJ₁P⟩ := (Δ.pairData 0 1 h01).exists_generic_near_complexStructure
    ((Δ.pairData 0 1 h01).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![P₁, Δ.IsRegularPath 4 0 1 h01]) (by
        intro i
        fin_cases i
        exacts [hP₁, Δ.holdsForGenericPath_isRegularPath hp hp' h01])) (inter_mem hO hN)
  obtain ⟨J₂, hJ₂O, hJ₂, hJ₂P⟩ := (Δ.pairData 0 2 h02).exists_generic_near_complexStructure
    ((Δ.pairData 0 2 h02).holdsForGenericPath_forall (ι := Fin 2)
      (P := ![P₂, Δ.IsRegularPath 4 0 2 h02]) (by
        intro i
        fin_cases i
        exacts [hP₂, Δ.holdsForGenericPath_isRegularPath hp hp' h02])) (inter_mem hO hN)
  obtain ⟨J₃, hJ₃O, hJ₃, hJ₃P⟩ := (Δ.pairData 1 2 h12).exists_generic_near_complexStructure
    ((Δ.pairData 1 2 h12).holdsForGenericPath_forall (ι := Fin 3)
      (P := ![Δ.IsRegularPath 4 1 2 h12, P₁₂, fun J => CodeCells.CountsPolygons
        (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)) J]) (by
        intro i
        fin_cases i
        · exact Δ.holdsForGenericPath_isRegularPath hp hp' h12
        · exact hP₁₂
        · obtain ⟨G, h1, h2, hG⟩ := counts_in_nice_diagrams_polygonDomain
            (F.thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num))
            (Δ.pairData 1 2 h12) (F.isNiceDiagram_winding_core a b _ _)
          exact ⟨G, h1, h2, fun J hJ x y φ hw hi =>
            ⟨fun f hf hp => ((hG J hJ x y φ hw hi).1 f hf hp).2, (hG J hJ x y φ hw hi).2⟩⟩))
    (inter_mem hO hO₁₂)
  let J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn :=
    fun i j => if i = 0 then (if j = 1 then J₁ else J₂) else J₃
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm h01 h12 h02 hJ₁ hJ₃ hJ₂ hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex h01 h12 h02 hJ₁ hJ₃ hJ₂ hp hp' T
  obtain ⟨L, hK, hone⟩ := hfamily J₁ hJ₁O.1 J₃ hJ₃O.1 J₂ hJ₂O.1 hJ₁ hJ₃ hJ₂
    (Δ.IsRegularFamily 4 J 0 1 2) fun T hT => by
      obtain ⟨hex, G, hG, hGd, h⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
        h02 hJ₁ hJ₃ hJ₂ hp hp' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T) hfred T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨h L hL, T, hT, L.2⟩⟩
  refine ⟨J₁, J₂, hJ₁O.2, hJ₂O.2, hJ₁P 0, hJ₂P 0, fun oab oac => ?_⟩
  intro lab t l E hE k _
  -- the systems
  obtain ⟨obc, hcW, -⟩ := hθ _ hJ₃O.2 hJ₃ (hJ₃P 1)
  obtain ⟨oac₀, hsys⟩ := FarFloer.LensSpace.exists_surgerySystem F a b
    FarFloer.Signs.hasTamedTriangleSystems hnullY Δ oab obc
  obtain ⟨𝒦, G, h𝒦, ⟨o⟩⟩ := hsys J₁ J₃ J₂ hJ₁ hJ₃ hJ₂
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨N, e, he⟩ := Δ.exists_isStripTarget
  have : CompactSpace (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric
    (M := SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)
    (E := Fin (F.tripleW a b).d → ℂ)
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily ⟨0, one_pos⟩ h01 h12 h02 hp hp' (J := J)
    (hJ₁P 1) (hJ₃P 0) (hJ₂P 1) hindex hK g he le_rfl
  have hcnt := hasMinusCounts_of_regular Δ hp hp' (J := J) (hJ₁P 1) (hJ₃P 0) (hJ₂P 1) hfred
    hindex hK g he hcharts hnullY hnullK (t := t) hW (hJ₃P 2)
  obtain ⟨M₀, hM₀⟩ := D₂.exists_grading_of_periodic_null (⟨0, one_pos⟩ : Fin 1) hnullK
  have hlab : ∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.winding a b)) x.1 y.1) → lab y = lab x := fun x y ⟨φ⟩ =>
    surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
      hW.apply_one hHw.isLift hHw.add_two_pi (fun j => by
        simp only [windingDegree]
        split_ifs
        · rw [Int.cast_neg, neg_eq_zero]
          exact_mod_cast ZMod.natCast_self (a + b + 1)
        · exact Int.cast_zero) φ
  have hmiddle := finrank_signed_middle_class Δ hz hp hp' (J := J) (hJ₁P 1) (hJ₃P 0) (hJ₂P 1) hK o
    (h𝒦 T L hfam) hW hcnt (signedDiscs_theta_eq_zero Δ obc J₃ hcnt.finite_discs.2.1
      hcnt.nonneg_discs.2.1 hcW) hnullY hone hfar hHK hwQ hzQ (isAdmissibleDiagram_far hnullK)
    (lab := lab) hlab E hE hM₀ k
  -- any other system of the pair of the cores differs by signs
  obtain ⟨s, hs⟩ := FarFloer.LensSpace.exists_signs_diskSign_eq
    (A := Δ.pairData 0 2 h02) rfl hR oac₀ oac
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) := D₂.finite_generator
  have hgauge := finrank_folded_eq_of_signs (K := k)
    (c := fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
      (TriangleLevels.signedDiscs (D := F.tripleW a b) (a := 0) (b := 2) oac₀ J₂ F.wPoint
        v v' n : k))
    (c' := fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
      (TriangleLevels.signedDiscs (D := F.tripleW a b) (a := 0) (b := 2) oac J₂ F.wPoint
        v v' n : k))
    s fun v v' n => by
      rw [← Int.cast_mul]
      exact congrArg (Int.cast : ℤ → k) (signedDiscs_eq_mul_of_signs (D := F.tripleW a b)
        (i := 0) (j := 2) s (hs J₂) F.wPoint v v' n)
  exact ⟨hmiddle.1.trans hgauge.1.symm, hmiddle.2.trans hgauge.2.symm⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
