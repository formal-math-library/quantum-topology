/-
Discs of a path and of its image on a nearby surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Setting
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular

/-!
# Discs are carried to nearby surfaces

The diffeomorphism `Φ a` of a trivialised family carries the discs of a path to those of the carried
path, in the classes that the map of the surfaces gives, and regular discs to regular ones.  For a
path of the data a class all of whose non-constant discs are regular is cut out transversally.

## Main results

* `FurtherTheory.FloerNaturality.exists_mem_moduliSpace_of_carried`: every disc of the carried path
  is the image of a disc.
* `FurtherTheory.FloerNaturality.isTransverseClass_of_isRegularDisc`: the moduli space of one class.
-/

open scoped Manifold ContDiff ENNReal
open Set Function Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.SymFamily FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **A class with regular discs is cut out transversally**, constant discs included. -/
theorem isTransverseClass_of_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J φ := by
  intro u hu
  have hu' := hu
  obtain ⟨-, hw, hφ, hol⟩ := hu
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hw hol
  subst hφ
  refine Transverse.exists_transverse_stripRep hp hp' hJ.1 hw hol hsm hends ?_
    fun h => TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) ⟨J, hJ⟩
  by_cases hne : ∃ c c', u c ≠ u c'
  · exact hreg u hu' hne
  -- what is left is the constant disc at a generator, a member of the constant family of paths
  simp only [not_exists, not_not] at hne
  have hux : ∀ c, u c = x.1 := fun c =>
    (hne c StripPath.bottomPoint).trans (hw.1 StripPath.bottomPoint rfl)
  obtain rfl : y = x := Subtype.ext ((hw.2.1 StripPath.topPoint rfl).symm.trans (hux _))
  rw [show u = ContinuousMap.const _ y.1 from ContinuousMap.ext hux]
  have hconst : Continuation.IsPathJoining (fun _ : ℝ => J) J J 0 :=
    ⟨fun _ => hJ.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1).2 x₀).comp
        contDiff_snd.contDiffOn fun _ hb => hb.2⟩
  exact Continuation.isRegularMember_const A.toNearlySymmetricData hp hp' hconst (fun _ => hJ) y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {r : ℝ}

/-- **Discs of the carried path.**  Every disc of the image of the path `J` on a nearby surface is
the image of a disc of `J`, in the image of its class, and it is regular if that disc is. -/
theorem exists_mem_moduliSpace_of_carried (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal) (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r)
    (hh : IsOrientationPreservingOn (h a) univ) {x y : D.Generator}
    {φ' : Cls (D.pushforward (h a) hh).lower (D.pushforward (h a) hh).upper
      (D.pushGenerator (h a) hh x) (D.pushGenerator (h a) hh y)}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (R a) D.d)}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (pullbackPath (Φ a).symm J)
      (torus (range ∘ (D.pushforward (h a) hh).lower))
      (torus (range ∘ (D.pushforward (h a) hh).upper)) (D.pushGenerator (h a) hh x).1
      (D.pushGenerator (h a) hh y).1 φ') :
    ∃ φ, D.pushClass (h a) hh x.1 y.1 φ = φ' ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∀ c, Φ a (u c) = u' c) ∧
          (TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u →
            TR.IsRegularDisc p (pullbackPath (Φ a).symm J)
              (torus (range ∘ (D.pushforward (h a) hh).lower))
              (torus (range ∘ (D.pushforward (h a) hh).upper)) (D.pushGenerator (h a) hh x).1
              (D.pushGenerator (h a) hh y).1 u') := by
  obtain ⟨hac, hw', hφ', hol'⟩ := hu'
  subst hφ'
  set σ := symmetricHomeomorph (d := D.d) (h a) with hσ
  have hoff : ∀ z ∉ W, Φ a z = σ z := fun z hz => by
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective z
    exact (hF.apply_of_notMem _ (hr ha) q hz).trans (symmetricMap_mk _ q).symm
  have hdisj : ∀ {c : Fin D.d → Circle → D.Surface},
      torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      Disjoint (torus (range ∘ c)) W := fun hc => disjoint_left.2 fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) (hc hs)
  have hiff : ∀ {c : Fin D.d → Circle → D.Surface},
      torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) →
      ∀ z, Φ a z ∈ torus (range ∘ fun i => h a ∘ c i) ↔ z ∈ torus (range ∘ c) := by
    refine fun {c} hc z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have h1 := D.mapsTo_push_symm (h a) c hz
      have h2 : Φ a (σ.symm (Φ a z)) = Φ a z :=
        (hoff _ (disjoint_left.1 (hdisj hc) h1)).trans (σ.apply_symm_apply _)
      exact (Φ a).injective h2 ▸ h1
    · rw [hoff z (disjoint_left.1 (hdisj hc) hz)]
      exact D.mapsTo_push (h a) c hz
  have hl := hiff (c := D.lower) subset_union_left
  have hu := hiff (c := D.upper) subset_union_right
  have hpt : ∀ z : D.Generator, Φ a z.1 = (D.pushGenerator (h a) hh z).1 := fun z =>
    hoff z.1 (disjoint_left.1 (hdisj subset_union_left) z.2.1)
  have hint := intertwines_pullbackPath (Φ a).symm J
  set u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ((Φ a).symm.toHomeomorph : C(_, _)).comp u' with hudef
  have huΦ : ∀ c, Φ a (u c) = u' c := fun c => (Φ a).apply_symm_apply (u' c)
  have hinj : Injective ⇑(Φ a) := (Φ a).injective
  have hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u :=
    ⟨fun z hz => hinj (((huΦ z).trans (hw'.1 z hz)).trans (hpt x).symm),
      fun z hz => hinj (((huΦ z).trans (hw'.2.1 z hz)).trans (hpt y).symm),
      fun z hz hre => (hl _).1 ((huΦ z).symm ▸ hw'.2.2.1 z hz hre),
      fun z hz hre => (hu _).1 ((huΦ z).symm ▸ hw'.2.2.2 z hz hre)⟩
  obtain ⟨w, hwc, hwW, hhom⟩ := hF.exists_homotopicWith_comparisonMap hr ha
    (hdisj subset_union_left) (hdisj subset_union_right) hw
  refine ⟨Quot.mk _ ⟨u, hw⟩, ?_, u, ⟨isAlmostComplexPath_of_intertwines hint hac, hw, rfl,
    isHolomorphicDisk_comp hint hol'⟩, huΦ, fun hreg => ?_⟩
  · rw [show (Quot.mk _ ⟨u, hw⟩ : Cls D.lower D.upper x y) = Quot.mk _ ⟨w, hwW⟩ from
      Quot.sound hhom]
    refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => ?_))
    show σ (w z) = u' z
    rw [hwc z]
    exact (map_comparisonMap a (u z)).trans (huΦ z)
  · have hfin := TR.IsRegularDisc.comp_diffeomorph (Ψ := Φ a) hreg hint.symm hl hu
    rw [hpt x, hpt y] at hfin
    exact (ContinuousMap.ext huΦ : ((Φ a).toHomeomorph : C(_, _)).comp u = u') ▸ hfin

end FurtherTheory.FloerNaturality
