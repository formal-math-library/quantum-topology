/-
The class of an open book with trivial monodromy is not zero.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FloerAnalysis.ISO.CornerBands
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.ContactStep

/-!
# The class of an open book with trivial monodromy

If the monodromy of an open book is trivial, the circles of its contact diagram are graphs in
disjoint bands, which cross twice in each band.  The differential of such a diagram is zero, so the
distinguished generator is not null-homologous.

## Main results

* `FurtherProofs.ContactClass.IsContactPair.hasNonzeroClass_of_graphs`.
-/

open Set Filter Function HeegaardFloer FloerAnalysis Manifold3
open FloerAnalysis.Isotopy (IsBand IsPositiveAt IsTwoCrossing)
open FarFloer.Signs (toBasedData)
open KnotFloer.SurgeryFormula (analyticDiagramOfData)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A lower circle that climbs and falls crosses a level twice. -/
theorem isTwoCrossing_level {κ : ℝ} (hκ : κ ∈ Ioo (1 / 8 : ℝ) (1 / 4)) :
    IsTwoCrossing (fun t => κ - -Real.cos t / 2) (-crossAngle κ 0 0) (crossAngle κ 0 0) := by
  obtain ⟨h1, h2⟩ := crossAngle_spec (ε := 0) (k := 0) hκ ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  set τ := crossAngle κ 0 0
  have hc : Real.cos τ = -(2 * κ) := by linarith
  have hd : ∀ t, deriv (fun t => κ - -Real.cos t / 2) t = -Real.sin t / 2 := fun t => by
    exact (((Real.hasDerivAt_cos t).neg.div_const 2).const_sub κ).deriv.trans (by ring)
  have hs := Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2
  refine ⟨by fun_prop, fun t => by simp, by linarith [h1.1], by linarith [h1.2], ?_, ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [Real.cos_neg, hc]
    ring
  · rw [hc]
    ring
  · rw [hd, Real.sin_neg]
    linarith
  · rw [hd]
    linarith
  · have : Real.cos τ < Real.cos |t| := Real.strictAntiOn_cos ⟨abs_nonneg t, (abs_lt.2 ht).le.trans
      h1.2.le⟩ ⟨h1.1.le, h1.2.le⟩ (abs_lt.2 ht)
    rw [Real.cos_abs] at this
    linarith
  · have : Real.cos t < Real.cos τ := by
      rcases le_total t π with hle | hle
      · exact Real.strictAntiOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h1.1.le.trans ht.1.le, hle⟩ ht.1
      · rw [← Real.cos_two_pi_sub t]
        exact Real.strictAntiOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨by linarith [ht.2, h1.1], by linarith⟩
          (by linarith [ht.2])
    linarith

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The differential of a complex with one generator does not reach it. -/
private theorem notMem_range_of_subsingleton {X : Type*} [Subsingleton X] {x : X}
    {D : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} (h : D (Finsupp.single x 1) = 0) :
    Finsupp.single x 1 ∉ LinearMap.range D := by
  rintro ⟨v, hv⟩
  have hv' : v = v x • Finsupp.single x 1 := by
    ext y
    obtain rfl := Subsingleton.elim x y
    simp
  rw [hv', map_smul, h, smul_zero, eq_comm, Finsupp.single_eq_zero] at hv
  exact one_ne_zero hv

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {κ : ℝ} {z : S} {θ : S → M}
  {H₁ H₂ : Set M}

/-- **Trivial monodromy gives a non-zero class.** -/
theorem IsContactPair.hasNonzeroClass_of_graphs
    (hb : IsContactPair o α θ H₁ H₂ a (levelCircles G κ) z fun i => G i (crossAngle κ 0 0, κ))
    (hκ : κ ∈ Ioo (1 / 8 : ℝ) (1 / 4)) (hG : ∀ i, IsBand (G i)) (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hdis : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j)
    (hz : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z)
    (ha : ∀ i t, a i (Circle.exp t) = G i (t, -Real.cos t / 2)) (hone : HasOneClass o α) :
    HasNonzeroClass o α := by
  have hcs := hb.isDiagram.complexStructure
  have : CompactSpace S := (hcs.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hcs.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hcs.range_eq)).symm).compactSpace
  obtain ⟨haf, hbf, hab⟩ := DiagramClasses.isCurveFamily_and_crosses hb.isDiagram (a := a)
    (b := levelCircles G κ) fun _ _ => ⟨rfl, rfl⟩
  have hw := DiagramClasses.basepoint_notMem hb.isDiagram (a := a)
    (b := levelCircles G κ) (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => z) (fun _ => rfl) 0
  obtain ⟨V, U, η, hzV, hmeet, hU, hJ⟩ := Diag.exists_analyticData haf hbf hab (finite_singleton z)
    (disjoint_singleton_left.2 fun hm => by
      obtain ⟨i, hm | hm⟩ := mem_iUnion.1 hm
      exacts [(hw i).1 hm, (hw i).2 hm])
  have hzV : z ∈ V := hzV rfl
  -- the distinguished generator
  obtain ⟨-, h2⟩ := crossAngle_spec (ε := 0) (k := 0) hκ ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hlev : ∀ i t, levelCircles G κ i (Circle.exp t) = G i (t, κ) := fun i =>
    Manifold.circleDescent_exp ((hG i).periodic_graph (h := fun _ => κ) fun _ => rfl)
  have hx : SymmetricProductSpace.mk (fun i => G i (crossAngle κ 0 0, κ)) ∈
      torus (range ∘ a) ∩ torus (range ∘ levelCircles G κ) := by
    refine ⟨⟨_, fun i => ⟨Circle.exp (crossAngle κ 0 0), ?_⟩, rfl⟩, ⟨_, fun i => ⟨_, hlev i _⟩,
      rfl⟩⟩
    rw [ha]
    congr 2
    linarith
  have hD := hb.isContactDiagram hJ hmeet hzV hU hx
  let D := analyticDiagramOfData hb.isDiagram hb.sphere_eq_const hJ hmeet hzV hU
  rcases Nat.eq_zero_or_pos d with hd | hd
  · obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
    refine hone.hasNonzeroClass hD hJ fun h => ?_
    have : Subsingleton ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
        torus.model SymmetricProductSpace.mk (range ∘ D.upper)) :=
      ⟨fun p q => Subtype.ext (by
        obtain ⟨_, ⟨p, -, rfl⟩, -⟩ := p
        obtain ⟨_, ⟨q, -, rfl⟩, -⟩ := q
        exact congrArg SymmetricProductSpace.mk (funext fun k => (Fin.cast hd k).elim0))⟩
    have := AnalyticBridge.finite_generator D
    have h := (FloerTheory.BoundaryGenerators.isBoundaryGenerator_iff_hatFloerDifferential
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J ⟨_, hx⟩).1 h
    exact notMem_range_of_subsingleton h.1 h.2
  · let P := pairDiagram hd hb.isDiagram
    have hfam : Isotopy.IsBandFamily (range P.w) G := ⟨hG, hdis, fun i p hp => by
      rintro ⟨_, e⟩
      exact hz i p hp e.symm⟩
    have hrange : ∀ (c : Circle → S) (γ : ℝ → S), (∀ t, c (Circle.exp t) = γ t) →
        range c = range γ := fun c γ h => by
      rw [← funext h]
      exact (Circle.exp_surjective.range_comp c).symm
    have hlow : ∀ i, range (P.lower i) = range fun t => G i (t, -Real.cos t / 2) := fun i =>
      hrange (a i) _ (ha i)
    have hup : ∀ i, range (P.upper i) = range fun t => G i (t, κ) := fun i =>
      hrange (levelCircles G κ i) _ (hlev i)
    obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_corner (D := P) hfam hpos
      (f := fun _ t => -Real.cos t / 2) (g := fun _ _ => κ) (fun _ => by fun_prop)
      (fun _ => contDiff_const) (fun _ t => by simp) (fun _ _ => rfl) (fun _ t => by
        rw [abs_div, abs_neg, abs_two]
        linarith [Real.abs_cos_le_one t])
      (fun _ _ => abs_lt.2 ⟨by linarith [hκ.1], by linarith [hκ.2]⟩)
      (fun _ => isTwoCrossing_level hκ) hlow hup
    obtain ⟨R, -⟩ := hG'.exists_pairRealisation
    have hnice := R.isNiceDiagram
    let E := AnalyticBridge.data D hd
    obtain ⟨W, hW, hWd, hWP⟩ := counts_in_nice_diagrams_polygonDomain P E hnice
    have hzero : E.HoldsForGenericPath fun K => P.hatDifferential K = 0 :=
      hG'.holdsForGenericPath_eq_zero
        (fun _ _ _ _ hf hw hi hpos => Cells.isEmptyPolygon_of_index_one hnice hf hpos
          ((hf.isWFree_iff P.w_notMem).1 hw) (P.maslovIndex_eq_measures _ _ hi hf))
        ⟨W, hW, hWd, fun K hK a b φ hw hμ =>
          ⟨fun f hf hp => ((hWP K hK a b φ hw hμ).1 f hf hp).2, (hWP K hK a b φ hw hμ).2⟩⟩
    obtain ⟨O, hO, hgen⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D hd
      (holdsForGenericPath_mem_genericPaths D)
    have hgen : (toBasedData E).HoldsForGenericPath fun J => J ∈ O → J ∈ GenericPaths D := hgen
    obtain ⟨J, hJO, -, hJ, h0⟩ :=
      (toBasedData E).toNearlySymmetricData.exists_generic_near_complexStructure
        (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and hgen hzero) hO
    refine hone.hasNonzeroClass hD (hJ hJO) fun h => ?_
    obtain ⟨v, hv⟩ := (isBoundaryGenerator_iff_mem_range hD (hJ hJO)).1 h
    have h0 : P.hatDifferential J v = 0 := by rw [h0]; rfl
    exact one_ne_zero (Finsupp.single_eq_zero.1 (hv.symm.trans h0))

end FurtherProofs.ContactClass

end
