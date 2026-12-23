/-
The discs off the basepoint keep their signs on the model of a stretched stabilisation.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericNeck
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PlainNeckSigns

/-!
# Signs on stretched stabilisations

A disc in the region of the basepoint is replaced by a short neck with the torus of a
stabilisation at its end. For every short neck the discs off the basepoint of the diagram and of
the model correspond, with the same domains on the old surface, and one pair of systems of
orientations gives corresponding discs the same signs.

## Main definitions

* `FurtherProofs.ContactClass.HasNeckSigns`: the model of a neck has the signs of the diagram.

## Main results

* `FurtherProofs.ContactClass.eventually_hasNeckSigns`: the models of short necks have them.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Placement
open Supplements.ContactIndependence (OrientsImages)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  (hd : 0 < D.genus + 1 - 1)

section Neck

variable (J) {z : OpenPartialHomeomorph D.Surface ℂ}
  (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
  (hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
  {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))

/-- Adding the crossing of the new circles to the tuples of the diagram. -/
abbrev neckCrossing : D.SymProduct → SymmetricProductSpace (neckModel hd hzm hz hdisj hε).Surface
    (neckModel hd hzm hz hdisj hε).d :=
  addCrossing (D := pointed D hd) (neckCoordinates_target hzm hz hε)
    (disjoint_neckCoordinates hd hzm hz hdisj hε)

/-- The model of a neck *has the signs of the diagram*: its path is a path of some data, the discs
off the basepoint correspond, with the same domains on the old surface, and some pair of systems of
orientations, one induced by the other, gives corresponding discs the same signs. -/
def HasNeckSigns : Prop :=
  (∃ A : AnalyticData (neckModel hd hzm hz hdisj hε), A.IsPath (neckPath J hd hzm hz hdisj hε)) ∧
    ∃ (o : TamedOrientations (pointed D hd))
      (o' : TamedOrientations (neckModel hd hzm hz hdisj hε)),
      OrientsImages (neckCrossing hd hzm hz hdisj hε) (complexStructurePath _)
          (complexStructurePath _) o o' ∧ ∀ x y : D.Generator,
        ∃ e : levelOrbits (pointed D hd) (0 : Fin 1) J x y 0 ≃
            levelOrbits (neckModel hd hzm hz hdisj hε) (0 : Fin 1) (neckPath J hd hzm hz hdisj hε)
              (neckGenerator hd hzm hz hdisj hε x) (neckGenerator hd hzm hz hdisj hε y) 0,
          ∀ (O : levelOrbits (pointed D hd) (0 : Fin 1) J x y 0)
            (φ : Degeneration.Cls D.lower D.upper x y)
            (ψ : Degeneration.Cls (neckModel hd hzm hz hdisj hε).lower
              (neckModel hd hzm hz hdisj hε).upper (neckGenerator hd hzm hz hdisj hε x)
              (neckGenerator hd hzm hz hdisj hε y)),
            O.1 ∈ Degeneration.Orbits D.lower D.upper J φ →
            (e O).1 ∈ Degeneration.Orbits (neckModel hd hzm hz hdisj hε).lower
              (neckModel hd hzm hz hdisj hε).upper (neckPath J hd hzm hz hdisj hε) ψ →
            o'.diskSign (x := neckGenerator hd hzm hz hdisj hε x)
                (y := neckGenerator hd hzm hz hdisj hε y) (neckPath J hd hzm hz hdisj hε) ψ
                (e O).1 =
              o.diskSign (x := x) (y := y) J φ O.1 ∧
              ∀ (f : D.Surface → ℤ) (g : (neckModel hd hzm hz hdisj hε).Surface → ℤ),
                FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
                FloerAnalysis.IsDomain (range ∘ (neckModel hd hzm hz hdisj hε).lower)
                  (range ∘ (neckModel hd hzm hz hdisj hε).upper) ψ g →
                ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
                  p ∈ (oldMap (neckCoordinates hzm hz hε)).source →
                    g (oldMap (neckCoordinates hzm hz hε) p) = f p

end Neck

/-- **The models of short necks have the signs of the diagram**, at a disc in the region of the
basepoint. -/
theorem eventually_hasNeckSigns (hJ : IsRegular D hd J)
    {z : OpenPartialHomeomorph D.Surface ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hdisj : Disjoint (z.symm '' closedBall 0 1)
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
    (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
      (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
    (hreg : z.symm 0 ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
      D.basepoint) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hε : ε ∈ Ioc (0 : ℝ) (1 / 16), HasNeckSigns J hd hzm hz hdisj hε := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h16 : (1 / 16 : ℝ) ∈ Ioc (0 : ℝ) (1 / 16) := ⟨by norm_num, le_rfl⟩
  have hsub := neckCoordinates_source_subset hzm hz h16
  obtain ⟨S, l₁, hl₁, hp, -⟩ := exists_stabSetup_of_point (D := pointed D hd) (A := data D hd)
    hJ (neckCoordinates hzm hz h16) (neckCoordinates_target hzm hz h16)
    (disjoint_neckCoordinates hd hzm hz hdisj h16) (i₀ := (0 : Fin 1)) hreg
    (fun x ⟨a, ha, haU⟩ => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      exact hnear p ⟨k, hsub haU⟩) ∅ (by simp)
  have hχI : ∀ e, modelCutoff e ∈ Icc (0 : ℝ) 1 :=
    fun e => FloerTheory.StageEdges.radiusStep_mem_Icc _
  have hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), modelCutoff e = 0 :=
    fun e he => modelCutoff_eq_zero he
  have hχ1 : ∀ e ∈ crossNbhd (3 / 2), modelCutoff e = 1 := fun e he => modelCutoff_eq_one fun hs =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hs he
  obtain ⟨B, K, hev⟩ := exists_gluedPlainModel S contMDiff_modelCutoff hχI hχ0 hχ1
  have hl0 := hl₁.pos
  have ht : Tendsto (fun ε : ℝ => (ε / (1 / 16) / l₁) ^ (1 / 20 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' ?_ _ _ ?_).mono_left nhdsWithin_le_nhds, ?_⟩
    · exact (by fun_prop : Continuous fun ε : ℝ => ε / (1 / 16) / l₁).rpow_const
        fun _ => Or.inr (by norm_num)
    · simp
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Real.rpow_pos_of_pos (div_pos (div_pos hε (by norm_num)) hl0) _
  filter_upwards [ht.eventually hev,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 16 * l₁ by positivity)] with ε h1 h2
  have hl1 := hl₁.le_one
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 16) := ⟨h2.1, by linarith [h2.2]⟩
  have hs := isShrunkCoordinate_div (isShrunkCoordinate_neckCoordinates hzm hz hε h16 hε.2) hl₁ (by
    rw [div_le_iff₀ (by norm_num)]
    linarith [h2.2])
  have hpow : ((ε / (1 / 16) / l₁) ^ (1 / 20 : ℝ)) ^ 20 = ε / (1 / 16) / l₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos (div_pos hε.1 (by norm_num)) hl0).le]
    norm_num
  obtain ⟨β, A', Θ, hM, hG⟩ := h1 _ (neckCoordinates_target hzm hz hε)
    (disjoint_neckCoordinates hd hzm hz hdisj hε) (hpow.symm ▸ hs) hp.symm
  exact ⟨hε, ⟨A', hM.isPath⟩,
    exists_levelOrbits_diskSign contMDiff_modelCutoff hχI hχ0 hχ1 rfl (0 : Fin 1) hM hG⟩

end FurtherProofs.ContactClass

end
