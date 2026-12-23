/-
The resolutions of a diagram are vertices of a cube which has the official complex.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.BaseClock
import Canon.Lemmas.FurtherProofs.SingularCube.CopiedComplex
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ClockSpeed
import Canon.Lemmas.FurtherProofs.SingularCube.Necks
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialFamilies
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.WallSweeps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Angles

/-!
# The official complex of a cube of resolutions

The links of a cube of resolutions are vertices of a cube of links whose changes take place at free
times.  These changes make one complex with exact lines, and its differentials and maps between the
resolutions are the official ones.

## Main result

* `FurtherProofs.SingularCube.exists_isComplexOf`: **this complex.**
-/

open scoped Manifold Quaternion ContDiff Topology
open Function Manifold Metric Set
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (ResolutionCubeData)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism SkeinTriangle

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P : Diagram.PD} {o : P.Orientation}

/-- **The official complex of a cube of resolutions**: the resolutions are vertices of a cube of
links which has a complex of all changes with the official maps. -/
theorem exists_isComplexOf (X : ResolutionCubeData P o) :
    ∃ Z₀ Z : SaddleCube P.numCrossings, Z₀.IsCubeOf X.link X.chart (X.ball 0) ∧
      (∀ v, (Z.link v).link.carrier = (Z₀.link v).link.carrier ∧
        (Z.link v).arc '' Icc 0 1 = (Z₀.link v).arc '' Icc 0 1) ∧
      Z.ShowsResolutions P id id ∧
      ∀ {V : Set S3}, IsOpen V → (∀ v, (Z.link v).arc '' Icc 0 1 ⊆ V) →
        ∃ R : Z.Realization 5, R.ground.core ⊆ V ∧ R.HasModels ∧
          (Nonempty (R.vertex 0).Generator →
            ∃ f c m, R.IsComplexOf X f c m ∧ AreOfficialMaps X m) := by
  obtain ⟨h, ι, U, f, Q, hQ⟩ := exists_isAngular
  obtain ⟨Z, hZ, hZP, hR⟩ := exists_hasMetrics X Q
  obtain ⟨Z₀, hZ₀, -⟩ := exists_isCubeOf X.isDirectedCube.1 (fun v i => (X.link_standard v i).trans
    (congrArg (X.chart i '' ·) (Set.ext fun p =>
      (InstantonFloer.CubeExample.mem_image_innerArcs (v i) p).symm))) (X.ball 0)
    (X.ball_disjoint 0)
  refine ⟨Z₀, Z, hZ₀, fun v => ⟨?_, (hZ.image_arc v).trans (hZ₀.image_arc v).symm⟩, hZP,
    fun {V} hV hXV => ?_⟩
  · rw [hZ.carrier_link, hZ₀.carrier_link]
  obtain ⟨R₀, Ψ₀, χ, rfl, hRV, ⟨f₀, hRf⟩, hRm, hRX⟩ := hR hV hXV
  obtain ⟨R, f₀, hRQ, hRc, hRm', hRf, hRX, hRS⟩ := hRX.exists_vertexSlice (hRf 0) fun v =>
    (hZ.image_arc v).trans (hZ.image_arc 0).symm
  choose S g₀ hS using fun v => hRS v (pictures_embed (raise _ v))
  by_cases h₀ : Nonempty (R.vertex 0).Generator
  swap
  · exact ⟨R, hRc.trans_subset hRV, hRm' hRm, fun h => (h₀ h).elim⟩
  let c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) :=
    ⟨.refl ℝ _, .refl _, fun _ => rfl⟩
  let μ : MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) :=
    borel _
  have hμ : BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) := ⟨rfl⟩
  obtain ⟨β, hβ⟩ := Z.exists_isBaseClock
  obtain ⟨G₀, hG₀⟩ := hβ.isSpeed.exists_stretch R
  obtain ⟨ε, k, Ψ, ρ, hε, hk, hΨ, hρ, hd, H⟩ := R.exists_isSweep_of_areWalls (hRQ ▸ hQ) c₀
  obtain ⟨s, hs, H'⟩ := R.exists_necks_of_speed c₀ hk hΨ hρ hd
    (fun k => isOpen_innerPlace (hε k).ne') (fun k => isPreconnected_innerPlace (hε k))
    (fun _ => setOf_snd_eq_zero_subset_innerPlace) (fun _ => image_closedBall_subset_innerPlace)
    hβ.isSpeed hG₀
  obtain ⟨b, hb, hb'⟩ : ∃ b, 3 + 14 * ((P.numCrossings : ℝ) + 1) ≤ b ∧ 19 ≤ b :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hr : 0 < b + 10 := by linarith
  let L : Slab (b + 10) := ⟨b + 7, b + 8, by linarith, by linarith, by linarith⟩
  obtain ⟨g, hg, hgf⟩ := InstantonKnot.exists_isWallClock hr.le
  obtain ⟨f', hf'⟩ := hgf L
  obtain ⟨w, hw, hwm⟩ := R.exists_isClockCube hs hβ c₀ (fun p _ => hG₀ p) hr.le hg
  have hwp (v : lastLinks P.numCrossings 5) (p : ℝ × S3) :
      (w v).place p = 4 * (b + 10 + 4) * (p.1 - (R.withSteps hs).graph v.1 p.2) :=
    congrFun (hw.place_eq v) p
  obtain ⟨T, F, V', K, G, C, f, Q, hK, hF, hKw⟩ := H' hr.le (fun v hv => hw.le_one hv) w hwp hwm
    fun v p hp => by
      rw [hw.core_eq] at hp
      have h1 : |4 * (b + 10 + 4) * (p.1 - (R.withSteps hs).graph v.1 p.2)| ≤
        b + 10 + 4 + 1 / 20 := hp
      rw [abs_mul, abs_of_pos (by linarith)] at h1
      nlinarith
  obtain ⟨J₀, J, Y, W, hW, hW', hS'⟩ := H (L := L) hK (by linarith) (by show 21 ≤ b + 7; linarith)
    (by show b + 8 + 21 ≤ 2 * (b + 10); linarith) hb'
  have h1 := hRX.exists_isOfficialSystem hRf (fun v => (hZ.image_arc v).trans (hZ.image_arc 0).symm)
    hS hβ (fun p _ => hG₀ p) (by linarith) hf' (by show 3 ≤ b + 7; linarith)
    (by show b + 8 + 3 ≤ 2 * (b + 10); linarith) hw hwm
  obtain ⟨p, q, E, c, m, κ, hE, hm⟩ := h1
  obtain ⟨f, c', hf⟩ := (R.withSteps hs).exists_isComplexOf_of_isReplica (μ := μ) (hμ := hμ) h₀
    hK.isPositive hK.map_mul hK.isCovered hK.eq_refl hK.place_eq hK.map_eq hb le_rfl
    (by show b + 8 + 2 ≤ b + 10; linarith) hW hW' hS' hE hF.isReplica hKw (fun _ => mem_univ _)
    fun _ => mem_univ _
  exact ⟨R.withSteps hs, hRc.trans_subset hRV, hRm' hRm, fun _ => ⟨f, c', m, hf, hm⟩⟩

end FurtherProofs.SingularCube
