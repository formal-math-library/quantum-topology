/-
No torsion in the knot Floer homology of a knot with a lens space surgery of positive slope.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.GridBridge
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotSquare
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.FingerDoubling
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ValidDiagram
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.HookTorsion
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.LensGroups
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.WideHooks

/-!
# Integral knot Floer homology of lens space surgery knots has no torsion

If a surgery of slope `p ≥ 1` on a knot is a lens space, the hooks and both axes of the signed full
complex of the knot have one dimension of homology modulo every prime.  So its levels, and hence
the groups of its grids, have no torsion (Ozsváth and Szabó, *On knot Floer homology and lens
space surgeries*, Theorem 1.2).

## Main results

* `FurtherProofs.LensSpaceIntegral.isAddTorsionFree_gridHomology_of_lensSpace_surgery`
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FarFloer.Signs
open FarFloer.LensSpace Manifold3
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p : ℕ} {q : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A diagram of the three-sphere with one basepoint has an odd number of generators. -/
theorem odd_natCard_generator {D : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsDiagramOf (Manifold.sphereOrientation 3)) : Odd (Nat.card D.Generator) := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, -, -, hJ⟩ := A.exists_generic_near_complexStructure
    (holdsForGenericPath_hatGroup_sphere hasSignedEnds FarFloer.Based.hasHatSignedEnds hk hD A)
    Filter.univ_mem
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  have := natCard_eq_add_two_mul_finrank_of_addEquiv 2 (hJ o).1 (hJ o).2.some
  exact ⟨_, this.trans (add_comm _ _)⟩

/-- **A diagram with hooks of rank one.**  If the surgery of slope `p ≥ 1` along a zero framed tube
of a knot is a lens space, some doubly pointed diagram of the knot has data such that, with any
generic property, some regular path has it at which the signed full complex has square zero and all
its hooks are one-dimensional modulo every prime. -/
theorem exists_diagram_hooks_eq_one [Fact ((1 : ℝ≥0∞) ≤ 3)] (hT : T.IsZeroFramed) (hp : 1 ≤ p)
    (hq : IsCoprime (p : ℤ) q)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface) (A : AnalyticData D), D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K ∧
      ∀ P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
        A.HoldsForGenericPath P → ∃ J, A.IsPath J ∧ D.IsMinusRegular 3 J ∧ P J ∧
          ∀ o : CoherentOrientation {Q | A.IsPath Q} (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)),
            (∀ (R : Type) [CommRing R],
              signedKnotDifferential o J R ∘ₗ signedKnotDifferential o J R = 0) ∧
            ∀ (l : ℕ) [Fact l.Prime] (L : D.Generator → ℤ),
              D.IsLevel (Set.finite_range z).toFinset L → ∀ s : ℤ,
                regionDim (signedKnotDifferential o J (ZMod l)) L
                  {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1 := by
  classical
  obtain ⟨Sf, _, _, _, _, d, F, hK, -, hsurg, hfar⟩ := exists_windingFrame T hM.2.1 hT
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  have hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ := hK 0 0
    exact odd_natCard_generator (D := (F.tripleW 0 0).pair 0 2 (by decide)) rfl ⟨H₁, H₂, ι, hc⟩
  obtain ⟨B, a, b, Δ, hz, hB, hpath⟩ := exists_wide_path hasSignedEnds
    FarFloer.Based.hasHatSignedEnds hW hK hsurg hfar hodd hT hp hq hM e
  set D := (F.tripleW a b).pair 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  set A := Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  have : Subsingleton (Fin D.k) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨D, fun _ => F.zPoint, A, rfl, hK a b, fun P hP => ?_⟩
  obtain ⟨J, hJ, ⟨hJr, hJP⟩, hhook⟩ := hpath _ (holdsForGenericPath_and A
    (A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top) hP)
  obtain ⟨Mg, A', hMA⟩ := (MinusLaws.isValid_of_isDoublyPointedDiagramOf
    (P := ⟨D, (0 : Fin 1), rfl, F.zPoint⟩) (K := K) (hK a b)).exists_isRelativeGrading
  refine ⟨J, hJ, hJr.2, hJP, fun o => ⟨fun R _ => signedKnotDifferential_comp_self o (0 : Fin 1)
    hMA.sub_two_mul_eq A (fun _ h => h) (by norm_num) ENNReal.ofNat_ne_top hJ hJr.2 R
    (Diag.isRigid_of_isKnotDiagramOf_sphere K D _ (hK a b)).isAdmissible
    (Degeneration.signedFull_eq_zero rfl A hJ hJr.2 (fun _ h => h) o), fun l _ L hL s => ?_⟩⟩
  -- a level is that of the frame moved by a constant
  have hpt : (Set.finite_range fun _ : Fin 1 => F.zPoint).toFinset = {F.zPoint} :=
    Finset.ext fun x => by simp
  obtain ⟨v₀⟩ : Nonempty ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    (Nat.card_pos_iff.1 hodd.pos).1
  obtain ⟨c, rfl⟩ : ∃ c, L = fun v => F.coreGrading Hb v.1 - c :=
    ⟨F.coreGrading Hb v₀.1 - L v₀, funext fun v => by
      obtain ⟨φ, k, n, μ, hw, hn, -⟩ := BP.classesJoin_of_isKnotDiagramOf K (hK a b) v v₀
      have := hL.sub_eq_sub (hpt ▸ isLevel_coreGrading F hW) ⟨φ, k, n, hw, hn⟩
      omega⟩
  rw [regionDim_hook_sub_const]
  have hlev := regionDim_hook_of_levels (A := fun v : D.Generator => F.coreGrading Hb v.1)
    (signedKnotDifferential_translate o J (0 : Fin 1) hMA.sub_two_mul_eq (ZMod l))
  have hB' := fun v => abs_le.1 (hB v)
  rcases lt_or_ge (B : ℤ) |s + c| with hs | hs
  · rcases lt_abs.1 hs with h | h
    · exact ((hlev (s + c)).1 fun v => (hB' v).2.trans h.le).trans
        (((hlev B).1 fun v => (hB' v).2).symm.trans (hhook _ (by simp) o l))
    · exact ((hlev (s + c)).2 fun v => by have := (hB' v).1; omega).trans
        (((hlev (-B)).2 fun v => (hB' v).1).symm.trans (hhook _ (by simp) o l))
  · exact hhook _ hs o l

/-- The further basepoint of a doubly pointed diagram lies off its circles. -/
theorem notMem_iUnion_range_union {D : PointedDiagram} {z : D.Surface}
    (h : D.VanishesOnPeriodic {z}) : z ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) := fun hz =>
  BP.notMem_circleSet_of_vanishesOnPeriodic h (Finset.mem_singleton_self z)
    (by simpa [circleSet, iUnion_union_distrib] using hz)

/-- **The levels have no torsion.**  If the surgery of slope `p ≥ 1` along a zero framed tube is a
lens space, some admissible doubly pointed diagram of the knot has groups of all levels without
torsion. -/
theorem exists_levelGroups_of_lensSpace_surgery (hT : T.IsZeroFramed) (hp : 1 ≤ p)
    (hq : IsCoprime (p : ℤ) q)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface) (M : ℤ → Type) (_ : ∀ b, AddCommGroup (M b)),
      D.k = 1 ∧ D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K ∧ D.IsAdmissible ∧
        (∀ b, IsAddTorsionFree (M b)) ∧ HasLevelGroups M ⟨D, (Set.finite_range z).toFinset⟩ 0 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D, z, A, hk, hK, hpath⟩ := exists_diagram_hooks_eq_one hT hp hq hM e
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  have i₀ : Fin D.k := ⟨0, hk ▸ one_pos⟩
  have hz : (Set.finite_range z).toFinset = {z i₀} := Grid.finite_range_toFinset_eq i₀ z
  obtain ⟨L, hL⟩ := PointedDiagram.exists_isLevel hR.vanishes (Γ := ℤ)
  have : Finite D.Generator := D.finite_generator
  obtain ⟨g, hg⟩ : ∃ g : ℕ, ∀ v, |L v| ≤ g := by
    obtain ⟨g, hg⟩ := (Set.finite_range fun v => (L v).natAbs).bddAbove
    exact ⟨g, fun v => (Int.abs_eq_natAbs _).trans_le (by exact_mod_cast hg (mem_range_self v))⟩
  obtain ⟨Mg, hMg⟩ := D.exists_grading_of_periodic_null i₀ fun f hf => hR.eq_zero f hf
    fun p hp => by
      have h := hR.vanishes f hf
      rw [hz] at h hp
      rwa [Finset.mem_singleton.1 hp, ← Finset.sum_singleton f]
  obtain ⟨J, hJ, -, hform, h⟩ := hpath _
    (exists_hasLevelGroups_zero (P := ⟨D, (Set.finite_range z).toFinset⟩) hR A)
  obtain ⟨o⟩ := nonempty_pointedOrientation A
  refine ⟨D, z, fun b => lineGroup D _ o J L b, fun _ => inferInstance, hk, hK, hR.isAdmissible,
    fun b => ?_, hform o L hL⟩
  have hlev := fun (l : ℕ) [Fact l.Prime] => regionDim_hook_of_levels (A := L)
    (signedKnotDifferential_translate o J i₀ hMg (ZMod l))
  have h1 := fun l hl => @(h o).2 l hl L hL
  rw [hz] at hL ⊢
  refine isAddTorsionFree_lineGroup_of_hooks o i₀ hMg A
    (notMem_iUnion_range_union (hz ▸ hR.vanishes)) hL hJ (c := 0) (g := g)
    (fun x => by simpa using hg x) (h o).1 ?_ ?_ b
  · simp only [sub_zero]
    exact fun l hl => ⟨((hlev l g).1 fun v => (abs_le.1 (hg v)).2).symm.trans (h1 l hl _),
      ((hlev l (-g)).2 fun v => (abs_le.1 (hg v)).1).symm.trans (h1 l hl _)⟩
  · simp only [sub_zero]
    exact fun l hl s _ => h1 l hl s

/-- **No torsion at a slope `p ≥ 1`.**

Route: the groups of all levels of the knot's diagram in a wide frame have no torsion, since at one
path the axes and all hooks have rank one; the torus diagram of a grid carries copies of these
groups. -/
theorem isAddTorsionFree_gridHomology_of_lensSpace_surgery
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 1 ≤ p) (hq : IsCoprime (p : ℤ) q)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => 1)
      oM)
    (e : LensSpace p q ≃ₜ M) {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K)
    (S : Grid.SignAssignment n) (i : Fin n) (s m : ℤ) :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} m fun _ => (s : ℚ)) := by
  obtain ⟨D, z, L, _, hk, hK, hadm, htf, hform⟩ :=
    exists_levelGroups_of_lensSpace_surgery hT hp hq hM e
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  exact isAddTorsionFree_gridHomology_of_knotDiagram
    (isKeptByRigidMoves_hasLevelGroups hasSignedEnds FarFloer.Based.hasHatSignedEnds)
    isDoubledByFingers_hasLevelGroups z hk hK hadm hform htf hG S i s m

end FurtherProofs.LensSpaceIntegral

end
