/-
The framings at the two ends of a concordance agree.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.ConcordanceComplement.Space
import Canon.Lemmas.Knot.ConcordanceComplement.Twist
import Canon.Lemmas.Knot.MilnorLinkGroup
import Canon.Lemmas.Knot.PeripheralHomology

/-!
# Zero framings propagate along a concordance

Tubes around the cylinders can be chosen with null-homologous parallels at the lower end. Their
parallels at the upper end are then null-homologous too, as a meridian has infinite order in the
homology of the complement of its cylinder.

## Main results

* `Knot.Link.Concordant.exists_zeroFramed_cylinderTubes`: tubes zero-framed at both ends.
-/

open scoped Manifold
open Set Metric AlgebraicTopology Topology

namespace Knot

/-- A loop with trivial class in the abelianisation has homology class zero. -/
theorem loopClass_eq_zero_of_abelianization {Y : Type} [TopologicalSpace Y] {y : Y}
    {g : FundamentalGroup Y y} (hg : Abelianization.of g = 1) :
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
      (Additive.ofMul g) = 0 := by
  have h := Abelianization.commutator_subset_ker
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv y)) ((QuotientGroup.eq_one_iff g).1 hg)
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 h)

/-- The parallel of a twisted tube. -/
theorem IsTube.abelianization_parallel_eq_one_of_twist {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν ν' : Circle × closedBall (0 : ℂ) 1 → M} (h : IsTube K ν) (h' : IsTube K ν') (n : ℤ)
    (heq : ∀ x, ν' x = ν (solidTorusTwist n x))
    (hn : Abelianization.of (h.parallel (1, 1) * h.meridian (1, 1) ^ n) = 1) :
    Abelianization.of (h'.parallel (1, 1)) = 1 := by
  let τ : C(Circle × Circle, Circle × Circle) :=
    ⟨fun x => (x.1, x.1 ^ n * x.2),
      continuous_fst.prodMk (((continuous_zpow n).comp continuous_fst).mul continuous_snd)⟩
  have hbt : h'.boundaryTorus = h.boundaryTorus.comp τ := ContinuousMap.ext fun x => Subtype.ext
    ((heq (torusInclusion x)).trans (congrArg ν (Prod.ext rfl (Subtype.ext
      (by simp [solidTorusTwist, torusInclusion, τ])))))
  -- a class on the torus at a base point equal to the standard one
  have key : ∀ (z w : Circle) (g : FundamentalGroup (Circle × Circle) (z, w)), z = 1 → w = 1 →
      FundamentalGroup.torusEquiv z w g = (Multiplicative.ofAdd 1, Multiplicative.ofAdd n) →
      Abelianization.of (FundamentalGroup.map h.boundaryTorus (z, w) g) = 1 := by
    rintro z w g rfl rfl hg
    have h1 : g = (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1) *
        (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) ^ n := by
      rw [← map_zpow, ← map_mul, MulEquiv.eq_symm_apply, hg]
      exact Prod.ext (by simp) (by simp [← ofAdd_zsmul])
    rw [h1, torusEquiv_symm_eq_loops.1, torusEquiv_symm_eq_loops.2, map_mul, map_zpow]
    exact hn
  let g : FundamentalGroup (Circle × Circle) (τ (1, 1)) :=
    FundamentalGroup.map τ (1, 1)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1))))
  have hg : FundamentalGroup.torusEquiv (τ (1, 1)).1 (τ (1, 1)).2 g =
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd n) := by
    refine (FundamentalGroup.torusEquiv_apply_eq_iff ((torusParallelLoop (1, 1)).map τ.continuous)
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ ⟨fun t => n * (2 * Real.pi * t), by fun_prop⟩
      (fun t => ?_) (fun t => ?_) 1 n).2 ⟨by simp, by simp⟩
    · simp [torusParallelLoop, τ]
    · simp [torusParallelLoop, τ]
  have h2 := key _ _ g rfl (by simp) hg
  rw [IsTube.parallel, hbt, FundamentalGroup.map_comp_apply]
  exact h2

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C)

/-- If at one end a combination of parallel and meridian is null-homologous in the complement of
the component, so is that combination on the torus of the cylinder, in the complement of the
cylinder. -/
theorem loopClass_torus_eq_zero {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) (i : Fin m)
    (j : C(↥(TubeCores.compl T.embedding), ↥(T.embedding i '' {x | x.2.2 = 0})ᶜ))
    (hj : ∀ y, (j y).1 = y.1) (g : FundamentalGroup (Circle × Circle) (1, 1))
    (hg : Abelianization.of
      (FundamentalGroup.map (T.isPositiveTube_endTube i hu).isTube.boundaryTorus (1, 1) g) = 1) :
    SingularHomology.integralH1.map
      (j.comp (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i))
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
        ((1, 1) : Circle × Circle) (Additive.ofMul g)) = 0 := by
  have hs : s * s = 1 := by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  obtain ⟨a, ha, hb⟩ := T.exists_height u s hs
  have h := (T.isPositiveTube_endTube i hu).isTube
  let ι : C(↥(range fun t => T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩))ᶜ,
      ↥(T.embedding i '' {x | x.2.2 = 0})ᶜ) :=
    ⟨fun y => ⟨⟨Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)),
        smul_ne_zero (Real.exp_pos a).ne' (ne_zero_of_mem_unit_sphere y.1)⟩,
        fun ⟨x, hx, hxy⟩ => y.2 (T.mem_core_of_smul_eq hu ha hx (congrArg Subtype.val hxy))⟩,
      ((show Continuous fun y : ↥(range fun t =>
          T.endTube i u (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩))ᶜ =>
        Real.exp a • (y.1 : EuclideanSpace ℝ (Fin 4)) by fun_prop).subtype_mk _).subtype_mk _⟩
  have hhom := T.homotopic_torus hu (hb i) (Y := (T.embedding i '' {x | x.2.2 = 0})ᶜ)
    (fun x hx ⟨x', hx', he⟩ => hx ((T.isOpenEmbedding_embedding i).injective he ▸ hx'))
    (ι.comp (T.isPositiveTube_endTube i hu).isTube.boundaryTorus)
    (j.comp (TubeCores.torus T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding i))
    (fun x => rfl) (fun x => hj _)
  rw [← SingularHomology.integralH1.map_eq_of_homotopic hhom,
    SingularHomology.integralH1.map_comp_apply, TubeCores.map_loopClass,
    loopClass_eq_zero_of_abelianization hg, map_zero]

/-- Null-homologous parallels at the lower end force them at the upper end. -/
theorem abelianization_parallel_top (i : Fin m)
    (h₀ : Abelianization.of
      ((T.isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube.parallel (1, 1)) = 1) :
    Abelianization.of
      ((T.isPositiveTube_endTube i (Or.inr ⟨rfl, rfl⟩)).isTube.parallel (1, 1)) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h := (T.isPositiveTube_endTube i (Or.inr ⟨rfl, rfl⟩)).isTube
  obtain ⟨n, hn⟩ := h.exists_abelianization_parallel_mul_meridian_zpow (1, 1)
  suffices hn0 : n = 0 by
    subst hn0
    simpa using hn
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))) :=
    subsingleton_singularHomology_compl_singleton (d := 3) two_ne_zero (by norm_num) 0
  let j : C(↥(TubeCores.compl T.embedding), ↥(T.embedding i '' {x | x.2.2 = 0})ᶜ) :=
    ⟨fun y => ⟨y.1, fun hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩, continuous_subtype_val.subtype_mk _⟩
  let P := (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)
  let M := (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd n)
  have hP := T.loopClass_torus_eq_zero (Or.inl ⟨rfl, rfl⟩) i j (fun _ => rfl) P (by
    simp only [P, torusEquiv_symm_eq_loops.1]
    exact h₀)
  have hPM := T.loopClass_torus_eq_zero (Or.inr ⟨rfl, rfl⟩) i j (fun _ => rfl) (P * M) (by
    have hM : M = (FundamentalGroup.torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) ^ n := by
      rw [← map_zpow]
      change (FundamentalGroup.torusEquiv 1 1).symm _ = (FundamentalGroup.torusEquiv 1 1).symm _
      refine congrArg _ (Prod.ext ?_ ?_) <;> simp [← ofAdd_zsmul]
    simp only [P, hM, torusEquiv_symm_eq_loops.1, torusEquiv_symm_eq_loops.2, map_mul, map_zpow]
    simpa only [map_mul, map_zpow, IsTube.parallel, IsTube.meridian] using hn)
  rw [ofMul_mul, map_add, map_add, hP, zero_add, TubeCores.map_loopClass] at hPM
  exact TubeCores.eq_zero_of_loopClass_meridian T.isOpenEmbedding_embedding
    T.pairwise_disjoint_embedding T.isClosed_image_core i n j (fun _ => rfl) hPM

end CylinderTubes

/-- A concordance has tubes around its cylinders whose ends have null-homologous parallels. -/
theorem Link.Concordant.exists_zeroFramed_cylinderTubes {m : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.Concordant L') :
    ∃ (C : ConcordanceCylinders (fun i t => (L i t : EuclideanSpace ℝ (Fin 4)))
        (fun i t => (L' i t : EuclideanSpace ℝ (Fin 4)))) (T : CylinderTubes C),
      ∀ i (u s : ℝ) (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1),
        Abelianization.of ((T.isPositiveTube_endTube i hu).isTube.parallel (1, 1)) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨C, ⟨T⟩⟩ := h.exists_cylinderTubes
  have hex : ∀ i, ∃ n : ℤ, Abelianization.of
      ((T.isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube.parallel (1, 1) *
        (T.isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube.meridian (1, 1) ^ n) = 1 := fun i =>
    (T.isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube.exists_abelianization_parallel_mul_meridian_zpow _
  choose k hk using hex
  refine ⟨C, T.twist k, fun i u s hu => ?_⟩
  have hrange : (range fun t => T.endTube i 0 (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩))
      = range fun t =>
        (T.twist k).endTube i 0 (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    congr 1
    funext t
    exact Subtype.ext ((T.endTube_core_zero i t).trans ((T.twist k).endTube_core_zero i t).symm)
  have h₀ : Abelianization.of
      (((T.twist k).isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube.parallel (1, 1)) = 1 := by
    have gen : ∀ K, (range fun t => T.endTube i 0
        (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) = K →
        ∀ h' : IsTube K ((T.twist k).endTube i 0), Abelianization.of (h'.parallel (1, 1)) = 1 := by
      rintro _ rfl h'
      exact (T.isPositiveTube_endTube i (Or.inl ⟨rfl, rfl⟩)).isTube
        |>.abelianization_parallel_eq_one_of_twist h' (k i) (T.endTube_twist k i 0) (hk i)
    exact gen _ hrange _
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h₀
  · exact (T.twist k).abelianization_parallel_top i h₀

end Knot
