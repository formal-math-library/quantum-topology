import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.PushInterior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.LoopTube.Framed
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Algebra.Order.Ring.Star

/-!
# Loops to surger

A first cohomology class of a four-manifold with boundary which is not zero takes a value other
than zero on some loop.  The loop is pushed into the interior, made smooth and embedded, and
framed; the tube is then shifted and thinned to miss finitely many points.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_loopTube_map_ne_zero`: the tube.
-/

open Set Function Filter Topology AlgebraicTopology

open HandleCalculus.Wall (IsEmbeddedLoop)
open FurtherProofs.DInvariant.HandleCalculus.Wall (squash)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] {oX : Manifold.Orientation (𝓡∂ 4) X}

omit [T2Space X] in
/-- A tube about a loop is shifted and thinned to miss finitely many points, its core staying in
its homotopy class. -/
theorem IsLoopTube.exists_avoid {T : LoopModel → X} (hT : IsLoopTube oX T) {P : Set X}
    (hP : P.Finite) :
    ∃ T', ∃ hT' : IsLoopTube oX T', (∀ p ∈ P, p ∉ range T') ∧
      hT.coreMap.Homotopic hT'.coreMap := by
  have hQ : (Prod.fst '' (T ⁻¹' P) : Set (EuclideanSpace ℝ (Fin 3))).Finite :=
    (hP.preimage hT.injective.injOn).image _
  obtain ⟨a₀, ha₀⟩ := hQ.infinite_compl.nonempty
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhds_iff.1 (hQ.isClosed.isOpen_compl.mem_nhds ha₀)
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun a => a₀ + squash ε a
  have hs := HandleCalculus.Wall.isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hε
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun a =>
    IsLocalDiffeomorphAt.comp _ _ (hs a)
      ((Diffeomorph.mk (Equiv.addLeft a₀) (contMDiff_const.add contMDiff_id)
        (contMDiff_const.add contMDiff_id) :
          EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)).isLocalDiffeomorph _)
  have hfp : ∀ a, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) f a := fun a =>
    Manifold.Orientation.PreservesAt.comp (g := fun x => a₀ + x) (f := squash ε)
      (Manifold.Orientation.euclidean_preserves_add_left a₀ _)
      (HandleCalculus.Wall.preserves_squash hε a)
      ((differentiableAt_id.const_add a₀).mdifferentiableAt)
      ((hs a).mdifferentiableAt (by simp))
  let σ : LoopModel → LoopModel := Prod.map f id
  have hσ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ σ :=
    hf.prodMap (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hT' : IsLoopTube oX (T ∘ σ) := by
    refine ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hσ p) (hT.isLocalDiffeomorph _),
      fun p q h => ?_, fun p => ?_⟩
    · have h' := hT.injective h
      exact Prod.ext (HandleCalculus.Wall.injective_squash hε
        (add_left_cancel (congrArg Prod.fst h'))) (congrArg Prod.snd h' :)
    · exact Manifold.Orientation.PreservesAt.comp (hT.preserves _)
        ((hfp p.1).prodMap (Manifold.Orientation.preservesAt_id Surface.circleOrientation p.2)
          ((hf p.1).mdifferentiableAt (by simp)) mdifferentiableAt_id)
        (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        ((hσ p).mdifferentiableAt (by simp))
  refine ⟨T ∘ σ, hT', ?_, ⟨{
    toFun := fun x => T ((x.1 : ℝ) • a₀, x.2)
    continuous_toFun := hT.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
    map_zero_left := fun θ => by simp [IsLoopTube.coreMap]
    map_one_left := fun θ => by
      simp [IsLoopTube.coreMap, σ, f, HandleCalculus.Wall.squash_zero] }⟩⟩
  rintro _ hp ⟨q, rfl⟩
  exact hεQ (show f q.1 ∈ Metric.ball a₀ ε by
    simp [f, HandleCalculus.Wall.norm_squash_lt hε q.1]) ⟨σ q, hp, rfl⟩

/-- **A loop to surger**: a first cohomology class which is not zero is not zero on the core of a
positive tube which misses given finitely many points. -/
theorem exists_loopTube_map_ne_zero [CompactSpace X] (oX : Manifold.Orientation (𝓡∂ 4) X)
    {a : singularCohomologyB ℚ X ℚ 1} (ha : a ≠ 0) {P : Set X} (hP : P.Finite) :
    ∃ T, ∃ hT : IsLoopTube oX T, (∀ p ∈ P, p ∉ range T) ∧
      singularCohomologyB.map ℚ ℚ 1 hT.coreMap a ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_circle_map_ne_zero ha
  -- into the interior
  obtain ⟨Q, -, -, hQ⟩ := ModelWithCorners.exists_push_interior (J := 𝓡∂ 4)
    (isCompact_singleton (x := c 1)) isOpen_univ (subset_univ _)
  obtain ⟨h, hh, hh0, -, -, hh1⟩ := Manifold.exists_interiorPush (I := 𝓡∂ 4)
    (hQ (c 1) (mem_singleton _)) (isCompact_range c.continuous)
  let U₀ : TopologicalSpace.Opens X :=
    ⟨(𝓡∂ 4).interior X, (𝓡∂ 4).isOpen_interior (M := X) (n := ∞) (by simp)⟩
  have : BoundarylessManifold (𝓡∂ 4) U₀ :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  let e := Manifold.OverEuclidean.diffeomorph 4 U₀ ∞
  have : T2Space (Manifold.OverEuclidean 4 U₀) := e.symm.toHomeomorph.isEmbedding.t2Space
  let j : Manifold.OverEuclidean 4 U₀ → X := fun y => (e.symm y).1
  have hj : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ j := fun y =>
    IsLocalDiffeomorphAt.comp _ _ (e.symm.isLocalDiffeomorph y)
      (Manifold.isLocalDiffeomorph_subtype_val U₀ _)
  let γ : C(Circle, Manifold.OverEuclidean 4 U₀) :=
    ⟨fun θ => e ⟨h (1, c θ), hh1 _ (mem_range_self θ)⟩,
      e.continuous.comp ((hh.comp (continuous_const.prodMk c.continuous)).subtype_mk _)⟩
  obtain ⟨δ₀, hδ₀, hγ₀⟩ := exists_contMDiff_homotopic (n := 4) γ
  obtain ⟨δ, hδ, hδe, hγ⟩ := exists_isEmbeddedLoop_homotopic (n := 4) (by norm_num) hδ₀
  let jc : C(Manifold.OverEuclidean 4 U₀, X) := ⟨j, hj.contMDiff.continuous⟩
  have hhom : c.Homotopic (jc.comp δ) := by
    refine (ContinuousMap.Homotopic.trans ?_
      ((ContinuousMap.Homotopic.refl jc).comp (hγ₀.trans hγ)))
    exact ⟨{
      toFun := fun x => h (x.1, c x.2)
      continuous_toFun := hh.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))
      map_zero_left := fun θ => hh0 _
      map_one_left := fun θ => by simp [jc, j, γ] }⟩
  -- the part with a retraction
  obtain ⟨M', hKM, N, ι, U, r, hι, hU, hr, hmem, hinv⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := 4)
      (isCompact_range δ.continuous) (range_nonempty _)
  let δ' : Circle → M' := fun θ => ⟨δ θ, hKM (mem_range_self θ)⟩
  have hδ' : ContMDiff (𝓡 1) (𝓡 4) ∞ δ' := fun θ =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (hδ θ)
  have hδ'e : IsEmbeddedLoop (𝓡 4) δ' := by
    refine ⟨fun p q h => hδe.1 (congrArg Subtype.val h), fun s => ?_⟩
    have h1 : mfderiv 𝓘(ℝ) (𝓡 4) (fun u => δ (Circle.exp u)) s =
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : M' → Manifold.OverEuclidean 4 U₀)
          (δ' (Circle.exp s))).comp (mfderiv 𝓘(ℝ) (𝓡 4) (fun u => δ' (Circle.exp u)) s) :=
      mfderiv_comp s ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((HandleCalculus.Wall.contMDiff_comp_circleExp hδ').mdifferentiableAt (by simp))
    intro x y hxy
    refine hδe.2 s ?_
    rw [h1]
    exact congrArg (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : M' → _) _) hxy
  have hji : Injective fun y : M' => j y.1 := fun y z hyz =>
    Subtype.ext (e.symm.injective (Subtype.ext hyz))
  obtain ⟨T, hT, hTc⟩ := exists_loopTube_of_retraction hι hU hr hmem hinv
    (fun y : M' => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val M' y)
      (hj _))
    hji oX hδ' hδ'e
  obtain ⟨T', hT', havoid, hcore⟩ := hT.exists_avoid hP
  refine ⟨T', hT', havoid, ?_⟩
  have hcT : hT.coreMap = jc.comp δ := ContinuousMap.ext hTc
  rwa [← singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hcore, hcT,
    ← singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hhom]

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
