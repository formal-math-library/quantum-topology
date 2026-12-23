/-
The box of a modification of the proofs as the cube of an official one.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Chart
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# The cube of a box

The proofs make a local modification in the box `[0, 3] × [-1, 1] × [0, 2]` of a chart of all of
space, the official notion makes it in the cube `[0, 1]³` of a chart defined near the cube. The map
`CGP.ModelBox.map` of space carries the box onto the cube. Every chart of all of space comes by this
map from a chart near the cube.

## Main results

* `Published2.Links.ColouredTriple.exists_spaceMap_boxChart_eq`
-/

open Set Function
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart)
open CGP CGP.ModelBox

noncomputable section

namespace Published2.Links.ColouredTriple

/-- A map which is injective on an open set `V` and a local diffeomorphism at a point `x` of `V`
has a smooth inverse near `f x`. -/
private theorem contMDiffAt_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [Nonempty N] {n : WithTop ℕ∞} {f : N → X} {V : Set N}
    (hV : IsOpen V) (hinj : InjOn f V) {x : N} (hx : x ∈ V)
    (hf : IsLocalDiffeomorphAt J I n f x) : ContMDiffAt I J n (Function.invFunOn f V) (f x) := by
  have hc : ContinuousAt hf.localInverse (f x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (f x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact hV.mem_nhds hx)] with y hy1 hy2
  have h2 : f (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc Function.invFunOn f V y = Function.invFunOn f V (f (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := hinj.leftInvOn_invFunOn hy2

/-- The map of space preserves orientation. -/
theorem preservesAt_map (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
        (map 1 ∘ coords) p := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    RibbonGraphB.finrank_space RibbonGraphB.finrank_space
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord) rfl rfl ?_
  have h01 : (0 : ℝ) < 1 := one_pos
  obtain ⟨A, B, D, S, hA, hB, hD, h⟩ := exists_fderiv_map_coords h01 p
  have e0 : Module.Basis.ofEquivFun RibbonGraphB.spaceCoord 0 = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    RibbonGraphB.spaceBasis_apply.1
  have e1 : Module.Basis.ofEquivFun RibbonGraphB.spaceCoord 1 = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :=
    RibbonGraphB.spaceBasis_apply.2.1
  have e2 : Module.Basis.ofEquivFun RibbonGraphB.spaceCoord 2 = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    RibbonGraphB.spaceBasis_apply.2.2
  have hc (w : Fin 3 → ℝ × ℝ × ℝ) (h0 : w 0 = (0, B, 0)) (h1 : w 1 = (-A, 0, 0))
      (h2 : w 2 = (0, S, D)) : 0 < (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det w := by
    have hm : (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).toMatrix w =
        !![(w 0).1, (w 1).1, (w 2).1; (w 0).2.1, (w 1).2.1, (w 2).2.1;
          (w 0).2.2, (w 1).2.2, (w 2).2.2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    refine lt_of_lt_of_eq (mul_pos (mul_pos hA hB) hD) ?_
    rw [Module.Basis.det_apply, hm, h0, h1, h2, Matrix.det_fin_three]
    simp
  have hb (b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ)) :
      (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (map 1 ∘ coords) p (b i)) =
      fun i => fderiv ℝ (map 1 ∘ coords) p (b i) := by
    funext i
    rw [mfderiv_eq_fderiv] <;> rfl
  refine lt_of_lt_of_eq (hc (fun i => fderiv ℝ (map 1 ∘ coords) p
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord i)) ?_ ?_ ?_)
    (congrArg (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det
      (hb (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord))).symm
  · simp only [e0, h]
    simp
  · simp only [e1, h]
    simp
  · simp only [e2, h]
    simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Every chart of all of space comes from a chart near the cube.** An injective local
diffeomorphism `φ` of space which preserves the orientation is a chart `ψ` near the cube after the
map of space that carries the box onto the cube. -/
theorem exists_spaceMap_boxChart_eq {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : Canon.IsOrientationPreserving (Canon.standardOrientation 3) o.toOther φ) :
    ∃ (ψ : SpaceChart o) (hmem : ∀ p, map 1 p ∈ ψ.nhd), cube ⊆ ψ.nhd ∧
      spaceMap (boxChart ψ one_pos hmem) = φ := by
  let j : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := map 1 ∘ coords
  have hj : ContDiff ℝ ∞ j := (contDiff_map 1).comp coords.contDiff
  have hji : Injective j := (injective_map one_pos).comp coords.injective
  have hjl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j :=
    Manifold.Orientation.Preserves.isLocalDiffeomorph preservesAt_map hj.contMDiff
  have hinv : ∀ p, invFunOn j univ (j p) = p := fun p => hji.injOn.leftInvOn_invFunOn (mem_univ p)
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun x => (hφ x).contMDiffAt
  have hch : (φ ∘ coords ∘ invFunOn j univ) ∘ j = φ ∘ coords :=
    funext fun p => congrArg (φ ∘ coords) (hinv p)
  have hs : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (φ ∘ coords ∘ invFunOn j univ) (j p) :=
    fun p => (hφs.comp coords.contDiff.contMDiff).contMDiffAt.comp (j p)
      (contMDiffAt_invFunOn isOpen_univ hji.injOn (mem_univ p) (hjl p))
  have hc : (Skein.ofCoords3 : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = coords := funext fun v => by
    ext i
    fin_cases i <;> rfl
  have hpres : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      RibbonGraphB.spaceOrientation).PreservesAt o (φ ∘ coords) p := fun p => by
    refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.Orientation.euclidean 3) ?_
      (hc ▸ RibbonGraphB.preserves_ofCoords3 p) (hφs.mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 coords.differentiableAt)
    refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o φ).1 ?_ _
    rwa [Manifold.Orientation.toOther_euclidean]
  let ψ : SpaceChart o :=
    { nhd := range j
      chart := φ ∘ coords ∘ invFunOn j univ
      isOpen_nhd := hjl.isOpen_range
      contMDiffOn := by
        rintro _ ⟨p, rfl⟩
        exact (hs p).contMDiffWithinAt
      injOn := by
        rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
        exact congrArg j (coords.injective (hinj
          ((congrFun hch p).symm.trans (h.trans (congrFun hch q)))))
      preservesAt := by
        rintro _ ⟨p, rfl⟩
        exact Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_map p)
          (hch.symm ▸ hpres p) ((hs p).mdifferentiableAt (by simp))
          (mdifferentiableAt_iff_differentiableAt.2 (hj.differentiable (by simp) p)) }
  have hmem : ∀ p, map 1 p ∈ ψ.nhd := fun p =>
    ⟨coords.symm p, congrArg (map 1) (coords.apply_symm_apply p)⟩
  refine ⟨ψ, hmem, fun q hq => ?_, funext fun x => ?_⟩
  · rw [cube_eq, ← image_modificationBox one_pos] at hq
    obtain ⟨x, -, rfl⟩ := hq
    exact hmem x
  · exact (congrFun hch (coords.symm x)).trans (congrArg φ (coords.apply_symm_apply x))

end Published2.Links.ColouredTriple

end
