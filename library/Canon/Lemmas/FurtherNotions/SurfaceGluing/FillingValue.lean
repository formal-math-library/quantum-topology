/-
The two kinds of round balls that fill round spheres have the same value.
-/
import Canon.Lemmas.FurtherNotions.SurfaceGluing.BallUnique

/-!
# The value of fillings of round spheres

Round spheres are filled by balls with one arc through a coupon and by balls with two bands from the
top base of a coupon.  If the balls have the same maps in a graph field theory one by one, so have
all such fillings of every surface that consists of round spheres.

## Main results

* `FurtherNotions.SurfaceGluing.map_unionFilling_congr`: two fillings side by side.
* `FurtherNotions.SurfaceGluing.map_eq_of_isOutwardArcBalls`: the two kinds of fillings have one map.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT.MappingCylinder DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open scoped Manifold

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} (hZ : IsGraphFunctor obj map μ ε)
include hZ

/-- The map of two fillings side by side is determined by the maps of the fillings. -/
theorem map_unionFilling_congr {H H' : DecoratedSurface C}
    {B₁ B₂ : DecoratedCobordism DecoratedSurface.empty H}
    {B₁' B₂' : DecoratedCobordism DecoratedSurface.empty H'} (h : map B₁ = map B₂)
    (h' : map B₁' = map B₂') : map (unionFilling B₁ B₁') = map (unionFilling B₂ B₂') := by
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)).symm
  have key : ∀ (B : DecoratedCobordism DecoratedSurface.empty H)
      (B' : DecoratedCobordism DecoratedSurface.empty H'), map (unionFilling B B') =
        map L ≫ (μ _ _).inv ≫ (map B ⊗ₘ map B') ≫ (μ H H').hom := fun B B' => by
    let N : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (H.sum H') :=
      ⟨B.toBordismB.sum B'.toBordismB, B.graph.juxtapose B'.graph (δ := 1 / 8)
        ⟨by norm_num, le_rfl⟩, B.weight + B'.weight⟩
    have hN : B.IsDisjointUnion B' N :=
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
        CobordismGraph.figure_juxtapose_fst (hδ := ⟨by norm_num, le_rfl⟩) ..,
        CobordismGraph.figure_juxtapose_snd (hδ := ⟨by norm_num, le_rfl⟩) .., rfl⟩
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing L N
    rw [hZ.μ_natural B B' N hN, Iso.inv_hom_id_assoc, ← hZ.map_comp L N X hX]
    exact (hZ.map_congr _ _ (hL.gluing_left hX)).symm
  rw [key, key, h, h']

variable {ι : Type} [Finite ι] {U U' : ι → C} {c : ∀ i, (U' i)ᘁ ⟶ U i}
  {f : ∀ i, 𝟙_ C ⟶ U i ⊗ U' i} {M : CGP.UnitBall.Model}
  (hcf : ∀ i, map (outwardBall M (c i)) = map (forkBall M (f i)))
include hcf

/-- Some surface of round spheres has fillings of both kinds with one map. -/
theorem exists_fillings :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B B' : DecoratedCobordism DecoratedSurface.empty H), IsSpheres sphere U U' ∧
        B.weight = 0 ∧ B'.weight = 0 ∧
        (∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (f i)) sector B Ψ) ∧
        (∃ Ψ, IsArcReading sphere U U' c B' Ψ (1 / 16)) ∧ map B = map B' := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨H, sphere, B, B', h, h0, h0', ⟨Ψ, hB⟩, ⟨Ψ', hB'⟩, hm⟩ := ih fun i => hcf (e i)
    exact ⟨H, _, B, B', h.congr e, h0, h0',
      ⟨_, IsBallReading.congr (label := fun i => Arrow.mk (f i)) e hB⟩, ⟨_, hB'.congr e⟩, hm⟩
  | h_empty =>
    obtain ⟨H, sphere, B, h, hB⟩ := exists_isOutwardArcBalls U U' c
    obtain ⟨h0, Ψ, δ, hB⟩ := isOutwardArcBalls_iff.1 hB
    refine ⟨H, sphere, B, B, h, h0, h0, ⟨Ψ, ?_⟩, ⟨Ψ, ?_⟩, rfl⟩
    · exact { (isArcReading_iff.1 hB).2 with
        figure_snd := hB.figure_snd.trans (Set.ext fun w => by simp) }
    · exact { hB with
        width := by norm_num
        figure_snd := hB.figure_snd.trans (Set.ext fun w => by simp) }
  | @h_option α _ ih =>
    let e : α ⊕ Unit ≃ Option α := (Equiv.optionEquivSumPUnit α).symm
    obtain ⟨H, sphere, B, B', h, h0, h0', ⟨Ψ, hB⟩, ⟨Ψ', hB'⟩, hm⟩ := ih fun i => hcf (some i)
    have h1 := IsSpheres.sum (U := fun i => U (e i)) (V := fun i => U' (e i)) h
      (isSpheres_outwardSphere (U none) (U' none))
    have h2 := IsBallReading.sum (U := fun i => U (e i)) (V := fun i => U' (e i))
      (label := fun i => Arrow.mk (f (e i))) hB (isBallReading_forkBall M (f none))
    have h3 := IsArcReading.sum (U := fun i => U (e i)) (V := fun i => U' (e i))
      (coupon := fun i => c (e i)) hB' (isArcReading_outwardBall M (c none))
    exact ⟨_, _, unionFilling B (forkBall M _), unionFilling B' (outwardBall M (c none)),
      h1.congr e, (congrArg (· + (0 : ℤ)) h0).trans (add_zero 0),
      (congrArg (· + (0 : ℤ)) h0').trans (add_zero 0),
      ⟨_, IsBallReading.congr (label := fun i => Arrow.mk (f i)) e h2⟩, ⟨_, h3.congr e⟩,
      map_unionFilling_congr hZ hm (hcf none).symm⟩

/-- **The two kinds of fillings have one map**, on every surface that consists of round spheres, if
the single balls have. -/
theorem map_eq_of_isOutwardArcBalls {H : DecoratedSurface C} {sphere : ι → S2 → H.surface.carrier}
    (hs : IsSpheres sphere U U') {B B' : DecoratedCobordism DecoratedSurface.empty H}
    {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} (hw : B.weight = 0)
    (h : IsBallReading sphere U U' (fun i => Arrow.mk (f i)) sector B Ψ)
    (h' : FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' c B') : map B = map B' := by
  obtain ⟨H₀, sphere₀, B₀, B₀', hs₀, hw₀, hw₀', ⟨Ψ₀, h₀⟩, ⟨Ψ₀', h₀'⟩, hm⟩ := exists_fillings hZ hcf
  obtain ⟨g, hg, hgs⟩ := exists_diffeomorph_spheres hs₀ hs
  have hL := comap_lagrangian_spheres hs g
  have hr := sameRays_spheres hs₀ hs hgs
  obtain ⟨A, hA⟩ := exists_cylinder_of_sameRays hg hL hr
  have key := fun B : DecoratedCobordism DecoratedSurface.empty H₀ =>
    map_readRays_relabelOut hg hL hr hZ B hA
  refine (hZ.map_congr _ _ ((h₀.readRays hg hL hr hgs).isDiffeomorphic h hs.surjective
    (hw₀.trans hw.symm))).trans ?_
  refine ((key B₀).trans ((congrArg (· ≫ map A) hm).trans (key B₀').symm)).trans ?_
  exact hZ.map_congr _ _ (isDiffeomorphic_of_isOutwardArcBalls hs.surjective h'
    (isOutwardArcBalls_readRays hg hL hr hgs (isOutwardArcBalls_iff.2 ⟨hw₀', _, _, h₀'⟩)))

end FurtherNotions.SurfaceGluing

end
