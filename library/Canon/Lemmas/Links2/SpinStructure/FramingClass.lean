/-
A framed manifold has exactly one spin structure that is trivial on the frames of the framing.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinGroup
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates

/-!
# The spin structure of a framing

A framing of a connected oriented manifold is a frame over every point that depends continuously on
the point.  Read in the framing, a loop of frames is a loop of matrices of positive determinant.
The fundamental group of these matrices has a character that is `-1` on every turn of a plane, and
it gives the only spin structure that is `1` on all loops of frames of the framing.

## Main results

* `Published2.SpinStructure.exists_turnCharacter`: the character of the matrices.
* `Published2.SpinStructure.existsUnique_framing`: the spin structure.
* `Published2.SpinStructure.framing_apply_turned`: its value on the frames of the framing, turned
  once around along a loop.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace Published2.SpinStructure

/-- The loops of matrices of positive determinant have a character that is `-1` on every turn of a
coordinate plane: it tells whether the loop, made orthogonal, lifts to a loop in the spin group. -/
theorem exists_turnCharacter (n : ℕ) :
    ∃ χ : FundamentalGroup ↥(Matrix.DetPos (Fin n)) 1 →* ℤˣ,
      ∀ (i j : Fin n) (h : i ≠ j), χ (Matrix.rotationClass i j h) = -1 := by
  open FurtherNotions.SpinReduction in
  have h1 : orthogonalize n 1 = 1 := orthogonalize_toDetPos 1
  refine ⟨(FurtherNotions.SpinReduction.coverCharacter n).comp (FundamentalGroup.mapOfEq _ h1),
    fun i j h => ?_⟩
  obtain ⟨δ, hδ⟩ := FurtherNotions.SpinReduction.exists_path_planeRotation i j h
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
  refine FurtherNotions.SpinReduction.coverCharacter_eq (-1) δ
    ((((FundamentalGroup.circleLoop (Matrix.rotationLoop i j h)).cast
      (Matrix.rotationLoop_one i j h).symm (Matrix.rotationLoop_one i j h).symm).map
        (map_continuous (FurtherNotions.SpinReduction.orthogonalize n))).cast h1.symm h1.symm)
      fun t => ?_
  refine Eq.trans (congrArg (FurtherNotions.SpinReduction.orthogonalize n) (Subtype.ext (hδ t).symm :
    Matrix.rotationLoop i j h (Circle.exp (2 * Real.pi * t)) =
      FurtherNotions.SpinReduction.toDetPos n (FurtherNotions.SpinReduction.rotation n (δ t)))) ?_
  exact FurtherNotions.SpinReduction.orthogonalize_toDetPos _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The matrix of a frame in the framing `s`: the frame `p` at the point `x` is the frame `s x`
changed by the matrix. -/
def framingMatrix [FiniteDimensional ℝ E] (s : C(M, OrientedFrameBundle o))
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) :
    C(OrientedFrameBundle o, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :=
  ⟨fun p => OrientedFrameBundle.coordinates ⟨(s (OrientedFrameBundle.proj p), p), hs _⟩,
    OrientedFrameBundle.continuous_coordinates.comp (Continuous.subtype_mk (by fun_prop) _)⟩

/-- The matrix of the frame `s x` changed by `A` is `A`. -/
theorem framingMatrix_frameOfMatrix [FiniteDimensional ℝ E] (s : C(M, OrientedFrameBundle o))
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) (x : M)
    (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :
    framingMatrix s hs (OrientedFrameBundle.frameOfMatrix (s x) A) = A :=
  OrientedFrameBundle.coordinates_eq_of_frameOfMatrix_eq
    (congrArg (fun y => OrientedFrameBundle.frameOfMatrix (s y) A) (hs x))

/-- The frames of the framing along a loop have the identity matrix. -/
theorem framingMatrix_comp [FiniteDimensional ℝ E] (s : C(M, OrientedFrameBundle o))
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) (γ : C(Circle, M)) :
    (framingMatrix s hs).comp (s.comp γ) = ContinuousMap.const Circle 1 :=
  ContinuousMap.ext fun z => (congrArg (framingMatrix s hs)
    (OrientedFrameBundle.frameOfMatrix_one (s (γ z))).symm).trans
      (framingMatrix_frameOfMatrix s hs _ 1)

/-- The turn of a plane of a frame is the turn of a plane of its matrix in the framing. -/
theorem framingMatrix_rotationLoop [FiniteDimensional ℝ E] (s : C(M, OrientedFrameBundle o))
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) (z : Circle) :
    framingMatrix s hs (OrientedFrameBundle.rotationLoop p i j h z) =
      framingMatrix s hs p * Matrix.rotationLoop i j h z :=
  OrientedFrameBundle.coordinates_eq_of_frameOfMatrix_eq (by
    rw [OrientedFrameBundle.frameOfMatrix_mul]
    refine Eq.trans ?_ (OrientedFrameBundle.frameOfMatrix_rotationLoop p i j h z)
    exact congrArg (fun r => OrientedFrameBundle.frameOfMatrix r (Matrix.rotationLoop i j h z))
      (OrientedFrameBundle.frameOfMatrix_coordinates
        ⟨(s (OrientedFrameBundle.proj p), p), hs _⟩))

/-- A character of the matrices that is `-1` on the turns of planes gives, for a framing of a
connected manifold, a spin structure: its value on a loop of frames is that of the character on the
loop of matrices of the frames in the framing. -/
theorem exists_framing_eq [ConnectedSpace M] [FiniteDimensional ℝ E]
    {χ : FundamentalGroup ↥(Matrix.DetPos (Fin (finrank ℝ E))) 1 →* ℤˣ}
    (hχ : ∀ (i j : Fin (finrank ℝ E)) (h : i ≠ j), χ (Matrix.rotationClass i j h) = -1)
    (s : C(M, OrientedFrameBundle o)) (hs : ∀ x, OrientedFrameBundle.proj (s x) = x)
    (p₀ : OrientedFrameBundle o) :
    ∃ σ : SpinStructureB o p₀, ∀ (ℓ : C(Circle, OrientedFrameBundle o))
      (g : FundamentalGroup (OrientedFrameBundle o) p₀) (m : FundamentalGroup ↥(Matrix.DetPos _) 1),
        FundamentalGroup.RepresentsLoop g ℓ →
          FundamentalGroup.RepresentsLoop m ((framingMatrix s hs).comp ℓ) → σ.1 g = χ m := by
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ E))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  let T := framingMatrix s hs
  let q : Path (T p₀) 1 := PathConnectedSpace.somePath _ _
  let ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* ℤˣ :=
    χ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom.comp
      (FundamentalGroup.map T p₀))
  have hξ : ∀ (ℓ : C(Circle, OrientedFrameBundle o))
      (g : FundamentalGroup (OrientedFrameBundle o) p₀) (m : FundamentalGroup ↥(Matrix.DetPos _) 1),
        FundamentalGroup.RepresentsLoop g ℓ → FundamentalGroup.RepresentsLoop m (T.comp ℓ) →
          ξ g = χ m := fun ℓ g m hg hm =>
    FundamentalGroup.RepresentsLoop.map_eq χ
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 (hg.map T)) hm
  refine ⟨⟨ξ, fun p i j h g hg => (hξ _ _ _ hg ?_).trans (hχ i j h)⟩, hξ⟩
  let r : Path 1 (T p) := PathConnectedSpace.somePath _ _
  have h1 : (Matrix.rotationLoop i j h).Homotopic
      (T.comp (OrientedFrameBundle.rotationLoop p i j h)) :=
    ⟨⟨⟨fun z => r z.1 * Matrix.rotationLoop i j h z.2, by fun_prop⟩, fun z => by simp,
      fun z => by simp [T, framingMatrix_rotationLoop]⟩⟩
  exact (FundamentalGroup.representsLoop_cast_circleLoop _ _).of_homotopic h1

/-- A connected oriented manifold with a framing `s` has exactly one spin structure that is `1` on
every loop of frames of `s`. -/
theorem existsUnique_framing [ConnectedSpace M] (s : C(M, OrientedFrameBundle o))
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) (p₀ : OrientedFrameBundle o) :
    ∃! σ : SpinStructureB o p₀, ∀ (γ : C(Circle, M)) (g : FundamentalGroup _ p₀),
      FundamentalGroup.RepresentsLoop g (s.comp γ) → σ.1 g = 1 := by
  obtain ⟨χ, hχ⟩ := exists_turnCharacter (finrank ℝ E)
  have : FiniteDimensional ℝ E := by
    obtain ⟨b, -⟩ := p₀.2
    exact Module.Finite.of_basis (show Basis _ ℝ E from b)
  obtain ⟨σ, hσ⟩ := exists_framing_eq hχ s hs p₀
  have hone : ∀ (γ : C(Circle, M)) (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      FundamentalGroup.RepresentsLoop g (s.comp γ) → σ.1 g = 1 := fun γ g hg => by
    refine (hσ _ g 1 hg ?_).trans (map_one χ)
    rw [framingMatrix_comp]
    exact (FundamentalGroup.representsLoop_const_iff 1).2 ⟨Joined.refl _, rfl⟩
  refine ⟨σ, hone, fun τ hτ => ?_⟩
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq σ τ
  suffices hα : α = 1 by
    subst hα
    exact Subtype.ext (MonoidHom.ext fun g => mul_one _)
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  refine MonoidHom.ext fun h => ?_
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self h
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ (s.comp γ)
  have h1 : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) γ := by
    have h2 := hg.map OrientedFrameBundle.proj
    have h3 : OrientedFrameBundle.proj.comp (s.comp γ) = γ := ContinuousMap.ext fun z => hs (γ z)
    rwa [h3] at h2
  have h4 : σ.1 g * α (FundamentalGroup.map OrientedFrameBundle.proj p₀ g) = 1 := hτ γ g hg
  rw [hone γ g hg, one_mul] at h4
  exact (FundamentalGroup.RepresentsLoop.map_eq α hγ h1).trans h4

/-- The spin structure of a framing is `-1` on the frames of the framing along a loop, turned once
around in a coordinate plane on the way. -/
theorem framing_apply_turned [ConnectedSpace M] {s : C(M, OrientedFrameBundle o)}
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) {p₀ : OrientedFrameBundle o}
    {σ : SpinStructureB o p₀} (hσ : ∀ (γ : C(Circle, M)) (g : FundamentalGroup _ p₀),
      FundamentalGroup.RepresentsLoop g (s.comp γ) → σ.1 g = 1)
    {i j : Fin (finrank ℝ E)} (h : i ≠ j) (γ : C(Circle, M)) {ℓ : C(Circle, OrientedFrameBundle o)}
    (hℓ : ∀ z, ℓ z = OrientedFrameBundle.rotationLoop (s (γ z)) i j h z)
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : FundamentalGroup.RepresentsLoop g ℓ) :
    σ.1 g = -1 := by
  obtain ⟨χ, hχ⟩ := exists_turnCharacter (finrank ℝ E)
  have : FiniteDimensional ℝ E := by
    obtain ⟨b, -⟩ := p₀.2
    exact Module.Finite.of_basis (show Basis _ ℝ E from b)
  obtain ⟨τ, hτ⟩ := exists_framing_eq hχ s hs p₀
  have h1 : σ = τ := (existsUnique_framing s hs p₀).unique hσ fun γ g hg => by
    refine (hτ _ g 1 hg ?_).trans (map_one χ)
    rw [framingMatrix_comp]
    exact (FundamentalGroup.representsLoop_const_iff 1).2 ⟨Joined.refl _, rfl⟩
  have h2 : (framingMatrix s hs).comp ℓ = Matrix.rotationLoop i j h := ContinuousMap.ext fun z => by
    rw [ContinuousMap.comp_apply, hℓ, ← OrientedFrameBundle.frameOfMatrix_rotationLoop]
    exact framingMatrix_frameOfMatrix s hs _ _
  rw [h1]
  refine (hτ ℓ g (Matrix.rotationClass i j h) hg ?_).trans (hχ i j h)
  rw [h2]
  exact FundamentalGroup.representsLoop_cast_circleLoop _ _

end Published2.SpinStructure
