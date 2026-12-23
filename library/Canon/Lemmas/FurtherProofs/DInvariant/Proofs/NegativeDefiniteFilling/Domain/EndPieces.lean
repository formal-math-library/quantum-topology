import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.CollarFrame

/-!
# Ends of a gluing

Near its incoming end a gluing is its first piece and near its outgoing end its second piece, so
there a structure of the gluing and one of the piece which the inclusion intertwines have the
same field, and restrict to the same class.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.tubeRead_eq_of_intertwine`: readings of intertwined
  structures.
* `FurtherProofs.DInvariant.FloerAnalysis.endField_inEnd_of_isGluing`,
  `FurtherProofs.DInvariant.FloerAnalysis.endField_outEnd_of_isGluing`. -/

open Set Function Filter

open scoped Manifold ContDiff Topology

open FloerAnalysis.LoopSurgery FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

@[reducible] private def E4 : Type := EuclideanSpace ℝ (Fin 4)

section Reading

variable {Z X : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  [IsManifold (𝓡∂ 4) ∞ Z] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oZ : Manifold.Orientation (𝓡∂ 4) Z}
  {oX : Manifold.Orientation (𝓡∂ 4) X} {Y : Type*} [TopologicalSpace Y] {b : Y → Z} {b' : Y → X}
  {A : ∀ y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b y)}
  {A' : ∀ y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b' y)}

/-- Structures which a map of frames intertwines have one reading. -/
theorem tubeRead_eq_of_intertwine (hA : IsTubeReading oZ b A) (hA' : IsTubeReading oX b' A')
    (y : Y) {J : TangentSpace (𝓡∂ 4) (b y) →L[ℝ] TangentSpace (𝓡∂ 4) (b y)}
    {J' : TangentSpace (𝓡∂ 4) (b' y) →L[ℝ] TangentSpace (𝓡∂ 4) (b' y)}
    (L : TangentSpace (𝓡∂ 4) (b y) →L[ℝ] TangentSpace (𝓡∂ 4) (b' y))
    (hL : ∀ v, L (A y v) = A' y v) (hJ : ∀ u, J' (L u) = L (J u)) :
    tubeRead (A' y) J' = tubeRead (A y) J :=
  ContinuousLinearMap.ext fun v => (hA'.bijective y).1 <| by
    rw [hA'.apply_tubeRead, ← hL, hJ, ← hA.apply_tubeRead, hL]

end Reading

/-- The points of small coordinate are near the end of the half line. -/
private theorem setOf_coord_lt_mem_nhds {Y : Type} [TopologicalSpace Y] {ε : ℝ} (hε : 0 < ε)
    (y : Y) : {p : EuclideanHalfSpace 1 × Y | p.1.1 0 < ε} ∈ 𝓝 ((0 : EuclideanHalfSpace 1), y) :=
  (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
    (show (0 : ℝ) < ε from hε)

/-- Where a map carries one collar to another it carries the frame of one to that of the other. -/
theorem mfderiv_collarFrame_of_eventuallyEq {Z X : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {c : EuclideanHalfSpace 1 × Y → Z} {c' : EuclideanHalfSpace 1 × Y → X} {f : Z → X}
    {p : EuclideanHalfSpace 1 × Y} (hf : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f (c p))
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p) (heq : f ∘ c =ᶠ[𝓝 p] c') (σ : ℝ)
    (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y) (v : TubeVector) :
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) f (c p) (collarFrame σ c e p v) : E4) = collarFrame σ c' e p v := by
  have h1 := (hf.hasMFDerivAt.comp p hc.hasMFDerivAt).mfderiv.symm.trans heq.mfderiv_eq
  exact congrArg (fun L => L (collarVector σ e p.2 v)) h1

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)

include h

/-- **The field of a gluing on its incoming end** is that of its first piece. -/
theorem endField_inEnd_of_isGluing {e : ∀ y : A.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame A.orientation e)
    (J : ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (J₁ : ∀ x : W₁.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (hJ : ∀ y v, J (j₁ (W₁.inCollar (0, y))) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.inCollar (0, y)) v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.inCollar (0, y)) (J₁ (W₁.inCollar (0, y)) v)) :
    endField (fun y => W.inCollar (0, y)) e (fun y => collarFrame (-1) W.inCollar e (0, y)) J =
      endField (fun y => W₁.inCollar (0, y)) e (fun y => collarFrame (-1) W₁.inCollar e (0, y))
        J₁ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  funext y
  have hev : j₁ ∘ W₁.inCollar =ᶠ[𝓝 (0, y)] W.inCollar :=
    eventually_of_mem (setOf_coord_lt_mem_nhds hε y) hc
  have hpt : j₁ (W₁.inCollar (0, y)) = W.inCollar (0, y) := hev.eq_of_nhds
  have key : ∀ x, x = j₁ (W₁.inCollar (0, y)) → ∀ u : E4,
      ((J x : E4 →L[ℝ] E4) u : E4) = (J (j₁ (W₁.inCollar (0, y))) : E4 →L[ℝ] E4) u :=
    fun x hx u => by rw [hx]
  refine congrArg (e y) (congrArg upright ?_)
  exact tubeRead_eq_of_intertwine (isEndFrame_inEnd W₁ 0 he).reading
    (isEndFrame_inEnd W 0 he).reading y
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.inCollar (0, y)) : E4 →L[ℝ] E4)
    (fun v => mfderiv_collarFrame_of_eventuallyEq (h.contMDiff_left.mdifferentiableAt (by simp))
      ((W₁.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)) hev (-1) e v)
    fun u => (key _ hpt.symm _).trans (hJ y u)

/-- **The field of a gluing on its outgoing end** is that of its second piece. -/
theorem endField_outEnd_of_isGluing {e : ∀ y : C.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame C.orientation e)
    (J : ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (J₂ : ∀ x : W₂.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (hJ : ∀ y v, J (j₂ (W₂.outCollar (0, y)))
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.outCollar (0, y)) v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.outCollar (0, y)) (J₂ (W₂.outCollar (0, y)) v)) :
    endField (fun y => W.outCollar (0, y)) e (fun y => collarFrame 1 W.outCollar e (0, y)) J =
      endField (fun y => W₂.outCollar (0, y)) e (fun y => collarFrame 1 W₂.outCollar e (0, y))
        J₂ := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  funext y
  have hev : j₂ ∘ W₂.outCollar =ᶠ[𝓝 (0, y)] W.outCollar :=
    eventually_of_mem (setOf_coord_lt_mem_nhds hε y) hc
  have hpt : j₂ (W₂.outCollar (0, y)) = W.outCollar (0, y) := hev.eq_of_nhds
  have key : ∀ x, x = j₂ (W₂.outCollar (0, y)) → ∀ u : E4,
      ((J x : E4 →L[ℝ] E4) u : E4) = (J (j₂ (W₂.outCollar (0, y))) : E4 →L[ℝ] E4) u :=
    fun x hx u => by rw [hx]
  refine congrArg (e y) (congrArg upright ?_)
  exact tubeRead_eq_of_intertwine (isEndFrame_outEnd W₂ 0 he).reading
    (isEndFrame_outEnd W 0 he).reading y
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.outCollar (0, y)) : E4 →L[ℝ] E4)
    (fun v => mfderiv_collarFrame_of_eventuallyEq (h.contMDiff_right.mdifferentiableAt (by simp))
      ((W₂.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)) hev 1 e v)
    fun u => (key _ hpt.symm _).trans (hJ y u)

end FurtherProofs.DInvariant.FloerAnalysis

end
