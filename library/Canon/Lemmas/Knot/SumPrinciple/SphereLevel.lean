/-
The cut of a smooth sphere by a transverse plane.
-/
import Canon.Lemmas.Jordan.FreeDomainPair
import Canon.Lemmas.Knot.SmoothSphere
import Canon.Lemmas.Knot.SpanningStep

/-!
# Regular levels of a smooth sphere

Let `S` be a smooth sphere of `ℝ³` (`Knot.IsSmoothSphere`) and let the plane `x = a` be
transverse to it (`Knot.IsRegularLevel ∅ S a`).  Read in the complex coordinate of the plane, the
cut `Γ` of `S` by the plane is a compact set with finitely many connected components, each of
them a smooth closed curve without double points which is closed and open in `Γ`.

If the cut is not empty and two points of the plane are marked, one of these curves bounds a
domain of the plane that the sphere does not meet and along which the sphere can be compressed:
its inside, with at most one of the marked points in it, or its outside, with both marked points
inside the curve.

## Main statements

* `Knot.IsSmoothSphere.isCompact_level`, `Knot.IsSmoothSphere.finite_connectedComponents_level`:
  the cut is compact and has finitely many components.
* `Knot.IsSmoothSphere.exists_circle_level`: each component of the cut is a smooth Jordan curve,
  and the rest of the cut is closed.
* `Knot.IsSmoothSphere.exists_free_circle_level`: the selection of a curve with a free
  complementary domain.
* `Knot.IsSmoothSphere.lt_or_gt_of_forall_ne`: a smooth sphere that misses the plane lies on one
  side of it.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

namespace IsSmoothSphere

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}

/-- The part of a smooth sphere on a plane `x = a` is the image of the cut, read in the complex
coordinate of the plane. -/
theorem inter_level_eq_image (S : Set (EuclideanSpace ℝ (Fin 3))) (a : ℝ) :
    S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a} = levelPoint a '' (levelPoint a ⁻¹' S) := by
  apply Subset.antisymm
  · rintro p ⟨hpS, hpa⟩
    have hp : levelPoint a (planeCoord p) = p := levelPoint_planeCoord_of_eq hpa
    exact ⟨planeCoord p, by rw [mem_preimage, hp]; exact hpS, hp⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

/-- The cut of a smooth sphere by a plane `x = a`, read in the complex coordinate of the plane,
is compact. -/
theorem isCompact_level (hS : IsSmoothSphere S) (a : ℝ) : IsCompact (levelPoint a ⁻¹' S) := by
  have hc : IsCompact (S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a}) :=
    hS.isCompact.inter_right
      (isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const)
  have h : levelPoint a ⁻¹' S =
      planeCoord '' (S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a}) := by
    rw [inter_level_eq_image, image_image]
    simp
  rw [h]
  exact hc.image continuous_planeCoord

/-- The cut of a smooth sphere by a transverse plane `x = a`, read in the complex coordinate of
the plane, has finitely many connected components. -/
theorem finite_connectedComponents_level (hS : IsSmoothSphere S)
    (hreg : IsRegularLevel ∅ S a) : Finite (ConnectedComponents ↥(levelPoint a ⁻¹' S)) := by
  have hfin : Finite (ConnectedComponents ↥(S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a})) :=
    hS.isSpanning.finite_connectedComponents_level hreg
  have hmaps : MapsTo planeCoord (S ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = a})
      (levelPoint a ⁻¹' S) := fun p hp => by
    show levelPoint a (planeCoord p) ∈ S
    rw [levelPoint_planeCoord_of_eq hp.2]
    exact hp.1
  have hf : Continuous (hmaps.restrict planeCoord _ _) :=
    continuous_planeCoord.continuousOn.mapsToRestrict hmaps
  refine Finite.of_surjective hf.connectedComponentsMap fun y => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe y
  exact ⟨ConnectedComponents.mk ⟨levelPoint a z, hz, rfl⟩, congrArg ConnectedComponents.mk
    (Subtype.ext (planeCoord_levelPoint a z))⟩

/-- **The curves of a regular level of a smooth sphere.**  If the plane `x = a` is transverse to
the smooth sphere `S`, the connected component of each point of the cut, read in the complex
coordinate of the plane, is a closed curve without double points: the image of an injective
continuous map of the circle.  The curve is smooth and regular, and the rest of the cut is a
closed set. -/
theorem exists_circle_level (hS : IsSmoothSphere S) (hreg : IsRegularLevel ∅ S a) {x : ℂ}
    (hx : x ∈ levelPoint a ⁻¹' S) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn (levelPoint a ⁻¹' S) x ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧
      IsClosed (levelPoint a ⁻¹' S \ range γ) := by
  set X : Set (EuclideanSpace ℝ (Fin 3)) := S ∩ {p | p 0 = a} with hX
  set Γ : Set ℂ := levelPoint a ⁻¹' S with hΓ
  have hXlev : ∀ p ∈ X, p 0 = a := fun p hp => hp.2
  have hΓX : levelPoint a ⁻¹' X = Γ := by
    ext z
    simp [hX, hΓ]
  have hcomp : levelPoint a ⁻¹' connectedComponentIn X (levelPoint a x) =
      connectedComponentIn Γ x := by
    have h := preimage_levelPoint_connectedComponentIn hXlev (z := x) ⟨hx, rfl⟩
    rwa [hΓX] at h
  have hfinΓ : Finite (ConnectedComponents ↥Γ) := hS.finite_connectedComponents_level hreg
  obtain ⟨γ, hγ, hinj, hγr⟩ :=
    hS.isSpanning.exists_circle_of_isRegularLevel hreg hx rfl (disjoint_empty _)
  have hγr' : range γ = connectedComponentIn Γ x := by
    rw [← hcomp, ← hγr, preimage_image_eq _ (levelPoint_injective a)]
  have hJsub : range γ ⊆ Γ := hγr' ▸ connectedComponentIn_subset Γ x
  have hcl : IsClosed (Γ \ range γ) := by
    rw [hγr']
    exact (hS.isCompact_level a).isClosed.diff_connectedComponentIn x
  refine ⟨γ, hγ, hinj, hγr', fun z hz => ?_, hcl⟩
  have hzS : levelPoint a z ∈ S := hJsub hz
  obtain ⟨w, hw, hw0⟩ := hreg.1 _ hzS rfl
  have h1 : PlaneCurve.IsCurveAt Γ z := isCurveAt_level (hS.isSurfaceAt hzS) hzS hw hw0
  refine h1.of_inter_eq hcl.isOpen_compl (fun h => h.2 hz) ?_
  ext v
  simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, not_and, not_not]
  constructor
  · rintro ⟨hvΓ, hv⟩
    exact ⟨hv hvΓ, fun _ => hv hvΓ⟩
  · rintro ⟨hv, -⟩
    exact ⟨hJsub hv, fun _ => hv⟩

/-- **A curve of a regular level with a free complementary domain.**  Let the plane `x = a` be
transverse to the smooth sphere `S` and meet it, and let `z₀`, `z₁` be two points of the plane,
in its complex coordinate.  Then the cut of `S` by the plane contains a smooth closed curve
without double points, closed and open in the cut, of one of two kinds: either no point inside
the curve lies on `S` and the inside does not contain both `z₀` and `z₁`; or no point outside
the curve lies on `S` and both `z₀` and `z₁` are inside the curve. -/
theorem exists_free_circle_level (hS : IsSmoothSphere S) (hreg : IsRegularLevel ∅ S a)
    (hne : (levelPoint a ⁻¹' S).Nonempty) (z₀ z₁ : ℂ) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, levelPoint a z ∈ S) ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧
      IsClosed (levelPoint a ⁻¹' S \ range γ) ∧
      (((∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S) ∧
          ¬ (z₀ ∈ Jordan.inside (range γ) ∧ z₁ ∈ Jordan.inside (range γ))) ∨
        ((∀ z ∈ Jordan.outside (range γ), levelPoint a z ∉ S) ∧
          z₀ ∈ Jordan.inside (range γ) ∧ z₁ ∈ Jordan.inside (range γ))) := by
  have hfinΓ : Finite (ConnectedComponents ↥(levelPoint a ⁻¹' S)) :=
    hS.finite_connectedComponents_level hreg
  have hJ : ∀ x ∈ levelPoint a ⁻¹' S, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn (levelPoint a ⁻¹' S) x := by
    intro x hx
    obtain ⟨γ, hγ, hinj, hγr, -⟩ := hS.exists_circle_level hreg hx
    exact ⟨γ, hγ, hinj, hγr⟩
  obtain ⟨x, hx, hfree⟩ := PlaneCurve.exists_free_inside_or_outside hne hJ z₀ z₁
  obtain ⟨γ, hγ, hinj, hγr, hsm, hcl⟩ := hS.exists_circle_level hreg hx
  have hJsub : range γ ⊆ levelPoint a ⁻¹' S := hγr ▸ connectedComponentIn_subset _ x
  refine ⟨γ, hγ, hinj, fun z hz => hJsub hz, hsm, hcl, ?_⟩
  rw [hγr]
  rcases hfree with ⟨hin, hz⟩ | ⟨hout, hz⟩
  · refine Or.inl ⟨fun z hz hzS => ?_, hz⟩
    have : z ∈ Jordan.inside (connectedComponentIn (levelPoint a ⁻¹' S) x) ∩
        levelPoint a ⁻¹' S := ⟨hz, hzS⟩
    rw [hin] at this
    exact this
  · refine Or.inr ⟨fun z hz hzS => ?_, hz⟩
    have : z ∈ Jordan.outside (connectedComponentIn (levelPoint a ⁻¹' S) x) ∩
        levelPoint a ⁻¹' S := ⟨hz, hzS⟩
    rw [hout] at this
    exact this

/-- **A smooth sphere that misses a plane lies on one side of it.**  If no point of the smooth
sphere `S` has first coordinate `a`, then either all its points have first coordinate less than
`a`, or all of them have first coordinate greater than `a`: the sphere is connected. -/
theorem lt_or_gt_of_forall_ne (hS : IsSmoothSphere S) (h : ∀ p ∈ S, p 0 ≠ a) :
    (∀ p ∈ S, p 0 < a) ∨ ∀ p ∈ S, a < p 0 := by
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hpre : IsPreconnected ((fun p : EuclideanSpace ℝ (Fin 3) => p 0) '' S) :=
    hS.isConnected.isPreconnected.image _ hcont.continuousOn
  have hord := hpre.ordConnected
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqa⟩⟩ := hcon
  have hmem : a ∈ (fun p : EuclideanSpace ℝ (Fin 3) => p 0) '' S :=
    hord.out (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) ⟨hqa, hpa⟩
  obtain ⟨r, hr, hra⟩ := hmem
  exact h r hr hra

end IsSmoothSphere

end Knot
