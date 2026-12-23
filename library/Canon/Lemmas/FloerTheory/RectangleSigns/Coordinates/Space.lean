/-
Spaces of rectangles read as zeros of the equation in chart families.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliLocal

/-!
# Spaces of rectangles with their readings

A set of rectangles with given vertices is a space of rectangles when the family has coefficients
in the chart families and rectangles of the set near one with a section have near sections that
solve the equation.  At a reading the equation in the height and the section is smooth, with the
derivative `heightLinearization`, and the coordinate of a form at a point is the value of the form
at the section.

## Main definitions

* `FloerTheory.RectangleSigns.IsRectangleSpace`: the spaces.

## Main results

* `FloerTheory.RectangleSigns.isRectangleSpace_of_moved`: the pieces of a moved family.
* `FloerTheory.RectangleSigns.IsRectangleSpace.hasStrictFDerivAt`: the derivative at a reading.
* `FloerTheory.RectangleSigns.IsRectangleSpace.eventually_exists_reading`: nearby readings.
* `FloerTheory.RectangleSigns.IsRectangleSpace.continuousAt_coordinate`: coordinates are continuous.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The set `M` of rectangles of the family `J` with the vertices `x`, `y`, `z`, `v` is a space:
the family has coefficients in every chart family and near rectangles of `M` have near
sections. -/
structure IsRectangleSpace (a b c e : Fin d → Circle → S) (J : RectangleFields S d)
    (x y z v : SymmetricProductSpace S d)
    (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))) : Prop where
  smooth : ∀ q ∈ M, IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2
  coeff : ∀ (x y z v : SymmetricProductSpace S d) (h : ℝ), 1 / 5 ≤ h →
    ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ R : ℝ),
      IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R →
      ∃ R', Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ)
        ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
        (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
  nearby : HasNearbyRectangleSections a b c e 4 (fun _ : Unit => J) fun _ => M

variable {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}

/-- **A piece of the rectangles of a moved family** is a space. -/
theorem isRectangleSpace_of_moved {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {σ : Fin 4 → ℝ → ℝ} (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hJ : IsMovedRectangleFamily V g P σ J)
    (hM : ∀ q ∈ M, IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2)
    (hsec : HasNearbyRectangleSections a b c e 4 (fun _ : Unit => J) fun _ => M) :
    IsRectangleSpace a b c e J x y z v M where
  smooth := hM
  coeff x y z v h hh Φ Ψ V₀ W₀ ρ R hc :=
    hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc univ _ isOpen_univ (hJ.isSmoothRectangleFamilies 0)
  nearby := hsec

/-- A section of a chart family is read off from its rectangle at the moved points. -/
theorem inverse_reading {h : ℝ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
    {x y z v : SymmetricProductSpace S d}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R δ : ℝ} {ξ : ℝ × ℝ → Fin d → ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V₀ W₀ ρ R)
    (hs : IsBandSection h Φ ρ δ ξ u) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ rectangleStrip h) :
    (p₀, stripForm u (bandPoint h δ p₀)) ∈ W₀ ∧
      Ψ (p₀, stripForm u (bandPoint h δ p₀)) = ξ p₀ := by
  obtain ⟨r, hr, hle⟩ := hs.1
  rw [hs.2 p₀ hp₀]
  exact hc.left_inv (p₀, ξ p₀)
    (hc.subset_source ⟨hp₀, mem_ball_zero_iff.2 ((hle p₀ hp₀).trans_lt hr)⟩)

variable {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d hh}

/-- The sections of the strip of a rectangle form a Banach space. -/
instance completeSpace_rectangleW : CompleteSpace (RectangleW d hh) :=
  Punctured.completeSpace_puncturedSections (by norm_num) (by norm_num)

/-- The coordinate at a reading is the value of the form at the section. -/
theorem IsRectangleReading.coordinate_eq (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) (α : ℝ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ rectangleStrip h) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    rectangleCoordinate h Ψ α p₀ ℓ q = α * (h + δ) + ℓ (Punctured.rep ξ p₀) := by
  obtain ⟨x, y, z, v, V₀, W₀, ρ, R, -, hc, hq, -, hs, -⟩ := hr
  rw [rectangleCoordinate, hq, add_sub_cancel_left, (inverse_reading hc hs hp₀).2]

/-- Near a reading the equation is smooth with the derivative `heightLinearization`. -/
theorem IsRectangleSpace.eventually_contDiffAt (hS : IsRectangleSpace a b c e J x y z v M)
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) :
    ∀ᶠ ζ : ℝ × RectangleW d hh in 𝓝 (δ, ξ),
      ContDiffAt ℝ ∞ (fun ζ : ℝ × RectangleW d hh => rectangleEquation h Φ
          (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, ζ.1), ζ.2)) ζ ∧
        fderiv ℝ (fun ζ : ℝ × RectangleW d hh => rectangleEquation h Φ
          (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, ζ.1), ζ.2)) ζ =
          heightLinearization J hh Φ ζ.1 ζ.2 := by
  obtain ⟨x', y', z', v', V₀, W₀, ρ, R, -, hc, -, hδ, hs, -⟩ := hr
  obtain ⟨R', hab⟩ := hS.coeff x' y' z' v' h hh Φ Ψ V₀ W₀ ρ R hc
  set ι : ℝ × RectangleW d hh →L[ℝ] (EuclideanSpace ℝ (Fin 0) × ℝ) × RectangleW d hh :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).prodMap
      (ContinuousLinearMap.id ℝ (RectangleW d hh)) with hι
  have hdom : ι (δ, ξ) ∈ Punctured.puncturedDomain (p := 4)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨mem_univ _, abs_lt.1 hδ⟩, hs.exists_norm_le⟩
  filter_upwards [ι.continuous.continuousAt.eventually_mem
    ((Punctured.isOpen_puncturedDomain (by norm_num) (by norm_num) hab.isOpen ρ).mem_nhds hdom)]
    with ζ hζ
  have hd := contDiffAt_rectangleEquation (p := 4) (by norm_num) (by norm_num) hab hζ
  refine ⟨hd.comp ζ ι.contDiff.contDiffAt, ?_⟩
  exact ((hd.differentiableAt (by simp)).hasFDerivAt.comp ζ ι.hasFDerivAt).fderiv

/-- **The derivative at a reading.** -/
theorem IsRectangleSpace.hasStrictFDerivAt (hS : IsRectangleSpace a b c e J x y z v M)
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) :
    HasStrictFDerivAt (fun ζ : ℝ × RectangleW d hh => rectangleEquation h Φ
      (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, ζ.1), ζ.2))
      (heightLinearization J hh Φ δ ξ) (δ, ξ) := by
  obtain ⟨hd, he⟩ := (hS.eventually_contDiffAt hr).self_of_nhds
  exact he ▸ hd.hasStrictFDerivAt (by simp)

/-- The derivative is continuous at a reading. -/
theorem IsRectangleSpace.continuousAt_linearization (hS : IsRectangleSpace a b c e J x y z v M)
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) :
    ContinuousAt (fun ζ : ℝ × RectangleW d hh => heightLinearization J hh Φ ζ.1 ζ.2) (δ, ξ) :=
  ((hS.eventually_contDiffAt hr).self_of_nhds.1.continuousAt_fderiv (by simp)).congr
    ((hS.eventually_contDiffAt hr).mono fun _ h => h.2)

/-- The part in the sections is continuous at a reading. -/
theorem IsRectangleSpace.continuousAt_slice (hS : IsRectangleSpace a b c e J x y z v M)
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ) :
    ContinuousAt (fun ζ : ℝ × RectangleW d hh => sliceLinearization J hh Φ ζ.1 ζ.2) (δ, ξ) :=
  (hS.continuousAt_linearization hr).clm_comp continuousAt_const

/-- The readings of a rectangle of a space keep its vertices. -/
theorem IsRectangleSpace.vertices_eq (hS : IsRectangleSpace a b c e J x y z v M) (hq : q ∈ M)
    {x' y' z' v' : SymmetricProductSpace S d}
    (hsm : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x' y' z' v' q.1 q.2) :
    x' = x ∧ y' = y ∧ z' = z ∧ v' = v :=
  have e₀ := fun k =>
    (apply_rectangleVertex hsm.2.1 k).symm.trans (apply_rectangleVertex (hS.smooth q hq).2.1 k)
  ⟨e₀ 0, e₀ 1, e₀ 2, e₀ 3⟩

/-- **Nearby rectangles have nearby readings** at a reading with Fredholm part in the sections. -/
theorem IsRectangleSpace.eventually_exists_reading (hS : IsRectangleSpace a b c e J x y z v M)
    {u : M} (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ)
    (hF : (sliceLinearization J hh Φ δ ξ).IsFredholm) {O : Set (ℝ × RectangleW d hh)}
    (hO : O ∈ 𝓝 (δ, ξ)) :
    ∀ᶠ w : M in 𝓝 u, ∃ ζ ∈ O, IsRectangleReading a b c e J w.1 hh Φ Ψ ζ.1 ζ.2 := by
  obtain ⟨x', y', z', v', V₀, W₀, ρ, R, hsm, hc, hu, hδ, hs, -⟩ := hr
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hS.vertices_eq u.2 hsm
  have hm : (h + δ, (u : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).2) = u.1 :=
    Prod.ext hu.symm rfl
  have hslice : sliceLinearization J hh Φ δ ξ =
      (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (((0 : EuclideanSpace ℝ (Fin 0)), δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) (RectangleW d hh)) :=
    ContinuousLinearMap.ext fun w => rfl
  have hnear := hS.nearby () x' y' z' v' h δ (isSpaced_pair hh) u.1.2 (hm.symm ▸ u.2) hh hδ
    (hm.symm ▸ hsm) Φ Ψ V₀ W₀ ρ R hc ξ hs (hslice ▸ hF) _
    (inter_mem hO ((continuous_fst.tendsto (δ, ξ)).eventually_mem
      (isOpen_Ioo.mem_nhds (abs_lt.1 hδ))))
  rw [hm] at hnear
  filter_upwards [((continuous_const.prodMk continuous_subtype_val).tendsto u).eventually hnear]
    with w hw
  obtain ⟨η, ⟨hη, hb⟩, hs', h0⟩ := hw w.2 (hS.smooth w.1 w.2)
  exact ⟨(w.1.1 - h, η), hη, x', y', z', v', V₀, W₀, ρ, R, hS.smooth w.1 w.2, hc,
    (add_sub_cancel _ _).symm, abs_lt.2 hb, hs', h0⟩

/-- **The coordinates are continuous** at a rectangle with a reading. -/
theorem IsRectangleSpace.continuousAt_coordinate {u : M}
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) (α : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ rectangleStrip h) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ContinuousAt (fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1) u := by
  obtain ⟨x', y', z', v', V₀, W₀, ρ, R, -, hc, hu, -, hs, -⟩ := hr
  have hfst : Continuous fun w : M =>
      (w : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).1 :=
    continuous_fst.comp continuous_subtype_val
  have hpt : Continuous fun w : M =>
      GLUB.stripPointIn ⟨p₀.1, hp₀.1.1⟩ (bandPoint h (w.1.1 - h) p₀).2 := by
    have hs : Continuous fun w : M =>
        p₀.2 + (w.1.1 - h) * rectangleBandWeight h p₀.2 := by fun_prop
    exact GLUB.continuous_stripPointIn.comp (f := fun w : M =>
      ((⟨p₀.1, hp₀.1.1⟩ : Icc (0 : ℝ) 1), (bandPoint h (w.1.1 - h) p₀).2))
      (continuous_const.prodMk hs)
  have hmap : Continuous fun w : M => (p₀, stripForm w.1.2 (bandPoint h (w.1.1 - h) p₀)) := by
    refine continuous_const.prodMk ?_
    refine (continuous_eval.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk hpt)).congr fun w => ?_
    exact GLUB.apply_stripPointIn _ _ _
  have hmem : (p₀, stripForm u.1.2 (bandPoint h (u.1.1 - h) p₀)) ∈ W₀ := by
    rw [hu, add_sub_cancel_left]
    exact (inverse_reading hc hs hp₀).1
  exact (hfst.continuousAt.const_mul α).add (ℓ.continuous.continuousAt.comp
    (f := fun w : M => Ψ (p₀, stripForm w.1.2 (bandPoint h (w.1.1 - h) p₀)))
    (ContinuousAt.comp (hc.contMDiffOn_inverse.continuousOn.continuousAt
      (hc.isOpen_target.mem_nhds hmem)) hmap.continuousAt))

end FloerTheory.RectangleSigns

end
