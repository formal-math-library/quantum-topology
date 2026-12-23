/-
Flat circles in any plane through the horizontal axis, framed at any constant angle.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Unknot

/-!
# Tilted circles

The round circle of the cube, turned about the first coordinate axis through the centre and framed
at a constant angle to the normal of its plane, can be deformed to the round annulus, whatever
its direction. So beside a graph it counts with the dimension of its colour.

## Main definitions

* `LatticeConjectures.Skein.tiltedCircle`: the circles.

## Main results

* `LatticeConjectures.Skein.isDeformableTo_tiltedCircle`: the deformation to the round annulus.
* `LatticeConjectures.Skein.IsRegionInvariant.map_sup_tiltedCircle`: their value beside a graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The second axis of the plane turned by the angle `φ` about the first axis. -/
def tiltedAxis (φ : ℝ) : ℝ × ℝ × ℝ :=
  (0, Real.cos φ, Real.sin φ)

/-- The unit radius at the parameter `s` of the circle in the plane turned by `φ`. -/
def tiltedRadius (φ s : ℝ) : ℝ × ℝ × ℝ :=
  Real.cos (2 * Real.pi * s) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    Real.sin (2 * Real.pi * s) • tiltedAxis φ

/-- The circle of radius `1 / 4` round the centre of the cube in the plane turned by `φ`. -/
def tiltedStrand (φ s : ℝ) : ℝ × ℝ × ℝ :=
  ((1 : ℝ) / 2, (1 : ℝ) / 2, (1 : ℝ) / 2) + (1 / 4 : ℝ) • tiltedRadius φ s

/-- The framing at the angle `a` to the normal of the plane turned by `φ`, towards the radius. -/
def tiltedFraming (φ a s : ℝ) : ℝ × ℝ × ℝ :=
  Real.cos a • ((0 : ℝ), -Real.sin φ, Real.cos φ) + Real.sin a • tiltedRadius φ s

/-- The circle is smooth in the angle and the parameter. -/
theorem contDiff_tiltedStrand : ContDiff ℝ ∞ fun z : ℝ × ℝ => tiltedStrand z.1 z.2 := by
  simp only [tiltedStrand, tiltedRadius, tiltedAxis]
  fun_prop

/-- The framing is smooth in the angles and the parameter. -/
theorem contDiff_tiltedFraming :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => tiltedFraming z.1 z.2.1 z.2.2 := by
  simp only [tiltedFraming, tiltedRadius, tiltedAxis]
  fun_prop

/-- The velocity of the circle. -/
theorem deriv_tiltedStrand (φ s : ℝ) :
    deriv (tiltedStrand φ) s = (-(Real.pi / 2 * Real.sin (2 * Real.pi * s)),
      Real.pi / 2 * Real.cos (2 * Real.pi * s) * Real.cos φ,
      Real.pi / 2 * Real.cos (2 * Real.pi * s) * Real.sin φ) := by
  have hx : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h : HasDerivAt (fun t => (((1 : ℝ) / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
      1 / 2 + 1 / 4 * Real.cos φ * Real.sin (2 * Real.pi * t),
      1 / 2 + 1 / 4 * Real.sin φ * Real.sin (2 * Real.pi * t)) : ℝ × ℝ × ℝ))
      (1 / 4 * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)),
        1 / 4 * Real.cos φ * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)),
        1 / 4 * Real.sin φ * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
    ((hx.cos.const_mul (1 / 4)).const_add (1 / 2)).prodMk
      (((hx.sin.const_mul (1 / 4 * Real.cos φ)).const_add (1 / 2)).prodMk
        ((hx.sin.const_mul (1 / 4 * Real.sin φ)).const_add (1 / 2)))
  have e : tiltedStrand φ = fun t => (((1 : ℝ) / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
      1 / 2 + 1 / 4 * Real.cos φ * Real.sin (2 * Real.pi * t),
      1 / 2 + 1 / 4 * Real.sin φ * Real.sin (2 * Real.pi * t)) : ℝ × ℝ × ℝ) := by
    funext t
    simp only [tiltedStrand, tiltedRadius, tiltedAxis, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  rw [e, h.deriv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The framing is nowhere tangent to the circle. -/
theorem linearIndependent_tiltedFraming (φ a s : ℝ) :
    LinearIndependent ℝ ![deriv (tiltedStrand φ) s, tiltedFraming φ a s] := by
  rw [deriv_tiltedStrand, LinearIndependent.pair_iff]
  intro x y h
  simp only [tiltedFraming, tiltedRadius, tiltedAxis, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e₁ := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e₂ := Real.sin_sq_add_cos_sq φ
  have e₃ := Real.sin_sq_add_cos_sq a
  set c := Real.cos (2 * Real.pi * s)
  set d := Real.sin (2 * Real.pi * s)
  -- inner products with the unit tangent, the normal and the radius
  have hx : x * (Real.pi / 2) = 0 := by
    linear_combination (-d) * h1 + c * Real.cos φ * h2 + c * Real.sin φ * h3 -
      x * (Real.pi / 2) * e₁ - (x * (Real.pi / 2) * c ^ 2 + y * Real.sin a * c * d) * e₂
  have hx0 : x = 0 := by simpa [Real.pi_ne_zero] using hx
  subst hx0
  have hn : y * Real.cos a = 0 := by
    linear_combination (-Real.sin φ) * h2 + Real.cos φ * h3 - y * Real.cos a * e₂
  have hr : y * Real.sin a = 0 := by
    linear_combination c * h1 + d * Real.cos φ * h2 + d * Real.sin φ * h3 -
      y * Real.sin a * e₁ - y * Real.sin a * d ^ 2 * e₂
  exact ⟨rfl, by linear_combination Real.cos a * hn + Real.sin a * hr - y * e₃⟩

/-- Two parameters give the same point of the circle only if they give the same point of the
round circle. -/
theorem roundStrand_eq_of_tiltedStrand_eq {φ s s' : ℝ}
    (h : tiltedStrand φ s = tiltedStrand φ s') : roundStrand s = roundStrand s' := by
  simp only [tiltedStrand, tiltedRadius, tiltedAxis, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [roundStrand, Prod.mk.injEq, and_true]
  refine ⟨by linear_combination h1, ?_⟩
  linear_combination Real.cos φ * h2 + Real.sin φ * h3 -
    1 / 4 * (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * s')) * Real.sin_sq_add_cos_sq φ

/-- The circle lies in the open cube. -/
theorem tiltedStrand_mem_openCube (φ s : ℝ) : tiltedStrand φ s ∈ openCube := by
  have h1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
  have h2 : ∀ t : ℝ, |t| ≤ 1 → |Real.sin (2 * Real.pi * s) * t| ≤ 1 := fun t ht => by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * s), abs_nonneg t,
      abs_nonneg (Real.sin (2 * Real.pi * s))]
  have h3 := abs_le.1 (h2 _ (Real.abs_cos_le_one φ))
  have h4 := abs_le.1 (h2 _ (Real.abs_sin_le_one φ))
  simp only [tiltedStrand, tiltedRadius, tiltedAxis, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;>
    nlinarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The tilted circle** coloured `X`: the round circle turned by `φ` about the first axis,
framed at the angle `a` to the normal of its plane, directed as its parameter when `d = true`. -/
def tiltedCircle (X : C) (d : Bool) (φ a : ℝ) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := annulusGraph d
  colouring := ⟨fun _ => X, fun c => Fin.elim0 c⟩
  strand := fun _ => tiltedStrand φ
  framing := fun _ => tiltedFraming φ a
  plaque := fun c => Fin.elim0 c
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun c => Fin.elim0 c
  strand_contDiff := fun _ =>
    contDiff_tiltedStrand.comp (f := fun s : ℝ => (φ, s))
      ((contDiff_const (c := φ)).prodMk contDiff_id)
  framing_contDiff := fun _ =>
    contDiff_tiltedFraming.comp (f := fun s : ℝ => (φ, a, s))
      ((contDiff_const (c := φ)).prodMk ((contDiff_const (c := a)).prodMk contDiff_id))
  plaque_contDiff := fun c => Fin.elim0 c
  framing_independent := fun _ s _ => linearIndependent_tiltedFraming φ a s
  plaque_immersion := fun c => Fin.elim0 c
  annular_periodic := fun _ _ => ⟨fun s => by
      simp only [tiltedStrand, tiltedRadius, mul_add, mul_one, Real.cos_add_two_pi,
        Real.sin_add_two_pi], fun s => by
      simp only [tiltedFraming, tiltedRadius, mul_add, mul_one, Real.cos_add_two_pi,
        Real.sin_add_two_pi]⟩
  strand_injective := fun r r' s s' hs hs' h =>
    (Diagram.roundAnnulus X d).strand_injective r r' s s' hs hs'
      (roundStrand_eq_of_tiltedStrand_eq (φ := φ) h)
  plaque_injective := fun c => Fin.elim0 c
  strand_plaque := fun _ c => Fin.elim0 c
  legs_attached := fun c => Fin.elim0 c
  strand_mem_openCube := fun _ s _ _ => tiltedStrand_mem_openCube φ s
  plaque_mem_openCube := fun c => Fin.elim0 c
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [annulusGraph])

/-- Tilted circles of one direction are deformable into each other. -/
theorem isDeformableTo_tiltedCircle_tiltedCircle (X : C) (d : Bool) (φ a φ' a' : ℝ) :
    (tiltedCircle X d φ a).IsDeformableTo (tiltedCircle X d φ' a') := by
  refine Relation.EqvGen.rel _ _ (Or.inr ⟨
    fun _ z => tiltedStrand (φ + z.1 * (φ' - φ)) z.2,
    fun _ z => tiltedFraming (φ + z.1 * (φ' - φ)) (a + z.1 * (a' - a)) z.2,
    fun c => (id c : Fin 0).elim0, fun _ => ?_, fun _ => ?_, fun c => (id c : Fin 0).elim0,
      fun t _ =>
      ⟨tiltedCircle X d (φ + t * (φ' - φ)) (a + t * (a' - a)), ?_⟩, ?_, ?_⟩)
  · exact (contDiff_tiltedStrand.comp ((contDiff_const.add (contDiff_fst.mul
      contDiff_const)).prodMk contDiff_snd)).contDiffOn
  · exact (contDiff_tiltedFraming.comp ((contDiff_const.add (contDiff_fst.mul
      contDiff_const)).prodMk ((contDiff_const.add (contDiff_fst.mul
      contDiff_const)).prodMk contDiff_snd))).contDiffOn
  all_goals
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · funext r s
      simp [Diagram.data, tiltedCircle]
    · funext r s
      simp [Diagram.data, tiltedCircle]
    · funext c
      exact (id c : Fin 0).elim0

/-- The circle that is neither turned nor tilted has the points of the round annulus. -/
theorem figure_tiltedCircle_zero (X : C) (d : Bool) :
    (tiltedCircle X d 0 0).figure = (Diagram.roundAnnulus X d).figure := by
  have hs : tiltedStrand 0 = roundStrand := by
    funext s
    simp [tiltedStrand, tiltedRadius, tiltedAxis, roundStrand]
  have hf : tiltedFraming 0 0 = fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    funext s
    simp [tiltedFraming]
  refine Prod.ext ?_ rfl
  simp only [Diagram.figure, Diagram.strandFigure, tiltedCircle, hs, hf]
  rfl

/-- The backward circle turned over and tilted over has the points of the forward round
annulus. -/
theorem figure_tiltedCircle_pi (X : C) :
    (tiltedCircle X false Real.pi Real.pi).figure = (Diagram.roundAnnulus X true).figure := by
  have hs : tiltedStrand Real.pi = fun s => roundStrand (1 - s) := by
    funext s
    simp [tiltedStrand, tiltedRadius, tiltedAxis, roundStrand, mul_sub]
  have hd : ∀ s, deriv (fun t => roundStrand (1 - t)) s = -deriv roundStrand (1 - s) := fun s =>
    deriv_comp_const_sub (f := roundStrand) (1 : ℝ) s
  have hf : tiltedFraming Real.pi Real.pi = fun _ => ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    funext s
    simp [tiltedFraming]
  refine Prod.ext ?_ (Set.ext fun w => ⟨fun ⟨c, _⟩ => (id c : Fin 0).elim0,
    fun ⟨c, _⟩ => (id c : Fin 0).elim0⟩)
  ext z
  simp only [Diagram.figure, Diagram.strandFigure, tiltedCircle, mem_ofPred_eq]
  constructor
  · rintro ⟨r, s, hs', x, hx, b, hb, c, rfl⟩
    refine ⟨r, 1 - s, ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, x, hx, b, hb, -c, ?_⟩
    simp [Diagram.roundAnnulus, annulusGraph, outward, hs, hd, hf]
  · rintro ⟨r, s, hs', x, hx, b, hb, c, rfl⟩
    refine ⟨r, 1 - s, ⟨by linarith [hs'.2], by linarith [hs'.1]⟩, x, hx, b, hb, -c, ?_⟩
    simp [Diagram.roundAnnulus, annulusGraph, outward, hs, hd, hf]

/-- **Every tilted circle can be deformed to the round annulus.** -/
theorem isDeformableTo_tiltedCircle (X : C) (d : Bool) (φ a : ℝ) :
    (tiltedCircle X d φ a).IsDeformableTo (Diagram.roundAnnulus X true) := by
  cases d
  · exact (isDeformableTo_tiltedCircle_tiltedCircle X false φ a Real.pi Real.pi).trans
      (Diagram.isDeformableTo_of_figure_eq (figure_tiltedCircle_pi X))
  · exact (isDeformableTo_tiltedCircle_tiltedCircle X true φ a 0 0).trans
      (Diagram.isDeformableTo_of_figure_eq (figure_tiltedCircle_zero X true))

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C} {U : Set M} {f : InManifold C o → X} {β : ℝ × ℝ × ℝ → M}
  {T T' : InManifold C o}

omit [CompleteSpace E] in
/-- **A flat circle beside a graph counts with the dimension of its colour**, in either direction
and framed at any constant angle to the normal of its plane. -/
theorem IsRegionInvariant.map_sup_tiltedCircle (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hβ : IsOrientedCube o β) (hU : β '' Icc 0 1 ⊆ U)
    (hT : T.support ⊆ U) (hdisj : Disjoint T.support (β '' Icc 0 1)) {V : C} {e : k}
    (he : TensorCat.ribbonDim θ V = e • 𝟙 (𝟙_ C)) (d : Bool) (φ a : ℝ)
    (hT' : T'.figure = T.figure ⊔ Figure.image I β (tiltedCircle V d φ a).figure) :
    f T' = e • f T := by
  obtain ⟨T₁, hT₁⟩ := exists_graph_beside hβ T hdisj (Diagram.roundAnnulus V true)
  rw [hf.map_isotopic
    (isLooseIsotopic_beside hβ hU hT hdisj (isDeformableTo_tiltedCircle V d φ a) hT' hT₁)]
  exact hf.map_sup_roundAnnulus hθ hβ hU hT hdisj he hT₁

end LatticeConjectures.Skein
