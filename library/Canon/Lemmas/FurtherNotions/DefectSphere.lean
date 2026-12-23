/-
The defect sphere between two diagrams, constructed from the cube by radial projection.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Spheres
import Canon.Lemmas.FurtherTheory.ChartedSphere.Round
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness

/-!
# The defect sphere of two diagrams

Two parallel sequences `X` and `X'` of generators drawn by lines and folds are drawn on the bottom
and on the top of the unit cube. The surface of this cube, projected from its centre onto the
round sphere around it, is the decorated sphere `S_{X,X'}`. It is constructed here as a
triangulated decorated surface, which gives an element of `FurtherTheory.SphereChoice`.

## Main definitions and results

* `FurtherNotions.DefectSphere.radialProjection`: the projection of the boundary of the cube from its
  centre onto the round sphere.
* `FurtherNotions.DefectSphere.roundMark glyph X X'`: the decorations of the round sphere.
* `FurtherNotions.DefectSphere.spheres hglyph`: the spheres `S_{X,X'}` with their charts.
* `FurtherNotions.DefectSphere.toRound S X X'`: the homeomorphism of a chosen sphere with the round one.
* `FurtherNotions.DefectSphere.labelAt_toRound_symm`: it carries the strata to those of the round
  sphere.
* `FurtherNotions.DefectSphere.labelAt_radialProjection`: over the projection of a point of the cube the
  sphere has the stratum that the cube shows there.
* `FurtherNotions.DefectSphere.eq_of_mem_ray`: the projection is determined by the rays.
* `FurtherNotions.DefectSphere.existsUnique_iso_spheres`: every choice of spheres is this one, up to a
  unique isomorphism.
-/

noncomputable section

namespace FurtherNotions.DefectSphere

open DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.ChartedSphere

universe u

/-- The projection of the boundary of the unit cube from the centre of the cube onto the round
sphere around it. -/
def radialProjection : cubeBoundary ≃ₜ roundSphere :=
  exists_radialProjection.choose

/-- A point and its projection lie on one ray from the centre, the projection not nearer to it. -/
theorem exists_radialProjection_eq (q : cubeBoundary) :
    ∃ t : ℝ, 1 ≤ t ∧ ∀ i, (radialProjection q).1 i - 1 / 2 = t * (q.1 i - 1 / 2) :=
  exists_radialProjection.choose_spec q

/-- The projection is the only one: a point of the round sphere on the ray through a point of the
boundary of the cube is its projection. -/
theorem eq_of_mem_ray (q : cubeBoundary) (p : roundSphere) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, p.1 i - 1 / 2 = t * (q.1 i - 1 / 2)) : p = radialProjection q := by
  obtain ⟨s, hs, hq⟩ := exists_radialProjection_eq q
  have hp : ∑ i, (p.1 i - 1 / 2) ^ 2 = 3 / 4 := p.2
  have hr : ∑ i, ((radialProjection q).1 i - 1 / 2) ^ 2 = 3 / 4 := (radialProjection q).2
  simp only [h, hq, mul_pow, ← Finset.mul_sum] at hp hr
  have hne : ∑ i, (q.1 i - 1 / 2) ^ 2 ≠ 0 := fun h0 => by norm_num [h0] at hp
  have hts : t = s := by
    have h2 : t ^ 2 = s ^ 2 := mul_right_cancel₀ hne (hp.trans hr.symm)
    exact (pow_left_inj₀ ht (by linarith) two_ne_zero).1 h2
  refine Subtype.ext (funext fun i => ?_)
  linarith [h i, hq i, congrArg (· * (q.1 i - 1 / 2)) hts]

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b}

/-- The decorations of the round sphere around the cube between the diagrams of `X` and `X'`: each
point carries what is drawn where its ray from the centre leaves the cube. -/
def roundMark (glyph : Glyph A G) (X X' : StepSequence G f g) (p : roundSphere) : Mark D.Label :=
  sphereMark glyph X X' (radialProjection.symm p).1

/-- The origin, a corner of the cube, lies on its boundary. -/
theorem zero_mem_cubeBoundary : (0 : Fin 3 → ℝ) ∈ cubeBoundary :=
  ⟨fun _ => by simp, 0, .inl rfl⟩

/-- The spheres `S_{X,X'}` of generators drawn by lines and folds: the surface of the cube with `X`
at the bottom and `X'` at the top, triangulated along its strata, with their labels and
orientations, and the chart that puts the triangulation onto the boundary of the cube. -/
def spheres (hglyph : glyph.IsLineOrFold) : SphereChoice glyph where
  sphere X X' := (exists_sphere hglyph X X' zero_mem_cubeBoundary).choose
  sphereChart X X' := (exists_sphere hglyph X X' zero_mem_cubeBoundary).choose_spec.choose

/-- The chart of a constructed sphere is linear on its simplices: the sphere is the surface of the
cube, triangulated. -/
theorem exists_spheres_chart_eq (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g) :
    ∃ place : ℕ → Fin 3 → ℝ, ∀ x, (((spheres hglyph).sphereChart X X').toHomeomorph x).1 =
      evalAt ((spheres hglyph).sphere X X').complex place x :=
  (exists_sphere hglyph X X' zero_mem_cubeBoundary).choose_spec.choose_spec.imp fun _ h => h.1

/-- A chosen sphere is the round sphere: its chart followed by the radial projection. -/
def toRound (S : SphereChoice glyph) (X X' : StepSequence G f g) :
    (S.sphere X X').complex.Space ≃ₜ roundSphere :=
  (S.sphereChart X X').toHomeomorph.trans radialProjection

/-- The round sphere is decorated by the projected strata of the cube between the diagrams. -/
theorem labelAt_toRound_symm (S : SphereChoice glyph) (X X' : StepSequence G f g)
    (p : roundSphere) :
    (S.sphere X X').complex.labelAt ((toRound S X X').symm p) =
      some (roundMark glyph X X' p).stratum := by
  rw [(S.sphereChart X X').labelAt_eq]
  exact congrArg (fun q : cubeBoundary => some (sphereMark glyph X X' q.1).stratum)
    ((S.sphereChart X X').toHomeomorph.apply_symm_apply (radialProjection.symm p))

/-- **The sphere between two diagrams is the surface of the cube, projected from its centre**: over
the projection of a point `q` of the boundary of the cube, a chosen sphere has the stratum that
`sphereMark` draws at `q`. -/
theorem labelAt_radialProjection (S : SphereChoice glyph) (X X' : StepSequence G f g)
    (q : cubeBoundary) :
    (S.sphere X X').complex.labelAt ((toRound S X X').symm (radialProjection q)) =
      some (sphereMark glyph X X' q.1).stratum := by
  rw [labelAt_toRound_symm, roundMark, Homeomorph.symm_apply_apply]

/-- Every choice of spheres is the constructed one: exactly one isomorphism of decorated surfaces
keeps the places on the round sphere. -/
theorem existsUnique_iso_spheres (hglyph : glyph.IsLineOrFold) (S : SphereChoice glyph)
    (X X' : StepSequence G f g) :
    ∃! e : Iso ((spheres hglyph).sphere X X').complex (S.sphere X X').complex, ∀ x,
      toRound S X X' (e.toHomeomorph x) = toRound (spheres hglyph) X X' x := by
  simpa only [toRound, Homeomorph.trans_apply, radialProjection.injective.eq_iff] using
    existsUnique_iso ((spheres hglyph).sphereChart X X') (S.sphereChart X X')

end FurtherNotions.DefectSphere

end
