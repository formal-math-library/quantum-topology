/-
A knot which bounds a disc is the unknot, up to a homeomorphism of the ambient space.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.DiscChart
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereStraighten
import Canon.Lemmas.Knot.SphereTrefoil
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.Schoenflies.Straighten

/-!
# The unknot is the only knot which bounds a disc

A knot with a Seifert surface of genus zero, that is, a knot which bounds a smoothly embedded
disc, is trivial: some homeomorphism of the ambient space carries it onto a round circle.  This
is the statement that the unknot is the unique knot of genus zero, for the equivalence of knots
by homeomorphisms of the ambient space (`Knot.CoarseEquivalent`).

The proof is topological.  The disc is parametrized by the closed unit disc of `ℂ`, with the knot
as the image of the unit circle (`Knot.IsSeifertSurface.exists_disc_param`); the flattening
charts of the surface become charts in which the parametrization is the inclusion of the plane
(`Knot.exists_isDiscChart_of_plane`, `Knot.exists_isDiscChart_of_edge`); the knot is pushed along
the disc onto a small round circle in one chart (`Knot.exists_homeomorph_shrink_disc`,
`Knot.exists_homeomorph_image_circle_of_shrink`); and a chart of `ℝ³` or of the `3`-sphere is
straightened on a ball by a homeomorphism (`Schoenflies.exists_homeomorph_straighten`,
`Knot.exists_homeomorph_sphere_straighten`).

## Main results

* `Knot.IsSeifertSurface.exists_coarseEquivalent_chart`: in any Hausdorff `3`-manifold, a knot
  which bounds a disc is carried by a homeomorphism onto a round circle in a chart.
* `Knot.IsSeifertSurface.coarseEquivalent_unknot`,
  `Knot.IsSeifertSurface.coarseEquivalent_unknot_toSphere`: in `ℝ³` and in the `3`-sphere it is
  carried onto the unknot.
* `Knot.coarseEquivalent_unknot_of_genus_eq_zero`,
  `Knot.coarseEquivalent_unknot_toSphere_of_genus_eq_zero`: a knot of genus zero with a Seifert
  surface is trivial.
* `Knot.not_isSeifertSurface_leftTrefoil_disc`: the left trefoil of `ℝ³` bounds no disc.
* `Knot.not_isSeifertSurface_torusKnot_three_two_disc`, `Knot.one_le_genus_torusKnot_three_two`:
  the torus knot `T(3, 2)` of the `3`-sphere bounds no disc.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The plane circle lies on the unit sphere of `ℝ³`. -/
theorem norm_unknotCurve (t : ℝ) : ‖unknotCurve t‖ = 1 := by
  have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_three]
    simp [unknotCurve]
  nlinarith [norm_nonneg (unknotCurve t)]

/-- A Seifert surface of genus zero is a locally flat disc: it is the image of the closed unit
disc of `ℂ` under a map `h` which carries the unit circle onto the knot, and every point of the
disc has a chart of the ambient space in which `h` is the inclusion of the plane. -/
theorem IsSeifertSurface.exists_discCharts {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    ∃ h : ℂ → M, h '' sphere (0 : ℂ) 1 = K.carrier ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε := by
  obtain ⟨h, hc, hi, hFh, hKh⟩ := hF.exists_disc_param h0
  refine ⟨h, hKh, fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with hlt | heq
  · have hzF : h z ∈ F \ K.carrier := by
      refine ⟨hFh ▸ mem_image_of_mem h (mem_closedBall_zero_iff.2 hz), ?_⟩
      rw [← hKh]
      rintro ⟨w, hw, hwz⟩
      have := hi (sphere_subset_closedBall hw) (mem_closedBall_zero_iff.2 hz) hwz
      rw [this, mem_sphere_zero_iff_norm] at hw
      linarith
    obtain ⟨φ, -, hp, hφ⟩ := hF.2.1 _ hzF
    exact exists_isDiscChart_of_plane hc hi φ hlt hp (hFh ▸ hφ)
  · have hzK : h z ∈ K.carrier := hKh ▸ mem_image_of_mem h (mem_sphere_zero_iff_norm.2 heq)
    obtain ⟨φ, -, hp, hφ, hφK⟩ := hF.2.2 _ hzK
    exact exists_isDiscChart_of_edge hc hi φ heq hp (hFh ▸ hφ) (hKh ▸ hφK)

/-- **A knot which bounds a disc is a round circle in a chart.**  Let `K` be a knot in a Hausdorff
`3`-manifold with a Seifert surface of genus zero.  Then some homeomorphism of the manifold
carries `K` onto the image of the standard unit circle of `ℝ³` under an open embedding of `ℝ³`
into the manifold. -/
theorem IsSeifertSurface.exists_coarseEquivalent_chart [T2Space M] {K : Link (𝓡 3) M 1}
    {F : Set M} (hF : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    ∃ γ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding γ ∧
      CoarseEquivalent K.carrier (γ '' range unknotCurve) := by
  obtain ⟨h, hK, hLF⟩ := hF.exists_discCharts h0
  obtain ⟨γ, Θ, hγ, hΘ⟩ := exists_homeomorph_image_circle_of_shrink hLF
    fun ε₀ hε₀ => exists_homeomorph_shrink_disc hLF hε₀
  exact ⟨γ, hγ, Θ, hK ▸ hΘ⟩

/-- **The unknot is the only knot of `ℝ³` which bounds a disc.**  A knot in `ℝ³` with a Seifert
surface of genus zero is carried onto the unknot by a homeomorphism of `ℝ³`. -/
theorem IsSeifertSurface.coarseEquivalent_unknot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    CoarseEquivalent K.carrier unknot.carrier := by
  obtain ⟨γ, hγ, Θ, hΘ⟩ := hF.exists_coarseEquivalent_chart h0
  obtain ⟨Ψ, hΨ⟩ := Schoenflies.exists_homeomorph_straighten hγ
  have hball : ∀ y ∈ range unknotCurve, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro _ ⟨t, rfl⟩
    rw [mem_closedBall_zero_iff, norm_unknotCurve]
  refine ⟨Θ.trans Ψ, ?_⟩
  have hcomp : ⇑(Θ.trans Ψ) = Ψ ∘ Θ := rfl
  rw [carrier_unknot_eq_range, hcomp, image_comp, hΘ]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [hΨ y (hball y hy)]
    exact hy
  · intro hx
    exact ⟨γ x, mem_image_of_mem γ hx, hΨ x (hball x hx)⟩

/-- **The unknot is the only knot of the `3`-sphere which bounds a disc.**  A knot in the
`3`-sphere with a Seifert surface of genus zero is carried onto the unknot by a homeomorphism of
the sphere. -/
theorem IsSeifertSurface.coarseEquivalent_unknot_toSphere
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsSeifertSurface K F) (h0 : Surface.IsOfType F 0 1 0) :
    CoarseEquivalent K.carrier unknot.toSphere.carrier := by
  obtain ⟨γ, hγ, Θ, hΘ⟩ := hF.exists_coarseEquivalent_chart h0
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_sphere_straighten hγ
  have hball : ∀ y ∈ range unknotCurve, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro _ ⟨t, rfl⟩
    rw [mem_closedBall_zero_iff, norm_unknotCurve]
  refine ⟨Θ.trans Ψ, ?_⟩
  have hcomp : ⇑(Θ.trans Ψ) = Ψ ∘ Θ := rfl
  rw [Link.carrier_toSphere, carrier_unknot_eq_range, hcomp, image_comp, hΘ]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (hΨ y (hball y hy)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨γ y, mem_image_of_mem γ hy, hΨ y (hball y hy)⟩

/-- A knot of `ℝ³` of genus zero which has a Seifert surface is trivial: a homeomorphism of
`ℝ³` carries it onto the unknot. -/
theorem coarseEquivalent_unknot_of_genus_eq_zero
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSeifertSurface K F) (hg : genus K = 0) :
    CoarseEquivalent K.carrier unknot.carrier := by
  obtain ⟨F', hF', h0⟩ := exists_isSeifertSurface_genus hF
  rw [hg] at h0
  exact hF'.coarseEquivalent_unknot h0

/-- A knot of the `3`-sphere of genus zero which has a Seifert surface is trivial: a
homeomorphism of the sphere carries it onto the unknot. -/
theorem coarseEquivalent_unknot_toSphere_of_genus_eq_zero
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsSeifertSurface K F) (hg : genus K = 0) :
    CoarseEquivalent K.carrier unknot.toSphere.carrier := by
  obtain ⟨F', hF', h0⟩ := exists_isSeifertSurface_genus hF
  rw [hg] at h0
  exact hF'.coarseEquivalent_unknot_toSphere h0

/-- The left trefoil bounds no disc: it has no Seifert surface of genus zero. -/
theorem not_isSeifertSurface_leftTrefoil_disc :
    ¬ ∃ F, IsSeifertSurface leftTrefoil F ∧ Surface.IsOfType F 0 1 0 := by
  rintro ⟨F, hF, h0⟩
  exact not_coarseEquivalent_leftTrefoil_unknot (hF.coarseEquivalent_unknot h0)

/-- The image of the torus knot `T(3, 2)` of the `3`-sphere is the trefoil curve
`s ↦ (s², s³) / √2` on the Clifford torus. -/
theorem carrier_torusKnot_three_two_eq_range_curve (h : Int.gcd 3 2 = 1) :
    (torusKnot 3 2 h).carrier = range SphereTrefoil.curve := by
  have hs : ∀ s : Circle, SphereTrefoil.curve s = cliffordCurve 3 2 s := by
    intro s
    have h2 : ((s ^ (2 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 2 := by
      rw [zpow_ofNat, Circle.coe_pow]
    have h3 : ((s ^ (3 : ℤ) : Circle) : ℂ) = (s : ℂ) ^ 3 := by
      rw [zpow_ofNat, Circle.coe_pow]
    apply sphere_ext_apply <;>
      simp only [cliffordCurve, cliffordMap, sphereMk_apply_zero, sphereMk_apply_one,
        sphereMk_apply_two, sphereMk_apply_three, h2, h3, cliffordRadius] <;>
      simp [SphereTrefoil.curve, SphereTrefoil.pt, div_eq_inv_mul]
  rw [carrier_torusKnot_eq_range_cliffordCurve]
  congr 1
  funext s
  exact (hs s).symm

/-- The trefoil `T(3, 2)` of the `3`-sphere bounds no disc: it has no Seifert surface of genus
zero. -/
theorem not_isSeifertSurface_torusKnot_three_two_disc (h : Int.gcd 3 2 = 1) :
    ¬ ∃ F, IsSeifertSurface (torusKnot 3 2 h) F ∧ Surface.IsOfType F 0 1 0 := by
  rintro ⟨F, hF, h0⟩
  obtain ⟨ψ, hψ⟩ := hF.coarseEquivalent_unknot_toSphere h0
  refine SphereTrefoil.not_exists_homeomorph_image_range_curve ⟨ψ, ?_⟩
  rw [← carrier_unknot_toSphere_eq_greatCircle, ← hψ, carrier_torusKnot_three_two_eq_range_curve]

/-- Every Seifert surface of the trefoil `T(3, 2)` of the `3`-sphere has positive genus, so the
genus of the trefoil is at least one as soon as it has a Seifert surface. -/
theorem one_le_genus_torusKnot_three_two (h : Int.gcd 3 2 = 1)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hF : IsSeifertSurface (torusKnot 3 2 h) F) : 1 ≤ genus (torusKnot 3 2 h) := by
  rw [Nat.one_le_iff_ne_zero]
  intro hg
  obtain ⟨F', hF', h0⟩ := exists_isSeifertSurface_genus hF
  rw [hg] at h0
  exact not_isSeifertSurface_torusKnot_three_two_disc h ⟨F', hF', h0⟩

end Knot
