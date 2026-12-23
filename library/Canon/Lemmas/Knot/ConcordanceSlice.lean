/-
A knot concordant to the unknot of the three-sphere bounds a smooth disc in the four-ball.
-/
import Canon.Knot.Concordance
import Canon.Knot.Slice
import Canon.Lemmas.Knot.AdaptedSliceChart
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.SliceCoords
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Capping a concordance to the unknot

A knot `K` of the three-sphere that is concordant to the unknot is smoothly slice: the annulus of
the concordance, placed in the shell between the spheres of radius `1` and `1 / 2` of `ℝ⁴`, and
the flat disc of radius `1 / 2` spanned by the unknot make up a smooth disc in the closed unit
ball, properly embedded, with boundary `K`.

The construction is carried out in `ℝ⁴`.  A concordance `F : ℝ × ℝ → S³ × ℝ` has the *radial
model* `shell F (t, u) = (1 - h / 2) • x`, where `(x, h) = F (t, u)`: the height `h` of the
concordance becomes the distance `1 - h / 2` from the origin.  Since a concordance to the unknot
is the product over the unknot from the height `1` on, the image `cap F` of the strip
`0 ≤ u ≤ 2` under the radial model is the annulus together with the flat disc.

## Main results

* `Knot.Capping.injective_fderiv_shell`: the radial model of an immersion is an immersion.
* `Knot.Capping.exists_nhds_cap`: the capped annulus is embedded.
* `Knot.Capping.exists_chart_interior`, `Knot.Capping.exists_chart_boundary`,
  `Knot.Capping.exists_chart_origin`: adapted charts at the points inside the ball, at the points
  of the knot, and at the centre of the flat disc.
* `Knot.Capping.cap_inter_sphere`: the capped annulus meets the unit sphere exactly in the knot.
* `Knot.Capping.isOfType_cap`: the capped annulus is a closed disc.
* `Knot.Capping.isSliceSurface_cap`: the capped annulus is a slice surface of genus zero.
* `Knot.Concordant.exists_isSliceSurface`, `Knot.Concordant.sliceGenus_eq_zero`: a knot
  concordant to the unknot bounds a slice surface of genus zero, and its slice genus is zero.
-/

open scoped Manifold ContDiff Topology
open Metric

namespace Knot

namespace Capping

/-- For a map of the plane `ℝ × ℝ` into a normed space, the differential with respect to the
product manifold structure of the plane is the Fréchet derivative. -/
theorem mfderiv_prod_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) f p = fderiv ℝ f p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

section General

universe uE uH uN

variable {E₁ : Type uE} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type uH}
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type uN} [TopologicalSpace N₁]
  [ChartedSpace H₁ N₁]
  {E₂ : Type uE} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type uH}
  [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type uN} [TopologicalSpace N₂]
  [ChartedSpace H₂ N₂]
  {E₃ : Type uE} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type uH}
  [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃} {N₃ : Type uN} [TopologicalSpace N₃]
  [ChartedSpace H₃ N₃]

/-- If a map `h` with injective differential at `x` factors near `x` as `g ∘ f` through
differentiable maps, then the differential of `f` at `x` is injective. -/
theorem injective_mfderiv_of_comp_eventuallyEq {f : N₁ → N₂} {g : N₂ → N₃} {h : N₁ → N₃} {x : N₁}
    (hf : MDifferentiableAt J₁ J₂ f x) (hg : MDifferentiableAt J₂ J₃ g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = h y) (hh : Function.Injective (mfderiv J₁ J₃ h x)) :
    Function.Injective (mfderiv J₁ J₂ f x) := by
  have h1 : mfderiv J₁ J₃ (g ∘ f) x = (mfderiv J₂ J₃ g (f x)).comp (mfderiv J₁ J₂ f x) :=
    mfderiv_comp x hg hf
  have h2 : mfderiv J₁ J₃ (g ∘ f) x = mfderiv J₁ J₃ h x :=
    Filter.EventuallyEq.mfderiv_eq hgf
  rw [← h2, h1] at hh
  exact Function.Injective.of_comp hh

end General

section Shell

/-- The radial model of a map `F` of the plane into `S³ × ℝ`: the point of the sphere
`(F p).1` is moved to the distance `1 - h / 2` from the origin, where `h = (F p).2` is the height
of `F p`. -/
noncomputable def shell (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  (1 - (F p).2 / 2) • ((F p).1 : EuclideanSpace ℝ (Fin 4))

/-- The inverse of the radial model: the direction of a point of `ℝ⁴` and the height
`2 (1 - ‖x‖)`. -/
noncomputable def unshell (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 4)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ :=
  (Manifold.SphereCone.radial v x, 2 * (1 - ‖x‖))

variable {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}

/-- The radial model of a smooth map is smooth. -/
theorem contDiff_shell (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ F) :
    ContDiff ℝ ∞ (shell F) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p => ((F p).1 : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_coe_sphere (n := 3)).comp (contMDiff_fst.comp hF)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p => (F p).2 :=
    contMDiff_snd.comp hF
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (shell F) :=
    ((contDiff_const.sub (contDiff_id.div_const 2)).contMDiff.comp h2).smul h1
  exact Link.contMDiff_prod_iff_contDiff.1 h3

/-- The distance from the origin of a point of the radial model. -/
theorem norm_shell (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) (p : ℝ × ℝ) :
    ‖shell F p‖ = |1 - (F p).2 / 2| := by
  rw [shell, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]

/-- Below the height `2`, the direction and the height of a point of the radial model of `F` give
back the point of `F`. -/
theorem unshell_shell (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {p : ℝ × ℝ}
    (hp : (F p).2 < 2) : unshell v (shell F p) = F p := by
  have hc : 0 < 1 - (F p).2 / 2 := by linarith
  refine Prod.ext ?_ ?_
  · exact Manifold.SphereCone.radial_smul v hc _
  · show 2 * (1 - ‖shell F p‖) = (F p).2
    rw [norm_shell, abs_of_pos hc]
    ring

/-- Below the height `2`, the radial model misses the origin. -/
theorem shell_ne_zero {p : ℝ × ℝ} (hp : (F p).2 < 2) : shell F p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_shell]
  have hc : 0 < 1 - (F p).2 / 2 := by linarith
  rw [abs_of_pos hc]
  exact hc.ne'

/-- The inverse of the radial model is continuous off the origin. -/
theorem continuousAt_unshell (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : ContinuousAt (unshell v) x := by
  refine ContinuousAt.prodMk ?_ (by fun_prop)
  exact (Manifold.SphereCone.continuousOn_radial v).continuousAt (isOpen_ne.mem_nhds hx)

/-- The inverse of the radial model is differentiable off the origin. -/
theorem mdifferentiableAt_unshell (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (unshell v) x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 3)
      (Manifold.SphereCone.radial v) x :=
    ((Manifold.SphereCone.contMDiffOn_radial v).contMDiffAt
      (isOpen_ne.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ)
      (fun x : EuclideanSpace ℝ (Fin 4) => 2 * (1 - ‖x‖)) x := by
    have h3 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) => 2 * (1 - ‖x‖)) x :=
      ((differentiableAt_const _).sub (differentiableAt_id.norm ℝ hx)).const_mul _
    exact h3.mdifferentiableAt
  exact h1.prodMk h2

/-- The radial model of `F` has injective derivative wherever `F` has injective differential and
height less than `2`. -/
theorem injective_fderiv_shell
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ F) {p : ℝ × ℝ}
    (hp : (F p).2 < 2)
    (hd : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) F p)) :
    Function.Injective (fderiv ℝ (shell F) p) := by
  rw [← mfderiv_prod_eq_fderiv]
  have hG : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (shell F) p :=
    ((Link.contMDiff_prod_iff_contDiff.2 (contDiff_shell hF)).mdifferentiable (by simp)) p
  refine injective_mfderiv_of_comp_eventuallyEq hG
    (mdifferentiableAt_unshell (F p).1 (shell_ne_zero hp)) ?_ hd
  have h2 : ∀ᶠ q in 𝓝 p, (F q).2 < 2 :=
    (continuous_snd.comp hF.continuous).continuousAt.eventually (gt_mem_nhds hp)
  filter_upwards [h2] with q hq
  exact unshell_shell _ hq

end Shell

section Embedding

variable {N : Type*} [TopologicalSpace N]

/-- For a map `F` of the plane, of period `2π` in its first variable, whose induced map of the
cylinder is a homeomorphism onto its image, the points of the image near `F p₀` are the images of
points near `p₀`. -/
theorem exists_nhds_of_isInducing_descent {F : ℝ × ℝ → N}
    (hF : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (he : Topology.IsInducing (Annulus.descent F)) (p₀ : ℝ × ℝ) {V : Set (ℝ × ℝ)}
    (hV : V ∈ 𝓝 p₀) : ∃ W ∈ 𝓝 (F p₀), ∀ q, F q ∈ W → ∃ q' ∈ V, F q' = F q := by
  have hπ : IsOpenMap (Prod.map Circle.exp (id : ℝ → ℝ)) :=
    isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id
  have h1 : Prod.map Circle.exp id '' V ∈ 𝓝 (Prod.map Circle.exp (id : ℝ → ℝ) p₀) :=
    hπ.image_mem_nhds hV
  rw [he.nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨W, hW, hWsub⟩ := h1
  have hexp : ∀ q : ℝ × ℝ, Annulus.descent F (Prod.map Circle.exp id q) = F q := fun q =>
    Annulus.descent_exp hF q.1 q.2
  refine ⟨W, by rwa [hexp] at hW, fun q hq => ?_⟩
  have hq' : Prod.map Circle.exp id q ∈ Annulus.descent F ⁻¹' W := by
    rw [Set.mem_preimage, hexp]
    exact hq
  obtain ⟨q', hq'V, hq'eq⟩ := hWsub hq'
  refine ⟨q', hq'V, ?_⟩
  rw [← hexp q', hq'eq, hexp]

end Embedding

section Concordance

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ}

/-- The three regimes of a concordance over a parameter `u ≥ 0`: the first knot at `u = 0`, heights
strictly between `0` and `1` for `0 < u < 1`, and the product over the second knot for `u ≥ 1`. -/
theorem apply_cases (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (u = 0 ∧ F (t, u) = (K₀ 0 t, 0)) ∨
      (0 < u ∧ u < 1 ∧ 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∨
      (1 ≤ u ∧ F (t, u) = (K₁ 0 t, u)) := by
  obtain ⟨-, -, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, -⟩ := h
  rcases eq_or_lt_of_le hu with h' | h'
  · left
    subst h'
    exact ⟨rfl, h0 t 0 hε₀⟩
  · rcases lt_or_ge u 1 with h'' | h''
    · right; left
      exact ⟨h', h'', hm t u h' h''⟩
    · right; right
      exact ⟨h'', h1 t u (by linarith)⟩

/-- Over a parameter `0 ≤ u < 2` the height of a concordance is less than `2`. -/
theorem snd_lt_two (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu2 : u < 2) :
    (F (t, u)).2 < 2 := by
  rcases apply_cases h t hu with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, h1⟩
  · rw [h1]
    norm_num
  · linarith
  · rw [h1]
    exact hu2

/-- Over a parameter `u ≥ 0` the height of a concordance is nonnegative. -/
theorem snd_nonneg (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (F (t, u)).2 := by
  rcases apply_cases h t hu with ⟨-, h1⟩ | ⟨-, -, h1, -⟩ | ⟨h2, h1⟩
  · rw [h1]
  · exact h1.le
  · rw [h1]
    exact hu

/-- The capped annulus of a map `F` of the plane into `S³ × ℝ`: the image of the strip
`0 ≤ u ≤ 2` under the radial model of `F`. -/
def cap (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  shell F '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 2)

/-- The radial model of a concordance has period `2π` in its first variable. -/
theorem shell_periodic (h : IsConcordance K₀ K₁ F) (t u : ℝ) :
    shell F (t + 2 * Real.pi, u) = shell F (t, u) := by
  obtain ⟨-, hp, -⟩ := h
  rw [shell, shell, hp t u]

/-- Near the level `u = 0` the radial model of a concordance is the cone over the first knot. -/
theorem exists_shell_eq (h : IsConcordance K₀ K₁ F) :
    ∃ ε > 0, ∀ t u, u < ε →
      shell F (t, u) = (1 - u / 2) • (K₀ 0 t : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨-, -, ⟨ε₀, hε₀, h0⟩, -⟩ := h
  exact ⟨ε₀, hε₀, fun t u hu => by rw [shell, h0 t u hu]⟩

/-- From the level `u = 1` on, the radial model of a concordance to the unknot is the cone over
the great circle `(cos t, sin t, 0, 0)`. -/
theorem shell_of_one_le (h : IsConcordance K₀ unknot.toSphere F) (t : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    shell F (t, u) = (1 - u / 2) • !₂[Real.cos t, Real.sin t, 0, 0] := by
  obtain ⟨-, -, -, ⟨ε₁, hε₁, h1⟩, -⟩ := h
  rw [shell, h1 t u (by linarith), OpenBook.unknot_toSphere_apply]

/-- The norm of a point of the radial model of a concordance over a parameter `0 ≤ u ≤ 2`. -/
theorem norm_shell_of_mem (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hu2 : u ≤ 2) : ‖shell F (t, u)‖ = 1 - (F (t, u)).2 / 2 := by
  rw [norm_shell, abs_of_nonneg]
  rcases apply_cases h t hu with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, h1⟩
  · rw [h1]
    norm_num
  · linarith
  · rw [h1]
    show 0 ≤ 1 - u / 2
    linarith

/-- The capped annulus of a concordance lies in the closed unit ball. -/
theorem cap_subset_closedBall (h : IsConcordance K₀ K₁ F) : cap F ⊆ closedBall 0 1 := by
  rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_shell_of_mem h t hu.1 hu.2]
  have := snd_nonneg h t hu.1
  linarith

/-- The capped annulus of a concordance meets the unit sphere exactly in the first knot. -/
theorem cap_inter_sphere (h : IsConcordance K₀ K₁ F) :
    cap F ∩ sphere 0 1 = Subtype.val '' K₀.carrier := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩, hx⟩
    rw [mem_sphere_zero_iff_norm, norm_shell_of_mem h t hu.1 hu.2] at hx
    rcases apply_cases h t hu.1 with ⟨h0, h1⟩ | ⟨-, -, h1, -⟩ | ⟨h2, h1⟩
    · refine ⟨K₀ 0 t, Set.mem_iUnion.2 ⟨0, t, rfl⟩, ?_⟩
      subst h0
      rw [shell, h1]
      simp
    · linarith
    · rw [h1] at hx
      have : u = 0 := by
        have hx' : 1 - u / 2 = 1 := hx
        linarith
      linarith
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hy
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have h0 : F (t, 0) = (K₀ 0 t, 0) := by
      obtain ⟨-, -, ⟨ε₀, hε₀, h0⟩, -⟩ := h
      exact h0 t 0 hε₀
    refine ⟨⟨(t, 0), ⟨trivial, ⟨le_rfl, by norm_num⟩⟩, ?_⟩, ?_⟩
    · rw [shell, h0]
      simp
    · exact (K₀ 0 t).2

/-- Over a parameter `u > 0` the height of a concordance is positive. -/
theorem snd_pos (h : IsConcordance K₀ K₁ F) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < (F (t, u)).2 := by
  rcases apply_cases h t hu.le with ⟨h0, -⟩ | ⟨-, -, h1, -⟩ | ⟨h2, h1⟩
  · exact absurd h0 hu.ne'
  · exact h1
  · rw [h1]
    exact hu

/-- The points of the plane `x₂ = x₃ = 0` at distance at most `1 / 2` from the origin lie on the
capped annulus of a concordance to the unknot. -/
theorem mem_cap_of_plane (h : IsConcordance K₀ unknot.toSphere F)
    {x : EuclideanSpace ℝ (Fin 4)} (h2 : x 2 = 0) (h3 : x 3 = 0) (hx : ‖x‖ ≤ 1 / 2) :
    x ∈ cap F := by
  rcases eq_or_ne x 0 with rfl | hne
  · refine ⟨(0, 2), ⟨trivial, by norm_num, le_rfl⟩, ?_⟩
    rw [shell_of_one_le h 0 (by norm_num)]
    simp
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [norm_sq_eq_sum_four, h2, h3]
      ring
    obtain ⟨t, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one (a := x 0 / ‖x‖) (b := x 1 / ‖x‖)
      (by field_simp; linarith)
    refine ⟨(t, 2 * (1 - ‖x‖)), ⟨trivial, by linarith, by linarith⟩, ?_⟩
    rw [shell_of_one_le h t (by linarith)]
    have hcoef : 1 - 2 * (1 - ‖x‖) / 2 = ‖x‖ := by ring
    rw [hcoef, hc, hs]
    ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
    · simp [h2]
    · simp [h3]

/-- The points of the capped annulus of a concordance to the unknot at distance at most `1 / 2`
from the origin lie in the plane `x₂ = x₃ = 0`. -/
theorem plane_of_mem_cap (h : IsConcordance K₀ unknot.toSphere F)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ cap F) (hn : ‖x‖ ≤ 1 / 2) : x 2 = 0 ∧ x 3 = 0 := by
  obtain ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩ := hx
  rw [norm_shell_of_mem h t hu.1 hu.2] at hn
  have h1 : 1 ≤ u := by
    rcases apply_cases h t hu.1 with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ | ⟨h2, -⟩
    · rw [h1] at hn
      norm_num at hn
    · linarith
    · exact h2
  rw [shell_of_one_le h t h1]
  simp

/-- Near a point of the strip `u < 2`, the radial model carries the half-plane `0 ≤ u` into the
capped annulus. -/
theorem eventually_mem_cap (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)
    {p₀ : ℝ × ℝ} (h2 : p₀.2 < 2) : ∀ᶠ q in 𝓝 p₀, 0 ≤ q.2 → shell F q ∈ cap F := by
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p₀, q.2 < 2 :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds h2)
  filter_upwards [h1] with q hq h0
  exact ⟨q, ⟨trivial, h0, hq.le⟩, rfl⟩

/-- The capped annulus of a concordance is embedded: near the image of a parameter `p₀` with
`0 ≤ u < 2`, its points are the images of parameters near `p₀`. -/
theorem exists_nhds_cap (h : IsConcordance K₀ K₁ F) {p₀ : ℝ × ℝ} (h0 : 0 ≤ p₀.2)
    (h2 : p₀.2 < 2) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀) :
    ∃ W ∈ 𝓝 (shell F p₀), ∀ x ∈ cap F ∩ W, ∃ q ∈ V, shell F q = x := by
  have hlt : (F p₀).2 < 2 := snd_lt_two h p₀.1 h0 h2
  have hlt' : ∀ t u, 0 ≤ u → u < 2 → (F (t, u)).2 < 2 := fun t u => snd_lt_two h t
  obtain ⟨hs, hp, ⟨ε₀, hε₀, hb⟩, ⟨ε₁, hε₁, ht⟩, -, hi, -⟩ := h
  have he : Topology.IsInducing (Annulus.descent F) :=
    (Annulus.isClosedEmbedding_descent (Annulus.contMDiff_descent hs hp).continuous
      (Annulus.descent_injective hi) (fun t u hu => by rw [hb t u (by linarith)])
      (fun t u hu => by rw [ht t u (by linarith)])).isInducing
  obtain ⟨W', hW', hWF⟩ := exists_nhds_of_isInducing_descent hp he p₀ hV
  have hne := shell_ne_zero hlt
  refine ⟨{x | x ≠ 0} ∩ unshell (F p₀).1 ⁻¹' W', Filter.inter_mem (isOpen_ne.mem_nhds hne)
    ((continuousAt_unshell _ hne).preimage_mem_nhds (by rwa [unshell_shell _ hlt])), ?_⟩
  rintro _ ⟨⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩, hx0, hxW⟩
  have hlt'' : (F (t, u)).2 < 2 := by
    rcases lt_or_eq_of_le hu.2 with hu2 | hu2
    · exact hlt' t u hu.1 hu2
    · exfalso
      apply hx0
      have hu2' : u = 2 := hu2
      rw [hu2', shell, ht t 2 (by linarith)]
      simp
  rw [Set.mem_preimage, unshell_shell _ hlt''] at hxW
  obtain ⟨q, hqV, hq⟩ := hWF _ hxW
  exact ⟨q, hqV, by rw [shell, shell, hq]⟩

/-- A chart of `ℝ⁴` adapted to the ball and to the capped annulus of a concordance, at the image
of a parameter with `0 < u < 2`. -/
theorem exists_chart_interior (h : IsConcordance K₀ K₁ F) {p₀ : ℝ × ℝ} (h0 : 0 < p₀.2)
    (h2 : p₀.2 < 2) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      shell F p₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ cap F) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hs := h.1
  have hlt : (F p₀).2 < 2 := snd_lt_two h p₀.1 h0.le h2
  obtain ⟨Γ, A, hΓ, hA, hΓG⟩ := exists_normalCoords (contDiff_shell hs) p₀
    (injective_fderiv_shell hs hlt (h.2.2.2.2.2.2 p₀))
  refine exists_chart_of_param isOpen_univ (Set.mem_univ _) hΓ.contDiffOn hA
    (cap_subset_closedBall h) (Filter.Eventually.of_forall hΓG) ?_ (eventually_mem_cap F h2)
    (fun V hV => exists_nhds_cap h h0.le h2 hV)
  have hΓy₀ : Γ !₂[p₀.2, p₀.1, 0, 0] = shell F p₀ := hΓG _ rfl rfl
  have hnorm : ‖shell F p₀‖ < 1 := by
    have h3 : ‖shell F (p₀.1, p₀.2)‖ = 1 - (F (p₀.1, p₀.2)).2 / 2 :=
      norm_shell_of_mem h p₀.1 h0.le h2.le
    have h4 := snd_pos h p₀.1 h0
    have h5 : ‖shell F p₀‖ = 1 - (F p₀).2 / 2 := h3
    have h6 : 0 < (F p₀).2 := h4
    linarith
  have e1 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)), ‖Γ y‖ < 1 :=
    hΓ.continuous.norm.continuousAt.eventually (gt_mem_nhds (by
      show ‖Γ !₂[p₀.2, p₀.1, 0, 0]‖ < 1
      rw [hΓy₀]
      exact hnorm))
  have e2 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)), 0 < y 0 := by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < p₀.2 from h0))
  filter_upwards [e1, e2] with y hy1 hy2
  exact ⟨fun _ => hy2.le, fun _ => mem_closedBall_zero_iff.2 hy1.le⟩

/-- A chart of `ℝ⁴` adapted to the ball and to the capped annulus of a concordance, at a point of
the first knot. -/
theorem exists_chart_boundary (h : IsConcordance K₀ K₁ F) (t₀ : ℝ) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      shell F (t₀, 0) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ cap F) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨ε, hε, hcone⟩ := exists_shell_eq h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hk : ContDiff ℝ ∞ fun t => (K₀ 0 t : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp (K₀.contMDiff 0))
  have hd : deriv (fun t => (K₀ 0 t : EuclideanSpace ℝ (Fin 4))) t₀ ≠ 0 :=
    Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      (((K₀.contMDiff 0).mdifferentiable (by simp)) t₀) (K₀.mfderiv_ne_zero 0 t₀)
  obtain ⟨Γ, V, A, hV, hyV, hΓ, hA, hnorm, hΓk⟩ :=
    exists_radialCoords hk (fun t => norm_eq_of_mem_sphere _) t₀ hd
  have e1 : ∀ᶠ y in 𝓝 (!₂[0, t₀, 0, 0] : EuclideanSpace ℝ (Fin 4)), y ∈ V := hV.mem_nhds hyV
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
  refine exists_chart_of_param (p₀ := (t₀, 0)) hV hyV hΓ hA (cap_subset_closedBall h) ?_ ?_
    (eventually_mem_cap F (by norm_num)) (fun V' hV' => exists_nhds_cap h le_rfl (by norm_num) hV')
  · have e2 : ∀ᶠ y in 𝓝 (!₂[0, t₀, 0, 0] : EuclideanSpace ℝ (Fin 4)), y 0 < ε :=
      hc.continuousAt.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))
    filter_upwards [e1, e2] with y hy1 hy2 h2 h3
    rw [hΓk y hy1 h2 h3, hcone _ _ hy2]
  · have e2 : ∀ᶠ y in 𝓝 (!₂[0, t₀, 0, 0] : EuclideanSpace ℝ (Fin 4)), y 0 < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))
    filter_upwards [e1, e2] with y hy1 hy2
    rw [mem_closedBall_zero_iff, hnorm y hy1, abs_of_pos (by linarith)]
    constructor <;> intro _ <;> linarith

/-- A chart of `ℝ⁴` adapted to the ball and to the capped annulus of a concordance to the unknot,
at the origin: a translation. -/
theorem exists_chart_origin (h : IsConcordance K₀ unknot.toSphere F) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      (0 : EuclideanSpace ℝ (Fin 4)) ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ cap F) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  set e : EuclideanSpace ℝ (Fin 4) := !₂[1, 0, 0, 0] with he
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y - e)
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) e :=
    (hasFDerivAt_id e).sub_const e
  have hball : ∀ᶠ y in 𝓝 e, ‖y - e‖ < 1 / 2 := by
    filter_upwards [ball_mem_nhds e (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rwa [mem_ball, dist_eq_norm] at hy
  have key := exists_chart_of_coords (Γ := fun y => y - e) isOpen_univ (Set.mem_univ e)
    (contDiff_id.sub contDiff_const).contDiffOn hA (cap_subset_closedBall h) ?_ ?_ ?_
  · rwa [sub_self] at key
  · filter_upwards [hball] with y hy
    have h0 : |(y - e) 0| ≤ ‖y - e‖ := abs_coord_le_norm _ 0
    have h1 : (y - e) 0 = y 0 - 1 := by simp [he]
    rw [h1, abs_le] at h0
    exact ⟨fun _ => by linarith, fun _ => mem_closedBall_zero_iff.2 (by linarith)⟩
  · filter_upwards [hball] with y hy _ h2 h3
    exact mem_cap_of_plane h (by simp [he, h2]) (by simp [he, h3]) hy.le
  · intro N hN
    refine ⟨(fun x => x + e) ⁻¹' N ∩ ball 0 (1 / 2), ?_, ?_⟩
    · rw [sub_self]
      refine Filter.inter_mem ?_ (ball_mem_nhds 0 (by norm_num))
      have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) => x + e) 0 := by fun_prop
      exact hc.preimage_mem_nhds (by rwa [zero_add])
    · rintro x ⟨hxS, hxN, hxb⟩
      obtain ⟨h2, h3⟩ := plane_of_mem_cap h hxS (by
        rw [mem_ball_zero_iff] at hxb
        exact hxb.le)
      exact ⟨x + e, hxN, by simp [he, h2], by simp [he, h3], add_sub_cancel_right x e⟩

/-- The radial model of a concordance is injective on the strip `0 ≤ u < 2`, modulo the period
`2π` in the first variable. -/
theorem shell_injective (h : IsConcordance K₀ K₁ F) {s t u v : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2)
    (hv0 : 0 ≤ v) (hv2 : v < 2) (he : shell F (s, u) = shell F (t, v)) :
    u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := snd_lt_two h s hu0 hu2
  have h2 := snd_lt_two h t hv0 hv2
  have h3 : F (s, u) = F (t, v) := by
    rw [← unshell_shell (F (s, u)).1 h1, he, unshell_shell _ h2]
  exact h.2.2.2.2.2.1 s t u v h3

/-- The capped annulus of a concordance to the unknot is a closed disc: a surface of genus zero
with one boundary circle. -/
theorem isOfType_cap (h : IsConcordance K₀ unknot.toSphere F) :
    Surface.IsOfType ↥(cap F) 0 1 0 :=
  isOfType_image_strip (contDiff_shell h.1) (shell_periodic h)
    (fun _ _ _ _ hu0 hu2 hv0 hv2 he => shell_injective h hu0 hu2 hv0 hv2 he)
    (fun t _ hu0 hu2 => shell_ne_zero (snd_lt_two h t hu0 hu2))
    (fun t _ hu => shell_of_one_le h t hu)

/-- **Capping a concordance to the unknot.**  The capped annulus of a concordance from a knot `K`
of the three-sphere to the unknot is a slice surface of genus zero of `K`: a smooth disc in the
four-ball, properly embedded, with boundary `K`. -/
theorem isSliceSurface_cap (h : IsConcordance K₀ unknot.toSphere F) :
    IsSliceSurface K₀ (cap F) 0 := by
  refine ⟨?_, cap_inter_sphere h, isOfType_cap h⟩
  rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have h0' : u = 0 := h0.symm
    subst h0'
    exact exists_chart_boundary h t
  · rcases eq_or_lt_of_le hu.2 with h2 | h2
    · have h2' : u = 2 := h2
      have h3 : shell F (t, u) = 0 := by
        rw [h2', shell_of_one_le h t (by norm_num)]
        simp
      rw [h3]
      exact exists_chart_origin h
    · exact exists_chart_interior h (p₀ := (t, u)) h0 h2

end Concordance


end Capping

/-- **A knot concordant to the unknot is slice.**  A knot of the three-sphere that is concordant
to the unknot bounds a slice surface of genus zero: a smooth disc in the four-ball, properly
embedded, with boundary the knot. -/
theorem Concordant.exists_isSliceSurface
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant K unknot.toSphere) : ∃ S, IsSliceSurface K S 0 := by
  obtain ⟨F, hF⟩ := h
  exact ⟨Capping.cap F, Capping.isSliceSurface_cap hF⟩

/-- The slice genus of a knot of the three-sphere that is concordant to the unknot is zero. -/
theorem Concordant.sliceGenus_eq_zero
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant K unknot.toSphere) : sliceGenus K = 0 := by
  obtain ⟨S, hS⟩ := h.exists_isSliceSurface
  exact Nat.le_zero.1 (Nat.sInf_le ⟨S, hS⟩)

end Knot
