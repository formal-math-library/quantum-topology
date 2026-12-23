/-
Annuli in `M × ℝ` given by maps of the plane: tracks of families of knots, affine changes of the
height, stacking, and the induced smooth embeddings of the cylinder.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Maps of the plane into `M × ℝ`

The constructions behind the first properties of concordance of knots, stated for plain maps
`F : ℝ × ℝ → M × ℝ` so that they do not depend on the definition of concordance:

* `Knot.Annulus.track Φ φ`: the track `(t, u) ↦ (Φ (φ u) t, u)` of a family of knots;
* `Knot.Annulus.rescale c d c' d' F`: the map `F` after affine changes of the parameter `u` and
  of the height;
* `Knot.Annulus.reverse F`: the map `(t, u) ↦ F (-t, u)`;
* `Knot.Annulus.stack F G`: the map `F` on the lower half of the plane and `G` on the upper half,
  each at double speed and half height.

For each of them the file proves smoothness, periodicity, injectivity of the differential and
injectivity modulo the period from the corresponding properties of the ingredients.

A map `F : ℝ × ℝ → M × ℝ` of period `2π` in its first variable induces a map of the cylinder
`Circle × ℝ`, the plane divided by the period:

* `Knot.Annulus.descent F`: the map `(z, u) ↦ F (arg z, u)` of the cylinder `Circle × ℝ`;
* `Knot.Annulus.contMDiff_descent`, `Knot.Annulus.injective_mfderiv_descent`,
  `Knot.Annulus.descent_injective`, `Knot.Annulus.isClosedEmbedding_descent`: it is as smooth as
  `F`, its differential is injective where that of `F` is, and it is a closed embedding when `F`
  is injective modulo the period and preserves the height outside a bounded range;
* `Knot.Annulus.isSmoothEmbedding_descent`: the induced map is then a smooth embedding in the
  sense of Mathlib.

The file ends with the restriction of a link to an open subset of the ambient manifold that
contains it, `Knot.Link.restrict`, the way a knot of a manifold becomes a knot of an open part
of it.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section General

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {J₃ : ModelWithCorners ℝ E₃ H₃} {N₃ : Type*} [TopologicalSpace N₃] [ChartedSpace H₃ N₃]

/-- A differentiable map with a differentiable left inverse has injective differential. -/
theorem injective_mfderiv_of_leftInverse {f : N₁ → N₂} {g : N₂ → N₁} {x : N₁}
    (hf : MDifferentiableAt J₁ J₂ f x) (hg : MDifferentiableAt J₂ J₁ g (f x))
    (hgf : ∀ y, g (f y) = y) : Function.Injective (mfderiv J₁ J₂ f x) := by
  have h1 : mfderiv J₁ J₁ (g ∘ f) x = (mfderiv J₂ J₁ g (f x)).comp (mfderiv J₁ J₂ f x) :=
    mfderiv_comp x hg hf
  have h2 : g ∘ f = id := funext hgf
  rw [h2, mfderiv_id] at h1
  intro v w hvw
  have hv : v = mfderiv J₂ J₁ g (f x) (mfderiv J₁ J₂ f x v) :=
    congrArg (fun L => L v) h1
  have hw : w = mfderiv J₂ J₁ g (f x) (mfderiv J₁ J₂ f x w) :=
    congrArg (fun L => L w) h1
  rw [hv, hw, hvw]

/-- The differential of a composite of maps with injective differentials is injective. -/
theorem injective_mfderiv_comp {f : N₁ → N₂} {g : N₂ → N₃} {x : N₁}
    (hf : MDifferentiableAt J₁ J₂ f x) (hg : MDifferentiableAt J₂ J₃ g (f x))
    (hf' : Function.Injective (mfderiv J₁ J₂ f x))
    (hg' : Function.Injective (mfderiv J₂ J₃ g (f x))) :
    Function.Injective (mfderiv J₁ J₃ (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hg'.comp hf'

end General

/-! ### Maps of the form `(t, u) ↦ (g (t, u), u)` -/

/-- The differential of a curve `t ↦ g (t, u)` of a two-parameter family is the differential of
the family in the first coordinate direction. -/
theorem mfderiv_slice_apply {g : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => g (t, p.2)) p.1 a =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p (a, 0) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, p.2)) p.1 :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h2 : mfderiv 𝓘(ℝ, ℝ) I (g ∘ fun t : ℝ => (t, p.2)) p.1 =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g (p.1, p.2)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, p.2)) p.1) :=
    mfderiv_comp p.1 hg h1
  have h3 : (fun t => g (t, p.2)) = g ∘ fun t : ℝ => (t, p.2) := rfl
  rw [h3, h2, mfderiv_prod_left]
  rfl

/-- A map `(t, u) ↦ (g (t, u), u)` has injective differential wherever the curve `t ↦ g (t, u)`
has non-zero differential. -/
theorem injective_mfderiv_prodMk_snd {g : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p)
    (h : mfderiv 𝓘(ℝ, ℝ) I (fun t => g (t, p.2)) p.1 ≠ 0) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (g q, q.2)) p) := by
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p :=
    mdifferentiableAt_snd
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (g q, q.2)) p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p).prod
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p) :=
    mfderiv_prodMk hg h2
  rw [h3]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p v = 0 := congrArg Prod.fst hv
  have hv2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p v = 0 :=
    congrArg Prod.snd hv
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = (((a, b) : ℝ × ℝ)) := ⟨(v : ℝ × ℝ).1, (v : ℝ × ℝ).2, rfl⟩
  have hb : b = 0 := by
    have := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (x := p)
    rw [this] at hv2
    exact hv2
  subst hb
  by_contra hne
  apply h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hne rfl
  have h5 := mfderiv_slice_apply hg a
  rw [hv1] at h5
  have h6 : ∀ c : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => g (t, p.2)) p.1 c = 0 := by
    intro c
    have key := (mfderiv 𝓘(ℝ, ℝ) I (fun t => g (t, p.2)) p.1).map_smul (c / a) a
    have hc : (c / a) • a = c := by rw [smul_eq_mul, div_mul_cancel₀ _ ha]
    exact (congrArg _ hc).symm.trans (key.trans (by rw [h5, smul_zero]))
  exact ContinuousLinearMap.ext h6

/-- If a map `(t, u) ↦ (g (t, u), u)` has injective differential at a point, then the curve
`t ↦ g (t, u)` has non-zero differential there. -/
theorem mfderiv_slice_ne_zero_of_injective {g : ℝ × ℝ → M} {p : ℝ × ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p)
    (h : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (g q, q.2)) p)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => g (t, p.2)) p.1 ≠ 0 := by
  intro h0
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p :=
    mdifferentiableAt_snd
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (g q, q.2)) p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I g p).prod
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p) :=
    mfderiv_prodMk hg h2
  have h5 := mfderiv_slice_apply hg 1
  rw [h0] at h5
  have h6 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => q.2) p
      (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 :=
    congrArg (fun L => L (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ))
      (mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (x := p))
  have h7 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (g q, q.2)) p
      (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 := by
    rw [h3]
    exact Prod.ext h5.symm h6
  have h8 : (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = 0 := h (h7.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h8)

/-! ### The track of a family of knots -/

/-- The track of a one-parameter family `Φ` of knots, run through by the reparametrization `φ`:
the map `(t, u) ↦ (Φ (φ u) t, u)` of the plane into `M × ℝ`. -/
def track (Φ : ℝ → Link I M 1) (φ : ℝ → ℝ) : ℝ × ℝ → M × ℝ :=
  fun p => (Φ (φ p.2) 0 p.1, p.2)

/-- The value of the track of a family of knots. -/
theorem track_apply (Φ : ℝ → Link I M 1) (φ : ℝ → ℝ) (t u : ℝ) :
    track Φ φ (t, u) = (Φ (φ u) 0 t, u) := rfl

/-- The track of a smooth family of knots along a smooth reparametrization is smooth. -/
theorem contMDiff_track {Φ : ℝ → Link I M 1} {φ : ℝ → ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 0 p.2)
    (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (track Φ φ) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (φ p.2, p.1)) :=
    (hφ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  exact (hΦ.comp h1).prodMk contMDiff_snd

/-- The track of a family of knots has period `2π` in its first variable. -/
theorem track_periodic (Φ : ℝ → Link I M 1) (φ : ℝ → ℝ) (t u : ℝ) :
    track Φ φ (t + 2 * Real.pi, u) = track Φ φ (t, u) := by
  simp only [track_apply]
  rw [(Φ (φ u)).periodic 0 t]

/-- The track of a family of knots identifies two points only if they lie on the same level and
their first coordinates differ by a multiple of the period. -/
theorem track_injective (Φ : ℝ → Link I M 1) (φ : ℝ → ℝ) {s t u v : ℝ}
    (h : track Φ φ (s, u) = track Φ φ (t, v)) :
    u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  simp only [track_apply, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨rfl, ((Φ (φ u)).injective h1).2⟩

/-- The track of a smooth family of knots has injective differential at every point. -/
theorem injective_mfderiv_track {Φ : ℝ → Link I M 1} {φ : ℝ → ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 0 p.2)
    (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (track Φ φ) p) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (φ p.2, p.1)) :=
    (hφ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => Φ (φ q.2) 0 q.1) p :=
    ((hΦ.comp h1).mdifferentiable (by simp)) p
  exact injective_mfderiv_prodMk_snd h2 ((Φ (φ p.2)).mfderiv_ne_zero 0 p.1)

/-! ### Affine changes of the parameter and of the height -/

/-- The affine change `(t, u) ↦ (t, c u + d)` of the second coordinate of the plane. -/
def affineDom (c d : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, c * p.2 + d)

/-- The affine change `(x, h) ↦ (x, c h + d)` of the height in `M × ℝ`. -/
def affineCod (c d : ℝ) : M × ℝ → M × ℝ := fun q => (q.1, c * q.2 + d)

/-- An affine change of the second coordinate of the plane is smooth. -/
theorem contMDiff_affineDom (c d : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (affineDom c d) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => c * u + d :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)

/-- An affine change of the height in `M × ℝ` is smooth. -/
theorem contMDiff_affineCod (c d : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (affineCod (M := M) c d) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => c * u + d :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd)

/-- An affine change of the second coordinate with non-zero slope is undone by another one. -/
theorem affineDom_leftInverse {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    affineDom c⁻¹ (-(c⁻¹ * d)) (affineDom c d p) = p := by
  simp only [affineDom]
  ext
  · rfl
  · simp only
    field_simp
    ring

omit [TopologicalSpace M] in
/-- An affine change of the height with non-zero slope is undone by another one. -/
theorem affineCod_leftInverse {c : ℝ} (hc : c ≠ 0) (d : ℝ) (q : M × ℝ) :
    affineCod c⁻¹ (-(c⁻¹ * d)) (affineCod c d q) = q := by
  simp only [affineCod]
  ext
  · rfl
  · simp only
    field_simp
    ring

/-- An affine change of the second coordinate with non-zero slope has injective differential. -/
theorem injective_mfderiv_affineDom {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (affineDom c d) p) :=
  injective_mfderiv_of_leftInverse (((contMDiff_affineDom c d).mdifferentiable (by simp)) p)
    (((contMDiff_affineDom c⁻¹ (-(c⁻¹ * d))).mdifferentiable (by simp)) _)
    (affineDom_leftInverse hc d)

/-- An affine change of the height with non-zero slope has injective differential. -/
theorem injective_mfderiv_affineCod {c : ℝ} (hc : c ≠ 0) (d : ℝ) (q : M × ℝ) :
    Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (affineCod (M := M) c d) q) :=
  injective_mfderiv_of_leftInverse (((contMDiff_affineCod c d).mdifferentiable (by simp)) q)
    (((contMDiff_affineCod c⁻¹ (-(c⁻¹ * d))).mdifferentiable (by simp)) _)
    (affineCod_leftInverse hc d)

/-- The map `F` with the parameter `u` replaced by `c u + d` and the height `h` by
`c' h + d'`. -/
def rescale (c d c' d' : ℝ) (F : ℝ × ℝ → M × ℝ) : ℝ × ℝ → M × ℝ :=
  affineCod c' d' ∘ F ∘ affineDom c d

omit [TopologicalSpace M] in
/-- The value of a rescaled map. -/
theorem rescale_apply (c d c' d' : ℝ) (F : ℝ × ℝ → M × ℝ) (t u : ℝ) :
    rescale c d c' d' F (t, u) = ((F (t, c * u + d)).1, c' * (F (t, c * u + d)).2 + d') := rfl

/-- A rescaled smooth map is smooth. -/
theorem contMDiff_rescale (c d c' d' : ℝ) {F : ℝ × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (rescale c d c' d' F) :=
  (contMDiff_affineCod c' d').comp (hF.comp (contMDiff_affineDom c d))

/-- A rescaled map, with non-zero slopes, has injective differential at `p` if the original map
has injective differential at the corresponding point. -/
theorem injective_mfderiv_rescale {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) (d d' : ℝ)
    {F : ℝ × ℝ → M × ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F)
    (p : ℝ × ℝ)
    (h : Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F (affineDom c d p))) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (rescale c d c' d' F) p) := by
  have ha : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (affineDom c d) p :=
    ((contMDiff_affineDom c d).mdifferentiable (by simp)) p
  have hF' : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F (affineDom c d p) :=
    (hF.mdifferentiable (by simp)) _
  have hb : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (affineCod (M := M) c' d')
      ((F ∘ affineDom c d) p) :=
    ((contMDiff_affineCod c' d').mdifferentiable (by simp)) _
  exact injective_mfderiv_comp (hF'.comp p ha) hb
    (injective_mfderiv_comp ha hF' (injective_mfderiv_affineDom hc d p) h)
    (injective_mfderiv_affineCod hc' d' _)

/-! ### Reversal of the circle direction -/

/-- The reversal `(t, u) ↦ (-t, u)` of the first coordinate of the plane. -/
def flipDom : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)

/-- The reversal of the first coordinate of the plane is smooth. -/
theorem contMDiff_flipDom :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ flipDom :=
  (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The reversal of the first coordinate of the plane is an involution. -/
theorem flipDom_flipDom (p : ℝ × ℝ) : flipDom (flipDom p) = p := by
  simp [flipDom]

/-- The reversal of the first coordinate of the plane has injective differential. -/
theorem injective_mfderiv_flipDom (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) flipDom p) :=
  injective_mfderiv_of_leftInverse ((contMDiff_flipDom.mdifferentiable (by simp)) p)
    ((contMDiff_flipDom.mdifferentiable (by simp)) _) flipDom_flipDom

/-- The map `F` with the direction of its first variable reversed: `(t, u) ↦ F (-t, u)`. -/
def reverse (F : ℝ × ℝ → M × ℝ) : ℝ × ℝ → M × ℝ := F ∘ flipDom

omit [TopologicalSpace M] in
/-- The value of a reversed map. -/
theorem reverse_apply (F : ℝ × ℝ → M × ℝ) (t u : ℝ) : reverse F (t, u) = F (-t, u) := rfl

/-- A reversed smooth map is smooth. -/
theorem contMDiff_reverse {F : ℝ × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (reverse F) :=
  hF.comp contMDiff_flipDom

/-- A reversed map has injective differential at `p` if the original map has injective
differential at the corresponding point. -/
theorem injective_mfderiv_reverse {F : ℝ × ℝ → M × ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F) (p : ℝ × ℝ)
    (h : Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F (flipDom p))) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (reverse F) p) :=
  injective_mfderiv_comp ((contMDiff_flipDom.mdifferentiable (by simp)) p)
    ((hF.mdifferentiable (by simp)) _) (injective_mfderiv_flipDom p) h

/-! ### Stacking -/

/-- The map `F` on the lower half `u < 1/2` of the plane and the map `G` on the upper half, each
run through at double speed and with its height halved. -/
noncomputable def stack (F G : ℝ × ℝ → M × ℝ) : ℝ × ℝ → M × ℝ :=
  fun p => if p.2 < 1 / 2 then rescale 2 0 (1 / 2) 0 F p else rescale 2 (-1) (1 / 2) (1 / 2) G p

omit [TopologicalSpace M] in
/-- Below the middle the stacked map is the rescaled lower map. -/
theorem stack_of_lt (F G : ℝ × ℝ → M × ℝ) {p : ℝ × ℝ} (h : p.2 < 1 / 2) :
    stack F G p = rescale 2 0 (1 / 2) 0 F p := if_pos h

omit [TopologicalSpace M] in
/-- From the middle on the stacked map is the rescaled upper map. -/
theorem stack_of_le (F G : ℝ × ℝ → M × ℝ) {p : ℝ × ℝ} (h : 1 / 2 ≤ p.2) :
    stack F G p = rescale 2 (-1) (1 / 2) (1 / 2) G p := if_neg (not_lt.2 h)

omit [TopologicalSpace M] in
/-- Where the upper end of `F` and the lower end of `G` are the same product, the stacked map is
the rescaled `F` up to a little above the middle. -/
theorem stack_eq_lower {F G : ℝ × ℝ → M × ℝ} {k : ℝ → M} {a b : ℝ} (ha : 0 < a)
    (hF : ∀ t u, 1 - a < u → F (t, u) = (k t, u)) (hG : ∀ t u, u < b → G (t, u) = (k t, u))
    {p : ℝ × ℝ} (hp : p.2 < 1 / 2 + b / 2) : stack F G p = rescale 2 0 (1 / 2) 0 F p := by
  obtain ⟨t, u⟩ := p
  rcases lt_or_ge u (1 / 2) with h | h
  · exact stack_of_lt F G h
  · rw [stack_of_le F G h, rescale_apply, rescale_apply]
    have h1 : G (t, 2 * u + -1) = (k t, 2 * u + -1) := hG t _ (by simp only at hp; linarith)
    have h2 : F (t, 2 * u + 0) = (k t, 2 * u + 0) := hF t _ (by linarith)
    rw [h1, h2]
    ext
    · rfl
    · simp only
      ring

omit [TopologicalSpace M] in
/-- Where the upper end of `F` and the lower end of `G` are the same product, the stacked map is
the rescaled `G` from a little below the middle on. -/
theorem stack_eq_upper {F G : ℝ × ℝ → M × ℝ} {k : ℝ → M} {a b : ℝ} (hb : 0 < b)
    (hF : ∀ t u, 1 - a < u → F (t, u) = (k t, u)) (hG : ∀ t u, u < b → G (t, u) = (k t, u))
    {p : ℝ × ℝ} (hp : 1 / 2 - a / 2 < p.2) :
    stack F G p = rescale 2 (-1) (1 / 2) (1 / 2) G p := by
  obtain ⟨t, u⟩ := p
  rcases lt_or_ge u (1 / 2) with h | h
  · rw [stack_of_lt F G h, rescale_apply, rescale_apply]
    have h1 : G (t, 2 * u + -1) = (k t, 2 * u + -1) := hG t _ (by linarith)
    have h2 : F (t, 2 * u + 0) = (k t, 2 * u + 0) := hF t _ (by simp only at hp; linarith)
    rw [h1, h2]
    ext
    · rfl
    · simp only
      ring
  · exact stack_of_le F G h

omit [TopologicalSpace M] in
/-- The stack of two maps of period `2π` in the first variable has period `2π`. -/
theorem stack_periodic {F G : ℝ × ℝ → M × ℝ}
    (hF : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (hG : ∀ t u, G (t + 2 * Real.pi, u) = G (t, u)) (t u : ℝ) :
    stack F G (t + 2 * Real.pi, u) = stack F G (t, u) := by
  rcases lt_or_ge u (1 / 2) with h | h
  · rw [stack_of_lt F G (p := (t + 2 * Real.pi, u)) h, stack_of_lt F G (p := (t, u)) h,
      rescale_apply, rescale_apply, hF]
  · rw [stack_of_le F G (p := (t + 2 * Real.pi, u)) h, stack_of_le F G (p := (t, u)) h,
      rescale_apply, rescale_apply, hG]

/-- The stack of two smooth maps is smooth when the upper end of the first and the lower end of
the second are the same product. -/
theorem contMDiff_stack {F G : ℝ × ℝ → M × ℝ} {k : ℝ → M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : ∀ t u, 1 - a < u → F (t, u) = (k t, u)) (hG : ∀ t u, u < b → G (t, u) = (k t, u))
    (hF' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F)
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ G) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (stack F G) := by
  intro p
  rcases lt_or_ge p.2 (1 / 2 + b / 2) with h | h
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 1 / 2 + b / 2} :=
      isOpen_lt continuous_snd continuous_const
    have hev : stack F G =ᶠ[nhds p] rescale 2 0 (1 / 2) 0 F :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds h) fun q hq => stack_eq_lower ha hF hG hq
    exact ((contMDiff_rescale 2 0 (1 / 2) 0 hF') p).congr_of_eventuallyEq hev
  · have hopen : IsOpen {q : ℝ × ℝ | 1 / 2 - a / 2 < q.2} :=
      isOpen_lt continuous_const continuous_snd
    have hp : 1 / 2 - a / 2 < p.2 := by linarith
    have hev : stack F G =ᶠ[nhds p] rescale 2 (-1) (1 / 2) (1 / 2) G :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) fun q hq => stack_eq_upper hb hF hG hq
    exact ((contMDiff_rescale 2 (-1) (1 / 2) (1 / 2) hG') p).congr_of_eventuallyEq hev

/-- The stack of two smooth maps with injective differentials has injective differential at every
point when the upper end of the first and the lower end of the second are the same product. -/
theorem injective_mfderiv_stack {F G : ℝ × ℝ → M × ℝ} {k : ℝ → M} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b)
    (hF : ∀ t u, 1 - a < u → F (t, u) = (k t, u)) (hG : ∀ t u, u < b → G (t, u) = (k t, u))
    (hF' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F)
    (hG' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ G)
    (hFi : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F p))
    (hGi : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) G p))
    (p : ℝ × ℝ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (stack F G) p) := by
  rcases lt_or_ge p.2 (1 / 2 + b / 2) with h | h
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < 1 / 2 + b / 2} :=
      isOpen_lt continuous_snd continuous_const
    have hev : stack F G =ᶠ[nhds p] rescale 2 0 (1 / 2) 0 F :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds h) fun q hq => stack_eq_lower ha hF hG hq
    rw [hev.mfderiv_eq]
    exact injective_mfderiv_rescale (by norm_num) (by norm_num) 0 0 hF' p (hFi _)
  · have hopen : IsOpen {q : ℝ × ℝ | 1 / 2 - a / 2 < q.2} :=
      isOpen_lt continuous_const continuous_snd
    have hp : 1 / 2 - a / 2 < p.2 := by linarith
    have hev : stack F G =ᶠ[nhds p] rescale 2 (-1) (1 / 2) (1 / 2) G :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hp) fun q hq => stack_eq_upper hb hF hG hq
    rw [hev.mfderiv_eq]
    exact injective_mfderiv_rescale (by norm_num) (by norm_num) (-1) (1 / 2) hG' p (hGi _)

omit [TopologicalSpace M] in
/-- Below the middle, the stack of `F` and `G` lies below height `1/2`, if `F` is a product near
and below height `0` and keeps the strip `0 < u < 1` between heights `0` and `1`. -/
theorem stack_snd_lt {F G : ℝ × ℝ → M × ℝ} {k₀ : ℝ → M} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hF0 : ∀ t u, u < a₀ → F (t, u) = (k₀ t, u))
    (hFm : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) {t u : ℝ}
    (hu : u < 1 / 2) : (stack F G (t, u)).2 < 1 / 2 := by
  rw [stack_of_lt F G (p := (t, u)) hu, rescale_apply]
  have h1 : (F (t, 2 * u + 0)).2 < 1 := by
    rcases le_or_gt (2 * u + 0) 0 with h | h
    · rw [hF0 t _ (by linarith)]
      simp only
      linarith
    · exact (hFm t _ h (by linarith)).2
  simp only
  linarith

omit [TopologicalSpace M] in
/-- From the middle on, the stack of `F` and `G` lies at height at least `1/2`, if `G` is a
product near and below height `0` and near and above height `1`, and keeps the strip `0 < u < 1`
between heights `0` and `1`. -/
theorem stack_snd_ge {F G : ℝ × ℝ → M × ℝ} {k k₂ : ℝ → M} {b b₂ : ℝ} (hb : 0 < b) (hb₂ : 0 < b₂)
    (hG0 : ∀ t u, u < b → G (t, u) = (k t, u))
    (hG1 : ∀ t u, 1 - b₂ < u → G (t, u) = (k₂ t, u))
    (hGm : ∀ t u, 0 < u → u < 1 → 0 < (G (t, u)).2 ∧ (G (t, u)).2 < 1) {t u : ℝ}
    (hu : 1 / 2 ≤ u) : 1 / 2 ≤ (stack F G (t, u)).2 := by
  rw [stack_of_le F G (p := (t, u)) hu, rescale_apply]
  have h1 : 0 ≤ (G (t, 2 * u + -1)).2 := by
    rcases le_or_gt (2 * u + -1) 0 with h | h
    · have h0 : 2 * u + -1 = 0 := le_antisymm h (by linarith)
      rw [hG0 t _ (by linarith)]
      simp only
      linarith
    · rcases lt_or_ge (2 * u + -1) 1 with h' | h'
      · exact (hGm t _ h h').1.le
      · rw [hG1 t _ (by linarith)]
        simp only
        linarith
  simp only
  linarith

omit [TopologicalSpace M] in
/-- The stack of two maps that are injective modulo the period is injective modulo the period,
under the conditions that keep the two halves at different heights. -/
theorem stack_injective {F G : ℝ × ℝ → M × ℝ} {k₀ k k₂ : ℝ → M} {a₀ b b₂ : ℝ} (ha₀ : 0 < a₀)
    (hb : 0 < b) (hb₂ : 0 < b₂)
    (hF0 : ∀ t u, u < a₀ → F (t, u) = (k₀ t, u))
    (hFm : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1)
    (hG0 : ∀ t u, u < b → G (t, u) = (k t, u))
    (hG1 : ∀ t u, 1 - b₂ < u → G (t, u) = (k₂ t, u))
    (hGm : ∀ t u, 0 < u → u < 1 → 0 < (G (t, u)).2 ∧ (G (t, u)).2 < 1)
    (hFi : ∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi))
    (hGi : ∀ s t u v, G (s, u) = G (t, v) → u = v ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi))
    {s t u v : ℝ} (h : stack F G (s, u) = stack F G (t, v)) :
    u = v ∧ ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
  have hsnd : (stack F G (s, u)).2 = (stack F G (t, v)).2 := congrArg Prod.snd h
  rcases lt_or_ge u (1 / 2) with hu | hu <;> rcases lt_or_ge v (1 / 2) with hv | hv
  · rw [stack_of_lt F G (p := (s, u)) hu, stack_of_lt F G (p := (t, v)) hv, rescale_apply,
      rescale_apply] at h
    have h1 : F (s, 2 * u + 0) = F (t, 2 * v + 0) := by
      refine Prod.ext (Prod.mk.inj h).1 ?_
      have := (Prod.mk.inj h).2
      linarith
    obtain ⟨h2, h3⟩ := hFi _ _ _ _ h1
    exact ⟨by linarith, h3⟩
  · have h1 := stack_snd_lt (G := G) ha₀ hF0 hFm (t := s) hu
    have h2 := stack_snd_ge (F := F) hb hb₂ hG0 hG1 hGm (t := t) hv
    linarith
  · have h1 := stack_snd_lt (G := G) ha₀ hF0 hFm (t := t) hv
    have h2 := stack_snd_ge (F := F) hb hb₂ hG0 hG1 hGm (t := s) hu
    linarith
  · rw [stack_of_le F G (p := (s, u)) hu, stack_of_le F G (p := (t, v)) hv, rescale_apply,
      rescale_apply] at h
    have h1 : G (s, 2 * u + -1) = G (t, 2 * v + -1) := by
      refine Prod.ext (Prod.mk.inj h).1 ?_
      have := (Prod.mk.inj h).2
      linarith
    obtain ⟨h2, h3⟩ := hGi _ _ _ _ h1
    exact ⟨by linarith, h3⟩

omit [TopologicalSpace M] in
/-- The stack of two maps keeps the strip `0 < u < 1` strictly between heights `0` and `1`, if
both maps do and the second is a product near and below height `0`. -/
theorem stack_snd_mem {F G : ℝ × ℝ → M × ℝ} {k : ℝ → M} {b : ℝ} (hb : 0 < b)
    (hFm : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1)
    (hG0 : ∀ t u, u < b → G (t, u) = (k t, u))
    (hGm : ∀ t u, 0 < u → u < 1 → 0 < (G (t, u)).2 ∧ (G (t, u)).2 < 1) {t u : ℝ}
    (h0 : 0 < u) (h1 : u < 1) : 0 < (stack F G (t, u)).2 ∧ (stack F G (t, u)).2 < 1 := by
  rcases lt_or_ge u (1 / 2) with hu | hu
  · rw [stack_of_lt F G (p := (t, u)) hu, rescale_apply]
    obtain ⟨h2, h3⟩ := hFm t (2 * u + 0) (by linarith) (by linarith)
    simp only
    constructor <;> linarith
  · rw [stack_of_le F G (p := (t, u)) hu, rescale_apply]
    rcases eq_or_lt_of_le hu with h | h
    · have h2 : G (t, 2 * u + -1) = (k t, 2 * u + -1) := hG0 t _ (by linarith)
      rw [h2]
      simp only
      constructor <;> linarith
    · obtain ⟨h2, h3⟩ := hGm t (2 * u + -1) (by linarith) (by linarith)
      simp only
      constructor <;> linarith

omit [TopologicalSpace M] in
/-- Near and below height `0`, the stack of `F` and `G` is the product that `F` is there. -/
theorem stack_eq_bottom {F G : ℝ × ℝ → M × ℝ} {k₀ : ℝ → M} {a₀ : ℝ}
    (hF0 : ∀ t u, u < a₀ → F (t, u) = (k₀ t, u)) {t u : ℝ} (hu : u < min a₀ 1 / 2) :
    stack F G (t, u) = (k₀ t, u) := by
  have h1 : u < a₀ / 2 := lt_of_lt_of_le hu (by
    have := min_le_left a₀ 1
    linarith)
  have h2 : u < 1 / 2 := lt_of_lt_of_le hu (by
    have := min_le_right a₀ 1
    linarith)
  rw [stack_of_lt F G (p := (t, u)) h2, rescale_apply, hF0 t _ (by linarith)]
  ext
  · rfl
  · simp only
    ring

omit [TopologicalSpace M] in
/-- Near and above height `1`, the stack of `F` and `G` is the product that `G` is there. -/
theorem stack_eq_top {F G : ℝ × ℝ → M × ℝ} {k₂ : ℝ → M} {b₂ : ℝ}
    (hG1 : ∀ t u, 1 - b₂ < u → G (t, u) = (k₂ t, u)) {t u : ℝ} (hu : 1 - min b₂ 1 / 2 < u) :
    stack F G (t, u) = (k₂ t, u) := by
  have h1 : 1 - b₂ / 2 < u := lt_of_le_of_lt (by
    have := min_le_left b₂ 1
    linarith) hu
  have h2 : 1 / 2 ≤ u := le_of_lt (lt_of_le_of_lt (by
    have := min_le_right b₂ 1
    linarith) hu)
  rw [stack_of_le F G (p := (t, u)) h2, rescale_apply, hG1 t _ (by linarith)]
  ext
  · rfl
  · simp only
    ring

/-! ### The induced map of the cylinder -/

section Descent

variable {N : Type*}

/-- The map induced on the cylinder `Circle × ℝ` by a map of the plane: the point `(z, u)` is
sent to `F (arg z, u)`.  For a map of period `2π` in its first variable this is the map induced
on `(ℝ / 2πℤ) × ℝ`, identified with the cylinder by `t ↦ exp (i t)`. -/
noncomputable def descent (F : ℝ × ℝ → N) (p : Circle × ℝ) : N := F (Complex.arg p.1, p.2)

/-- The induced map of the cylinder, composed with `(t, u) ↦ (exp (i t), u)`, is the map of the
plane. -/
theorem descent_exp {F : ℝ × ℝ → N} (hF : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) (t u : ℝ) :
    descent F (Circle.exp t, u) = F (t, u) :=
  Manifold.eq_of_circleExp_eq (γ := fun s => F (s, u)) (fun s => hF s u) (Circle.exp_arg _)

/-- The induced map of the cylinder is the map of the plane composed with any of the local
sections of `t ↦ exp (i t)`. -/
theorem descent_eq_comp_circleSection {F : ℝ × ℝ → N}
    (hF : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) (z₀ : Circle) :
    descent F = F ∘ Prod.map (Manifold.circleSection z₀) id := by
  funext p
  exact Manifold.eq_of_circleExp_eq (γ := fun s => F (s, p.2)) (fun s => hF s p.2)
    ((Circle.exp_arg p.1).trans (Manifold.circleExp_circleSection z₀ p.1).symm)

/-- The induced map of the cylinder is injective if the map of the plane identifies two points
only if they lie on the same level and their first coordinates differ by a multiple of the
period. -/
theorem descent_injective {F : ℝ × ℝ → N}
    (hi : ∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Function.Injective (descent F) := by
  rintro ⟨z, u⟩ ⟨w, v⟩ h
  obtain ⟨rfl, k, hk⟩ := hi _ _ _ _ h
  refine Prod.ext ?_ rfl
  rw [← Circle.exp_arg z, ← Circle.exp_arg w]
  exact Circle.exp_eq_exp.mpr ⟨k, by linarith⟩

end Descent

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The map induced on the cylinder by a smooth map of the plane of period `2π` in its first
variable is smooth. -/
theorem contMDiff_descent {F : ℝ × ℝ → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ F)
    (hper : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) J ∞ (descent F) := by
  intro p
  rw [descent_eq_comp_circleSection hper p.1]
  exact (hF _).comp p ((Manifold.contMDiffAt_circleSection p.1).prodMap' contMDiffAt_id)

/-- The differential of the induced map of the cylinder is injective at a point if the
differential of the map of the plane is injective at a point above it. -/
theorem injective_mfderiv_descent {F : ℝ × ℝ → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ F)
    (hper : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) (p : Circle × ℝ)
    (h : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J F
      (Prod.map (Manifold.circleSection p.1) id p))) :
    Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) J (descent F) p) := by
  rw [descent_eq_comp_circleSection hper p.1]
  have hσ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (Prod.map (Manifold.circleSection p.1) id) p :=
    ((Manifold.contMDiffAt_circleSection (n := ∞) p.1).prodMap' contMDiffAt_id).mdifferentiableAt
      (by simp)
  have hπ : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (Prod.map Circle.exp id) (Prod.map (Manifold.circleSection p.1) id p) :=
    (((contMDiff_circleExp (m := ∞)).prodMap contMDiff_id).mdifferentiable (by simp)) _
  exact injective_mfderiv_comp hσ ((hF.mdifferentiable (by simp)) _)
    (injective_mfderiv_of_leftInverse hσ hπ fun q =>
      Prod.ext (Manifold.circleExp_circleSection p.1 q.1) rfl) h

end Smooth

section Embedding

variable {M : Type*} [TopologicalSpace M]

/-- The map induced on the cylinder by a map `F` of the plane into `M × ℝ` is a closed embedding
if it is continuous and injective and `F` preserves the height below the level `0` and above the
level `1`. -/
theorem isClosedEmbedding_descent [T2Space M] {F : ℝ × ℝ → M × ℝ}
    (hc : Continuous (descent F)) (hinj : Function.Injective (descent F))
    (h0 : ∀ t u, u < 0 → (F (t, u)).2 = u) (h1 : ∀ t u, 1 < u → (F (t, u)).2 = u) :
    Topology.IsClosedEmbedding (descent F) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc hinj fun C hC => ?_
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, h⟩ hy
  -- only the compact part of the cylinder between the levels `± (|h| + 2)` matters near `(x, h)`
  set B : Set (Circle × ℝ) := Set.univ ×ˢ Set.Icc (-(|h| + 2)) (|h| + 2) with hB
  have hBc : IsCompact (C ∩ B) := (isCompact_univ.prod isCompact_Icc).inter_left hC
  have hV : IsOpen {q : M × ℝ | |q.2 - h| < 1} :=
    isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
  have hsub : {q : M × ℝ | |q.2 - h| < 1} ∩ descent F '' C ⊆ descent F '' (C ∩ B) := by
    rintro q ⟨hq, ⟨z, u⟩, hzu, rfl⟩
    refine ⟨(z, u), ⟨hzu, trivial, ?_⟩, rfl⟩
    have hq' : |(F (Complex.arg z, u)).2 - h| < 1 := hq
    rw [abs_lt] at hq'
    have hh := abs_nonneg h
    have hh1 := le_abs_self h
    have hh2 := neg_abs_le h
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rw [h0 _ u (by linarith)] at hq'
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      rw [h1 _ u (by linarith)] at hq'
      linarith
  have hmem : (x, h) ∈ {q : M × ℝ | |q.2 - h| < 1} ∩ closure (descent F '' C) :=
    ⟨by simp, hy⟩
  have hcl : (x, h) ∈ closure (descent F '' (C ∩ B)) :=
    closure_mono hsub (hV.inter_closure hmem)
  rw [(hBc.image hc).isClosed.closure_eq] at hcl
  exact Set.image_mono Set.inter_subset_left hcl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Embedded cylinders.**  Let `F` be a smooth map of the plane into `M × ℝ`, for a Hausdorff
manifold `M` of finite dimension, that has period `2π` in its first variable, preserves the
height below the level `0` and above the level `1`, identifies two points only if they lie on the
same level and their first coordinates differ by a multiple of `2π`, and has injective
differential everywhere.  Then the induced map of the cylinder `Circle × ℝ` is a smooth embedding
in the sense of Mathlib. -/
theorem isSmoothEmbedding_descent [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {F : ℝ × ℝ → M × ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ F)
    (hp : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (h0 : ∀ t u, u < 0 → (F (t, u)).2 = u) (h1 : ∀ t u, 1 < u → (F (t, u)).2 = u)
    (hi : ∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hd : ∀ p, Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p)) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (descent F) := by
  have hsm := contMDiff_descent hs hp
  have hdd := fun p => injective_mfderiv_descent hs hp p (hd _)
  have hM1 : IsManifold ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Circle × ℝ) := inferInstance
  have hM2 : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (M × ℝ) := inferInstance
  simp only [← modelWithCornersSelf_prod] at hsm hdd hM1 hM2 ⊢
  exact ⟨@Manifold.isImmersion_of_injective_mfderiv (EuclideanSpace ℝ (Fin 1) × ℝ) (E × ℝ) _ _ _
      _ _ _ (Circle × ℝ) (M × ℝ) _ (prodChartedSpace _ _ _ _) _ (prodChartedSpace _ _ _ _) ∞ hM1
      hM2 (by simp) _ hsm hdd,
    (isClosedEmbedding_descent hsm.continuous (descent_injective hi) h0 h1).isEmbedding⟩

end Embedding

end Annulus

/-! ### Links in an open subset -/

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A link of `M` all of whose points lie in the open subset `U`, as a link in the manifold `U`. -/
def restrict (L : Link I M n) (U : TopologicalSpace.Opens M) (h : ∀ i t, L i t ∈ U) :
    Link I U n where
  isManifold := haveI := L.isManifold; inferInstance
  t2Space := haveI := L.t2Space; inferInstance
  toFun i t := ⟨L i t, h i t⟩
  contMDiff' i := (ContMDiff.subtypeVal_comp_iff U fun t => (⟨L i t, h i t⟩ : U)).1 (L.contMDiff i)
  periodic' i t := Subtype.ext (L.periodic i t)
  mfderiv_ne_zero' i t := by
    have hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (⟨L i t, h i t⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U fun t => (⟨L i t, h i t⟩ : U)).1 (L.contMDiff i)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => (⟨L i t, h i t⟩ : U)) t :=
      (hf.mdifferentiable (by simp)) t
    have h2 : MDifferentiableAt I I (Subtype.val : U → M) ⟨L i t, h i t⟩ :=
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)).mdifferentiable (by simp)) _
    have h3 : mfderiv 𝓘(ℝ, ℝ) I ((Subtype.val : U → M) ∘ fun t => (⟨L i t, h i t⟩ : U)) t =
        (mfderiv I I (Subtype.val : U → M) ⟨L i t, h i t⟩).comp
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => (⟨L i t, h i t⟩ : U)) t) := mfderiv_comp t h2 h1
    intro h0
    apply L.mfderiv_ne_zero i t
    have h4 : ((Subtype.val : U → M) ∘ fun t => (⟨L i t, h i t⟩ : U)) = L i := rfl
    rw [h4, h0] at h3
    rw [h3]
    exact ContinuousLinearMap.comp_zero _
  injective' i j s t hst := L.injective (congrArg Subtype.val hst)

/-- The points of a restricted link are those of the link. -/
theorem restrict_apply (L : Link I M n) (U : TopologicalSpace.Opens M) (h : ∀ i t, L i t ∈ U)
    (i : Fin n) (t : ℝ) : (L.restrict U h i t : M) = L i t := rfl

end Link

end Knot
