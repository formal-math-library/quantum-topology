/-
Links in a unit sphere: rotations, projection away from a point, and general position with
respect to a point.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Analysis.PlaneRotation
import Canon.Lemmas.Analysis.SphereGeneralPosition

/-!
# Links in a sphere and general position with respect to a point

Let `S` be the unit sphere of a real inner product space `E` of dimension `n + 1`, and let
`ι : V → S` be a smooth embedding of a normed space onto the complement of a point `N`, with
inverse `σ` (a stereographic projection).  This file proves that `ι` induces a bijection between
isotopy classes of links in `V` and in `S`:

* `Knot.Link.exists_isotopic_map_of_sphere`: for `n ≥ 2` every link in `S` is isotopic to the image
  under `ι` of a link in `V`;
* `Knot.Link.isotopic_of_isotopic_map_sphere`: for `n ≥ 3`, two links in `V` whose images under
  `ι` are isotopic in `S` are isotopic in `V`.

Both are general position arguments.  A link, or the track of an isotopy of links, is the image of
a smooth map from a manifold of dimension one, or two, and so misses points of `S` arbitrarily
close to `N`; a small rotation of `S` carries such a point to `N`, and rotations act on links
through isotopies.

## Tools

* `Knot.Link.rotate`: the image of a link in `S` under a linear isometry of `E`.
* `Knot.Link.exists_isSmoothFamily_comp`: a smooth family of links in `S` avoiding `N` projects
  to a smooth family of links in `V`.
-/

open scoped Manifold ContDiff
open Metric Module Set

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m : ℕ}

/-- The components of a link in the unit sphere are smooth curves of the ambient space. -/
theorem contDiff_coe_sphere (L : Link (𝓡 n) (sphere (0 : E) 1) m) (i : Fin m) :
    ContDiff ℝ ∞ fun t => (L i t : E) :=
  contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (L.contMDiff i))

/-- A smooth family of links in the unit sphere is jointly smooth as a family of curves of the
ambient space. -/
theorem IsSmoothFamily.contDiff_coe_sphere {F : ℝ → Link (𝓡 n) (sphere (0 : E) 1) m}
    (hF : IsSmoothFamily F) (i : Fin m) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1 i p.2 : E) :=
  contMDiff_prod_iff_contDiff.1 (contMDiff_coe_sphere.comp (hF i))

/-- A family of links in the unit sphere is a smooth family as soon as it is jointly smooth as a
family of curves of the ambient space. -/
theorem isSmoothFamily_of_contDiff_coe_sphere {F : ℝ → Link (𝓡 n) (sphere (0 : E) 1) m}
    (h : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1 i p.2 : E)) : IsSmoothFamily F := fun i => by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ => (F p.1 i p.2 : E) :=
    contMDiff_prod_iff_contDiff.2 (h i)
  exact h1.codRestrict_sphere fun p => (F p.1 i p.2).2

/-- The differential of the map of the unit sphere induced by a linear isometry is injective. -/
theorem injective_mfderiv_sphereEquiv (A : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (Manifold.sphereEquiv A) x) :=
  ((Manifold.sphereDiffeomorph (n := n) A).mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The image of a link in the unit sphere under a linear isometry of the ambient space. -/
noncomputable def rotate (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A : E ≃ₗᵢ[ℝ] E) :
    Link (𝓡 n) (sphere (0 : E) 1) m :=
  L.map (Manifold.sphereEquiv A) ((Manifold.contMDiff_sphereEquiv A).of_le le_top)
    (Manifold.sphereEquiv A).injective (injective_mfderiv_sphereEquiv A)

/-- The points of a rotated link are the images of the points of the link. -/
@[simp] theorem coe_rotate_apply (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A : E ≃ₗᵢ[ℝ] E)
    (i : Fin m) (t : ℝ) : (L.rotate A i t : E) = A (L i t) := rfl

/-- Rotating by the identity does nothing. -/
@[simp] theorem rotate_refl (L : Link (𝓡 n) (sphere (0 : E) 1) m) :
    L.rotate (LinearIsometryEquiv.refl ℝ E) = L := by
  ext i t
  simp

/-- Rotating twice is rotating by the composite. -/
theorem rotate_rotate (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A B : E ≃ₗᵢ[ℝ] E) :
    (L.rotate A).rotate B = L.rotate (A.trans B) := by
  ext i t
  simp

/-- Rotating by a linear isometry and then by its inverse gives the link back. -/
@[simp] theorem rotate_rotate_symm (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A : E ≃ₗᵢ[ℝ] E) :
    (L.rotate A).rotate A.symm = L := by
  ext i t
  simp

/-- Rotating by the inverse of a linear isometry and then by the isometry gives the link back. -/
@[simp] theorem rotate_symm_rotate (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A : E ≃ₗᵢ[ℝ] E) :
    (L.rotate A.symm).rotate A = L := by
  ext i t
  simp

/-- The carrier of a rotated link is the image of the carrier under the rotation of the sphere. -/
theorem carrier_rotate (L : Link (𝓡 n) (sphere (0 : E) 1) m) (A : E ≃ₗᵢ[ℝ] E) :
    (L.rotate A).carrier = Manifold.sphereEquiv A '' L.carrier :=
  carrier_map L _ _ _ _

/-- Rotating the members of a smooth family of links in the unit sphere by a smooth family of
linear isometries gives a smooth family. -/
theorem IsSmoothFamily.rotate {G : ℝ → Link (𝓡 n) (sphere (0 : E) 1) m} (hG : IsSmoothFamily G)
    {R : ℝ → E ≃ₗᵢ[ℝ] E} (hR : ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2) :
    IsSmoothFamily fun u => (G u).rotate (R u) := by
  refine isSmoothFamily_of_contDiff_coe_sphere fun i => ?_
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (G p.1 i p.2 : E)) :=
    contDiff_fst.prodMk (hG.contDiff_coe_sphere i)
  exact hR.comp h1


section Projection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The velocity of a composite curve `f ∘ γ` in a normed space does not vanish where the
differential of `γ` does not vanish and the differential of `f` is injective. -/
theorem deriv_comp_ne_zero_of_injective_mfderiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M' → V} {γ : ℝ → M'} {t : ℝ}
    (hf : MDifferentiableAt I' 𝓘(ℝ, V) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ t)
    (hd : Function.Injective (mfderiv I' 𝓘(ℝ, V) f (γ t))) (h : mfderiv 𝓘(ℝ, ℝ) I' γ t ≠ 0) :
    deriv (fun t => f (γ t)) t ≠ 0 := by
  intro h0
  apply h
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t =
      (mfderiv I' 𝓘(ℝ, V) f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I' γ t) := mfderiv_comp t hf hγ
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (f ∘ γ) t = 0 := by
    rw [mfderiv_eq_fderiv]
    have h3 : deriv (f ∘ γ) t = 0 := h0
    rw [← toSpanSingleton_deriv, h3, ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  rw [h1] at h2
  refine ContinuousLinearMap.ext fun v => ?_
  apply hd
  have h3 : (mfderiv I' 𝓘(ℝ, V) f (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I' γ t) v) = 0 :=
    congrArg (fun φ => φ v) h2
  rw [h3]
  exact (map_zero _).symm

/-- A smooth family of links in the unit sphere all of whose members avoid a point `N` is carried
to a smooth family of links in a normed space `V` by any map `σ` to `V` that is smooth, injective
and of injective differential away from `N`. -/
theorem exists_isSmoothFamily_comp {N : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → V}
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ) (hσinj : InjOn σ {N}ᶜ)
    (hσd : ∀ x, x ≠ N → Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) σ x))
    {F : ℝ → Link (𝓡 n) (sphere (0 : E) 1) m} (hF : IsSmoothFamily F)
    (hN : ∀ u i t, F u i t ≠ N) :
    ∃ K : ℝ → Link 𝓘(ℝ, V) V m, IsSmoothFamily K ∧ ∀ u i t, K u i t = σ (F u i t) := by
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t => σ (F u i t) := fun u i =>
    contMDiff_iff_contDiff.1 (hσ.comp_contMDiff ((F u).contMDiff i) fun t => hN u i t)
  have hderiv : ∀ u i t, deriv (fun t => σ (F u i t)) t ≠ 0 := by
    intro u i t
    have hσx : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) σ (F u i t) :=
      (hσ.contMDiffAt (isOpen_compl_singleton.mem_nhds (hN u i t))).mdifferentiableAt (by simp)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (F u i) t :=
      (((F u).contMDiff i).mdifferentiable (by simp)) t
    exact deriv_comp_ne_zero_of_injective_mfderiv hσx hγ (hσd _ (hN u i t))
      ((F u).mfderiv_ne_zero i t)
  refine ⟨fun u => ofContDiff (fun i t => σ (F u i t)) (hcurve u)
    (fun i t => congrArg σ ((F u).periodic i t)) (hderiv u)
    (fun i j s t h => (F u).injective (hσinj (hN u i s) (hN u j t) h)), ?_, fun u i t => rfl⟩
  intro i
  exact hσ.comp_contMDiff (hF i) fun p => hN p.1 i p.2

/-- A link in a metric space stays at a positive distance from every point off its image. -/
theorem exists_pos_le_dist_of_forall_ne {X : Type*} [MetricSpace X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' X] (L : Link I' X m) {x : X}
    (hx : ∀ i t, L i t ≠ x) : ∃ δ : ℝ, 0 < δ ∧ ∀ i t, δ ≤ dist (L i t) x := by
  have hcompact : IsCompact (⋃ i, range (L i)) := by
    refine isCompact_iUnion fun i => ?_
    rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contMDiff i).continuous
  have hx' : x ∈ (⋃ i, range (L i))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact fun i t => hx i t
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcompact.isClosed.isOpen_compl x hx'
  refine ⟨δ, hδ, fun i t => ?_⟩
  by_contra hlt
  have hmem : L i t ∈ ball x δ := mem_ball.2 (not_le.1 hlt)
  exact hball hmem (mem_iUnion.2 ⟨i, mem_range_self t⟩)

/-- A map `σ` from the unit sphere that is smooth away from a point `N` and has there a smooth
right inverse `ι` has injective differential away from `N`. -/
theorem injective_mfderiv_of_rightInverse {N : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → V}
    {ι : V → sphere (0 : E) 1} (hι : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ ι)
    (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ) (hισ : ∀ x, x ≠ N → ι (σ x) = x)
    (x : sphere (0 : E) 1) (hx : x ≠ N) :
    Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) σ x) := by
  have hopen : ({N}ᶜ : Set (sphere (0 : E) 1)) ∈ nhds x := isOpen_compl_singleton.mem_nhds hx
  have hσx : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) σ x :=
    (hσ.contMDiffAt hopen).mdifferentiableAt (by simp)
  have hιx : MDifferentiableAt 𝓘(ℝ, V) (𝓡 n) ι (σ x) := (hι.mdifferentiable (by simp)) _
  have h1 : mfderiv (𝓡 n) (𝓡 n) (ι ∘ σ) x =
      (mfderiv 𝓘(ℝ, V) (𝓡 n) ι (σ x)).comp (mfderiv (𝓡 n) 𝓘(ℝ, V) σ x) :=
    mfderiv_comp x hιx hσx
  have h2 : mfderiv (𝓡 n) (𝓡 n) (ι ∘ σ) x = mfderiv (𝓡 n) (𝓡 n) id x := by
    apply Filter.EventuallyEq.mfderiv_eq
    filter_upwards [hopen] with y hy
    exact hισ y hy
  rw [mfderiv_id] at h2
  intro v w hvw
  have h3 : (mfderiv (𝓡 n) (𝓡 n) (ι ∘ σ) x) v = (mfderiv (𝓡 n) (𝓡 n) (ι ∘ σ) x) w := by
    rw [h1]
    exact congrArg (mfderiv 𝓘(ℝ, V) (𝓡 n) ι (σ x)) hvw
  rw [h2] at h3
  exact h3

variable {ι : V → sphere (0 : E) 1} (hι : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ ι)
  (hinj : Function.Injective ι) (hd : ∀ v, Function.Injective (mfderiv 𝓘(ℝ, V) (𝓡 n) ι v))
  {N : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → V}

include hι hinj hd in
/-- **Links in a sphere can be rotated off a point.**  Let `ι` embed a normed space `V` smoothly
into the unit sphere of `E`, of dimension at least two, with a left inverse `σ` that is smooth
away from the point `N` and satisfies `ι (σ x) = x` for `x ≠ N` (a stereographic projection).
Then every link `L` in the sphere has a rotation `A` such that the rotated link `L.rotate A` is
equal to the image under `ι` of a link in `V`; moreover `A` can be chosen at the end of a path of
rotations from the identity, so that `L` is isotopic to `L.rotate A`. -/
theorem exists_rotate_eq_map_of_sphere (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ)
    (hισ : ∀ x, x ≠ N → ι (σ x) = x) (hn : 2 ≤ n) (L : Link (𝓡 n) (sphere (0 : E) 1) m) :
    ∃ (k : Link 𝓘(ℝ, V) V m) (A : E ≃ₗᵢ[ℝ] E),
      L.rotate A = k.map ι hι hinj hd ∧ L.IsotopicB (L.rotate A) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hfin : finrank ℝ E = n + 1 := Fact.out
  have hσinj : InjOn σ {N}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy, hxy]
  have hσd := injective_mfderiv_of_rightInverse hι hσ hισ
  -- a point `p` of the sphere near `N` off the link
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => (L i t : E)) (fun i => (L.contDiff_coe_sphere i).of_le (by simp))
    (by rw [Module.finrank_self, hfin]; omega) (x := (N : E)) (by simp) one_pos
  have hpN' : p ≠ -(N : E) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (N : E), norm_smul] at hpN
    simp at hpN
  -- rotate `p` to `N`
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (N : E)) (p := p) (by simp) hp1 hpN'
  have hfam : IsSmoothFamily fun u => L.rotate (R u) := (isSmoothFamily_const L).rotate hRs
  have h01 : L.IsotopicB (L.rotate (R 1)) := by
    have h := isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, rotate_refl] at h
    exact h
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ N := by
    intro i t h
    apply hp i
    refine ⟨t, ?_⟩
    have h' : (R 1) (L i t : E) = (N : E) := by
      rw [← coe_rotate_apply, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  obtain ⟨K, -, hKσ⟩ := exists_isSmoothFamily_comp hσ hσinj hσd
    (isSmoothFamily_const (L.rotate (R 1))) fun _ => hmiss
  refine ⟨K 0, R 1, ?_, h01⟩
  ext i t
  rw [map_apply, hKσ, hισ _ (hmiss i t)]

include hι hinj hd in
/-- **Links in a sphere can be pushed off a point.**  Let `ι` embed a normed space `V` smoothly
into the unit sphere of `E`, of dimension at least two, with a left inverse `σ` that is smooth
away from the point `N` and satisfies `ι (σ x) = x` for `x ≠ N` (a stereographic projection).
Then every link in the sphere is isotopic to the image under `ι` of a link in `V`. -/
theorem exists_isotopic_map_of_sphere (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ)
    (hισ : ∀ x, x ≠ N → ι (σ x) = x) (hn : 2 ≤ n) (L : Link (𝓡 n) (sphere (0 : E) 1) m) :
    ∃ k : Link 𝓘(ℝ, V) V m, L.IsotopicB (k.map ι hι hinj hd) := by
  obtain ⟨k, A, hk, h⟩ := exists_rotate_eq_map_of_sphere hι hinj hd hσ hισ hn L
  exact ⟨k, hk ▸ h⟩

include hι hinj hd in
/-- A link `k` in `V` is isotopic to the link obtained by embedding it into the sphere by `ι`,
rotating it by the end `R 1` of a smooth path of linear isometries starting at the identity, and
projecting back by `σ`, provided that along the path the preimages of `N` stay off the link. -/
theorem exists_isotopic_comp_rotate (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ)
    (hσι : ∀ v, σ (ι v) = v) (hισ : ∀ x, x ≠ N → ι (σ x) = x) (k : Link 𝓘(ℝ, V) V m)
    {R : ℝ → E ≃ₗᵢ[ℝ] E} (hR0 : R 0 = LinearIsometryEquiv.refl ℝ E)
    (hRs : ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, (R s).symm (N : E) ≠ (ι (k i t) : E)) :
    ∃ k₁ : Link 𝓘(ℝ, V) V m, k.IsotopicB k₁ ∧
      ∀ i t, k₁ i t = σ ((k.map ι hι hinj hd).rotate (R 1) i t) := by
  have hσinj : InjOn σ {N}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy, hxy]
  have hσd := injective_mfderiv_of_rightInverse hι hσ hισ
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hRφ : ContDiff ℝ ∞ fun q : ℝ × E => R (Real.smoothTransition q.1) q.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × E => (Real.smoothTransition q.1, q.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact hRs.comp h
  have hfam : IsSmoothFamily fun u =>
      (k.map ι hι hinj hd).rotate (R (Real.smoothTransition u)) :=
    (isSmoothFamily_const (k.map ι hι hinj hd)).rotate
      (R := fun u => R (Real.smoothTransition u)) hRφ
  have hmiss : ∀ u i t, (k.map ι hι hinj hd).rotate (R (Real.smoothTransition u)) i t ≠ N := by
    intro u i t h
    apply hR _ (hφ u) i t
    have h' : (R (Real.smoothTransition u)) (ι (k i t) : E) = (N : E) := by
      rw [← h]
      rfl
    rw [← h', LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨K, hK, hKσ⟩ := exists_isSmoothFamily_comp hσ hσinj hσd hfam hmiss
  refine ⟨K 1, ?_, fun i t => ?_⟩
  · have h0 : K 0 = k := by
      ext i t
      rw [hKσ, Real.smoothTransition.zero, hR0, rotate_refl, map_apply, hσι]
    rw [← h0]
    exact isotopic_of_isSmoothFamily hK 0 1
  · rw [hKσ, Real.smoothTransition.one]

include hι hinj hd in
/-- **Isotopies in a sphere can be pushed off a point.**  Let `ι` embed a normed space `V` smoothly
into the unit sphere of `E`, of dimension at least three, missing the point `N`, with a left
inverse `σ` that is smooth away from `N` and satisfies `ι (σ x) = x` for `x ≠ N` (a stereographic
projection).  If the images under `ι` of two links in `V` are isotopic in the sphere, then the two
links are isotopic in `V`. -/
theorem isotopic_of_isotopic_map_sphere (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ)
    (hσι : ∀ v, σ (ι v) = v) (hισ : ∀ x, x ≠ N → ι (σ x) = x) (hιN : ∀ v, ι v ≠ N)
    (hn : 3 ≤ n) {k k' : Link 𝓘(ℝ, V) V m}
    (h : (k.map ι hι hinj hd).IsotopicB (k'.map ι hι hinj hd)) : k.IsotopicB k' := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hfin : finrank ℝ E = n + 1 := Fact.out
  have hσinj : InjOn σ {N}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy, hxy]
  have hσd := injective_mfderiv_of_rightInverse hι hσ hισ
  obtain ⟨G, hG', hG0, hG1⟩ := h
  have hG : IsSmoothFamily G := hG'
  -- the two ends stay at a positive distance from `N`
  obtain ⟨δ₀, hδ₀, hdist₀⟩ := exists_pos_le_dist_of_forall_ne (k.map ι hι hinj hd) (x := N)
    fun i t => hιN _
  obtain ⟨δ₁, hδ₁, hdist₁⟩ := exists_pos_le_dist_of_forall_ne (k'.map ι hι hinj hd) (x := N)
    fun i t => hιN _
  -- a point `p` of the sphere, close to `N`, off the track of the isotopy
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun i (q : ℝ × ℝ) => (G q.1 i q.2 : E)) (fun i => (hG.contDiff_coe_sphere i).of_le (by simp))
    (by rw [Module.finrank_prod, Module.finrank_self, hfin]; omega) (x := (N : E)) (by simp)
    (δ := min 1 (min δ₀ δ₁)) (lt_min one_pos (lt_min hδ₀ hδ₁))
  have hpN1 : dist p (N : E) < 1 := lt_of_lt_of_le hpN (min_le_left _ _)
  have hpN0 : dist p (N : E) < δ₀ :=
    lt_of_lt_of_le hpN ((min_le_right _ _).trans (min_le_left _ _))
  have hpN1' : dist p (N : E) < δ₁ :=
    lt_of_lt_of_le hpN ((min_le_right _ _).trans (min_le_right _ _))
  have hpN' : p ≠ -(N : E) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (N : E), norm_smul] at hpN1
    simp at hpN1
  -- a path of rotations from the identity to a rotation carrying `p` to `N`
  obtain ⟨R, hR0, hR1, hRs, -, hRdist⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (N : E)) (p := p) (by simp) hp1 hpN'
  -- the two outer legs
  have hleg : ∀ (κ : Link 𝓘(ℝ, V) V m) (δ : ℝ), dist p (N : E) < δ →
      (∀ i t, δ ≤ dist ((κ.map ι hι hinj hd) i t) N) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, (R s).symm (N : E) ≠ (ι (κ i t) : E) := by
    intro κ δ hpδ hδ s hs i t heq
    have h1 : dist ((κ.map ι hι hinj hd) i t) N = ‖(R s).symm (N : E) - (N : E)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, map_apply, ← heq]
    have h2 := hRdist s hs
    have h3 := hδ i t
    rw [dist_eq_norm] at hpδ
    linarith
  obtain ⟨k₁, hk₁, hk₁σ⟩ := exists_isotopic_comp_rotate hι hinj hd hσ hσι hισ k hR0 hRs
    (hleg k δ₀ hpN0 hdist₀)
  obtain ⟨k₁', hk₁', hk₁'σ⟩ := exists_isotopic_comp_rotate hι hinj hd hσ hσι hισ k' hR0 hRs
    (hleg k' δ₁ hpN1' hdist₁)
  -- the middle leg: the isotopy, rotated so that it misses `N`, projected to `V`
  have hmid : IsSmoothFamily fun u => (G u).rotate (R 1) :=
    hG.rotate (R := fun _ => R 1) ((R 1).contDiff.comp contDiff_snd)
  have hmiss : ∀ u i t, (G u).rotate (R 1) i t ≠ N := by
    intro u i t h
    apply hp i
    refine ⟨(u, t), ?_⟩
    have h' : (R 1) (G u i t : E) = (N : E) := by
      rw [← coe_rotate_apply, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  obtain ⟨K, hK, hKσ⟩ := exists_isSmoothFamily_comp hσ hσinj hσd hmid hmiss
  have h0 : K 0 = k₁ := by
    ext i t
    rw [hKσ, hk₁σ, hG0]
  have h1 : K 1 = k₁' := by
    ext i t
    rw [hKσ, hk₁'σ, hG1]
  have hmid' : k₁.IsotopicB k₁' := by
    rw [← h0, ← h1]
    exact isotopic_of_isSmoothFamily hK 0 1
  exact (hk₁.trans hmid').trans hk₁'.symm

end Projection

end Link

end Knot
