/-
Smooth isotopy extension: perturbations of the identity, closed curves in a finite-dimensional
space, ambient isotopies of links, and links in the 3-sphere.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Canon.Knot.Basic
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StereographicEquivalence

section

/-!
# Smooth perturbations of the identity as diffeomorphisms

The identity of a Banach space plus a smooth map with Lipschitz constant less than one is a
diffeomorphism. A smooth family of maps with common compact support which vanishes at one value of
the parameter has small Lipschitz constants for nearby values of the parameter, so that it gives a
family of such diffeomorphisms. Finally, a diffeomorphism which is joined to the identity by a
smooth family of diffeomorphisms preserves orientation.

## Main results

* `SmoothPerturbation.diffeomorph`: the diffeomorphism `x ↦ x + g x`.
* `SmoothPerturbation.exists_forall_lipschitzWith`: uniform smallness of the Lipschitz constants
  near a parameter at which the family vanishes.
* `SmoothPerturbation.det_fderiv_pos_of_family`: the Jacobian determinant is positive along a
  smooth family of diffeomorphisms starting at the identity.
-/

open Set Function Topology
open scoped ContDiff Manifold NNReal

namespace SmoothPerturbation

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity plus a smooth map with Lipschitz constant less than one, as a diffeomorphism of
a Banach space. -/
noncomputable def diffeomorph [CompleteSpace E] (g : E → E) {c : ℝ≥0} (hL : LipschitzWith c g)
    (hc : c < 1) (hg : ContDiff ℝ ∞ g) : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toEquiv := (LipschitzPerturbation.homeomorph g hL hc).toEquiv
  contMDiff_toFun := (LipschitzPerturbation.contDiff_homeomorph hL hc hg).contMDiff
  contMDiff_invFun :=
    (LipschitzPerturbation.contDiff_homeomorph_symm hL hc (by simp) hg).contMDiff

/-- The diffeomorphism `diffeomorph g` is the map `x ↦ x + g x`. -/
@[simp]
theorem diffeomorph_apply [CompleteSpace E] (g : E → E) {c : ℝ≥0} (hL : LipschitzWith c g)
    (hc : c < 1) (hg : ContDiff ℝ ∞ g) (x : E) : diffeomorph g hL hc hg x = x + g x :=
  rfl

/-- The derivative of `y ↦ H (u, y)` is the derivative of `H` restricted to the second factor. -/
theorem fderiv_comp_prodMk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ × E → F}
    (hH : ContDiff ℝ ∞ H) (u : ℝ) (x : E) :
    fderiv ℝ (fun y => H (u, y)) x =
      (fderiv ℝ H (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  ((hH.differentiable (by simp) (u, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right u x)).fderiv

/-- **Uniform smallness near a parameter.** Let `H (u, x)` be a smooth map of a real parameter
`u` and a point `x`, which vanishes for `x` outside a compact set and vanishes identically at the
parameter `u₀`. For every `c > 0` the maps `x ↦ H (u, x)` have Lipschitz constant `c` as soon
as `u` is close enough to `u₀`. -/
theorem exists_forall_lipschitzWith {H : ℝ × E → E} (hH : ContDiff ℝ ∞ H) {K : Set E}
    (hK : IsCompact K) (hsupp : ∀ u x, x ∉ K → H (u, x) = 0) {u₀ : ℝ}
    (h0 : ∀ x, H (u₀, x) = 0) {c : ℝ≥0} (hc : 0 < c) :
    ∃ δ > 0, ∀ u, |u - u₀| < δ → LipschitzWith c fun x => H (u, x) := by
  have hdiff : ∀ u x, DifferentiableAt ℝ (fun y => H (u, y)) x := fun u x =>
    ((hH.differentiable (by simp) (u, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right u x)).differentiableAt
  have hcont : Continuous fun p : ℝ × E =>
      ‖(fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ :=
    ((hH.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  let N : Set (ℝ × E) := {p | ‖(fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ < c}
  have hN : IsOpen N := isOpen_lt hcont continuous_const
  have hsub : ({u₀} : Set ℝ) ×ˢ K ⊆ N := by
    rintro ⟨u, x⟩ ⟨hu, -⟩
    obtain rfl : u = u₀ := hu
    have h1 : fderiv ℝ (fun y => H (u, y)) x = 0 := by
      have h2 : (fun y => H (u, y)) = fun _ => (0 : E) := funext h0
      rw [h2]
      simp
    change ‖(fderiv ℝ H (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ < c
    rw [← fderiv_comp_prodMk hH, h1, norm_zero]
    exact_mod_cast hc
  obtain ⟨W, V, hW, -, hu₀W, hKV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN hsub
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW u₀ (hu₀W rfl)
  refine ⟨δ, hδ, fun u hu => lipschitzWith_of_nnnorm_fderiv_le (hdiff u) fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : (u, x) ∈ N := hWV ⟨hδW (by simpa [Real.dist_eq] using hu), hKV hx⟩
    rw [fderiv_comp_prodMk hH]
    exact_mod_cast le_of_lt h1
  · have h1 : (fun y => H (u, y)) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hsupp u y hy
    rw [h1.fderiv_eq]
    simp

/-- **Diffeomorphisms isotopic to the identity preserve orientation.** If `ψ s` is a family of
diffeomorphisms of a real normed space, smooth in `(s, x)`, with `ψ 0` the identity, then the
Jacobian determinant of every `ψ s` is positive at every point. The statement has content in
finite dimension only: Mathlib's determinant of an endomorphism of an infinite-dimensional space
is one. -/
theorem det_fderiv_pos_of_family {ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × E => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞) (s : ℝ) (x : E) :
    0 < (fderiv ℝ (ψ s) x).det := by
  have hpart : ∀ s, fderiv ℝ (ψ s) x =
      (fderiv ℝ (fun p : ℝ × E => ψ p.1 p.2) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    fun s => fderiv_comp_prodMk hψ s x
  have hcont : Continuous fun s => (fderiv ℝ (ψ s) x).det := by
    simp_rw [hpart]
    exact ContinuousLinearMap.continuous_det.comp
      (((hψ.continuous_fderiv (by simp)).comp (Continuous.prodMk_left x)).clm_comp
        continuous_const)
  have hne : ∀ s, (fderiv ℝ (ψ s) x).det ≠ 0 := by
    intro s h
    have hd1 : DifferentiableAt ℝ (ψ s) x :=
      (contMDiff_iff_contDiff.mp (ψ s).contMDiff).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (ψ s).symm (ψ s x) :=
      (contMDiff_iff_contDiff.mp (ψ s).symm.contMDiff).differentiable (by simp) (ψ s x)
    have h1 : fderiv ℝ ((ψ s).symm ∘ ψ s) x = ContinuousLinearMap.id ℝ E := by
      have h2 : (ψ s).symm ∘ ψ s = id := funext (ψ s).symm_apply_apply
      rw [h2]
      exact fderiv_id
    rw [fderiv_comp x hd2 hd1] at h1
    have h3 : ((fderiv ℝ (ψ s).symm (ψ s x)).comp (fderiv ℝ (ψ s) x)).det = 1 := by
      rw [h1]
      exact LinearMap.det_id
    have h4 : ((fderiv ℝ (ψ s).symm (ψ s x)).comp (fderiv ℝ (ψ s) x)).det =
        (fderiv ℝ (ψ s).symm (ψ s x)).det * (fderiv ℝ (ψ s) x).det :=
      LinearMap.det_comp _ _
    rw [h4, h, mul_zero] at h3
    exact zero_ne_one h3
  have h1 : (fderiv ℝ (ψ 0) x).det = 1 := by
    rw [h0]
    have h2 : ⇑(Diffeomorph.refl 𝓘(ℝ, E) E ∞) = id := rfl
    rw [h2, fderiv_id]
    exact LinearMap.det_id
  by_contra hneg
  have hlt : (fderiv ℝ (ψ s) x).det < 0 := lt_of_le_of_ne (not_lt.mp hneg) (hne s)
  have hmem : (0 : ℝ) ∈ uIcc ((fderiv ℝ (ψ 0) x).det) ((fderiv ℝ (ψ s) x).det) := by
    rw [h1, mem_uIcc]
    exact Or.inr ⟨hlt.le, zero_le_one⟩
  obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := 0) (b := s) hcont.continuousOn hmem
  exact hne c hc

end Banach

end SmoothPerturbation


end

section

/-!
# Smooth isotopy extension for closed curves

A *system of closed curves* in a finite-dimensional real normed space `E` is a finite family of
smooth `2π`-periodic curves `γ i : ℝ → E` with nowhere vanishing velocity which are injective
modulo the period and pairwise disjoint: a parametrized link. This file proves the isotopy
extension theorem for such systems: a smooth family `F u` of systems of closed curves is carried
along by a smooth family of diffeomorphisms of the ambient space.

The proof uses no differential equation. Near a time `u₀` the displacement `F u - F u₀`, a
function on the curves of `F u₀`, is extended to a smooth map `H u` of the ambient space with
compact support (local parameters on the curves and a partition of unity); `H u₀ = 0`, so for
`u` near `u₀` the map `x ↦ x + H u x` is a small perturbation of the identity, hence a
diffeomorphism, and it carries `F u₀` to `F u`. The set of times that can be reached from a
given one is therefore open and closed.

## Main results

* `Knot.exists_local_parameter`: a smooth local parameter near a point of a system of curves.
* `Knot.exists_contDiff_extension`: smooth extension, with parameters, of functions on a system
  of curves to the ambient space.
* `Knot.exists_diffeomorph_family_of_curveFamily`: smooth isotopy extension between any two
  times of a family which consists of systems of closed curves at all times.
* `Knot.exists_diffeomorph_family_of_curveFamily_Icc`: the same between the times `0` and `1`,
  for a family which consists of systems of closed curves for the times in `[0, 1]`.
-/

open Set Function Topology
open scoped ContDiff Manifold NNReal

namespace Knot

/-- The union of the images of finitely many continuous `2π`-periodic curves is compact. -/
theorem isCompact_iUnion_range_of_periodic {ι : Type*} [Finite ι] {X : Type*}
    [TopologicalSpace X] {γ : ι → ℝ → X} (hγ : ∀ i, Continuous (γ i))
    (hper : ∀ i, Periodic (γ i) (2 * Real.pi)) : IsCompact (⋃ i, range (γ i)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h : (⋃ i, range (γ i)) = ⋃ i, γ i '' Icc 0 (0 + 2 * Real.pi) :=
    iUnion_congr fun i => ((hper i).image_Icc h2pi 0).symm
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (hγ i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι]

/-- **Local parameter of a system of closed curves.** Let `γ i` be finitely many smooth
`2π`-periodic curves in a finite-dimensional space, with nowhere vanishing velocity, which are
injective modulo the period and pairwise disjoint. Near every point `γ i₀ s₀` of the curves there
is a smooth real function `θ` which recovers the parameter: a point `x` of the neighbourhood lies
on the curves only as `x = γ i₀ s` with `s` equal to `θ x` modulo the period. -/
theorem exists_local_parameter {γ : ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Periodic (γ i) (2 * Real.pi))
    (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (i₀ : ι) (s₀ : ℝ) :
    ∃ U : Set E, IsOpen U ∧ γ i₀ s₀ ∈ U ∧ ∃ θ : E → ℝ, ContDiffOn ℝ ∞ θ U ∧
      ∀ x ∈ U, ∀ i s, γ i s = x → i = i₀ ∧ ∃ k : ℤ, θ x - s = k * (2 * Real.pi) := by
  classical
  have hpi := Real.pi_pos
  have hinj' : Injective (fderiv ℝ (γ i₀) s₀) := by
    intro x y hxy
    have h1 : x • deriv (γ i₀) s₀ = y • deriv (γ i₀) s₀ := by
      simpa [fderiv_eq_smul_deriv] using hxy
    exact smul_left_injective ℝ (hderiv i₀ s₀) h1
  -- a local change of coordinates of `E` which straightens the curve `γ i₀` near `s₀`
  obtain ⟨q, hq, L, Θ, V, hVo, hsV, -, hΘ, -, hV⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) isOpen_univ (mem_univ s₀)
      (hγ i₀).contDiffOn hinj'
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo s₀ hsV
  -- the compact set of the points of the curves with parameter away from `s₀`
  let K : ι → Set ℝ := fun i =>
    Icc (s₀ - Real.pi) (s₀ + Real.pi) \ (if i = i₀ then Metric.ball s₀ ε else ∅)
  have hK : ∀ i, IsCompact (K i) := fun i => by
    refine isCompact_Icc.diff ?_
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  let A : Set E := ⋃ i, γ i '' K i
  have hA : IsClosed A := (isCompact_iUnion fun i => (hK i).image (hγ i).continuous).isClosed
  have hx₁ : γ i₀ s₀ ∉ A := by
    simp only [A, mem_iUnion, mem_image, not_exists, not_and]
    intro i s hs h
    obtain ⟨rfl, k, hk⟩ := hinj i i₀ s s₀ h
    have hs1 : s ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) := hs.1
    have hs2 : s ∉ Metric.ball s₀ ε := by simpa [K] using hs.2
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← hk]; linarith [hs1.2]
      have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
        rw [← hk]; linarith [hs1.1]
      have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
      have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      omega
    rw [hk0] at hk
    have : s = s₀ := by simpa [sub_eq_zero] using hk
    exact hs2 (by simp [this, hε])
  refine ⟨Θ.source ∩ Aᶜ, Θ.open_source.inter hA.isOpen_compl, ⟨(hV s₀ hsV).1, hx₁⟩,
    fun x => (L.symm (Θ x)).1, ?_, ?_⟩
  · exact contDiff_fst.comp_contDiffOn
      (L.symm.contDiff.comp_contDiffOn (hΘ.mono inter_subset_left))
  · intro x hx i s hs
    -- reduce the parameter modulo the period to the interval of length `2π` centred at `s₀`
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    set s' : ℝ := toIcoMod h2pi (s₀ - Real.pi) s with hs'
    have hs'mem : s' ∈ Ico (s₀ - Real.pi) (s₀ - Real.pi + 2 * Real.pi) :=
      toIcoMod_mem_Ico h2pi _ _
    have hs'eq : s' = s - toIcoDiv h2pi (s₀ - Real.pi) s • (2 * Real.pi) := rfl
    have hγs' : γ i s' = x := by
      rw [hs'eq, (hper i).sub_zsmul_eq]
      exact hs
    have hnotK : s' ∉ K i := by
      intro hmem
      exact hx.2 (mem_iUnion.mpr ⟨i, s', hmem, hγs'⟩)
    have hIcc : s' ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) :=
      ⟨hs'mem.1, by linarith [hs'mem.2]⟩
    have hi : i = i₀ := by
      by_contra hne
      exact hnotK ⟨hIcc, by simp [hne]⟩
    subst hi
    have hball : s' ∈ Metric.ball s₀ ε := by
      by_contra hnb
      exact hnotK ⟨hIcc, by simpa using hnb⟩
    have hθ : (L.symm (Θ x)).1 = s' := by
      rw [← hγs', (hV s' (hεV hball)).2]
      simp
    refine ⟨rfl, -toIcoDiv h2pi (s₀ - Real.pi) s, ?_⟩
    simp only [hθ, hs'eq, zsmul_eq_mul]
    push_cast
    ring

/-- **Smooth extension off a system of closed curves, with parameters.** Let `γ i` be finitely
many smooth `2π`-periodic curves in a finite-dimensional space `E`, with nowhere vanishing
velocity, injective modulo the period and pairwise disjoint. Every smooth family `Φ u i` of
`2π`-periodic functions on the curves, depending on a parameter `u`, is the restriction of one
smooth map `G` of parameter and ambient point: `G (u, γ i s) = Φ u i s`. -/
theorem exists_contDiff_extension {γ : ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Periodic (γ i) (2 * Real.pi))
    (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → ι → ℝ → V} (hΦ : ∀ i, ContDiff ℝ ∞ (fun p : P × ℝ => Φ p.1 i p.2))
    (hΦper : ∀ u i, Periodic (Φ u i) (2 * Real.pi)) :
    ∃ G : P × E → V, ContDiff ℝ ∞ G ∧ ∀ u i s, G (u, γ i s) = Φ u i s := by
  classical
  -- the values allowed at a point: prescribed on the curves, arbitrary elsewhere
  let t : P × E → Set V := fun y => {v | ∀ i s, γ i s = y.2 → v = Φ y.1 i s}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b _ _ hab i s hs
    rw [hv i s hs, hw i s hs, ← add_smul, hab, one_smul]
  have hC : IsClosed (⋃ i, range (γ i)) :=
    (isCompact_iUnion_range_of_periodic (fun i => (hγ i).continuous) hper).isClosed
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, P × E))
    (n := (⊤ : ℕ∞)) ht (by
    intro y
    by_cases hy : y.2 ∈ ⋃ i, range (γ i)
    · -- near a point of the curves, compose with a local parameter
      obtain ⟨i₀, s₀, h₀⟩ := mem_iUnion.mp hy
      obtain ⟨U, hUo, hU, θ, hθ, hθU⟩ := exists_local_parameter hγ hper hderiv hinj i₀ s₀
      refine ⟨univ ×ˢ U, ?_, fun z => Φ z.1 i₀ (θ z.2), ?_, ?_⟩
      · rw [← Prod.mk.eta (p := y)]
        exact prod_mem_nhds Filter.univ_mem (hUo.mem_nhds (h₀ ▸ hU))
      · rw [contMDiffOn_iff_contDiffOn]
        have h1 : ContDiffOn ℝ ∞ (fun z : P × E => (z.1, θ z.2)) (univ ×ˢ U) :=
          contDiff_fst.contDiffOn.prodMk
            (hθ.comp contDiff_snd.contDiffOn fun z hz => hz.2)
        exact (hΦ i₀).comp_contDiffOn h1
      · rintro z ⟨-, hz⟩ i s hs
        obtain ⟨rfl, k, hk⟩ := hθU z.2 hz i s hs
        have h1 : θ z.2 = s + k * (2 * Real.pi) := by linarith
        change Φ z.1 i (θ z.2) = Φ z.1 i s
        rw [h1]
        exact (hΦper z.1 i).int_mul k s
    · -- away from the curves there is no condition
      refine ⟨univ ×ˢ (⋃ i, range (γ i))ᶜ, ?_, fun _ => 0, contMDiffOn_const, ?_⟩
      · rw [← Prod.mk.eta (p := y)]
        exact prod_mem_nhds Filter.univ_mem (hC.isOpen_compl.mem_nhds hy)
      · rintro z ⟨-, hz⟩ i s hs
        exact absurd (mem_iUnion.mpr ⟨i, mem_range.mpr ⟨s, hs⟩⟩) hz)
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun u i s => hg (u, γ i s) i s rfl⟩

/-- **Isotopy extension, locally in time.** Let `F u` be a smooth family of systems of finitely
many closed curves in a finite-dimensional space: jointly smooth, `2π`-periodic, with nowhere
vanishing velocity, injective modulo the period and pairwise disjoint, for every `u`. Every time
`u₀` has a neighbourhood such that for `a`, `b` in it the system `F a` is carried to `F b` by a
smooth family of diffeomorphisms `ψ s` of the ambient space starting at the identity, all equal
to the identity outside one compact set. -/
theorem exists_diffeomorph_family_near {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2))
    (hper : ∀ u i, Periodic (F u i) (2 * Real.pi)) (hderiv : ∀ u i t, deriv (F u i) t ≠ 0)
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (u₀ : ℝ) :
    ∃ δ > 0, ∀ a b, |a - u₀| < δ → |b - u₀| < δ →
      ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
        ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hγ : ∀ i, ContDiff ℝ ∞ (F u₀ i) := fun i =>
    (hF i).comp (contDiff_const.prodMk contDiff_id)
  -- extend the curves of all times to the ambient space, from the curves at time `u₀`
  obtain ⟨G, hG, hGF⟩ := exists_contDiff_extension hγ (hper u₀) (hderiv u₀) (hinj u₀)
    (P := ℝ) (Φ := F) hF hper
  -- a cut-off function equal to one on the curves at time `u₀`
  obtain ⟨R₀, hR₀⟩ := (isCompact_iUnion_range_of_periodic (fun i => (hγ i).continuous)
    (hper u₀)).isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : (⋃ i, range (F u₀ i)) ⊆ Metric.closedBall (0 : E) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hRpos, by linarith⟩
  -- the displacement from time `u₀` to time `u`, extended and cut off
  let H : ℝ × E → E := fun p => χ p.2 • (G p - G (u₀, p.2))
  have hH : ContDiff ℝ ∞ H :=
    (χ.contDiff.comp contDiff_snd).smul (hG.sub (hG.comp (contDiff_const.prodMk contDiff_snd)))
  have hH0 : ∀ x, H (u₀, x) = 0 := fun x => by simp [H]
  have hHK : ∀ u x, x ∉ Metric.closedBall (0 : E) (R + 1) → H (u, x) = 0 := by
    intro u x hx
    have h1 : χ x = 0 :=
      χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)))
    simp [H, h1]
  have hHγ : ∀ u i s, H (u, F u₀ i s) = F u i s - F u₀ i s := by
    intro u i s
    have h1 : χ (F u₀ i s) = 1 :=
      χ.one_of_mem_closedBall (hR (mem_iUnion.mpr ⟨i, mem_range_self s⟩))
    simp [H, h1, hGF]
  obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
    (isCompact_closedBall 0 (R + 1)) hHK hH0 (c := 1 / 2) (by norm_num)
  have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hsm : ∀ u, ContDiff ℝ ∞ fun x => H (u, x) := fun u =>
    hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨δ, hδ, fun a b ha hb => ?_⟩
  -- a smooth time change with values between `a` and `b`
  let τ : ℝ → ℝ := fun s => a + (b - a) * Real.smoothTransition s
  have hτ : ∀ s, |τ s - u₀| < δ := by
    intro s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rw [abs_lt] at ha hb ⊢
    simp only [τ]
    rcases le_total a b with hab | hab
    · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
      have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
      constructor <;> nlinarith
    · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
      have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
      constructor <;> nlinarith
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  -- the diffeomorphism `x ↦ x + H (u, x)` carries the curves at time `u₀` to those at time `u`
  let φ : ∀ u, |u - u₀| < δ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun u hu =>
    SmoothPerturbation.diffeomorph (fun x => H (u, x)) (hLip u hu) hc (hsm u)
  have hφ : ∀ u hu x, φ u hu x = x + H (u, x) := fun u hu x => rfl
  have hφsymm : ∀ x, x ∉ Metric.closedBall (0 : E) (R + 1) → (φ a ha).symm x = x := by
    intro x hx
    have h1 : φ a ha x = x := by rw [hφ a ha, hHK a x hx, add_zero]
    nth_rewrite 1 [← h1]
    exact (φ a ha).symm_apply_apply x
  have hφγ : ∀ i t, (φ a ha).symm (F a i t) = F u₀ i t := by
    intro i t
    have h1 : φ a ha (F u₀ i t) = F a i t := by rw [hφ a ha, hHγ]; abel
    rw [← h1]
    exact (φ a ha).symm_apply_apply _
  refine ⟨fun s => (φ a ha).symm.trans (φ (τ s) (hτ s)), ?_, ?_, ?_,
    Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, ?_⟩
  · have h1 : ContDiff ℝ ∞ (φ a ha).symm := contMDiff_iff_contDiff.mp (φ a ha).symm.contMDiff
    have h2 : ContDiff ℝ ∞ fun p : ℝ × E => (τ p.1, (φ a ha).symm p.2) :=
      (hτsm.comp contDiff_fst).prodMk (h1.comp contDiff_snd)
    change ContDiff ℝ ∞ fun p : ℝ × E => (φ a ha).symm p.2 + H (τ p.1, (φ a ha).symm p.2)
    exact (h1.comp contDiff_snd).add (hH.comp h2)
  · ext x
    have hτ0 : τ 0 = a := by simp [τ, Real.smoothTransition.zero]
    change (φ a ha).symm x + H (τ 0, (φ a ha).symm x) = x
    rw [hτ0, ← hφ a ha]
    exact (φ a ha).apply_symm_apply x
  · intro i t
    have hτ1 : τ 1 = b := by simp [τ, Real.smoothTransition.one]
    change (φ a ha).symm (F a i t) + H (τ 1, (φ a ha).symm (F a i t)) = F b i t
    rw [hφγ, hτ1, hHγ]
    abel
  · intro s x hx
    change (φ a ha).symm x + H (τ s, (φ a ha).symm x) = x
    rw [hφsymm x hx, hHK _ x hx, add_zero]

/-- **Smooth isotopy extension for systems of closed curves.** Let `F u` be a smooth family of
systems of finitely many closed curves in a finite-dimensional real normed space `E`: the maps
`(u, t) ↦ F u i t` are smooth, and for every `u` the curves `F u i` are `2π`-periodic, have
nowhere vanishing velocity, are injective modulo the period and pairwise disjoint. Then for any
two times `a`, `b` there is a family of diffeomorphisms `ψ s` of `E`, smooth in `(s, x)`, with
`ψ 0` the identity and `ψ 1 ∘ F a i = F b i` for every `i`; all `ψ s` are the identity outside
one compact set. -/
theorem exists_diffeomorph_family_of_curveFamily {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2))
    (hper : ∀ u i, Periodic (F u i) (2 * Real.pi)) (hderiv : ∀ u i t, deriv (F u i) t ≠ 0)
    (hinj : ∀ u i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (a b : ℝ) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  -- the relation between two times asserted by the statement is reflexive and transitive
  let Rel : ℝ → ℝ → Prop := fun a b =>
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x
  have hrefl : ∀ a, Rel a a := fun a =>
    ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, E) E ∞, contDiff_snd, rfl, fun _ _ => rfl, ∅,
      isCompact_empty, fun _ _ _ => rfl⟩
  have htrans : ∀ a b c, Rel a b → Rel b c → Rel a c := by
    rintro a b c ⟨ψ, hψ, hψ0, hψ1, K, hK, hψK⟩ ⟨ψ', hψ', hψ'0, hψ'1, K', hK', hψ'K⟩
    refine ⟨fun s => (ψ s).trans (ψ' s), ?_, ?_, ?_, K ∪ K', hK.union hK', ?_⟩
    · change ContDiff ℝ ∞ fun p : ℝ × E => ψ' p.1 (ψ p.1 p.2)
      exact hψ'.comp (contDiff_fst.prodMk hψ)
    · change (ψ 0).trans (ψ' 0) = _
      rw [hψ0, hψ'0, Diffeomorph.trans_refl]
    · intro i t
      change ψ' 1 (ψ 1 (F a i t)) = F c i t
      rw [hψ1, hψ'1]
    · intro s x hx
      change ψ' s (ψ s x) = x
      rw [hψK s x fun h => hx (Or.inl h), hψ'K s x fun h => hx (Or.inr h)]
  -- the set of times reachable from `a` is open and closed
  have hclopen : IsClopen {b | Rel a b} := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := exists_diffeomorph_family_near hF hper hderiv hinj b
      obtain ⟨c, hc, hcb⟩ := Metric.mem_closure_iff.mp hb δ hδ
      refine htrans a c b hc (hloc c b ?_ (by simpa using hδ))
      rw [← Real.dist_eq, dist_comm]
      exact hcb
    · rw [Metric.isOpen_iff]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := exists_diffeomorph_family_near hF hper hderiv hinj b
      refine ⟨δ, hδ, fun c hc => htrans a b c hb (hloc b c (by simpa using hδ) ?_)⟩
      rw [← Real.dist_eq]
      exact hc
  have huniv : {b | Rel a b} = univ := hclopen.eq_univ ⟨a, hrefl a⟩
  exact Set.eq_univ_iff_forall.mp huniv b

/-- **Smooth isotopy extension over the unit interval.** Let `F u` be a jointly smooth family of
curves in a finite-dimensional real normed space `E` which for every `u` in `[0, 1]` is a system
of closed curves: `2π`-periodic, with nowhere vanishing velocity, injective modulo the period and
pairwise disjoint. Then there is a family of diffeomorphisms `ψ s` of `E`, smooth in `(s, x)`,
with `ψ 0` the identity and `ψ 1 ∘ F 0 i = F 1 i` for every `i`; all `ψ s` are the identity
outside one compact set. -/
theorem exists_diffeomorph_family_of_curveFamily_Icc {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2))
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Periodic (F u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (F u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F 0 i t) = F 1 i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  -- run through the family by a smooth function with values in `[0, 1]`
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (Real.smoothTransition p.1) i p.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hF i).comp h
  obtain ⟨ψ, hψ, hψ0, hψ1, hK⟩ := exists_diffeomorph_family_of_curveFamily
    (F := fun u => F (Real.smoothTransition u)) hjoint (fun u => hper _ (hφ u))
    (fun u => hderiv _ (hφ u)) (fun u => hinj _ (hφ u)) 0 1
  refine ⟨ψ, hψ, hψ0, fun i t => ?_, hK⟩
  have h := hψ1 i t
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at h
  exact h

end Knot


end

section

/-!
# Isotopy and ambient isotopy of links

Two parametrized links are isotopic (`Knot.Link.IsotopicB`) if a smooth family of links joins
them. This file compares this relation with the ambient ones.

* In any manifold, a smooth ambient isotopy which carries the components of `L` to those of `L'`
  moves `L` through a smooth family of links: `Knot.Link.isotopic_of_smoothAmbientIsotopic`.
* In a finite-dimensional real normed space the converse holds: this is the isotopy extension
  theorem, `Knot.Link.IsotopicB.exists_diffeomorph_family`. Hence
  `Knot.Link.isotopic_iff_smoothAmbientIsotopic`: two links are isotopic if and only if their
  parametrizations are smoothly ambient isotopic.
* Consequently isotopic links `L`, `L'` in a finite-dimensional real normed space differ by an
  orientation-preserving diffeomorphism of the space: `Knot.Link.IsotopicB.exists_mapDiffeo`.
  (The topological consequences, ambient isotopy and coarse equivalence of the images, are in
  `Canon.Lemmas.Knot.IsotopyExtensionLink`.)
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Mapping a link by the identity diffeomorphism does not change it. -/
@[simp] theorem mapDiffeo_refl [IsManifold I ∞ M] [T2Space M]
    (L : Link I M n) : L.mapDiffeo (Diffeomorph.refl I M ∞) = L := by
  ext i t
  rfl

/-- **Ambient isotopic links are isotopic.** If a smooth family of diffeomorphisms `ψ s` of the
ambient manifold starts at the identity and `ψ 1` carries each component of `L` to the
corresponding component of `L'`, as parametrized curves, then `L` and `L'` are isotopic: the
links `ψ s ∘ L` form a smooth family. -/
theorem isotopic_of_smoothAmbientIsotopic [IsManifold I ∞ M] [T2Space M] {L L' : Link I M n}
    (h : SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L p.1 p.2) fun p => L' p.1 p.2) :
    L.IsotopicB L' := by
  obtain ⟨-, -, ψ, hψ, hψ0, hψ1⟩ := h
  refine ⟨fun u => L.mapDiffeo (ψ u), fun i => ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        fun p : ℝ × ℝ => (p.1, L i p.2) :=
      contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd)
    exact hψ.comp h1
  · change L.mapDiffeo (ψ 0) = L
    rw [hψ0]
    exact mapDiffeo_refl L
  · ext i t
    exact congrFun hψ1 (i, t)

end Manifold

/-- A map from the product of the line and a normed space to the space is smooth for the product
manifold structure exactly when it is smooth in the usual sense. -/
theorem contMDiff_prod_self_iff_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Isotopy extension theorem for links.** If two links `L`, `L'` in a finite-dimensional real
normed space `E` are isotopic, there is a family of diffeomorphisms `ψ s` of `E`, smooth in
`(s, x)`, with `ψ 0` the identity, such that `ψ 1` carries each component of `L` to the
corresponding component of `L'` as parametrized curves; all `ψ s` are the identity outside one
compact set. -/
theorem IsotopicB.exists_diffeomorph_family {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (L i t) = L' i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, hK⟩ := exists_diffeomorph_family_of_curveFamily
    (F := fun u i t => F u i t) (fun i => contMDiff_prod_iff_contDiff.mp (hF i))
    (fun u i => (F u).periodic i) (fun u i t => (F u).deriv_ne_zero i t)
    (fun u _ _ _ _ h => (F u).injective h) 0 1
  exact ⟨ψ, contMDiff_prod_self_iff_contDiff.mpr hψ, hψ0, hψ1, hK⟩

/-- **Isotopy is smooth ambient isotopy.** Two links in a finite-dimensional real normed space
are isotopic if and only if their parametrizations, as maps of `n` copies of the line to the
space, are smoothly ambient isotopic: some smooth family of diffeomorphisms of the space starting
at the identity carries at time `1` each component of the first link to the corresponding
component of the second. -/
theorem isotopic_iff_smoothAmbientIsotopic {L L' : Link 𝓘(ℝ, E) E n} :
    L.IsotopicB L' ↔
      SmoothAmbientIsotopic 𝓘(ℝ, E) (fun p : Fin n × ℝ => L p.1 p.2) fun p => L' p.1 p.2 := by
  refine ⟨fun h => ?_, isotopic_of_smoothAmbientIsotopic⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := h.exists_diffeomorph_family
  exact ⟨inferInstance, inferInstance, ψ, hψ, hψ0, funext fun p => hψ1 p.1 p.2⟩

/-- Isotopic links in a finite-dimensional real normed space differ by an orientation-preserving
diffeomorphism of the space: `L'` is the image of `L` under a diffeomorphism whose Jacobian
determinant is positive everywhere. -/
theorem IsotopicB.exists_mapDiffeo {L L' : Link 𝓘(ℝ, E) E n} (h : L.IsotopicB L') :
    ∃ Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ L.mapDiffeo Φ = L' := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := h.exists_diffeomorph_family
  refine ⟨ψ 1, fun x => ?_, ?_⟩
  · exact SmoothPerturbation.det_fderiv_pos_of_family
      (contMDiff_prod_self_iff_contDiff.mp hψ) hψ0 1 x
  · ext i t
    exact hψ1 i t

end NormedSpace

end Link

end Knot


end

section

/-!
# Smooth isotopy extension in the 3-sphere

Isotopic links in the 3-sphere are carried to each other by a smooth family of diffeomorphisms of
the sphere starting at the identity: `Knot.Link.IsotopicB.exists_diffeomorph_family_sphere`. Hence
isotopic links differ by a diffeomorphism of the sphere
(`Knot.Link.IsotopicB.exists_mapDiffeo_sphere`).

The proof reduces to `ℝ³`. The links of an isotopy sweep out a set of dimension two, so that
some point `p` of the sphere lies on none of them; after a rotation `p` is the pole of the
stereographic projection, which turns the isotopy into an isotopy of links in `ℝ³`. There the
isotopy extension theorem gives diffeomorphisms of `ℝ³` which are the identity outside a compact
set; such a diffeomorphism extends to the sphere by fixing the pole (`Knot.stereoExtendDiffeo`).
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Set

namespace Knot

/-- The extension to the 3-sphere of a map `ψ` of `ℝ³`: the pole is fixed, and a point `y` other
than the pole is sent to the point whose stereographic projection is the image under `ψ` of the
stereographic projection of `y`. -/
noncomputable def stereoExtend (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  classical exact if y = spherePole then spherePole else stereoInv (ψ (stereoProj y))

/-- The extension of a map of `ℝ³` to the 3-sphere fixes the pole. -/
@[simp] theorem stereoExtend_spherePole (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    stereoExtend ψ spherePole = spherePole := by
  simp [stereoExtend]

/-- Away from the pole, the extension of a map `ψ` of `ℝ³` to the 3-sphere is `ψ` read through
the stereographic projection. -/
theorem stereoExtend_of_ne (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ≠ spherePole) :
    stereoExtend ψ y = stereoInv (ψ (stereoProj y)) := by
  simp [stereoExtend, hy]

/-- The extension of a map `ψ` of `ℝ³` to the 3-sphere acts as `ψ` on the copy of `ℝ³` in the
sphere. -/
@[simp] theorem stereoExtend_stereoInv (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : stereoExtend ψ (stereoInv x) = stereoInv (ψ x) := by
  rw [stereoExtend_of_ne ψ (stereoInv_ne_spherePole x), stereoProj_stereoInv]

/-- The extension of the identity of `ℝ³` is the identity of the 3-sphere. -/
@[simp] theorem stereoExtend_id (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stereoExtend id y = y := by
  by_cases hy : y = spherePole
  · rw [hy, stereoExtend_spherePole]
  · rw [stereoExtend_of_ne _ hy, id, stereoInv_stereoProj_of_ne_spherePole hy]

/-- The extension to the 3-sphere of a composite of maps of `ℝ³` is the composite of the
extensions. -/
theorem stereoExtend_comp (ψ' ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stereoExtend (ψ' ∘ ψ) y = stereoExtend ψ' (stereoExtend ψ y) := by
  by_cases hy : y = spherePole
  · rw [hy, stereoExtend_spherePole, stereoExtend_spherePole, stereoExtend_spherePole]
  · rw [stereoExtend_of_ne _ hy, stereoExtend_of_ne _ hy, stereoExtend_stereoInv]
    rfl

/-- If a map `ψ` of `ℝ³` is the identity outside a set `K`, its extension to the 3-sphere is the
identity outside the image of `K` in the sphere. -/
theorem stereoExtend_of_notMem {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hψK : ∀ x, x ∉ K → ψ x = x)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ stereoInv '' K) :
    stereoExtend ψ y = y := by
  by_cases hp : y = spherePole
  · rw [hp, stereoExtend_spherePole]
  · have h1 : stereoProj y ∉ K := fun h =>
      hy ⟨stereoProj y, h, stereoInv_stereoProj_of_ne_spherePole hp⟩
    rw [stereoExtend_of_ne _ hp, hψK _ h1, stereoInv_stereoProj_of_ne_spherePole hp]

/-- **Extension of compactly supported families to the 3-sphere.** Let `ψ s` be maps of `ℝ³`,
smooth in `(s, x)`, which are all the identity outside one compact set. Then their extensions to
the 3-sphere, which fix the pole, are smooth in `(s, y)`. -/
theorem contMDiff_stereoExtend_family
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hψK : ∀ s x, x ∉ K → ψ s x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoExtend (ψ p.1) p.2 := by
  intro p
  by_cases hp : p.2 ∈ stereoInv '' K
  · -- away from the pole: conjugate by the stereographic projection
    have hpole : p.2 ≠ spherePole := by
      obtain ⟨x, -, hx⟩ := hp
      rw [← hx]
      exact stereoInv_ne_spherePole x
    have hopen : IsOpen {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | q.2 ≠ spherePole} :=
      isOpen_ne_fun continuous_snd continuous_const
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, stereoProj q.2))
        {q | q.2 ≠ spherePole} :=
      contMDiff_fst.contMDiffOn.prodMk
        (contMDiffOn_stereoProj_coe.comp contMDiff_snd.contMDiffOn fun q hq => hq)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun r : ℝ × EuclideanSpace ℝ (Fin 3) => ψ r.1 r.2 :=
      Link.contMDiff_prod_self_iff_contDiff.mpr hψ
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          stereoInv (ψ q.1 (stereoProj q.2))) {q | q.2 ≠ spherePole} :=
      contMDiff_stereoInv.comp_contMDiffOn (h2.comp_contMDiffOn h1)
    refine (h3.contMDiffAt (hopen.mem_nhds hpole)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hpole] with q hq
    exact stereoExtend_of_ne _ hq
  · -- near the pole and far from the support: the identity
    have hopen : IsOpen {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        q.2 ∈ (stereoInv '' K)ᶜ} :=
      (hK.image continuous_stereoInv).isClosed.isOpen_compl.preimage continuous_snd
    refine (contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact stereoExtend_of_notMem (hψK q.1) hq

/-- The extension to the 3-sphere of a diffeomorphism of `ℝ³` which is the identity outside a
compact set, as a diffeomorphism of the sphere fixing the pole. -/
noncomputable def stereoExtendDiffeo
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hψK : ∀ x, x ∉ K → ψ x = x) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := stereoExtend ψ
  invFun := stereoExtend ψ.symm
  left_inv y := by
    rw [← stereoExtend_comp]
    have h : ⇑ψ.symm ∘ ⇑ψ = id := funext ψ.symm_apply_apply
    rw [h, stereoExtend_id]
  right_inv y := by
    rw [← stereoExtend_comp]
    have h : ⇑ψ ∘ ⇑ψ.symm = id := funext ψ.apply_symm_apply
    rw [h, stereoExtend_id]
  contMDiff_toFun := by
    have h1 := contMDiff_stereoExtend_family (ψ := fun _ => ψ)
      ((contMDiff_iff_contDiff.mp ψ.contMDiff).comp contDiff_snd) hK fun _ => hψK
    exact h1.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  contMDiff_invFun := by
    have hsymm : ∀ x, x ∉ K → ψ.symm x = x := fun x hx => by
      nth_rewrite 1 [← hψK x hx]
      exact ψ.symm_apply_apply x
    have h1 := contMDiff_stereoExtend_family (ψ := fun _ => ψ.symm)
      ((contMDiff_iff_contDiff.mp ψ.symm.contMDiff).comp contDiff_snd) hK fun _ => hsymm
    exact h1.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The diffeomorphism `stereoExtendDiffeo ψ` of the 3-sphere acts as the extension of `ψ`. -/
@[simp] theorem stereoExtendDiffeo_apply
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hψK : ∀ x, x ∉ K → ψ x = x)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stereoExtendDiffeo ψ hK hψK y = stereoExtend ψ y := rfl

namespace Link

variable {n : ℕ}

/-- **Isotopy extension theorem for links in the 3-sphere.** If two links `L`, `L'` in the
3-sphere are isotopic, there is a family of diffeomorphisms `ψ s` of the sphere, smooth in
`(s, y)`, with `ψ 0` the identity, such that `ψ 1` carries each component of `L` to the
corresponding component of `L'` as parametrized curves. -/
theorem IsotopicB.exists_diffeomorph_family_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    ∃ ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ ∧
      ∀ i t, ψ 1 (L i t) = L' i t := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  -- a point `p` of the sphere which the links of the family never meet
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun i (q : ℝ × ℝ) => (F q.1 i q.2 : EuclideanSpace ℝ (Fin 4)))
    (fun i => (IsSmoothFamily.contDiff_coe_sphere hF i).of_le (by simp))
    (by simp [Module.finrank_prod])
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)),
      norm_smul] at hpN
    simp at hpN
  -- a rotation `A` of the sphere which moves `p` to the pole
  obtain ⟨R, -, hR1, -, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := p) (by simp) hp1 hpN'
  set A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := R 1 with hA
  have hfam : IsSmoothFamily fun u => (F u).rotate A :=
    IsSmoothFamily.rotate (G := F) hF (R := fun _ => A) (A.contDiff.comp contDiff_snd)
  have hmiss : ∀ u i t, (F u).rotate A i t ≠ spherePole := by
    intro u i t h
    apply hp i
    refine ⟨(u, t), ?_⟩
    have h' : A (F u i t : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← coe_rotate_apply, h]
    rw [← hR1] at h'
    exact A.injective h'
  -- the rotated family, seen in `ℝ³` through the stereographic projection
  have hσinj : InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← stereoInv_stereoProj_of_ne_spherePole hx, ← stereoInv_stereoProj_of_ne_spherePole hy]
    exact congrArg stereoInv hxy
  have hσd := injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
    contMDiffOn_stereoProj_coe fun x hx => stereoInv_stereoProj_of_ne_spherePole hx
  obtain ⟨K, hK, hKσ⟩ := exists_isSmoothFamily_comp (n := 3) contMDiffOn_stereoProj_coe hσinj hσd
    hfam hmiss
  have hKinv : ∀ u i t, stereoInv (K u i t) = (F u).rotate A i t := fun u i t => by
    rw [hKσ]
    exact stereoInv_stereoProj_of_ne_spherePole (hmiss u i t)
  -- isotopy extension in `ℝ³`, with compact support
  have hiso : (K 0).IsotopicB (K 1) := ⟨K, hK, rfl, rfl⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, C, hC, hψC⟩ := hiso.exists_diffeomorph_family
  -- extend to the sphere and rotate back
  have hAsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A) :=
    (Manifold.contMDiff_sphereEquiv A).of_le le_top
  have hAsm' : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A.symm) :=
    (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top
  let D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := hAsm
      contMDiff_invFun := hAsm' }
  refine ⟨fun s => D.trans ((stereoExtendDiffeo (ψ s) hC (hψC s)).trans D.symm), ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, Manifold.sphereEquiv A q.2) :=
      contMDiff_fst.prodMk (hAsm.comp contMDiff_snd)
    have h2 := (contMDiff_stereoExtend_family (contMDiff_prod_self_iff_contDiff.mp hψ) hC
      hψC).comp h1
    exact hAsm'.comp h2
  · ext1 y
    change D.symm (stereoExtend (ψ 0) (D y)) = y
    have h0 : ⇑(ψ 0) = id := by rw [hψ0]; rfl
    rw [h0, stereoExtend_id]
    exact D.symm_apply_apply y
  · intro i t
    change D.symm (stereoExtend (ψ 1) (D (F 0 i t))) = F 1 i t
    have h1 : D (F 0 i t) = stereoInv (K 0 i t) := (hKinv 0 i t).symm
    have h2 : stereoInv (K 1 i t) = D (F 1 i t) := hKinv 1 i t
    rw [h1, stereoExtend_stereoInv, hψ1, h2]
    exact D.symm_apply_apply _

/-- Isotopic links in the 3-sphere differ by a diffeomorphism of the sphere: `L'` is the image of
`L` under a diffeomorphism which is joined to the identity by a smooth family of
diffeomorphisms. -/
theorem IsotopicB.exists_mapDiffeo_sphere
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, L.mapDiffeo Φ = L' := by
  obtain ⟨ψ, -, -, hψ1⟩ := h.exists_diffeomorph_family_sphere
  exact ⟨ψ 1, Link.ext hψ1⟩

end Link

end Knot


end
