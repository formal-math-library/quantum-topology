/-
The inverse of a bundle map over a diffeomorphism of the bases.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.PrincipalDivision
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Bundle maps over diffeomorphisms

A smooth equivariant map of smooth principal bundles makes the one the pull-back of the other.  Over
a diffeomorphism of the bases it has a smooth equivariant inverse, and the form it pulls back
determines the form itself.

## Main results

* `PrincipalBundle.IsSmooth.exists_lift`: a map of bundles is a pull-back square.
* `PrincipalBundle.IsSmooth.exists_inverse`: the inverse.
* `PrincipalBundle.comp_mfderiv_inverse`: the inverse pulls the pulled back form back to the form.
-/

open MulOpposite
open scoped Manifold ContDiff Topology

universe u u'

noncomputable section

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EY' : Type*} [NormedAddCommGroup EY'] [NormedSpace ℝ EY'] {HY' : Type*} [TopologicalSpace HY']
  {IY' : ModelWithCorners ℝ EY' HY'} {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace HY' Y']
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{u} G Y} [ChartedSpace HQ Q.E]
  {EQ' : Type*} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type*} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{u'} G Y'} [ChartedSpace HQ' Q'.E]

/-- The inverse of a map pulls the form that the map pulls back to the form itself. -/
theorem comp_mfderiv_inverse {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [Module ℝ V]
    {ψ : Q'.E → Q.E} (hψ : MDifferentiable IQ' IQ ψ) {χ : Q.E → Q'.E}
    (hχ : MDifferentiable IQ IQ' χ) (hψχ : ∀ q, ψ (χ q) = q)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] V) (q : Q.E) :
    (A (ψ (χ q)) ∘L mfderiv IQ' IQ ψ (χ q)) ∘L mfderiv IQ IQ' χ q = A q := by
  have h : mfderiv IQ IQ (ψ ∘ χ) q = (mfderiv IQ' IQ ψ (χ q)).comp (mfderiv IQ IQ' χ q) :=
    mfderiv_comp q (hψ (χ q)) (hχ q)
  rw [ContinuousLinearMap.comp_assoc, ← h, show ψ ∘ χ = id from funext hψχ, mfderiv_id]
  ext v
  show A (ψ (χ q)) v = A q v
  rw [hψχ q]

omit [TopologicalSpace H] [ChartedSpace H G] in
/-- An equivariant map is injective on each fibre. -/
theorem eq_of_map_eq {ψ : Q'.E → Q.E} (hψg : ∀ (g : G) p, ψ (op g • p) = op g • ψ p) {p p' : Q'.E}
    (hp : Q'.proj p = Q'.proj p') (h : ψ p = ψ p') : p = p' := by
  obtain ⟨g, rfl⟩ := Q'.exists_smul_eq hp
  rw [hψg] at h
  have h1 : (fun a : G => op a • ψ p) g = (fun a : G => op a • ψ p) 1 := by simpa using h.symm
  rw [Q.smul_left_injective (ψ p) h1, op_one, one_smul]

variable [IsManifold IY ∞ Y] [IsManifold IY' ∞ Y'] [IsManifold IQ ∞ Q.E] [IsManifold IQ' ∞ Q'.E]
  [LieGroup I ∞ G] {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]

/-- **A map of smooth principal bundles is a pull-back square.**  A smooth map to the total space
of the target and a smooth map to the base of the source that agree in the base of the target come
from a smooth map to the total space of the source; by `PrincipalBundle.eq_of_map_eq` there is only
one. -/
theorem IsSmooth.exists_lift (hQ : Q.IsSmooth IY I IQ) (hQ' : Q'.IsSmooth IY' I IQ')
    {ψ : Q'.E → Q.E} (hψ : ContMDiff IQ' IQ ∞ ψ) (hψg : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    {φ : Y' → Y} (hφ : ∀ p, Q.proj (ψ p) = φ (Q'.proj p)) {σ : N → Q.E} (hσ : ContMDiff IN IQ ∞ σ)
    {b : N → Y'} (hb : ContMDiff IN IY' ∞ b) (hσb : ∀ x, Q.proj (σ x) = φ (b x)) :
    ∃ χ : N → Q'.E, ContMDiff IN IQ' ∞ χ ∧ (∀ x, Q'.proj (χ x) = b x) ∧ ∀ x, ψ (χ x) = σ x := by
  have hex : ∀ x, ∃ p, Q'.proj p = b x ∧ ψ p = σ x := fun x => by
    obtain ⟨p, hp⟩ := Q'.surjective_proj (b x)
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (p := ψ p) (q := σ x) (by rw [hφ, hp, hσb])
    exact ⟨op g • p, by rw [Q'.proj_smul, hp], by rw [hψg, hg]⟩
  choose χ hχb hχ using hex
  refine ⟨χ, fun x₀ => ?_, hχb, hχ⟩
  obtain ⟨e, hbe, he, hes, -⟩ := hQ.exists_trivialization (Q.proj (σ x₀))
  obtain ⟨U, t, hU, hbU, ht, -, htU⟩ := hQ'.exists_section (χ x₀)
  rw [hχb] at hbU
  have htb : ContMDiffAt IN IQ' ∞ (t ∘ b) x₀ :=
    (ht.contMDiffAt (hU.mem_nhds hbU)).comp x₀ hb.contMDiffAt
  have hsrc : ∀ x, b x ∈ U → Q.proj (σ x) ∈ e.baseSet → ψ (t (b x)) ∈ e.source :=
    fun x hxU hxe => by rwa [e.mem_source, hφ, htU _ hxU, ← hσb]
  have hes' : ∀ q ∈ e.source, ContMDiffAt IQ I ∞ (fun q => (e q).2) q := fun q hq =>
    contMDiffAt_snd.comp q (hes.contMDiffAt (e.open_source.mem_nhds hq))
  let g : N → G := fun x => (e (ψ (t (b x)))).2⁻¹ * (e (σ x)).2
  have hg : ContMDiffAt IN I ∞ g x₀ :=
    ((ContMDiffAt.comp (g := fun q => (e q).2) x₀ (hes' _ (hsrc x₀ hbU hbe))
      (hψ.contMDiffAt.comp x₀ htb)).inv).mul
        (ContMDiffAt.comp (g := fun q => (e q).2) x₀ (hes' _ (e.mem_source.2 hbe)) hσ.contMDiffAt)
  refine (hQ'.contMDiff_smul.contMDiffAt.comp x₀ (htb.prodMk hg)).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuous.continuousAt.eventually (hU.mem_nhds hbU),
    (Q.continuous_proj.comp hσ.continuous).continuousAt.eventually (e.open_baseSet.mem_nhds hbe)]
    with x hxU hxe
  have hm := hsrc x hxU hxe
  have hm' : op (g x) • ψ (t (b x)) ∈ e.source := by
    rw [e.mem_source, Q.proj_smul, ← e.mem_source]
    exact hm
  refine eq_of_map_eq hψg ?_ ?_
  · show Q'.proj (χ x) = Q'.proj (op (g x) • t (b x))
    rw [hχb, Q'.proj_smul, htU _ hxU]
  · show ψ (χ x) = ψ (op (g x) • t (b x))
    rw [hχ, hψg]
    refine e.toOpenPartialHomeomorph.injOn (e.mem_source.2 hxe) hm' (Prod.ext ?_ ?_)
    · show (e (σ x)).1 = (e (op (g x) • ψ (t (b x)))).1
      rw [e.coe_fst (e.mem_source.2 hxe), e.coe_fst hm', Q.proj_smul, hφ, htU _ hxU, hσb]
    · show (e (σ x)).2 = (e (op (g x) • ψ (t (b x)))).2
      rw [he _ hm, mul_inv_cancel_left]

/-- A smooth equivariant map over a diffeomorphism of the bases has a smooth equivariant
inverse. -/
theorem IsSmooth.exists_inverse (hQ : Q.IsSmooth IY I IQ) (hQ' : Q'.IsSmooth IY' I IQ')
    {ψ : Q'.E → Q.E} (hψ : ContMDiff IQ' IQ ∞ ψ) (hψg : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    (φ : Y' ≃ₘ⟮IY', IY⟯ Y) (hφ : ∀ p, Q.proj (ψ p) = φ (Q'.proj p)) :
    ∃ χ : Q.E → Q'.E, ContMDiff IQ IQ' ∞ χ ∧ (∀ (g : G) q, χ (op g • q) = op g • χ q) ∧
      (∀ p, χ (ψ p) = p) ∧ ∀ q, ψ (χ q) = q := by
  obtain ⟨χ, hχs, -, hχ⟩ := hQ.exists_lift hQ' hψ hψg hφ contMDiff_id
    (φ.symm.contMDiff.comp hQ.contMDiff_proj) fun q => (φ.apply_symm_apply _).symm
  have hinj : Function.Injective ψ := fun p p' h =>
    eq_of_map_eq hψg (φ.injective ((hφ p).symm.trans ((congrArg Q.proj h).trans (hφ p')))) h
  exact ⟨χ, hχs, fun g q => hinj (by rw [hψg, hχ, hχ]; rfl), fun p => hinj (hχ (ψ p)), hχ⟩

end PrincipalBundle
