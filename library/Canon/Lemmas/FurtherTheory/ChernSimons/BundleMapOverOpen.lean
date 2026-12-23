/-
The inverse of a bundle map over a diffeomorphism onto an open subset of the base.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.PrincipalDivision
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Bundle maps over diffeomorphisms onto open subsets

A smooth equivariant map of smooth principal bundles over a diffeomorphism of the bases onto an
open subset is a diffeomorphism onto the part of the total space over that subset.

## Main result

* `FurtherTheory.exists_diffeomorph_over_opens`
-/

open MulOpposite TopologicalSpace
open scoped Manifold ContDiff Topology

universe u u'

noncomputable section

namespace FurtherTheory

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

/-- A smooth equivariant map `ψ` over a diffeomorphism `φ` onto an open subset `U` of the base is a
diffeomorphism onto the part of the total space over `U`. -/
theorem exists_diffeomorph_over_opens [IsManifold IY ∞ Y] [IsManifold IY' ∞ Y']
    [IsManifold IQ ∞ Q.E] [IsManifold IQ' ∞ Q'.E] [LieGroup I ∞ G] (hQ : Q.IsSmooth IY I IQ)
    (hQ' : Q'.IsSmooth IY' I IQ') {ψ : Q'.E → Q.E} (hψ : ContMDiff IQ' IQ ∞ ψ)
    (hψg : ∀ (g : G) p, ψ (op g • p) = op g • ψ p) {U : Opens Y} (φ : Y' ≃ₘ⟮IY', IY⟯ U)
    (hφ : ∀ p, Q.proj (ψ p) = φ (Q'.proj p)) :
    ∃ Φ : Q'.E ≃ₘ⟮IQ', IQ⟯ U.comap ⟨Q.proj, Q.continuous_proj⟩, ∀ p, (Φ p : Q.E) = ψ p := by
  set V : Opens Q.E := U.comap ⟨Q.proj, Q.continuous_proj⟩
  have hinj : Function.Injective ψ := by
    intro p p' h
    have hb : Q'.proj p = Q'.proj p' := φ.injective (Subtype.ext
      ((hφ p).symm.trans ((congrArg Q.proj h).trans (hφ p'))))
    obtain ⟨g, rfl⟩ := Q'.exists_smul_eq hb
    rw [hψg] at h
    have h1 : (fun a : G => op a • ψ p) g = (fun a : G => op a • ψ p) 1 := by simpa using h.symm
    rw [Q.smul_left_injective (ψ p) h1, op_one, one_smul]
  -- the point of the base of the source below a point of the target
  let b : V → Y' := fun q => φ.symm ⟨Q.proj q, q.2⟩
  have hφb : ∀ q : V, (φ (b q) : Y) = Q.proj q := fun q =>
    congrArg Subtype.val (φ.apply_symm_apply ⟨Q.proj q, q.2⟩)
  have hbs : ContMDiff IQ IY' ∞ b :=
    φ.symm.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff U _).1
      (hQ.contMDiff_proj.comp contMDiff_subtype_val))
  have hsurj : ∀ q : V, ∃ p, ψ p = q := by
    intro q
    obtain ⟨p, hp⟩ := Q'.surjective_proj (b q)
    obtain ⟨g, hg⟩ := Q.exists_smul_eq (p := ψ p) (q := (q : Q.E)) (by rw [hφ, hp, hφb])
    exact ⟨op g • p, by rw [hψg, hg]⟩
  choose χ hχ using hsurj
  have hmem : ∀ p, ψ p ∈ V := fun p => by
    show Q.proj (ψ p) ∈ U
    rw [hφ]
    exact (φ (Q'.proj p)).2
  suffices hsmooth : ContMDiff IQ IQ' ∞ χ from
    ⟨{ toFun := fun p => ⟨ψ p, hmem p⟩
       invFun := χ
       left_inv := fun p => hinj (hχ ⟨ψ p, hmem p⟩)
       right_inv := fun q => Subtype.ext (hχ q)
       contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).1 hψ
       contMDiff_invFun := hsmooth }, fun _ => rfl⟩
  intro q₀
  obtain ⟨e, hb, he, hes, -⟩ := hQ.exists_trivialization (Q.proj q₀)
  obtain ⟨W, t, hW, hbW, ht, -, htW⟩ := hQ'.exists_section (χ q₀)
  have hbq : b q₀ ∈ W := by
    have h : φ (b q₀) = φ (Q'.proj (χ q₀)) := Subtype.ext (by rw [hφb, ← hφ, hχ])
    rwa [φ.injective h]
  have htb : ContMDiffAt IQ IQ' ∞ (t ∘ b) q₀ :=
    (ht.contMDiffAt (hW.mem_nhds hbq)).comp q₀ hbs.contMDiffAt
  have hsrc : ∀ q : V, b q ∈ W → Q.proj q ∈ e.baseSet → ψ (t (b q)) ∈ e.source := by
    intro q hqW hqe
    rw [e.mem_source, hφ, htW _ hqW, hφb]
    exact hqe
  have hes' : ∀ q ∈ e.source, ContMDiffAt IQ I ∞ (fun q => (e q).2) q := fun q hq =>
    contMDiffAt_snd.comp q (hes.contMDiffAt (e.open_source.mem_nhds hq))
  let g : V → G := fun q => (e (ψ (t (b q)))).2⁻¹ * (e q).2
  have hg : ContMDiffAt IQ I ∞ g q₀ :=
    ((ContMDiffAt.comp (g := fun q => (e q).2) q₀ (hes' _ (hsrc q₀ hbq hb))
      (hψ.contMDiffAt.comp q₀ htb)).inv).mul
      (ContMDiffAt.comp (g := fun q => (e q).2) (f := Subtype.val) q₀ (hes' q₀ (e.mem_source.2 hb))
        contMDiff_subtype_val.contMDiffAt)
  refine (hQ'.contMDiff_smul.contMDiffAt.comp q₀ (htb.prodMk hg)).congr_of_eventuallyEq ?_
  filter_upwards [hbs.continuous.continuousAt.eventually (hW.mem_nhds hbq),
    (hQ.contMDiff_proj.continuous.comp continuous_subtype_val).continuousAt.eventually
      (e.open_baseSet.mem_nhds hb)] with q hqW hqe
  apply hinj
  rw [hχ]
  show (q : Q.E) = ψ (op (g q) • t (b q))
  rw [hψg]
  have hm := hsrc q hqW hqe
  have hm' : op (g q) • ψ (t (b q)) ∈ e.source := by
    rw [e.mem_source, Q.proj_smul, ← e.mem_source]
    exact hm
  refine e.toOpenPartialHomeomorph.injOn (e.mem_source.2 hqe) hm' (Prod.ext ?_ ?_)
  · show (e q).1 = (e (op (g q) • ψ (t (b q)))).1
    rw [e.coe_fst (e.mem_source.2 hqe), e.coe_fst hm', Q.proj_smul, hφ, htW _ hqW, hφb]
  · show (e q).2 = (e (op (g q) • ψ (t (b q)))).2
    rw [he _ hm, mul_inv_cancel_left]

end FurtherTheory
