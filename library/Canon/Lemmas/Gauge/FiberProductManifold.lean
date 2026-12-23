/-
The fibre product of the total space of a smooth principal bundle with itself, as a manifold.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv

/-!
# The fibre product of a smooth principal bundle with itself

Let `P` be a principal `G`-bundle with projection `π`, and let `e` be a homeomorphism from the
fibre product `{(p, q) | π p = π q}` to `P × G` whose inverse is `(p, g) ↦ (p, p · g)`.  Give the
fibre product the charts of `P × G` composed with `e` (`Homeomorph.chartedSpacePullback`).

## Main results

* `PrincipalBundle.fiberProduct_fst_eq`, `PrincipalBundle.fiberProduct_smul_snd_eq`: `e` sends
  `(p, q)` to `(p, g)` with `p · g = q`.
* `PrincipalBundle.contMDiff_fiberProduct_div`, `PrincipalBundle.contMDiff_fiberProduct_fst`,
  `PrincipalBundle.contMDiff_fiberProduct_snd`, `PrincipalBundle.contMDiff_fiberProduct_diagonal`:
  the group coordinate of `e`, the two projections to `P` and the diagonal are smooth, for a
  smooth principal bundle.
* `PrincipalBundle.contMDiff_fiberProduct_iff`: a map into the fibre product is smooth if and
  only if its two components are smooth maps into `P`, the universal property of the fibre
  product of manifolds.
* `PrincipalBundle.mfderiv_fiberProduct_div`, `PrincipalBundle.mfderiv_fiberProduct_diagonal`,
  `PrincipalBundle.mfderiv_fiberProduct_orbit`: in the coordinates `(v, ζ)` of a tangent vector
  of the fibre product, the derivative of the group coordinate of `e` is `(v, ζ) ↦ ζ`, the
  derivative of the diagonal is `v ↦ (v, 0)`, and the derivative at `1` of the action on the
  second factor has first coordinate `0`.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  (e : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ≃ₜ P.E × G)
  (he : ∀ y : P.E × G, (e.symm y).1 = (y.1, op y.2 • y.1))

include he

omit [ChartedSpace H G] [ChartedSpace H' P.E] in
/-- The first coordinate of `e (p, q)` is `p`. -/
theorem fiberProduct_fst_eq (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :
    (e x).1 = x.1.1 := by
  have h := congrArg Prod.fst (he (e x))
  rw [e.symm_apply_apply] at h
  exact h.symm

omit [ChartedSpace H G] [ChartedSpace H' P.E] in
/-- The second coordinate `g` of `e (p, q)` is the element of the group with `p · g = q`. -/
theorem fiberProduct_smul_snd_eq (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :
    op (e x).2 • x.1.1 = x.1.2 := by
  have h := congrArg Prod.snd (he (e x))
  rw [e.symm_apply_apply] at h
  rw [← fiberProduct_fst_eq e he x]
  exact h.symm

omit [ChartedSpace H G] [ChartedSpace H' P.E] in
/-- The second coordinate of `e` turns the action on the second factor into right
multiplication. -/
theorem fiberProduct_snd_smul (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) (g : G)
    (h : P.proj x.1.1 = P.proj (op g • x.1.2)) :
    (e ⟨(x.1.1, op g • x.1.2), h⟩).2 = (e x).2 * g :=
  P.smul_left_injective x.1.1 (by
    show op (e ⟨(x.1.1, op g • x.1.2), h⟩).2 • x.1.1 = op ((e x).2 * g) • x.1.1
    rw [fiberProduct_smul_snd_eq e he ⟨(x.1.1, op g • x.1.2), h⟩, op_mul, mul_smul,
      fiberProduct_smul_snd_eq e he x])

omit [ChartedSpace H G] [ChartedSpace H' P.E] in
/-- The diagonal is the inverse image under `e` of the section `p ↦ (p, 1)`. -/
theorem fiberProduct_diagonal_eq (p : P.E) :
    (⟨(p, p), rfl⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) = e.symm (p, 1) :=
  Subtype.ext ((he (p, 1)).trans (by rw [op_one, one_smul])).symm

omit [IsManifold I' ∞ P.E] he in
/-- The group coordinate of `e` is smooth. -/
theorem contMDiff_fiberProduct_div :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    ContMDiff (I'.prod I) I ∞
      fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e x).2 := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  exact contMDiff_snd.comp (e.contMDiff_pullback (I'.prod I) ∞)

omit [IsManifold I' ∞ P.E] in
/-- The first projection of the fibre product is smooth. -/
theorem contMDiff_fiberProduct_fst :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    ContMDiff (I'.prod I) I' ∞ fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.1 := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  exact (contMDiff_fst.comp (e.contMDiff_pullback (I'.prod I) ∞)).congr
    fun x ↦ (fiberProduct_fst_eq e he x).symm

/-- The second projection of the fibre product of a smooth principal bundle is smooth: it is
`(p, g) ↦ p · g` read through `e`. -/
theorem contMDiff_fiberProduct_snd (hP : P.IsSmooth IM I I') :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    ContMDiff (I'.prod I) I' ∞ fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ x.1.2 := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  refine (hP.contMDiff_smul.comp (e.contMDiff_pullback (I'.prod I) ∞)).congr fun x ↦ ?_
  show x.1.2 = op (e x).2 • (e x).1
  rw [fiberProduct_fst_eq e he x, fiberProduct_smul_snd_eq e he x]

omit [IsManifold I' ∞ P.E] in
/-- The diagonal map into the fibre product is smooth. -/
theorem contMDiff_fiberProduct_diagonal :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    ContMDiff I' (I'.prod I) ∞
      fun p : P.E ↦ (⟨(p, p), rfl⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  exact ((e.contMDiff_pullback_symm (I'.prod I) ∞).comp
    (contMDiff_id.prodMk contMDiff_const)).congr fun p ↦ fiberProduct_diagonal_eq e he p

/-- A map into the fibre product of a smooth principal bundle with itself is smooth if and only
if its two components are smooth maps into the total space: with the charts of `P × G` composed
with `e` it has the universal property of the fibre product of manifolds.  The group coordinate
of `e` is, in a smooth local trivialisation of the bundle, the quotient of the coordinates in
the group. -/
theorem contMDiff_fiberProduct_iff [LieGroup I ∞ G] (hP : P.IsSmooth IM I I') {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    (f : N → {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    ContMDiff J (I'.prod I) ∞ f ↔
      ContMDiff J I' ∞ (fun y ↦ (f y).1.1) ∧ ContMDiff J I' ∞ (fun y ↦ (f y).1.2) := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  refine ⟨fun hf ↦ ⟨(contMDiff_fiberProduct_fst e he).comp hf,
    (contMDiff_fiberProduct_snd e he hP).comp hf⟩, fun ⟨hf1, hf2⟩ ↦ ?_⟩
  refine contMDiffOn_univ.1 (e.contMDiffOn_pullback (I'.prod I) J (contMDiffOn_univ.2 ?_))
  have hdiv : ContMDiff J I ∞ fun y ↦ (e (f y)).2 := by
    intro y₀
    obtain ⟨t, hb, hte, htsm, -⟩ := hP.exists_trivialization (P.proj (f y₀).1.1)
    have h1 : (f y₀).1.1 ∈ t.source := t.mem_source.mpr hb
    have h2 : (f y₀).1.2 ∈ t.source := t.mem_source.mpr ((f y₀).2 ▸ hb)
    have c1 : ContMDiffAt J I ∞ (fun y ↦ (t (f y).1.1).2) y₀ :=
      ContMDiffAt.comp (g := fun p : P.E ↦ (t p).2) (f := fun y ↦ (f y).1.1) y₀
        (contMDiffAt_snd.comp _ (htsm.contMDiffAt (t.open_source.mem_nhds h1))) (hf1 y₀)
    have c2 : ContMDiffAt J I ∞ (fun y ↦ (t (f y).1.2).2) y₀ :=
      ContMDiffAt.comp (g := fun p : P.E ↦ (t p).2) (f := fun y ↦ (f y).1.2) y₀
        (contMDiffAt_snd.comp _ (htsm.contMDiffAt (t.open_source.mem_nhds h2))) (hf2 y₀)
    refine (c1.inv.mul c2).congr_of_eventuallyEq ?_
    filter_upwards [hf1.continuous.continuousAt.eventually (t.open_source.mem_nhds h1)]
      with y hy
    have h3 := hte (f y).1.1 hy (e (f y)).2
    rw [fiberProduct_smul_snd_eq e he (f y)] at h3
    show (e (f y)).2 = ((t (f y).1.1).2)⁻¹ * (t (f y).1.2).2
    rw [h3, inv_mul_cancel_left]
  exact (hf1.prodMk hdiv).congr fun y ↦ Prod.ext (fiberProduct_fst_eq e he (f y)) rfl

omit [IsManifold I' ∞ P.E] he in
/-- In the coordinates `(v, ζ)` of a tangent vector of the fibre product, the derivative of the
group coordinate of `e` is `(v, ζ) ↦ ζ`. -/
theorem mfderiv_fiberProduct_div (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    (mfderiv (I'.prod I) I (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e y).2) x :
      E' × E →L[ℝ] E) = ContinuousLinearMap.snd ℝ E' E := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  have h1 : ((fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e y).2) ∘ e.symm) =
      Prod.snd := funext fun y ↦ congrArg Prod.snd (e.apply_symm_apply y)
  have h2 := e.mfderiv_comp_pullback (I'.prod I) I
    (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ (e y).2) x
    (by rw [h1]; exact mdifferentiableAt_snd)
  rw [h1, mfderiv_snd] at h2
  exact h2

omit [IsManifold I' ∞ P.E] in
/-- In the coordinates `(v, ζ)` of a tangent vector of the fibre product, the derivative of the
diagonal map is `v ↦ (v, 0)`. -/
theorem mfderiv_fiberProduct_diagonal (p : P.E) (v : E') :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    (mfderiv I' (I'.prod I)
      (fun p : P.E ↦ (⟨(p, p), rfl⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2})) p v :
        E' × E) = (v, 0) := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  have h1 : (e ∘ fun p : P.E ↦ (⟨(p, p), rfl⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2})) =
      fun p ↦ (p, (1 : G)) := funext fun p ↦ by
    rw [Function.comp_apply, fiberProduct_diagonal_eq e he p, e.apply_symm_apply]
  have h2 := e.mfderiv_pullback (I'.prod I) I'
    (fun p : P.E ↦ (⟨(p, p), rfl⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2})) p
  have hm : mfderiv I' (I'.prod I) (fun p : P.E ↦ (p, (1 : G))) p =
      (ContinuousLinearMap.id ℝ E').prod 0 := by
    have h3 := mfderiv_prodMk (I := I') (I' := I') (I'' := I) (f := fun p : P.E ↦ p)
      (g := fun _ : P.E ↦ (1 : G)) (x := p) mdifferentiableAt_id mdifferentiableAt_const
    have h4 : mfderiv I' I' (fun p : P.E ↦ p) p = ContinuousLinearMap.id ℝ E' := mfderiv_id
    rw [h4, mfderiv_const] at h3
    exact h3
  rw [h1] at h2
  exact congrArg (fun L : E' →L[ℝ] E' × E ↦ L v) (h2.trans hm)

omit [IsManifold I' ∞ P.E] in
/-- In the coordinates `(v, ζ)` of a tangent vector of the fibre product, the derivative at `1`
of the action of the group on the second factor, `a ↦ (p, q · a)`, has first coordinate `0`: the
vertical vectors of the fibre product over the first factor are the vectors `(0, ζ)`. -/
theorem mfderiv_fiberProduct_orbit [LieGroup I ∞ G]
    (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) (ξ : E) :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    (mfderiv I (I'.prod I) (fun a : G ↦ (⟨(x.1.1, op a • x.1.2),
      x.2.trans (P.proj_smul (op a) x.1.2).symm⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2}))
        1 ξ : E' × E) = (0, (mfderiv I I (fun a : G ↦ (e x).2 * a) 1 ξ : E)) := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  have h1 : (e ∘ fun a : G ↦ (⟨(x.1.1, op a • x.1.2),
      x.2.trans (P.proj_smul (op a) x.1.2).symm⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2})) =
      fun a ↦ (x.1.1, (e x).2 * a) := funext fun a ↦
    Prod.ext (fiberProduct_fst_eq e he _) (fiberProduct_snd_smul e he x a _)
  have h2 := e.mfderiv_pullback (I'.prod I) I (fun a : G ↦ (⟨(x.1.1, op a • x.1.2),
      x.2.trans (P.proj_smul (op a) x.1.2).symm⟩ : {x : P.E × P.E // P.proj x.1 = P.proj x.2})) 1
  rw [h1, mfderiv_prodMk mdifferentiableAt_const
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)), mfderiv_const] at h2
  exact congrArg (fun L : E →L[ℝ] E' × E ↦ L ξ) h2

end PrincipalBundle
