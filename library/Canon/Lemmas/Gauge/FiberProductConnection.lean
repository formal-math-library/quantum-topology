/-
The pullback of a connection to the fibre product of a smooth principal bundle with itself.
-/
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.FiberProductManifold

/-!
# The pullback of a connection to the fibre product

Let `P` be a smooth principal `G`-bundle with projection `π`, and give the fibre product
`{(p, q) | π p = π q}` the charts of `P × G` composed with a homeomorphism `e` whose inverse is
`(p, g) ↦ (p, p · g)`.  The second projection `(p, q) ↦ q` is then the action `(p, g) ↦ p · g`
read through `e`, and the pullback of a connection `Θ` on `P` by it is, at `(p, p · g)` on the
tangent vector with coordinates `(v, ζ)`, the sum `Ad(g⁻¹) (Θ_p v) + d(L_{g⁻¹})_g ζ`.

## Main results

* `PrincipalBundle.IsConnection.apply_mfderiv_fiberProduct_snd`: this formula.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The pullback of a connection `Θ` on a smooth principal bundle by the second projection of
the fibre product, in the coordinates `(v, ζ)` of a tangent vector at `(p, p · g)`:
`Ad(g⁻¹) (Θ_p v) + d(L_{g⁻¹})_g ζ`. -/
theorem IsConnection.apply_mfderiv_fiberProduct_snd {hP : P.IsSmooth IM I I'}
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I I' hP Θ)
    (e : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ≃ₜ P.E × G)
    (he : ∀ y : P.E × G, (e.symm y).1 = (y.1, op y.2 • y.1))
    (x : {x : P.E × P.E // P.proj x.1 = P.proj x.2}) (v : E') (ζ : E) :
    letI := e.chartedSpacePullback (H := ModelProd H' H)
    Θ x.1.2 (mfderiv (I'.prod I) I'
      (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ y.1.2) x (v, ζ) : E') =
      @id E (LieGroup.adjoint I G (e x).2⁻¹ (Θ x.1.1 v)) +
        @id E (mfderiv I I (fun z : G ↦ (e x).2⁻¹ * z) (e x).2 ζ) := by
  let _ := e.chartedSpacePullback (H := ModelProd H' H)
  have hA : ContMDiff (I'.prod I) I' ∞ (fun z : P.E × G ↦ op z.2 • z.1) := hP.contMDiff_smul
  have h1 : ((fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ y.1.2) ∘ e.symm) =
      fun z : P.E × G ↦ op z.2 • z.1 := funext fun y ↦ congrArg Prod.snd (he y)
  have h2 := e.mfderiv_comp_pullback (I'.prod I) I'
    (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ y.1.2) x
    (by rw [h1]; exact hA.mdifferentiableAt (by simp))
  rw [h1] at h2
  have h3 := mfderiv_prod_eq_add_apply (I := I') (I' := I) (I'' := I')
    (f := fun z : P.E × G ↦ op z.2 • z.1) (p := e x) (v := ((v : E'), (ζ : E)))
    (hA.mdifferentiableAt (by simp))
  have h4 : (mfderiv (I'.prod I) I'
      (fun y : {x : P.E × P.E // P.proj x.1 = P.proj x.2} ↦ y.1.2) x (v, ζ) : E') =
      (mfderiv I' I' (fun z : P.E ↦ op (e x).2 • z) (e x).1 v : E') +
        (mfderiv I I' (fun z : G ↦ op z • (e x).1) (e x).2 ζ : E') :=
    (congrArg (fun L : E' × E →L[ℝ] E' ↦ L (v, ζ)) h2).trans h3
  have hx : op (e x).2 • (e x).1 = x.1.2 := by
    rw [fiberProduct_fst_eq e he x, fiberProduct_smul_snd_eq e he x]
  let L : E' →L[ℝ] E := Θ x.1.2
  have t1 : L (mfderiv I' I' (fun z : P.E ↦ op (e x).2 • z) (e x).1 v : E') =
      @id E (LieGroup.adjoint I G (e x).2⁻¹ (Θ x.1.1 v)) :=
    ((form_apply_congr Θ hx.symm _).trans (hΘ.equivariant (e x).2 (e x).1 v)).trans
      (congrArg (fun c : E ↦ LieGroup.adjoint I G (e x).2⁻¹ c)
        (form_apply_congr Θ (fiberProduct_fst_eq e he x) v))
  have t2 : L (mfderiv I I' (fun z : G ↦ op z • (e x).1) (e x).2 ζ : E') =
      @id E (mfderiv I I (fun z : G ↦ (e x).2⁻¹ * z) (e x).2 ζ) :=
    (form_apply_congr Θ hx.symm _).trans (hΘ.apply_mfderiv_orbit (e x).1 (e x).2 ζ)
  exact ((congrArg (fun c : E' ↦ L c) h4).trans (map_add L _ _)).trans
    (congrArg₂ (· + ·) t1 t2)

end PrincipalBundle
