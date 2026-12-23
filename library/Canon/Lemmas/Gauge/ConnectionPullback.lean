/-
The pullback of a connection by an equivariant map of principal bundles.
-/
import Canon.Lemmas.Gauge.TrivializationForm

/-!
# The pullback of a connection by a map of principal bundles

Let `Q'` and `Q` be smooth principal `G`-bundles, possibly over different bases, and let
`φ : Q'.E → Q.E` be a smooth map of the total spaces that commutes with the action of the group.
The pullback `φ^*Θ` of a connection `Θ` on `Q` is a connection on `Q'`.

## Main results

* `PrincipalBundle.isConnection_comp_mfderiv`: the pullback of a connection by a smooth
  equivariant map is a connection.
* `PrincipalBundle.IsConnection.apply_mfderiv_orbit`: on an orbit `a ↦ p · a` a connection is
  the Maurer–Cartan form of the group.
* `PrincipalBundle.IsConnection.apply_mfderiv_smul`: a connection on a translate of a map.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u u'

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] {HB' : Type*}
  [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {EQ' : Type*} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type*}
  [TopologicalSpace HQ'] {IQ' : ModelWithCorners ℝ EQ' HQ'} {B' : Type*} [TopologicalSpace B']
  [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] {Q' : PrincipalBundle.{u'} G B'}
  [ChartedSpace HQ' Q'.E] [IsManifold IQ' ∞ Q'.E]

/-- The pullback `φ^*Θ` of a connection `Θ` on a smooth principal bundle `Q` by a smooth map `φ`
from the total space of a smooth principal bundle `Q'` that commutes with the action of the
group is a connection on `Q'`. -/
theorem isConnection_comp_mfderiv (hQ' : Q'.IsSmooth IB' I IQ') {hQ : Q.IsSmooth IB I IQ}
    {φ : Q'.E → Q.E} (hφ : ContMDiff IQ' IQ ∞ φ)
    (hφg : ∀ (g : G) (x : Q'.E), φ (op g • x) = op g • φ x)
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Q.IsConnection I IQ hQ Θ) :
    Q'.IsConnection I IQ' hQ' fun x ↦ Θ (φ x) ∘L mfderiv IQ' IQ φ x := by
  have hd : MDifferentiable IQ' IQ φ := hφ.mdifferentiable (by simp)
  refine ⟨hΘ.contMDiff.comp (hφ.contMDiff_tangentMap le_rfl), fun g x v ↦ ?_, fun x ξ ↦ ?_⟩
  · have e1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun q : Q'.E ↦ op g • q) x
      (hd (op g • x))
      ((hQ'.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) rfl v
    have e2 := mfderiv_comp_apply_of_eq (g := fun q : Q.E ↦ op g • q) (f := φ) x
      ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) (hd x) rfl v
    have e3 : (φ ∘ fun q : Q'.E ↦ op g • q) = (fun q : Q.E ↦ op g • q) ∘ φ :=
      funext fun q ↦ hφg g q
    rw [e3] at e1
    exact ((congrArg (fun c : EQ ↦ Θ (φ (op g • x)) c) (e1.symm.trans e2)).trans
      (form_apply_congr Θ (hφg g x) _)).trans (hΘ.equivariant g (φ x) (mfderiv IQ' IQ φ x v))
  · have e1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun a : G ↦ op a • x) 1 (hd x)
      ((hQ'.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (by simp) ξ
    have e3 : (φ ∘ fun a : G ↦ op a • x) = fun a : G ↦ op a • φ x := funext fun a ↦ hφg a x
    rw [e3] at e1
    exact (congrArg (fun c : EQ ↦ Θ (φ x) c) e1.symm).trans (hΘ.vertical (φ x) ξ)

/-- A connection pulled back to the group by an orbit map `a ↦ p · a` is the left Maurer–Cartan
form: its value at `p · g` on the derivative of the orbit map at `g` in the direction `w` is
`d(L_{g⁻¹})_g w`. -/
theorem IsConnection.apply_mfderiv_orbit {hQ : Q.IsSmooth IB I IQ}
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Q.IsConnection I IQ hQ Θ) (p : Q.E) (g : G) (w : E) :
    Θ (op g • p) (mfderiv I IQ (fun z : G ↦ op z • p) g w : EQ) =
      mfderiv I I (fun z : G ↦ g⁻¹ * z) g w := by
  have b1 : (fun z : G ↦ op z • p) = (fun a : G ↦ op a • (op g • p)) ∘ fun z : G ↦ g⁻¹ * z := by
    funext z
    show op z • p = op (g⁻¹ * z) • (op g • p)
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]
  have b2 := mfderiv_comp_apply_of_eq (g := fun a : G ↦ op a • (op g • p))
    (f := fun z : G ↦ g⁻¹ * z) g
    ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)) (inv_mul_cancel g) w
  rw [← b1] at b2
  exact (congrArg (fun c : EQ ↦ Θ (op g • p) c) b2).trans (hΘ.vertical (op g • p) _)

/-- A connection on the velocity of `y ↦ r y · h y`. -/
theorem IsConnection.apply_mfderiv_smul
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    {hQ : Q.IsSmooth IB I IQ} (hΘ : Q.IsConnection I IQ hQ Θ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] {r : N → Q.E} {h : N → G} {y : N} (hr : MDifferentiableAt J IQ r y)
    (hh : MDifferentiableAt J I h y) (v : TangentSpace J y) :
    @id E (Θ (op (h y) • r y) (mfderiv J IQ (fun z ↦ op (h z) • r z) y v)) =
      @id E (LieGroup.adjoint I G (h y)⁻¹ (Θ (r y) (mfderiv J IQ r y v))) +
        @id E (mfderiv I I (fun z : G ↦ (h y)⁻¹ * z) (h y) (mfderiv J I h y v)) := by
  have hA : ContMDiff (IQ.prod I) IQ ∞ (fun z : Q.E × G ↦ op z.2 • z.1) := hQ.contMDiff_smul
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : Q.E × G ↦ op z.2 • z.1)
    (f := fun w ↦ (r w, h w)) y (hA.mdifferentiableAt (by simp)) (hr.prodMk hh) rfl v
  rw [mfderiv_prodMk hr hh] at e1
  have e2 := mfderiv_prod_eq_add_apply (I := IQ) (I' := I) (I'' := IQ)
    (f := fun z : Q.E × G ↦ op z.2 • z.1) (p := (r y, h y))
    (v := ((mfderiv J IQ r y v : EQ), (mfderiv J I h y v : E)))
    (hA.mdifferentiableAt (by simp))
  let L : EQ →L[ℝ] E := Θ (op (h y) • r y)
  have e3 : (mfderiv J IQ (fun z ↦ op (h z) • r z) y v : EQ) =
      (mfderiv IQ IQ (fun p : Q.E ↦ op (h y) • p) (r y) (mfderiv J IQ r y v) : EQ) +
        (mfderiv I IQ (fun z : G ↦ op z • r y) (h y) (mfderiv J I h y v) : EQ) := e1.trans e2
  exact (congrArg L e3).trans ((map_add L _ _).trans (congrArg₂ (· + ·)
    (hΘ.equivariant (h y) (r y) (mfderiv J IQ r y v))
    (hΘ.apply_mfderiv_orbit (r y) (h y) (mfderiv J I h y v))))

end PrincipalBundle
