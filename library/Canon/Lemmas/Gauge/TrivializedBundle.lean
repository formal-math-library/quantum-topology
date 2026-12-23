/-
A principal bundle with a global trivialisation is smooth for the charts of the product.
-/
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph

/-!
# Principal bundles with a global trivialisation

Let `Q` be a principal `G`-bundle over a smooth manifold `B`, for a Lie group `G`, and let
`e : Q.E ≃ₜ B × G` be a global trivialisation: a homeomorphism that carries the projection to the
first projection and the action to right multiplication on the second factor.  With the charts
of the product `B × G` composed with `e` (`Homeomorph.chartedSpacePullback`) the total space is a
smooth manifold and `Q` is a smooth principal bundle.

The section `s b = e⁻¹ (b, 1)` of the trivialisation then singles out one connection on `Q`:
the pullback of the Maurer–Cartan form of `G` by the group coordinate of `e` is the only
connection whose pullback by `s` vanishes.

## Main results

* `PrincipalBundle.isSmooth_of_homeomorph`: `Q` is a smooth principal bundle for these charts.
* `PrincipalBundle.isConnection_and_pullback_eq_zero_iff`: a form is a connection on `Q` with
  vanishing pullback by the section of the trivialisation if and only if it is the pullback of
  the Maurer–Cartan form by the group coordinate.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  (Q : PrincipalBundle.{u} G B)

/-- A principal bundle `Q` with a global trivialisation `e : Q.E ≃ₜ B × G`, which carries the
projection to the first projection and the action of `g` to right multiplication by `g` on the
second factor, is a smooth principal bundle when its total space is given the charts of the
product composed with `e`: then `e` is a diffeomorphism, and the projection, the trivialisation
and the action are the smooth maps of the product read through `e`. -/
theorem isSmooth_of_homeomorph (e : Q.E ≃ₜ B × G) (hproj : ∀ x, (e x).1 = Q.proj x)
    (hsmul : ∀ (g : G) (x : Q.E), e (op g • x) = ((e x).1, (e x).2 * g)) :
    letI := e.chartedSpacePullback (H := ModelProd HB H)
    haveI := e.isManifold_pullback (IB.prod I) ∞
    Q.IsSmooth IB I (IB.prod I) := by
  let _ := e.chartedSpacePullback (H := ModelProd HB H)
  have := e.isManifold_pullback (IB.prod I) ∞
  have he : ContMDiff (IB.prod I) (IB.prod I) ∞ e := e.contMDiff_pullback (IB.prod I) ∞
  have hes : ContMDiff (IB.prod I) (IB.prod I) ∞ e.symm := e.contMDiff_pullback_symm (IB.prod I) ∞
  refine ⟨?_, fun b ↦ ?_, ?_⟩
  · exact (contMDiff_fst.comp he).congr fun x ↦ (hproj x).symm
  · exact ⟨{ toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
             baseSet := univ
             open_baseSet := isOpen_univ
             source_eq := rfl
             target_eq := by simp
             proj_toFun := fun p _ ↦ hproj p }, mem_univ b,
      fun p _ g ↦ congrArg Prod.snd (hsmul g p), he.contMDiffOn, hes.contMDiffOn⟩
  · have h : (fun x : Q.E × G ↦ op x.2 • x.1) =
        fun x ↦ e.symm ((e x.1).1, (e x.1).2 * x.2) := by
      funext x
      rw [← hsmul, e.symm_apply_apply]
    rw [h]
    have h1 : ContMDiff ((IB.prod I).prod I) (IB.prod I) ∞ fun x : Q.E × G ↦ e x.1 :=
      he.comp contMDiff_fst
    exact hes.comp ((contMDiff_fst.comp h1).prodMk ((contMDiff_snd.comp h1).mul contMDiff_snd))

/-- On a principal bundle `Q` with a global trivialisation `e : Q.E ≃ₜ B × G`, smooth for the
charts of the product composed with `e`, a form `Θ` is a connection whose pullback by the
section `s` of the trivialisation, `e (s b) = (b, 1)`, vanishes if and only if `Θ` is the
pullback of the Maurer–Cartan form of the group by the group coordinate of `e`.  So there is
exactly one such connection. -/
theorem isConnection_and_pullback_eq_zero_iff (e : Q.E ≃ₜ B × G)
    (hproj : ∀ x, (e x).1 = Q.proj x)
    (hsmul : ∀ (g : G) (x : Q.E), e (op g • x) = ((e x).1, (e x).2 * g)) {s : B → Q.E}
    (hs : ∀ b, e (s b) = (b, 1)) :
    letI := e.chartedSpacePullback (H := ModelProd HB H)
    haveI := e.isManifold_pullback (IB.prod I) ∞
    ∀ Θ : ∀ x : Q.E, TangentSpace (IB.prod I) x →L[ℝ] GroupLieAlgebra I G,
      (Q.IsConnection I (IB.prod I) (isSmooth_of_homeomorph IB I Q e hproj hsmul) Θ ∧
        ∀ (b : B) (v : TangentSpace IB b), Θ (s b) (mfderiv IB (IB.prod I) s b v) = 0) ↔
      Θ = trivializationForm I (IB.prod I) fun x ↦ (e x).2 := by
  let _ := e.chartedSpacePullback (H := ModelProd HB H)
  have := e.isManifold_pullback (IB.prod I) ∞
  have hτ : ContMDiff (IB.prod I) I ∞ fun x : Q.E ↦ (e x).2 :=
    contMDiff_snd.comp (e.contMDiff_pullback (IB.prod I) ∞)
  have hτg : ∀ (g : G) (x : Q.E), (e (op g • x)).2 = (e x).2 * g := fun g x ↦
    congrArg Prod.snd (hsmul g x)
  have hsm : ContMDiff IB (IB.prod I) ∞ s :=
    ((e.contMDiff_pullback_symm (IB.prod I) ∞).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr
        fun b ↦ (e.eq_symm_apply.2 (hs b))
  have hτs : ∀ b, (e (s b)).2 = 1 := fun b ↦ congrArg Prod.snd (hs b)
  intro Θ
  constructor
  · rintro ⟨hΘ, h0⟩
    exact eq_trivializationForm (isSmooth_of_homeomorph IB I Q e hproj hsmul) hτ hτg hΘ hsm
      (fun b ↦ (hproj (s b)).symm.trans (congrArg Prod.fst (hs b))) hτs h0
  · rintro rfl
    exact ⟨isConnection_trivializationForm (isSmooth_of_homeomorph IB I Q e hproj hsmul) hτ hτg,
      fun b v ↦ trivializationForm_mfderiv_eq_zero hτ hτs (hsm.mdifferentiableAt (by simp)) v⟩

end PrincipalBundle
