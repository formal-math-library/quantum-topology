/-
Homotopies of classifying maps of the product with a bundle, read on the product of parameters.
-/
import Canon.Lemmas.Gauge.CylinderValue

/-!
# Homotopies of maps that pull a connection back

A homotopy of maps of `X × Q` is a map of `T × (X × Q)`; read on `(T × X) × Q` it pulls a
connection back to the pullback of `A` by the projection.

## Main results

* `PrincipalBundle.pullsBackToProd_reassoc`: this reading of a homotopy.
* `PrincipalBundle.PullsBackToProd.comp_bundleMap`: composition with a map of bundles.
* `PrincipalBundle.comp_mfderiv_snd_snd`: the twice pulled back form is the pullback by the
  composite projection.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

universe u u'

noncomputable section

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type*} [TopologicalSpace B]
  {P : PrincipalBundle.{u} G B} [ChartedSpace HP P.E]
  {Y : Type*} [TopologicalSpace Y]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{u'} G Y} [ChartedSpace HQ Q.E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type*} [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} {T : Type*} [TopologicalSpace T] [ChartedSpace HT T]
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}

/-- The pullback by `pr` of the pullback of `A` by `pr` is the pullback by their composite. -/
theorem comp_mfderiv_snd_snd (w : T × (X × Q.E)) :
    (A w.2.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd w.2) ∘L
        mfderiv (IT.prod (IX.prod IQ)) (IX.prod IQ) Prod.snd w =
      A w.2.2 ∘L mfderiv (IT.prod (IX.prod IQ)) IQ (fun v => v.2.2) w := by
  have h : mfderiv (IT.prod (IX.prod IQ)) IQ (fun v : T × (X × Q.E) => v.2.2) w =
      (mfderiv (IX.prod IQ) IQ Prod.snd w.2).comp
        (mfderiv (IT.prod (IX.prod IQ)) (IX.prod IQ) Prod.snd w) :=
    mfderiv_comp w (g := (Prod.snd : X × Q.E → Q.E)) mdifferentiableAt_snd mdifferentiableAt_snd
  rw [h]
  rfl

/-- A homotopy of maps of `X × Q` that pulls `Θ` back to the pullback of `A`, read on
`(T × X) × Q`, pulls it back in the same way. -/
theorem pullsBackToProd_reassoc {F : T × (X × Q.E) → P.E}
    (hF : ContMDiff (IT.prod (IX.prod IQ)) IP ∞ F)
    (hFg : ∀ (g : G) t x q, F (t, (x, op g • q)) = op g • F (t, (x, q)))
    (hA : ∀ w, Θ (F w) ∘L mfderiv (IT.prod (IX.prod IQ)) IP F w =
      A w.2.2 ∘L mfderiv (IT.prod (IX.prod IQ)) IQ (fun v => v.2.2) w) :
    PullsBackToProd (IT.prod IX) Θ A fun z : (T × X) × Q.E => F (z.1.1, (z.1.2, z.2)) := by
  have hg : ContMDiff ((IT.prod IX).prod IQ) (IT.prod (IX.prod IQ)) ∞
      fun z : (T × X) × Q.E => (z.1.1, (z.1.2, z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨hF.comp hg, fun g x q => hFg g _ _ q, fun z => ?_⟩
  have e1 : mfderiv ((IT.prod IX).prod IQ) IP (fun z : (T × X) × Q.E => F (z.1.1, (z.1.2, z.2))) z =
      (mfderiv (IT.prod (IX.prod IQ)) IP F (z.1.1, (z.1.2, z.2))).comp
        (mfderiv ((IT.prod IX).prod IQ) (IT.prod (IX.prod IQ))
          (fun z : (T × X) × Q.E => (z.1.1, (z.1.2, z.2))) z) :=
    mfderiv_comp z (hF.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have e2 : mfderiv ((IT.prod IX).prod IQ) IQ Prod.snd z =
      (mfderiv (IT.prod (IX.prod IQ)) IQ (fun v => v.2.2) (z.1.1, (z.1.2, z.2))).comp
        (mfderiv ((IT.prod IX).prod IQ) (IT.prod (IX.prod IQ))
          (fun z : (T × X) × Q.E => (z.1.1, (z.1.2, z.2))) z) :=
    mfderiv_comp z (g := fun v : T × (X × Q.E) => v.2.2)
      (mdifferentiableAt_snd.comp (g := (Prod.snd : X × Q.E → Q.E)) _ mdifferentiableAt_snd)
      (hg.mdifferentiableAt (by simp))
  rw [e1, e2, ← ContinuousLinearMap.comp_assoc, hA (z.1.1, (z.1.2, z.2))]
  rfl

/-- Composed with a map of bundles that pulls `A` back to `A'`, a map of `X × Q` pulls `Θ` back to
the pullback of `A'`. -/
theorem PullsBackToProd.comp_bundleMap {EQ' : Type*} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ']
    {HQ' : Type*} [TopologicalSpace HQ'] {IQ' : ModelWithCorners ℝ EQ' HQ'}
    {Y' : Type*} [TopologicalSpace Y'] {Q' : PrincipalBundle.{u'} G Y'} [ChartedSpace HQ' Q'.E]
    {A' : ∀ x : Q'.E, TangentSpace IQ' x →L[ℝ] GroupLieAlgebra I G}
    {K : X × Q.E → P.E} (hK : PullsBackToProd IX Θ A K) {ψ : Q'.E → Q.E}
    (hψ : ContMDiff IQ' IQ ∞ ψ) (hψg : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    (hψA : ∀ p, A (ψ p) ∘L mfderiv IQ' IQ ψ p = A' p) :
    PullsBackToProd IX Θ A' fun z : X × Q'.E => K (z.1, ψ z.2) := by
  have hg : ContMDiff (IX.prod IQ') (IX.prod IQ) ∞ fun z : X × Q'.E => (z.1, ψ z.2) :=
    contMDiff_fst.prodMk (hψ.comp contMDiff_snd)
  refine ⟨hK.1.comp hg, fun g x p => by simp only [hψg, hK.2.1], fun z => ?_⟩
  have e1 : mfderiv (IX.prod IQ') IP (fun z : X × Q'.E => K (z.1, ψ z.2)) z =
      (mfderiv (IX.prod IQ) IP K (z.1, ψ z.2)).comp
        (mfderiv (IX.prod IQ') (IX.prod IQ) (fun z : X × Q'.E => (z.1, ψ z.2)) z) :=
    mfderiv_comp z (hK.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have e2 : mfderiv (IX.prod IQ') IQ (fun z : X × Q'.E => ψ z.2) z =
      (mfderiv (IX.prod IQ) IQ Prod.snd (z.1, ψ z.2)).comp
        (mfderiv (IX.prod IQ') (IX.prod IQ) (fun z : X × Q'.E => (z.1, ψ z.2)) z) :=
    mfderiv_comp z (g := (Prod.snd : X × Q.E → Q.E)) mdifferentiableAt_snd
      (hg.mdifferentiableAt (by simp))
  have e3 : mfderiv (IX.prod IQ') IQ (fun z : X × Q'.E => ψ z.2) z =
      (mfderiv IQ' IQ ψ z.2).comp (mfderiv (IX.prod IQ') IQ' Prod.snd z) :=
    mfderiv_comp z (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_snd
  rw [e1, ← ContinuousLinearMap.comp_assoc, hK.2.2 (z.1, ψ z.2), ContinuousLinearMap.comp_assoc,
    ← e2, e3, ← ContinuousLinearMap.comp_assoc, hψA z.2]

end PrincipalBundle
