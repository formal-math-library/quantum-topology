/-
Collars of the orbifold of a metric.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Metric
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric

/-!
# Collars of the orbifold of a metric

Over an interval let a metric on `ℝ × S³` with cone angle `π` along a surface be the product of the
line and a metric on the three-sphere with cone angle `π` along a link.  There the orbifold of the
metric is the cylinder over the orbifold of the three-sphere.

## Main definition

* `FurtherProofs.Orbifold.IsProductOver`: products over an interval.

## Main results

* `FurtherProofs.Orbifold.IsCoverMetric.isConformalAt_of_product`,
  `FurtherProofs.Orbifold.IsStructureOf.isConformalAt`: the equations where a metric is a product.
* `FurtherProofs.Orbifold.IsStructureOf.isLocalDiffeomorphAt`: the collars.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

variable {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ζ : SimpleFunction} {g : ConeMetric ζ} {s : Set ℝ}

/-- At the times in `s` the surface and the metric over `ℝ × S³` are products. -/
structure IsProductOver (s : Set ℝ) (S : Set (ℝ × ℍ[ℝ])) (G : Gram4) {ζ : SimpleFunction}
    (g : ConeMetric ζ) : Prop where
  mem_iff {t : ℝ} {x : ℍ[ℝ]} : t ∈ s → ‖x‖ = 1 → ((t, x) ∈ S ↔ ζ.toFun x = 0)
  gram_eq {t : ℝ} {x : ℍ[ℝ]} : t ∈ s → ‖x‖ = 1 → ζ.toFun x ≠ 0 → G t x = productGram (g.gram x)

/-- The differential of a function which does not depend on the time. -/
private theorem surfaceDeriv_const (f : ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) :
    surfaceDeriv (fun _ => f) p c = ∑ k : Fin 3, c k.succ • frameDeriv k f p.2 := by
  simp [surfaceDeriv]

/-- The length of a vector in a product. -/
private theorem sum_productGram (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, productGram A μ ν * c μ * c ν =
      c 0 ^ 2 + ∑ a : Fin 3, ∑ b : Fin 3, A a b * c a.succ * c b.succ := by
  simp [Fin.sum_univ_succ (n := 3), productGram, sq]

/-- Only the points of `ℝ × S³` matter. -/
private theorem isSurfaceFunctionOn_inter {U : Set (ℝ × ℍ[ℝ])} {ξ : ℝ → ℍ[ℝ] → ℂ}
    (h : IsSurfaceFunctionOn S U ξ) : IsSurfaceFunctionOn (S ∩ {p | ‖p.2‖ = 1}) U ξ :=
  ⟨h.1, h.2.1, fun t x hx ht => (h.2.2.1 t x hx ht).trans (and_iff_left hx).symm,
    fun p hp => h.2.2.2 p ⟨hp.1.1, hp.2⟩⟩

section

variable {O : Set (ℝ × ℍ[ℝ])} (hO : IsOpen O)
  (hS : ∀ {t x}, (t, x) ∈ O → ‖x‖ = 1 → ((t, x) ∈ S ↔ ζ.toFun x = 0))
  (hG : ∀ {t x}, (t, x) ∈ O → ‖x‖ = 1 → ζ.toFun x ≠ 0 → G t x = productGram (g.gram x))

include hO hS in
/-- The equation of the link is one of the surface. -/
private theorem isSurfaceFunctionOn_of_product :
    IsSurfaceFunctionOn (S ∩ {p | ‖p.2‖ = 1}) O fun _ => ζ.toFun := by
  refine ⟨hO, ?_, fun t x hx ht => ?_, fun p hp z => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => ζ.toFun (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ sphere 0 1} :=
      ζ.smoothOn
    exact h1.comp contDiffOn_snd fun p hp => mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hp.1)
  · exact (hS ht hx).symm.trans (and_iff_left hx).symm
  · obtain ⟨c, hc⟩ := ζ.exists_sum_frameDeriv_eq hp.1.2 ((hS hp.2 hp.1.2).1 hp.1.1) z
    exact ⟨Fin.cons 0 c, (surfaceDeriv_const _ _ _).trans hc⟩

include hG in
/-- The metric on the double cover. -/
private theorem isCoverMetric_of_product : IsCoverMetric G O (fun _ => ζ.toFun)
    fun p => p.2.1 ^ 2 + g.form (p.1.2, p.2.2) where
  contDiff := (contDiff_snd.fst.pow 2).add
    (g.contDiff_form.comp (contDiff_fst.snd.prodMk contDiff_snd.snd))
  apply_smul p ξ r := by
    show (r * ξ.1) ^ 2 + g.form (p.2, r • ξ.2) = r ^ 2 * (ξ.1 ^ 2 + g.form (p.2, ξ.2))
    rw [g.form_smul]
    ring
  sum_eq {t x w} c hx hw := by
    let y : DoubleCover ζ := ⟨(x, w), hx.1, hx.2.2⟩
    have h1 : y.IsTangent (fun a => c a.succ)
        (surfaceDeriv (fun _ => ζ.toFun) (t, x) c / (2 * w)) :=
      (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw)).trans (surfaceDeriv_const _ _ _)
    rw [hG hx.2.1 hx.1 fun h0 => hw (sq_eq_zero_iff.1 (hx.2.2.trans h0)), sum_productGram]
    exact congrArg (c 0 ^ 2 + ·) (g.sum_gram (y := y) _ _ hw h1)
  pos {t x w c z} hx hz hc := by
    let y : DoubleCover ζ := ⟨(x, w), hx.1, hx.2.2⟩
    have h1 : y.IsTangent (fun a => c a.succ) z := hz.trans (surfaceDeriv_const _ _ _)
    by_cases h2 : (fun a : Fin 3 => c a.succ) = 0 ∧ z = 0
    · have h3 (a : Fin 3) : c a.succ = 0 := congrFun h2.1 a
      have h4 : g.form ((x, w), 0) = 0 := by simpa using g.form_smul (x, w) 0 0
      have h5 : c 0 ≠ 0 := fun h0 => hc.elim (fun hc => hc (funext (Fin.cases h0 h3))) (· h2.2)
      have h6 : liftVector x c z = (c 0, 0) := by simp [liftVector, h3, h2.2]
      rw [h6]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h5) h4.ge
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (g.form_pos _ _ h1 (not_and_or.1 h2))

include hO hS hG in
/-- **The equation of the link**: where the surface and the metric are products, this is the equation
on whose double cover the metric is smooth. -/
theorem IsCoverMetric.isConformalAt_of_product {U : Set (ℝ × ℍ[ℝ])} {ξ : ℝ → ℍ[ℝ] → ℂ}
    {Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ} (hQ : IsCoverMetric G U ξ Q)
    (hξ : IsSurfaceFunctionOn S U ξ) {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : (p.1, toQuaternion p.2) ∈ O) (hq : (p.1, toQuaternion p.2) ∈ U) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (onCylinder ξ) (fun q => ζ.toFun (toQuaternion q.2)) p :=
  (isCoverMetric_of_product hG).isConformalAt hQ (isSurfaceFunctionOn_of_product hO hS)
    (isSurfaceFunctionOn_inter hξ) hp hq

include hO hS hG in
/-- The orbifold of a metric has the equation of the link where the surface and the metric are
products. -/
theorem IsStructureOf.isConformalAt (hD : IsStructureOf D S G)
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : (p.1, toQuaternion p.2) ∈ O)
    {k : D.Index} (hk : p ∈ D.source k) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k) (fun q => ζ.toFun (toQuaternion q.2)) p := by
  obtain ⟨U, ξ, Q, hq, hξ, hQ, he⟩ := hD.exists_isCoverMetric hk
  exact IsConformalAt.congr (hQ.isConformalAt_of_product hO hS hG hξ hp hq) he .rfl

end

/-- **Collars of the orbifold of a metric** on which the metric is a product are cylinders over the
three-sphere with cone angle `π` along a link. -/
theorem IsStructureOf.isLocalDiffeomorphAt (hD : IsStructureOf D S G) (hs : IsOpen s)
    (h : IsProductOver s S G g) {a : ℝ} {p : ℝ × ConeSphere ζ} (hp : a + p.1 ∈ s) :
    OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun q : ℝ × ConeSphere ζ => (a + q.1, (toConeSphere ζ).symm q.2)) p := by
  obtain ⟨l, hl⟩ := D.exists_mem_source (a + p.1, (toConeSphere ζ).symm p.2)
  let ψ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
    { toFun := fun q => (a + q.1, q.2)
      invFun := fun q => (-a + q.1, q.2)
      left_inv := fun q => Prod.ext (neg_add_cancel_left _ _) rfl
      right_inv := fun q => Prod.ext (add_neg_cancel_left _ _) rfl
      contMDiff_toFun := (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd }
  have h1 := hD.isConformalAt (hs.prod isOpen_univ) (fun ht => h.mem_iff ht.1)
    (fun ht => h.gram_eq ht.1) (p := (a + p.1, (toConeSphere ζ).symm p.2)) ⟨hp, mem_univ _⟩ hl
  have h2 := IsConformalAt.comp (x := (p.1, (toConeSphere ζ).symm p.2)) ψ.contMDiff h1
  exact ConeManifold.isLocalDiffeomorphAt_coneSphere (ψ.isLocalDiffeomorph _) hl h2

end FurtherProofs.Orbifold
