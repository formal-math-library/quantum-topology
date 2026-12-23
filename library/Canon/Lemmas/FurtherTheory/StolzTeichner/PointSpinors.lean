import Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartModel
import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleSpinors

/-!
# Spinors on surfaces over the point

A chart of a super Euclidean surface over the point identifies its domain with an open piece of the
plane, on which the spinors are the functions `f θ`, with smooth complex functions `f`.

## Main results

* `FurtherTheory.PlaneChart.IsOpenEmbedding.exists_pointModel`: the identification.
* `FurtherTheory.CSManifold.HasCoefficient.pullback_apply`: the coefficient of a spinor in it.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold
open Supermanifold (openImage)

/-- With one generator `θ`, the product of an element with `θ` is that of its scalar part. -/
theorem mul_ι_eq_smul (a : ExteriorAlgebra ℂ (Fin 1 → ℂ)) (v : Fin 1 → ℂ) :
    a * ExteriorAlgebra.ι ℂ v = ExteriorAlgebra.algebraMapInv a • ExteriorAlgebra.ι ℂ v := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.smul_def]; rfl
  | ι w =>
    have h : ∀ u : Fin 1 → ℂ, u = u 0 • Pi.single 0 1 := fun u =>
      funext fun i => by simp [Subsingleton.elim i 0]
    have h₀ : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ w) = 0 :=
      ExteriorAlgebra.lift_ι_apply ..
    rw [h₀, zero_smul, h w, h v, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, mul_smul_comm, ha, smul_smul, mul_comm]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, add_smul]

variable {S M : CSManifold.{0}} {D : Opens (EuclideanSpace ℝ (Fin 0) × ℂ)}

/-- Over a point a chart identifies its domain with an open piece of the plane. -/
theorem PlaneChart.IsOpenEmbedding.exists_pointModel (hS : S.IsPoint) {p : Hom M S}
    {c : PlaneChart M} (hc : c.IsOpenEmbedding p) :
    ∃ (D : Opens (EuclideanSpace ℝ (Fin 0) × ℂ)) (g : Hom (planeDomain 0 D) M),
      g.IsIsoOnto c.domain ∧ c.coords.pullback g = (standardPoint 0 D).restrict le_top := by
  obtain ⟨h₀, h₁, ⟨_⟩⟩ := hS
  have h := S.locallyTrivial default
  rw [h₀, h₁] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨D, -, g, hg, -, hz⟩ := hc.exists_model t
  have e : c.domain ⊓ Opens.comap p.toContinuousMap t.domain = c.domain :=
    inf_eq_left.2 fun y _ => show p y ∈ t.domain from (Unique.eq_default (p y)).symm ▸ ht
  exact ⟨D, g, e ▸ hg, hz⟩

/-- The value of a spinor in the local model is the product of its coefficient with `θ`. -/
theorem CSManifold.HasCoefficient.pullback_apply {c : PlaneChart M} {g : Hom (planeDomain 0 D) M}
    (hg : c.coords.pullback g = (standardPoint 0 D).restrict le_top) {U : Opens M.space}
    {a : M.functions U} {x : joinOpens D} {r : ℂ} (hx : g x ∈ U)
    (h : HasCoefficient a c.coords.θ (g x) r) :
    (g.pullback U a).1 ⟨x.1, x, hx, rfl⟩ = r • ExteriorAlgebra.ι ℂ (Pi.single (Fin.last 0) 1) := by
  obtain ⟨W, hW, hW', f, hxW, hf, e⟩ := h.pullback (M := planeDomain 0 D) g
  have hθ : g.pullback c.domain c.coords.θ = (planeDomain 0 D).restrict le_top
      (oddCoord (Fin.last 0)) := congrArg PlanePoint.θ hg
  have h₁ := congrFun (congrArg Subtype.val e) ⟨x.1, x, hxW, rfl⟩
  have h₂ := (hasValue_superDomain_iff hxW).1 hf
  rw [hθ] at h₁
  refine h₁.trans ((mul_ι_eq_smul _ _).trans ?_)
  exact congrArg (· • _) h₂

theorem ι_single_ne_zero :
    (ExteriorAlgebra.ι ℂ (Pi.single (Fin.last 0) 1 : Fin 1 → ℂ)) ≠ 0 := fun h =>
  one_ne_zero (Pi.single_eq_zero_iff.1 ((ExteriorAlgebra.ι_eq_zero_iff _).1 h))

section Charts

variable {Y : EuclideanFamily S} {c : PlaneChart Y.total} {U : Opens Y.total.space}
  {a : Y.total.functions U}

/-- The coefficient of a spinor in a chart is unique. -/
theorem EuclideanFamily.coefficient_unique (hS : S.IsPoint) (hc : c ∈ Y.atlas) {y : Y.total.space}
    {r r' : ℂ} (h : HasCoefficient a c.coords.θ y r) (h' : HasCoefficient a c.coords.θ y r') :
    r = r' := by
  obtain ⟨D, g, hg, hgc⟩ := (Y.isOpenEmbedding c hc).exists_pointModel hS
  have ⟨W, hU, hW, _, hy, _⟩ := h
  obtain ⟨x, rfl⟩ := hg.isOpenEmbedding.2.symm.subset (hW hy)
  exact smul_left_injective ℂ ι_single_ne_zero
    ((h.pullback_apply hgc (hU hy)).symm.trans (h'.pullback_apply hgc (hU hy)))

/-- A spinor with the coefficient zero at the points of an open set vanishes on this set. -/
theorem EuclideanFamily.restrict_eq_zero (hS : S.IsPoint) (hc : c ∈ Y.atlas)
    {W : Opens Y.total.space} (hW : W ≤ c.domain) (hU : W ≤ U)
    (h : ∀ y ∈ W, HasCoefficient a c.coords.θ y 0) : Y.total.restrict hU a = 0 := by
  obtain ⟨D, g, hg, hgc⟩ := (Y.isOpenEmbedding c hc).exists_pointModel hS
  refine (hg.bijective_pullback hW).1 ?_
  rw [map_zero, g.pullback_restrict]
  refine Subtype.ext (funext ?_)
  rintro ⟨_, x, hx, rfl⟩
  exact ((h (g x) hx).pullback_apply hgc (hU hx)).trans (zero_smul ℂ _)

end Charts

end FurtherTheory

end
