/-
The twisted product of two circles and an interval as a mapping torus.
-/
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.ExceptionalList

/-!
# The twisted product as a mapping torus

The quotient of the torus times the interval by the involution `(z, w, t) ↦ (z⁻¹, -w, 1 - t)` is
the mapping torus of `(z, t) ↦ (z⁻¹, 1 - t)`: the second circle is gone round half way.  This
diffeomorphism of the annulus preserves orientation, so the quotient is an orientable manifold.

## Main results

* `MappingTorusB.isOrientableManifold`: the mapping torus of an orientation-preserving
  diffeomorphism of a surface with boundary is an orientable manifold.
* `FurtherTheory.IsExceptionalManifold.isPresentation_twistedInterval`: the twisted product is the
  twisted thickening of the mapping torus of the inversion of the circle.
* `FurtherTheory.IsExceptionalManifold.isOrientableManifold_twistedInterval`: it is orientable.
* `FurtherTheory.IsExceptionalManifold.boundary_twistedInterval`: its boundary is a torus.
-/

open Manifold Manifold3
open scoped Manifold ContDiff

/-- The mapping torus of an orientation-preserving diffeomorphism of a surface with boundary is an
orientable manifold. -/
theorem MappingTorusB.isOrientableManifold {A : Type*} [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] [ChartedSpace (EuclideanHalfSpace 2) A] [IsManifold (𝓡∂ 2) ∞ A]
    {o : Orientation (𝓡∂ 2) A} {f : A ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ A} (hf : o.Preserves o f) :
    IsOrientableManifold (MappingTorusB f.toHomeomorph) := by
  obtain ⟨oM, -⟩ := existsUnique_orientation o f hf
    ((Module.Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (Module.finrank_self ℝ).symm)).orientation
  obtain ⟨e, he⟩ : ∃ e : Fin 2 ⊕ Fin 1 ≃ Fin 3, e (Sum.inl 0) = 0 := ⟨finSumFinEquiv, rfl⟩
  let D := HalfSpaceProdRealOverHalfSpace.diffeomorph e he (MappingTorusB f.toHomeomorph) ∞
  have := D.toHomeomorph.symm.isEmbedding.t2Space
  have := D.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact (IsOrientableManifold.of_isOrientable
    ((isOrientable_congr_diffeomorph (by simp) D).1 ⟨oM⟩)).of_homeomorph D.toHomeomorph.symm

namespace FurtherTheory.IsExceptionalManifold

/-- The quotient map onto the twisted product is open. -/
theorem isOpenMap_twistedInterval : IsOpenMap (Quotient.mk twistedInterval) := by
  intro U hU
  have hσ : Continuous fun x : (Circle × Circle) × unitInterval =>
      ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2) := by fun_prop
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  convert hU.union (hU.preimage hσ) using 1
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases Quotient.exact h with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr (by simpa using hy)
  · rintro (h | h)
    · exact ⟨x, h, rfl⟩
    · exact ⟨_, h, Quotient.sound (Or.inr (by simp))⟩

/-- The twisted product as a mapping torus: half a turn of the second circle inverts the first one
and reflects the interval. -/
theorem isPresentation_twistedInterval :
    MappingTorusB.IsPresentation (MappingTorusB.twist circleInversion).toHomeomorph
      fun a => Quotient.mk twistedInterval ((a.1.1, Circle.exp (Real.pi * a.2)), a.1.2) := by
  set f := (MappingTorusB.twist circleInversion).toHomeomorph
  have hf : ∀ x, f x = (x.1⁻¹, unitInterval.symm x.2) := fun x => rfl
  have hf2 : ∀ k : ℤ, f ^ (2 * k) = 1 := fun k => by
    have : f * f = 1 := Homeomorph.ext fun x => by
      rw [Homeomorph.mul_apply, hf, hf, inv_inv, unitInterval.symm_symm]
      rfl
    rw [zpow_mul, zpow_two, this, one_zpow]
  have hexp : ∀ s t : ℝ, Circle.exp (Real.pi * s) = Circle.exp (Real.pi * t) ↔
      ∃ k : ℤ, s = t + 2 * k := fun s t =>
    Circle.exp_eq_exp.trans (exists_congr fun k =>
      ⟨fun h => mul_left_cancel₀ Real.pi_ne_zero (h.trans (by ring)), fun h => by rw [h]; ring⟩)
  have hpi : ∀ t, Circle.exp (Real.pi * (t + 1)) = -Circle.exp (Real.pi * t) := fun t => by
    have h : Circle.exp Real.pi = -1 := Circle.ext (by simp)
    rw [mul_add, Circle.exp_add, mul_one, h, mul_neg, mul_one]
  have hopen : IsOpenMap fun t : ℝ => Circle.exp (Real.pi * t) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ _ Real.pi_ne_zero).isOpenMap
  refine .of_isOpenMap (continuous_quotient_mk'.comp (by fun_prop)) ?_ ?_ ?_
  · refine isOpenMap_twistedInterval.comp ?_
    exact (((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
      (Homeomorph.prodComm _ _))).trans (Homeomorph.prodAssoc _ _ _).symm).isOpenMap.comp
        (IsOpenMap.id.prodMap hopen)
  · refine Quotient.ind fun x => ?_
    obtain ⟨t, ht⟩ := Circle.exp_surjective x.1.2
    refine ⟨((x.1.1, x.2), t / Real.pi), ?_⟩
    simp only
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, ht]
  · rintro ⟨⟨z, u⟩, s⟩ ⟨⟨w, v⟩, t⟩
    rw [Quotient.eq, MappingTorusB.sameOrbit_iff]
    constructor
    · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨⟨rfl, h⟩, rfl⟩ := h
      · obtain ⟨k, rfl⟩ := (hexp _ _).1 h
        exact ⟨2 * k, by rw [hf2]; push_cast; rfl⟩
      · rw [← hpi] at h
        obtain ⟨k, rfl⟩ := (hexp _ _).1 h
        refine ⟨2 * k + 1, ?_⟩
        rw [zpow_add_one, hf2, one_mul, hf]
        push_cast
        rw [add_right_comm, add_assoc]
    · rintro ⟨n, h⟩
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [hf2] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (w = z ∧ v = u) ∧ t = s + (2 * k : ℤ) := by simpa using h
        exact Or.inl (Prod.ext (Prod.ext rfl ((hexp _ _).2 ⟨k, by push_cast; rfl⟩)) rfl)
      · rw [zpow_add_one, hf2, one_mul, hf] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        refine Or.inr (Prod.ext (Prod.ext rfl (Eq.trans ?_ (hpi s))) rfl)
        exact (hexp _ _).2 ⟨k, by push_cast; ring⟩

/-- The twisted product is an orientable manifold: the diffeomorphism `(z, t) ↦ (z⁻¹, 1 - t)` of the
annulus preserves orientation. -/
theorem isOrientableManifold_twistedInterval :
    IsOrientableManifold (Quotient twistedInterval) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 1 ≃ Fin 2, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm _ _).trans finSumFinEquiv, rfl⟩
  let D := EuclideanProdOverHalfSpace.diffeomorph e he (Circle × unitInterval) ∞
  obtain ⟨oA, hD, -⟩ := Orientation.existsUnique_preserves_diffeomorph (by simp)
    (Surface.circleOrientation.prod (Orientation.icc 0 1)) D
  exact (MappingTorusB.isOrientableManifold ((hD.diffeomorph_symm.diffeomorph_trans
    (MappingTorusB.preserves_twist KleinThickening.reverses_circleInversion)).diffeomorph_trans
      hD)).of_homeomorph
    ((MappingTorusB.isPresentation_mk _).homeomorph isPresentation_twistedInterval)

/-- The boundary of the twisted product is the torus at the end `0` of the interval, with which the
involution identifies that at the end `1`. -/
theorem boundary_twistedInterval : TopManifold.boundary 3 (Quotient twistedInterval) =
    Quotient.mk twistedInterval '' (Set.univ ×ˢ {0}) := by
  refine Set.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  let U : Set ((Circle × Circle) × unitInterval) := {y | 0 < ((y.1.2 / x.1.2 : Circle) : ℂ).re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hq : Topology.IsOpenEmbedding fun y : U => Quotient.mk twistedInterval y := by
    refine .of_continuous_injective_isOpenMap
      (continuous_quotient_mk'.comp continuous_subtype_val) ?_
      (isOpenMap_twistedInterval.comp hU.isOpenMap_subtype_val)
    rintro ⟨y, hy⟩ ⟨z, hz⟩ h
    rcases Quotient.exact h with rfl | rfl
    · rfl
    · exfalso
      simp only [U, Set.mem_ofPred_eq, neg_div, Circle.coe_neg, Complex.neg_re] at hy hz
      linarith
  have hx : x ∈ U := by
    simp only [U, Set.mem_ofPred_eq, div_self', Circle.coe_one, Complex.one_re, zero_lt_one]
  refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hq ⟨x, hx⟩).trans ?_
  rw [TopManifold.boundary_subtype_of_isOpen hU, TopManifold.boundary_torus_prod_unitInterval]
  constructor
  · rintro (h | h)
    · exact ⟨x, ⟨Set.mem_univ _, h⟩, rfl⟩
    · refine ⟨_, ⟨Set.mem_univ _, ?_⟩, (Quotient.sound (Or.inr rfl)).symm⟩
      rw [Set.mem_singleton_iff, show x.2 = 1 from h, unitInterval.symm_one]
  · rintro ⟨z, ⟨-, hz⟩, h⟩
    rcases Quotient.exact h with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (by rw [show z.2 = 0 from hz, unitInterval.symm_zero])

end FurtherTheory.IsExceptionalManifold
