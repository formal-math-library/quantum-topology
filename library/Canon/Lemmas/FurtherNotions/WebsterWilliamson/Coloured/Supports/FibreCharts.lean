import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedRings
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EntryEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.StrictProducts

/-!
# Fibre products with closed subschemes of charts

Let the fibre products of a map of quotient stacks with the charts of the target be products with
smooth schemes. Then a cocycle on a fibre product that becomes a coboundary over a closed substack
of the target is a coboundary over an étale neighbourhood of each point of the closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.HasSmoothFibres adj`: the fibre products are products
  with smooth schemes.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.exists_isEtale_map_eq_zero`: degree zero.
* `WebsterWilliamson.QuotientStack.Equations.exists_isEtale_d_eq`: positive degrees.
-/

open CategoryTheory TensorProduct StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace WebsterWilliamson.QuotientStack

namespace Equations

open Chart

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (E : Equations S)

/-- The restriction of functions to the closed subscheme of a chart. -/
abbrev closedHomApp (p : Chart S F) :
    p.locusRing ∅ →ₐ[k] ((E.closedChart F).obj p).locusRing ∅ := (E.closedHom F).locusAlgHom p

end

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {v : Chart T F ⥤ Chart S F}
  (adj : chartMap hφ ⊣ v) (E : Equations T)

/-- The fibre products with the charts are products with smooth schemes. -/
def HasSmoothFibres : Prop :=
  ∀ q : Chart T F, ∃ (P : Type) (_ : CommRing P) (_ : Algebra F P) (_ : Algebra.Smooth F P)
    (e : q.ring ⊗[F] P ≃+* (v.obj q).ring), ∀ a, e (a ⊗ₜ 1) = (adj.counit.app q).algHom a

variable {adj}

/-- The homomorphisms between the functions on the fibre products with a chart and with its étale
neighbourhoods, and on their closed subschemes. -/
theorem exists_fibreMaps (h : HasSmoothFibres adj) (q : Chart T F) :
    ∃ (_ : Algebra q.ring ((v.obj q).locusRing ∅))
      (_ : IsScalarTower k q.ring ((v.obj q).locusRing ∅)) (P : Type) (_ : CommRing P)
      (_ : Algebra F P) (_ : Algebra.Smooth F P)
      (_ : q.ring ⊗[F] P ≃ₐ[q.ring] (v.obj q).locusRing ∅)
      (ν : (((E.comap φ).closedChart F).obj (v.obj q)).locusRing ∅ →ₐ[k]
        (v.obj q).locusRing ∅ ⊗[q.ring] (q.ring ⧸ E.ideal q.point)),
      ν.comp ((E.comap φ).closedHomApp (v.obj q)) = includeLeft ∧
      ∀ (B : Type) [CommRing B] [Algebra q.ring B] [Algebra.Etale q.ring B],
        ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
          Set.range (PrimeSpectrum.comap (algebraMap q.ring B)) ⊆
            Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
          ∃ (_ : Algebra q.ring ((v.obj q').locusRing ∅))
            (_ : IsScalarTower k q.ring ((v.obj q').locusRing ∅))
            (_ : Algebra q.ring ((((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅))
            (_ : IsScalarTower k q.ring
              ((((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅))
            (_ : B →ₐ[q.ring] (v.obj q').locusRing ∅)
            (β : (v.obj q).locusRing ∅ →ₐ[q.ring] (v.obj q').locusRing ∅)
            (γ : (v.obj q').locusRing ∅ →ₐ[q.ring]
              (((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅)
            (α : q.ring ⧸ E.ideal q.point →ₐ[q.ring]
              (((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅),
            β.restrictScalars k = Chart.locusAlgHom ∅ (v.map g) ∧
            γ.restrictScalars k = (E.comap φ).closedHomApp (v.obj q') ∧
            ((Algebra.TensorProduct.productMap (γ.comp β) α).restrictScalars k).comp ν =
              Chart.locusAlgHom ∅ (((E.comap φ).closedChart F).map (v.map g)) := by
  obtain ⟨P, _, _, _, e, he⟩ := h q
  let c (q : Chart T F) : q.ring →ₐ[k] (v.obj q).ring := (adj.counit.app q).algHom
  let : Algebra q.ring ((v.obj q).locusRing ∅) :=
    ((Ideal.Quotient.mk _).comp (c q).toRingHom).toAlgebra
  have hB : IsScalarTower k q.ring ((v.obj q).locusRing ∅) :=
    .of_algebraMap_eq fun a ↦ congrArg (Ideal.Quotient.mk _) ((c q).commutes a).symm
  let e' : q.ring ⊗[F] P ≃ₐ[q.ring] (v.obj q).locusRing ∅ :=
    AlgEquiv.ofRingEquiv (f := e.trans (v.obj q).emptyEquiv.toRingEquiv) fun a ↦
      congrArg (Ideal.Quotient.mk _) (he a)
  let π : (v.obj q).ring →ₐ[k] (v.obj q).locusRing ∅ := Ideal.Quotient.mkₐ k _
  have hE (q : Chart T F) {a : q.ring} (ha : a ∈ E.ideal q.point) :
      c q a ∈ (E.comap φ).ideal (v.obj q).point :=
    (E.map_ideal_point (adj.counit.app q)).le (Ideal.mem_map_of_mem _ ha)
  let ν : (((E.comap φ).closedChart F).obj (v.obj q)).locusRing ∅ →ₐ[k]
      (v.obj q).locusRing ∅ ⊗[q.ring] (q.ring ⧸ E.ideal q.point) :=
    Ideal.Quotient.liftₐ _ (Ideal.Quotient.liftₐ _ (includeLeft.comp π) fun a ha ↦ by
      refine (Ideal.map_le_iff_le_comap (f := c q) (K := RingHom.ker (includeLeft.comp π))).2
        (fun b hb ↦ ?_) ((E.map_ideal_point (adj.counit.app q)).ge ha)
      refine (Algebra.TensorProduct.tmul_one_eq_one_tmul b).trans ?_
      exact (congrArg (1 ⊗ₜ[q.ring] ·) (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans
        (tmul_zero ..))
        fun a ha ↦ (congrArg _ ((locusIdeal_empty _).le ha)).trans (map_zero _)
  refine ⟨_, hB, P, _, _, inferInstance, e', ν, ?_, fun B _ _ _ ↦ ?_⟩
  · exact Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a ↦ rfl)
  · let q' := q.ofEtale B
    let g : q' ⟶ q := q.ofEtaleMap B
    let i : q.ring →+* (v.obj q').locusRing ∅ :=
      (Ideal.Quotient.mk _).comp ((c q').toRingHom.comp g.algHom.toRingHom)
    let : Algebra q.ring ((v.obj q').locusRing ∅) := i.toAlgebra
    have h₁ : IsScalarTower k q.ring ((v.obj q').locusRing ∅) := .of_algebraMap_eq fun a ↦
      congrArg (Ideal.Quotient.mk _) (((c q').comp g.algHom).commutes a).symm
    let : Algebra q.ring ((((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅) :=
      (((E.comap φ).closedHomApp (v.obj q')).toRingHom.comp i).toAlgebra
    have h₂ : IsScalarTower k q.ring
      ((((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅) := .of_algebraMap_eq fun a ↦
        (((E.comap φ).closedHomApp (v.obj q')).comp
          ((Ideal.Quotient.mkₐ k _).comp ((c q').comp g.algHom))).commutes a |>.symm
    let β : (v.obj q).locusRing ∅ →ₐ[q.ring] (v.obj q').locusRing ∅ :=
      { (Chart.locusAlgHom ∅ (v.map g)).toRingHom with
        commutes' := fun a ↦
          congrArg (Ideal.Quotient.mk _) congr(($(adj.counit.naturality g)).algHom a) }
    let γ : (v.obj q').locusRing ∅ →ₐ[q.ring]
        (((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅ :=
      { ((E.comap φ).closedHomApp (v.obj q')).toRingHom with commutes' := fun a ↦ rfl }
    let π' : (((E.comap φ).closedChart F).obj (v.obj q')).ring →ₐ[k]
      (((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅ := Ideal.Quotient.mkₐ k _
    let α : q.ring ⧸ E.ideal q.point →ₐ[q.ring]
        (((E.comap φ).closedChart F).obj (v.obj q')).locusRing ∅ :=
      Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) fun a ha ↦
        (congrArg π' (Ideal.Quotient.eq_zero_iff_mem.2 (hE q'
          ((E.map_ideal_point g).le (Ideal.mem_map_of_mem g.algHom ha))))).trans (map_zero π')
    refine ⟨q', g, q.isEtale_ofEtaleMap B, subset_rfl, _, h₁, _, h₂,
      { (Ideal.Quotient.mk _).comp (c q').toRingHom with commutes' := fun a ↦ rfl },
      β, γ, α, rfl, rfl, ?_⟩
    refine Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun b ↦ ?_))
    have h := Algebra.TensorProduct.productMap_apply_tmul (γ.comp β) α (π b) 1
    rw [map_one, mul_one] at h
    exact h

variable [IsAlgClosed F] (J : UnitsResolution k) {N : ℕ} (hN : (N : F) ≠ 0)

include hN

/-- A cocycle of degree zero on a fibre product that vanishes on a closed substack vanishes over an
étale neighbourhood of each of its points. -/
theorem exists_isEtale_map_eq_zero (h : HasSmoothFibres adj) {q : Chart T F}
    {p : PrimeSpectrum q.ring} (hp : E.ideal q.point ≤ p.asIdeal)
    {x : J.obj 0 ((v.obj q).locusRing ∅)} (hNx : N • x = 0) (hx : J.d 0 _ x = 0)
    (hxE : J.map 0 ((E.comap φ).closedHomApp (v.obj q)) x = 0) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      p ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        J.map 0 (Chart.locusAlgHom ∅ (v.map g)) x = 0 := by
  obtain ⟨_, _, P, _, _, _, e, ν, hν, H⟩ := E.exists_fibreMaps h q
  obtain ⟨B, _, _, _, hB, hx'⟩ := J.exists_etale_map_eq_zero hN e (A := q.ring ⧸ E.ideal q.point)
    Ideal.Quotient.mk_surjective (p := p) (fun a ha ↦ hp (Ideal.Quotient.eq_zero_iff_mem.1 ha)) hNx
    hx (by rw [← hν, J.map_comp, hxE, map_zero])
  obtain ⟨q', g, hg, hBg, _, _, _, _, μ, β, γ, α, hβ, -⟩ := H B
  exact ⟨q', g, hg, hBg hB, hβ ▸ hx' _ μ β⟩

/-- A cocycle on a fibre product that becomes a coboundary on a closed substack is a coboundary over
an étale neighbourhood of each of its points. -/
theorem exists_isEtale_d_eq (h : HasSmoothFibres adj) {q : Chart T F}
    {p : PrimeSpectrum q.ring} (hp : E.ideal q.point ≤ p.asIdeal) {n : ℕ}
    {x : J.obj (n + 1) ((v.obj q).locusRing ∅)}
    {y : J.obj n ((((E.comap φ).closedChart F).obj (v.obj q)).locusRing ∅)} (hNx : N • x = 0)
    (hx : J.d _ _ x = 0) (hNy : N • y = 0)
    (hxy : J.map _ ((E.comap φ).closedHomApp (v.obj q)) x = J.d _ _ y) :
    ∃ (q' : Chart T F) (g : q' ⟶ q), IsEtale g ∧
      p ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧
        ∃ w : J.obj n ((v.obj q').locusRing ∅), N • w = 0 ∧
          J.d _ _ w = J.map _ (Chart.locusAlgHom ∅ (v.map g)) x ∧ J.IsTorsionBoundary N n
            (J.map n ((E.comap φ).closedHomApp (v.obj q')) w -
              J.map n (Chart.locusAlgHom ∅ (((E.comap φ).closedChart F).map (v.map g))) y) := by
  obtain ⟨_, _, P, _, _, _, e, ν, hν, H⟩ := E.exists_fibreMaps h q
  obtain ⟨B, _, _, _, hB, hx'⟩ := J.exists_etale_map_d_eq hN e (A := q.ring ⧸ E.ideal q.point)
    Ideal.Quotient.mk_surjective (p := p) (fun a ha ↦ hp (Ideal.Quotient.eq_zero_iff_mem.1 ha)) hNx
    hx (y := J.map n ν y) (by rw [← map_nsmul, hNy, map_zero])
    (by rw [← hν, J.map_comp, hxy, J.d_map])
  obtain ⟨q', g, hg, hBg, _, _, _, _, μ, β, γ, α, hβ, hγ, hα⟩ := H B
  obtain ⟨w, hNw, hw, hwy⟩ := hx' _ _ μ β γ α
  refine ⟨q', g, hg, hBg hB, w, hNw, hβ ▸ hw, ?_⟩
  rwa [hγ, ← J.map_comp, hα] at hwy

end Equations

end WebsterWilliamson.QuotientStack
