/-
The first Betti number of a twisted product of a surface and the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Similar
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Betti numbers of products

The fundamental group of the product of a closed surface of genus `g` and the circle has `2 g + 1`
generators with dual maps to the integers, so this is the first Betti number.

## Main results

* `InstantonKnot.finrank_abelianization`: generators with dual maps.
* `InstantonKnot.finrank_integralH1_prod_circle`: the product.
* `InstantonKnot.Marked.IsTwistedProduct.betti_eq`: twisted products.
-/

open FundamentalGroup StatementNotions.NullType
open FurtherProofs.PropertyP (exists_form_expo_eq nonempty_fundamentalGroup_mulEquiv)
open scoped Manifold ContDiff
open AlgebraicTopology Set SingularHomology Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The rank of the abelianisation of a group with generators that have dual maps to the
integers. -/
theorem finrank_abelianization {D ι : Type*} [Group D] [Fintype ι] [DecidableEq ι] {x : ι → D}
    (hx : Subgroup.closure (range x) = ⊤) {d : ι → D →* Multiplicative ℤ}
    (hd : ∀ i j, (d i (x j)).toAdd = Pi.single (M := fun _ => ℤ) j 1 i) :
    finrank ℤ (Additive (Abelianization D)) = Fintype.card ι := by
  let e (i : ι) : Additive (Abelianization D) := .ofMul (.of (x i))
  have h1 : ⊤ ≤ Submodule.span ℤ (range e) := fun y _ => by
    have h2 : Subgroup.closure (range x) ≤
        (AddSubgroup.toSubgroup' (Submodule.span ℤ (range e)).toAddSubgroup).comap
          Abelianization.of := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    induction y using Additive.rec with | ofMul y =>
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact h2 (hx ▸ Subgroup.mem_top y)
  have h2 : LinearIndependent ℤ e := by
    let Φ : Additive (Abelianization D) →ₗ[ℤ] ι → ℤ := LinearMap.pi fun i =>
      (MonoidHom.toAdditiveLeft (Abelianization.lift (d i))).toIntLinearMap
    refine LinearIndependent.of_comp Φ ?_
    rw [show Φ ∘ e = fun k => Pi.single k 1 from funext fun k => funext fun i => hd i k]
    exact Pi.linearIndependent_single_one ι ℤ
  rw [Module.finrank_eq_card_basis (Module.Basis.mk h2 h1)]

/-- The first Betti number of the product of a closed surface and the circle. -/
theorem finrank_integralH1_prod_circle {S : Type} [TopologicalSpace S] {n : ℕ}
    (hS : Surface.IsOfType S n 0 0) : finrank ℤ (integralH1 (S × Circle)) = 2 * n + 1 := by
  have := hS.pathConnectedSpace
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS s
  let Q := PresentedGroup {Surface.surfaceRelator n}
  let F : FundamentalGroup (S × Circle) (s, 1) ≃* Q × Multiplicative ℤ :=
    (prodMulEquiv s 1).trans (E.prodCongr (Circle.fundamentalGroupEquiv 1))
  have hd (p : Fin n ⊕ Fin n) : ∃ d : Q →* Multiplicative ℤ, ∀ q,
      d (.of q) = .ofAdd (Pi.single (M := fun _ => ℤ) q 1 p) := by
    obtain ⟨v, hv⟩ := exists_form_expo_eq
      (FreeGroup.lift fun q => .ofAdd (Pi.single (M := fun _ => ℤ) q 1 p))
    refine ⟨PresentedGroup.toGroup (f := fun q => .ofAdd (Pi.single (M := fun _ => ℤ) q 1 p)) ?_,
      fun q => PresentedGroup.toGroup.of _⟩
    rintro _ rfl
    refine Multiplicative.toAdd.injective ((hv _).trans ?_)
    rw [StableMappingClass.expo_surfaceRelator, map_zero, toAdd_one]
  choose d hd using hd
  let x : Option (Fin n ⊕ Fin n) → Q × Multiplicative ℤ := fun i => i.elim (1, .ofAdd 1)
    fun p => (.of p, 1)
  have hx : Subgroup.closure (range x) = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun ⟨q, m⟩ => ?_
    have h1 : (q, (1 : Multiplicative ℤ)) ∈ Subgroup.closure (range x) := by
      have h2 : Subgroup.closure (range PresentedGroup.of) ≤
          (Subgroup.closure (range x)).comap (.inl Q (Multiplicative ℤ)) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨p, rfl⟩
        exact Subgroup.subset_closure ⟨some p, rfl⟩
      exact h2 (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top q)
    have h2 : ((1 : Q), m) ∈ Subgroup.closure (range x) := by
      have h3 := zpow_mem (Subgroup.subset_closure (k := range x) ⟨none, rfl⟩) m.toAdd
      simpa [x, Prod.pow_mk, ← ofAdd_zsmul] using h3
    simpa using mul_mem h1 h2
  have h1 := finrank_abelianization hx (d := fun i => i.elim (.snd _ _) fun p =>
    (d p).comp (.fst _ _)) fun i j => by
      cases i <;> cases j <;> simp [x, hd, Pi.single_apply]
  rw [← (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ)
      (s, (1 : Circle))).toIntLinearEquiv.finrank_eq,
    (MulEquiv.toAdditive F.abelianizationCongr).toIntLinearEquiv.finrank_eq, h1,
    Fintype.card_option, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- **The first Betti number of a twisted product.** -/
theorem Marked.IsTwistedProduct.betti_eq {A : Marked} {g : ℕ} (hA : A.IsTwistedProduct g) :
    0 < g ∧ A.betti = 2 * g + 1 := by
  obtain ⟨S, _, _, _, _, _, o, F, a, hS, -, -, ⟨c, hc⟩, -⟩ := hA.exists_diffeomorph
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ?_⟩
  · obtain ⟨h1, -, h2⟩ := hS.finrank_H1
    have h3 := h2 rfl
    rw [h0, mul_zero] at h3
    obtain ⟨n, hn, h4⟩ := (Module.finrank_eq_zero_iff.1 h3) c
    have h5 := congrArg a h4
    rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero, or_iff_right hn] at h5
    rw [h5] at hc
    exact absurd hc (by decide)
  · exact (singularHomologyCongr ℤ F.toHomeomorph 1).symm.finrank_eq.trans
      (finrank_integralH1_prod_circle hS)

end FurtherProofs.InstantonKnot
