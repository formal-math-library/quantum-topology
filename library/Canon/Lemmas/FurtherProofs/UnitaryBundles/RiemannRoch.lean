/-
The constant in the formula of Riemann and Roch.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered
import Canon.Lemmas.RiemannSurface.NormalForm
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarIndependence

/-!
# Functions with poles and holomorphic forms

On a compact connected Riemann surface the functions allowed by a divisor of large degree have the
dimension that the degree and the number of holomorphic forms give.

## Main results

* `RiemannSurface.finrank_riemannRochSpace_sum`: functions with simple poles.
* `RiemannSurface.exists_forall_finrank_riemannRochSpace`: divisors of large degree.
-/

noncomputable section

open Filter Module Set StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} [Fintype ι] {p : ι → X}

/-- The orders of a function with simple poles. -/
theorem _root_.StableMappingClass.Moduli.polarFunctions.order_spec
    {F : X → ℂ} (hF : F ∈ polarFunctions (κ := Empty) Empty.elim p) :
    MeromorphicOn F univ ∧ (∀ j, ((-1 : ℤ) : WithTop ℤ) ≤ order F (p j)) ∧
      ∀ x ∉ range p, 0 ≤ order F x := by
  have h1 (x) (hx : x ∉ range p) := polarFunctions.analyticAt_comp_symm hF
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target ℂ x)
    (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  have h2 (j) : MeromorphicAt F (p j) ∧ ((-1 : ℤ) : WithTop ℤ) ≤ order F (p j) := by
    obtain ⟨a, g, hg, h⟩ := polarFunctions.exists_principalPart hF j
    refine UnitaryBundles.le_meromorphicOrderAt_iff_exists (n := 1).2
      ⟨fun s ↦ a + s * g (chartAt ℂ (p j) (p j) + s), ?_, ?_⟩
    · exact analyticAt_const.add (analyticAt_id.mul (hg.comp_of_eq (by fun_prop) (add_zero _)))
    · rw [← add_zero (chartAt ℂ (p j) (p j)), ← map_add_left_nhdsNE] at h
      filter_upwards [eventually_map.1 h, self_mem_nhdsWithin] with s hs hs0
      rw [hs, add_zero, add_sub_cancel_left, pow_one, smul_eq_mul, mul_add, mul_div_cancel₀ _ hs0]
  refine ⟨fun x _ ↦ ?_, fun j ↦ (h2 j).2, fun x hx ↦ (h1 x hx).meromorphicOrderAt_nonneg⟩
  by_cases hx : x ∈ range p
  · obtain ⟨j, rfl⟩ := hx
    exact (h2 j).1
  · exact (h1 x hx).meromorphicAt

/-- The functions with simple poles at given points. -/
theorem finrank_riemannRochSpace_sum (hp : Function.Injective p) :
    finrank ℂ (riemannRochSpace (∑ j, Finsupp.single (p j) (1 : ℤ))) =
      finrank ℂ (polarFunctions (κ := Empty) Empty.elim p) := by
  classical
  set D : X →₀ ℤ := ∑ j, Finsupp.single (p j) (1 : ℤ) with hD
  have hD1 (j) : D (p j) = 1 := by
    rw [hD, Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hi ↦
      Finsupp.single_eq_of_ne (hp.ne hi.symm)) (by simp), Finsupp.single_eq_same]
  have hD0 (x) (hx : x ∉ range p) : D x = 0 := by
    rw [hD, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne fun h ↦ hx ⟨i, h.symm⟩
  let T : polarFunctions (κ := Empty) Empty.elim p →ₗ[ℂ] Germ (codiscrete X) ℂ :=
    { toFun := fun f ↦ (f.1 : X → ℂ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun F hF ↦ by
    refine Subtype.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ range p
    · obtain ⟨j, rfl⟩ := hx
      exact F.2.2.1 j
    · refine apply_eq_zero_of_order_pos (F.2.1.mdifferentiableAt
        ((finite_range p).isClosed.isOpen_compl.mem_nhds hx)) ?_
      rw [order_congr (Germ.coe_eq.1 hF) x]
      exact (WithTop.coe_lt_top 0).trans_eq
        (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ ↦ rfl)).symm
  have hr : LinearMap.range T = riemannRochSpace D := by
    ext φ
    constructor
    · rintro ⟨F, rfl⟩
      obtain ⟨hm, h1, h2⟩ := polarFunctions.order_spec F.2
      refine (coe_mem_riemannRochSpace hm).2 fun x ↦ ?_
      by_cases hx : x ∈ range p
      · obtain ⟨j, rfl⟩ := hx
        rw [hD1]
        exact h1 j
      · rw [hD0 x hx]
        exact h2 x hx
    · intro hφ
      obtain ⟨f, rfl, hf, -⟩ := id hφ
      rw [coe_mem_riemannRochSpace hf] at hφ
      obtain ⟨g, hg, hgm, hgd⟩ := hf.exists_eventuallyEq
      choose L hL hL0 using fun j ↦ exists_residue (hgm (p j) trivial) (by
        have := hφ (p j)
        rwa [hD1, ← order_congr hg] at this)
      obtain ⟨h, -⟩ := indicator_mem_polarFunctions (p := p) (f := g) (a := L) (fun x hx ↦
        hgd x (by simpa [hD0 x hx] using hφ x)) hL
      refine ⟨⟨_, h⟩, Germ.coe_eq.2 ?_⟩
      filter_upwards [hg, compl_finite_mem_codiscreteWithin (finite_range p)] with x hx hx'
      exact (indicator_of_mem hx' g).trans hx
  rw [← hr, LinearMap.finrank_range_of_inj hT]

/-- **The dimension of the functions allowed by a divisor of large degree.** -/
theorem exists_forall_finrank_riemannRochSpace [CompactSpace X] [ConnectedSpace X] :
    ∃ c : ℤ, ∀ D : X →₀ ℤ, c ≤ D.degree → (finrank ℂ (riemannRochSpace D) : ℤ) =
      D.degree + (1 - finrank ℂ (holomorphicOneForms X)) := by
  obtain ⟨c, hc⟩ : ∃ c, HasSharpSeries X c := ⟨_, hasSharpSeries⟩
  have : Infinite X := not_finite_iff_infinite.1 fun _ ↦ by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨y, -, hy⟩ := exists_mem_connectedComponent_notMem (toFinite univ) x
    exact hy trivial
  let p : Fin c.toNat ↪ X := Fin.valEmbedding.trans (Infinite.natEmbedding X)
  have h1 := finrank_polarFunctions_eq_of_hasSharpSeries (node := (Empty.elim : Empty → X × X)) hc
    p.injective (fun q ↦ q.1.elim) (fun k ↦ k.elim) fun x ↦ by
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, ← image_univ,
        ncard_image_of_injective _ p.injective, ncard_univ, Nat.card_eq_fintype_card]
      simp
  have h2 : (∑ j, Finsupp.single (p j) (1 : ℤ)).degree = c.toNat := by simp
  refine ⟨c, fun D hD ↦ ?_⟩
  have h3 := finrank_riemannRochSpace_sub_degree hc (D := D)
    (D' := ∑ j, Finsupp.single (p j) (1 : ℤ)) (by omega) (by omega)
  rw [finrank_riemannRochSpace_sum p.injective, h2] at h3
  rw [Fintype.card_fin, Nat.card_unique, Fintype.card_empty] at h1
  omega

end RiemannSurface
