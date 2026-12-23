/-
The classes of the boundary that extend over a manifold, and the product on the boundary.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.Duality.Oriented.EndHalfDimension

/-!
# Classes of the boundary that extend

The boundary of a fundamental chain of an oriented three-manifold with an end is a cycle of the
surface at infinity.  A first class of this surface extends over the manifold if its products with
all classes that extend vanish on this cycle.

## Main results

* `UniversalPairing.exists_cycle_of_end`: the cycle.
-/

open Set Topology Module AlgebraicTopology AlgebraicTopology.End

namespace UniversalPairing

section Algebra

/-- **A class that extends after a change.**  Let `L` contain everything that is orthogonal to it
for an alternating form, and let `e` be self-adjoint.  An element `x` that is orthogonal to all
`y` in `L` with `e y` in `L` is in `L` up to the image of `e`. -/
theorem exists_add_mem_of_forall {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    {B : LinearMap.BilinForm K H} (hB : ∀ x y, B x y = -B y x) {L : Submodule K H}
    [FiniteDimensional K L] (hL : ∀ x, (∀ y ∈ L, B y x = 0) → x ∈ L) {e : H →ₗ[K] H}
    (he : ∀ x y, B (e x) y = B x (e y)) {x : H} (hx : ∀ y ∈ L, e y ∈ L → B y x = 0) :
    ∃ u, x + e u ∈ L := by
  let Φ : H →ₗ[K] Dual K L := (B.domRestrict L).flip.comp e
  let l : Dual K L := -(B.domRestrict L).flip x
  have hl : l ∈ LinearMap.range Φ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Φ),
      Submodule.mem_dualAnnihilator]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    have h1 : e y ∈ L := hL _ fun z _ => by
      rw [hB, he, neg_eq_zero]
      exact hy _ ⟨z, rfl⟩
    exact neg_eq_zero.2 (hx y y.2 h1)
  obtain ⟨u, hu⟩ := hl
  refine ⟨u, hL _ fun y hy => ?_⟩
  have h1 : B y (e u) = -B y x := LinearMap.congr_fun hu ⟨y, hy⟩
  rw [map_add, h1, add_neg_cancel]

end Algebra

section Form

variable {V : Type} [TopologicalSpace V]

/-- **The product of first classes on a cycle** is an alternating form, for which the product with a
locally constant function is self-adjoint. -/
theorem exists_bilinForm_of_cycle {ζ : singularChain V 2} (hζ : singularChainBoundary V 2 ζ = 0) :
    ∃ B : LinearMap.BilinForm ℚ (singularCohomologyB ℚ V ℚ 1),
      (∀ {φ ψ : singularCochain V ℚ 1} (hφ : φ ∈ singularCocyclesB ℚ V ℚ 1)
        (hψ : ψ ∈ singularCocyclesB ℚ V ℚ 1), B (cocycleClass hφ) (cocycleClass hψ) =
          Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 φ ψ) ζ) ∧
      (∀ x y, B x y = -B y x) ∧
      ∀ {μ : V → ℚ} (hμ : IsLocallyConstant μ)
        (e : singularCohomologyB ℚ V ℚ 1 →ₗ[ℚ] singularCohomologyB ℚ V ℚ 1),
        (∀ (φ : singularCochain V ℚ 1) (hφ : φ ∈ singularCocyclesB ℚ V ℚ 1),
          e (cocycleClass hφ) = cocycleClass (scaleCochain_mem_singularCocycles hμ hφ)) →
        ∀ x y, B (e x) y = B x (e y) := by
  have hcob : ∀ {χ : singularCochain V ℚ 2}, χ ∈ singularCoboundariesB ℚ V ℚ 2 →
      Finsupp.linearCombination ℤ χ ζ = 0 := fun hχ =>
    linearCombination_eq_zero_of_mem_coboundariesOn (W := univ) (by rwa [coboundariesOn_univ])
      ((mem_singularChainsIn_iff ζ).2 fun _ _ _ => mem_univ _) hζ
  let l : singularCochain V ℚ 2 →ₗ[ℚ] ℚ :=
    { toFun := fun φ => Finsupp.linearCombination ℤ φ ζ
      map_add' := fun φ ψ => linearCombination_add_cochain φ ψ ζ
      map_smul' := fun r φ => linearCombination_smul_cochain r φ ζ }
  let E : singularCohomologyB ℚ V ℚ 2 →ₗ[ℚ] ℚ :=
    Submodule.liftQ _ (l.comp (singularCocyclesB ℚ V ℚ 2).subtype) fun φ hφ => hcob hφ
  let B : LinearMap.BilinForm ℚ (singularCohomologyB ℚ V ℚ 1) :=
    (cupProductB (LinearMap.mul ℚ ℚ) (p := 1) (q := 1)).compr₂ E
  have hB : ∀ {φ ψ : singularCochain V ℚ 1} (hφ : φ ∈ singularCocyclesB ℚ V ℚ 1)
      (hψ : ψ ∈ singularCocyclesB ℚ V ℚ 1), B (cocycleClass hφ) (cocycleClass hψ) =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 φ ψ) ζ :=
    fun hφ hψ => rfl
  -- the products in both orders differ by the sign
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have key : ∀ {μ : V → ℚ}, IsLocallyConstant μ → ∀ {φ ψ : singularCochain V ℚ 1},
      φ ∈ singularCocyclesB ℚ V ℚ 1 → ψ ∈ singularCocyclesB ℚ V ℚ 1 →
      Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 (scaleCochain μ φ) ψ) ζ =
        -Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 (scaleCochain μ ψ) φ) ζ := by
    intro μ hμ φ ψ hφ hψ
    have h1 := cochainCup_sub_mem_singularCoboundaries (R := ℚ) (LinearMap.mul ℚ ℚ) hφ hψ
    rw [hflip, pow_one, neg_smul, one_smul, sub_neg_eq_add] at h1
    have h2 := hcob (scaleCochain_mem_singularCoboundaries hμ h1)
    rw [scaleCochain_add, linearCombination_add_cochain] at h2
    rw [cochainCupAux_scaleCochain hμ, cochainCupAux_scaleCochain hμ]
    exact eq_neg_of_add_eq_zero_left h2
  have hskew : ∀ x y, B x y = -B y x := fun x y => by
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
    have h1 : ∀ χ : singularCochain V ℚ 1, scaleCochain (Function.const V 1) χ = χ := fun χ =>
      funext fun σ => one_mul _
    have h2 := key (IsLocallyConstant.const 1) hφ hψ
    rwa [h1, h1] at h2
  refine ⟨B, hB, hskew, fun {μ} hμ e he x y => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  rw [hskew (cocycleClass hφ), he, he, hB, hB]
  exact key hμ hφ hψ

end Form

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M] {β : C(ℝ × V, M)}
  [T2Space M] {O : singularChain M (2 + 1) → M → Prop}

/-- **The boundary cycle.**  A class of the end whose products with all classes that extend vanish
on this cycle extends. -/
theorem exists_cycle_of_end (hβ : IsOpenEmbedding β) (hO : IsOrientation O)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ) :
    ∃ ζ : singularChain V 2, singularChainBoundary V 2 ζ = 0 ∧
      ∀ {b : singularCochain V ℚ 1} (hb : b ∈ singularCocyclesB ℚ V ℚ 1),
        (∀ ψ ∈ singularCocyclesB ℚ M ℚ 1, Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 (singularCochainMap ℚ ℚ 1 (slice β (-1)) ψ) b)
            ζ = 0) → cocycleClass hb ∈ restrictionClasses β 1 := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  refine ⟨singularChainPush 2 negProj c, ?_, fun {b} hb h0 => ?_⟩
  · rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨χ, hχd, hχ, -⟩ := exists_spread hβ hb
  have hcs : singularCoboundary ℚ M ℚ 1 χ ∈ compactSupportCocycles (univ : Set M) (1 + 1) :=
    ⟨⟨(band β)ᶜ, hcpt, subset_univ _, by rwa [compl_compl]⟩,
      singularCoboundary_sq_apply ℚ M ℚ 1 χ⟩
  have hpair : ∀ ψ ∈ cocyclesOn (univ : Set M) 1,
      Oriented.cupPairing O univ ψ (singularCoboundary ℚ M ℚ 1 χ) = 0 := by
    intro ψ hψ
    have hψ' : ψ ∈ singularCocyclesB ℚ M ℚ 1 := by rwa [← cocyclesOn_univ]
    rw [Oriented.cupPairing_eq hO isOpen_univ (show 1 + (1 + 1) = 2 + 1 from rfl) hψ hcs.2 hcpt
      (subset_univ _) (by rw [compl_compl]; exact hχd)
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show 2 + 1 = 1 + 1 + 1 from rfl) ψ χ z
    rw [LinearMap.mem_ker.1 hψ', map_zero, LinearMap.zero_apply, linearCombination_zero_cochain,
      zero_add, ← hcz, linearCombination_cup_spread rfl (LinearMap.mem_ker.1 hψ') hb hχ hc,
      h0 ψ hψ'] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hcob : singularCoboundary ℚ M ℚ 1 χ ∈ compactSupportCoboundaries univ (1 + 1) := by
    by_contra hnot
    obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨ψ, hψ, hψl⟩ :=
      (Oriented.isPoincareDualityOn_univ hO (by norm_num)).exists_cupPairing_eq
        (show 1 + (1 + 1) = 2 + 1 from rfl) l
        fun φ hφ => by
          rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
          exact Submodule.mem_map_of_mem hφ
    exact hl ((hψl _ hcs).symm.trans (hpair ψ hψ))
  obtain ⟨η, hη, hdη⟩ := mem_compactSupportCoboundaries_succ.1 hcob
  exact mem_restrictionClasses_of_coboundary hβ hclosed hb hχ hη (by rw [map_sub, hdη, sub_self])

end UniversalPairing
