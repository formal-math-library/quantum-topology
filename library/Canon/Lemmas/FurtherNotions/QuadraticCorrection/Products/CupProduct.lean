/-
The cup product on a 2-handlebody.
-/
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.BoxValues
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported

/-!
# The cup product on a 2-handlebody

The value of the product of a relative and an absolute class of degree two on the fundamental class
of a 2-handlebody is the sum over the handles of the products of the value of the first one on the
disc across the tube and of the value of the second one on the closed core.

## Main results

* `FurtherNotions.QuadraticCorrection.linearCombination_cochainCup_eq_sum`.
-/

open Set Metric Filter AlgebraicTopology
open FloerTheory.NegativeDefinite
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {R G : Type} [CommRing R] [AddCommGroup G] [Module R G]

/-- A neighbourhood of the boundary contains the outer parts of the handles. -/
theorem exists_radius (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {O : Set W} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary W ⊆ O) :
    ∃ r ∈ Ioo (3 / 4 : ℝ) 1, ∀ i (q : ↥fullHandle), r ≤ ‖(q : Plane × Plane).2‖ →
      planeHandle φ i q ∈ O := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have key : ∀ i, ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ →
      planeHandle φ i q ∈ O := fun i => by
    have hK : IsCompact ((fun q : ↥fullHandle => ‖(q : Plane × Plane).2‖) ''
        (planeHandle φ i ⁻¹' Oᶜ)) :=
      (hO.isClosed_compl.preimage (map_continuous _)).isCompact.image (by fun_prop)
    have h1 : (1 : ℝ) ∉ (fun q : ↥fullHandle => ‖(q : Plane × Plane).2‖) ''
        (planeHandle φ i ⁻¹' Oᶜ) := by
      rintro ⟨q, hq, h1⟩
      refine hq (hbO ?_)
      rw [planeHandle_apply hW]
      exact handle_mem_boundary (SpinSurface.isHandleMaps hW) i
        (mem_closedBall_zero_iff.1 (toR4_symm_mem q).1) ((norm_toR4_symm q).2.trans h1)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 1 h1
    filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with r hr q hq
    by_contra hn
    refine hball (?_ : ‖(q : Plane × Plane).2‖ ∈ ball 1 ε) ⟨q, hn, rfl⟩
    have hq1 := mem_closedBall_zero_iff.1 q.2.2
    rw [Real.ball_eq_Ioo]
    exact ⟨hr.1.trans_le hq, by linarith⟩
  have h0 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (3 / 4 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, h⟩ := (h0.and (eventually_all.2 key)).exists
  exact ⟨r, hr, h⟩

/-- Every cocycle of degree two is, up to a coboundary, one which vanishes off the cocores. -/
theorem exists_vanishing_off_cocores (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {y : singularCochain W G 2} (hy : singularCoboundary R W G 2 y = 0) :
    ∃ θ : singularCochain W G 1,
      IsVanishingOn (y - singularCoboundary R W G 1 θ) (SpinSurface.cocores η)ᶜ := by
  have := SpinSurface.contractibleSpace_compl_cocores hW
  let j : C(↥(SpinSurface.cocores η)ᶜ, W) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 j y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  refine ⟨singularCochainExtend R G 1 j K, fun σ hσ => ?_⟩
  obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ hσ
  have h : singularCochainMap R G 2 j (y - singularCoboundary R W G 1
      (singularCochainExtend R G 1 j K)) = 0 := by
    rw [map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 1 j Subtype.val_injective, hK, sub_self]
  exact congrFun h τ

/-- The value on a closed core depends on the class of a cocycle only. -/
theorem capValue_sub_coboundary (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (y : singularCochain W G 2) (θ : singularCochain W G 1) (i : Fin m) :
    capValue φ (y - singularCoboundary R W G 1 θ) i = capValue φ y i := by
  have h : ((ballMap φ).comp (coneDisc T i 0)).comp discRim =
      (coreDisc φ i ⟨0, mem_closedBall_self zero_le_one⟩).comp discRim :=
    ContinuousMap.ext fun z => by
      show ballMap φ (coneDisc T i 0 (discRim z)) = handleMap φ i (discRim z, _)
      rw [ballMap_apply hW, handleMap_apply hW]
      show b (‖(z : ℂ)‖ • (T i (Complex.arg (z : ℂ), 0) : EuclideanSpace ℝ (Fin 4))) = η i (z, 0)
      rw [z.norm_coe, one_smul, (SpinSurface.isHandleMaps hW).ball_tube i _ (by simp),
        Circle.exp_arg]
  rw [capValue, capValue, discValue_sub, discValue_sub, discValue_coboundary, discValue_coboundary,
    h, sub_sub_sub_cancel_right]

/-- The value on a disc across a tube depends on the relative class of a cocycle only. -/
theorem crossValue_eq_of_sub_mem (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {x x' : singularCochain W G 2}
    (h : x - x' ∈ relativeCoboundaries R W G ((𝓡∂ 4).boundary W) 2) (i : Fin m) :
    crossValue φ x i = crossValue φ x' i := by
  obtain ⟨ζ, hζ, e⟩ := mem_relativeCoboundaries_succ_iff.1 h
  rw [← sub_eq_zero, crossValue, crossValue, ← discValue_sub, ← e, discValue_coboundary, loopValue]
  refine mem_relativeCochains_iff_forall.1 hζ _ fun s => ?_
  rw [SingularSimplex.toMap_ofPath]
  show ballMap φ (crossDisc T i 2 (discRim _)) ∈ _
  rw [ballMap_apply hW]
  refine ball_mem_boundary (SpinSurface.isHandleMaps hW) (T.apply_mem_exterior_iff.2 ?_)
  rw [norm_mul, show ‖((discRim _ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 from Circle.norm_coe _]
  norm_num

/-- **The cup product on a 2-handlebody.** -/
theorem linearCombination_cochainCup_eq_sum
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {z : singularChain W (2 + 2)}
    (hz : Manifold.IsFundamentalCycle oW z)
    (x : relativeCocycles R W R ((𝓡∂ 4).boundary W) 2) {y : singularCochain W R 2}
    (hy : singularCoboundary R W R 2 y = 0) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 x.1 y) z =
      ∑ i, crossValue φ x.1 i * capValue φ y i := by
  have h := SpinSurface.isHandleMaps hW
  have := h.compactSpace
  have := h.t2Space
  obtain ⟨θ, hwC⟩ := exists_vanishing_off_cocores hW hy
  obtain ⟨N, hN, hbN, hrep⟩ :=
    Manifold.exists_isOpen_forall_exists_isVanishingOn (M := W) (m := 3) R R 2
  obtain ⟨x', hx', hxN⟩ := hrep (Submodule.Quotient.mk x)
  have hxx : x' - x ∈ _ := (Submodule.Quotient.eq _).1 hx'
  replace hxx : x'.1 - x.1 ∈ relativeCoboundaries R W R ((𝓡∂ 4).boundary W) 2 := hxx
  set w := y - singularCoboundary R W R 1 θ with hw
  have hwd : singularCoboundary R W R 2 w = 0 := by
    rw [hw, map_sub, hy, singularCoboundary_singularCoboundary, sub_zero]
  obtain ⟨r, hr, hrO⟩ := exists_radius hW hN hbN
  -- the product of the better cocycles
  have hswap : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 x.1 y) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x'.1) z := by
    have hzero : ∀ χ ∈ relativeCoboundaries R W R ((𝓡∂ 4).boundary W) (2 + 2),
        Finsupp.linearCombination ℤ χ z = 0 := fun χ hχ => by
      obtain ⟨ζ, hζ, rfl⟩ := mem_relativeCoboundaries_iff.1 hχ
      rw [linearCombination_singularCoboundaryTo]
      exact linearCombination_eq_zero_of_mem_relativeCochains hζ hz.2.1
    have h1 := hzero _ (StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left
      (LinearMap.mul R R) x.2 (mem_singularCocycles_iff.2 hy))
    obtain ⟨ζ, hζ, e₁⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul R R)
      (S := (∅ : Set W)) (φ := singularCoboundary R W R 1 θ)
      (mem_relativeCoboundaries_succ_iff.2 ⟨θ, mem_relativeCochains_iff_forall.2
        fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, rfl⟩) x.2
    obtain ⟨ζ', hζ', e₂⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul R R)
      (StableMappingClass.mem_relativeCocycles_empty (mem_singularCocycles_iff.2 hwd)) hxx
    have h2 := hzero _ (mem_relativeCoboundaries_iff.2 ⟨ζ, hζ.2, e₁⟩)
    have h3 := hzero _ (mem_relativeCoboundaries_iff.2 ⟨ζ', hζ'.2, e₂⟩)
    rw [show (LinearMap.mul R R).flip = LinearMap.mul R R from
        LinearMap.ext₂ fun a b => mul_comm b a, linearCombination_sub_cochain,
      show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_smul, sub_eq_zero] at h1
    have e₃ : cochainCup (LinearMap.mul R R) 2 2 y x.1 = cochainCup (LinearMap.mul R R) 2 2 w x'.1 +
        cochainCup (LinearMap.mul R R) 2 2 (singularCoboundary R W R 1 θ) x.1 -
          cochainCup (LinearMap.mul R R) 2 2 w (x'.1 - x.1) := by
      rw [hw, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      abel
    refine h1.trans ?_
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 y x.1) z = _
    rw [e₃, linearCombination_sub_cochain, linearCombination_add_cochain, h2, h3, add_zero,
      sub_zero]
  have hC : IsOpen (SpinSurface.cocores η)ᶜ := (SpinSurface.isClosed_cocores hW).isOpen_compl
  obtain ⟨χ, hχmem, -, hχ⟩ := exists_relativeCocycles_union_linearCombination_eq
    (LinearMap.mul R R) (isOpen_preimage_val_of_isOpen hC ((SpinSurface.cocores η)ᶜ ∪ N))
    (isOpen_preimage_val_of_isOpen hN ((SpinSurface.cocores η)ᶜ ∪ N))
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hwC, hwd⟩)
    (mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hxN, x'.2.2⟩)
  obtain ⟨hbd, hbox⟩ := linearCombination_eq_neg_sum_boxChain hT hW hz hN hbN hr hrO
  rw [hswap, ← hχ z (Submodule.mem_sup_right (singularChainsIn_mono hbN _ hz.2.1)),
    hbox χ hχmem, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hχ _ (hbd i), linearCombination_cochainCup_boxMap hr _ (Z := (SpinSurface.cocores η)ᶜ)
    (fun q hq hn => hq ((planeHandle_mem_cocores_iff hW i q).1 hn)) hwC,
    apply_frontMap hW hwd hwC i hr, apply_backMap hW x'.2.2 hbN hxN i hr (hrO i), hw,
    capValue_sub_coboundary hW, crossValue_eq_of_sub_mem hW hxx]
  ring

end FurtherNotions.QuadraticCorrection

end
