/-
The periods of two one-cochains of a closed three-manifold on disjoint solid tori.
-/
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.FloerTheory.CobordismDegree.TubePeriods
import Canon.Lemmas.RelativeCohomology.CupCommMixed

/-!
# Reciprocity for periods on solid tori

Let `τ i` and `ν` be disjoint solid tori in a closed oriented three-manifold, with the same
orientation, let `g` be a rational one-cochain which is closed off the `τ i`, and let `θ` be one
which is closed off `ν`.  By Stokes' theorem for the product of the two on the complement of the
solid tori, the sum over `i` of the value of `θ` on the core times the value of `g` on the meridian
of `τ i` is the value of `g` on the core of `ν` times the value of `θ` on its meridian.

## Main results

* `FloerTheory.CobordismDegree.sum_linearCombination_boundary`: Stokes' theorem off the tubes.
* `FloerTheory.CobordismDegree.sum_core_mul_meridian`: the reciprocity.
-/

open Set Metric AlgebraicTopology SingularCochain SingularSimplex FundamentalGroup
open CategoryTheory Simplicial Opposite

noncomputable section

namespace FloerTheory.CobordismDegree

variable {Y M ι : Type} [TopologicalSpace Y] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [Fintype ι] {n : ℕ} {O' : singularChain Y (n + 1) → Y → Prop}
  {O : singularChain M (n + 1) → M → Prop}

/-- **Stokes' theorem off disjoint copies of a compact set.**  A cochain which is closed off the
copies vanishes on the boundaries of their fundamental chains. -/
theorem sum_linearCombination_boundary (hO : IsOrientation O) {σ : ι → C(Y, M)}
    (hσ : ∀ i, Function.Injective (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    {C : Set Y} (hC : IsCompact C)
    (hor : ∀ i, ∀ y ∈ C, ∀ c, O' c y → O (singularChainPush (n + 1) (σ i) c) (σ i y))
    {z : singularChain Y (n + 1)} (hz : IsOrientedFundamentalChain O' C z)
    {φ : singularCochain M ℚ n} (hφ : φ ∈ cocyclesOn (⋃ i, σ i '' C)ᶜ n) :
    ∑ i, Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ n (σ i) φ)
      (singularChainBoundary Y (n + 1) z) = 0 := by
  classical
  set K : Set M := ⋃ i, σ i '' C
  have hK : IsCompact K := isCompact_iUnion fun i => hC.image (σ i).continuous
  -- the images of the fundamental chain add up to a fundamental chain
  have hZ : IsOrientedFundamentalChain O K (∑ i, singularChainPush (n + 1) (σ i) z) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn _ _ (fun y hy hyK => ?_) hz.1
      obtain ⟨j, y', hy', h⟩ := mem_iUnion.1 hyK
      rcases eq_or_ne j i with rfl | hji
      · exact hy (hσ j h ▸ hy')
      · exact disjoint_left.1 (hd hji) ⟨y', h⟩ ⟨y, rfl⟩
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      refine hO.of_homologousRel (hor i y hy z (hz.2 y hy))
        ⟨0, ∑ j ∈ Finset.univ.erase i, singularChainPush (n + 1) (σ j) z, sum_mem fun j hj =>
          singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y' h => ?_) z, ?_⟩
      · exact disjoint_left.1 (hd (Finset.ne_of_mem_erase hj)) ⟨y', rfl⟩ ⟨y, h.symm⟩
      · rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        abel
  obtain ⟨zM, hzM⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := M))
  obtain ⟨w, u, hu, hw⟩ := hZ.homologousRel hO hK (hzM.mono (subset_univ K))
  have h0 : singularChainBoundary M (n + 1) zM = 0 := by
    have h := hzM.1
    rw [compl_univ] at h
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun τ hτ => ?_)
    exact (mem_singularChainsIn_iff _).1 h τ hτ (stdSimplex.vertex 0)
  have h1 := congrArg (singularChainBoundary M (n + 1)) hw
  rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, h0, zero_sub, map_sum] at h1
  have h2 : ∑ i, singularChainPush n (σ i) (singularChainBoundary Y (n + 1) z) =
      -singularChainBoundary M (n + 1) u := by
    refine (Finset.sum_congr rfl fun i _ =>
      (singularChainBoundary_singularChainPush (n + 1) (σ i) z).symm).trans ?_
    rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero, neg_add, ← sub_eq_add_neg]
    exact h1.symm
  simp only [linearCombination_singularCochainMap_eq (R := ℚ)]
  rw [← map_sum, h2, map_neg, ← linearCombination_singularCoboundary_eq (R := ℚ),
    (mem_cocyclesOn.1 hφ).linearCombination_eq_zero hu, neg_zero]

section Products

variable [T2Space Y] {O' : singularChain Y 3 → Y → Prop} (hO' : IsOrientation O') {C : Set Y}
  (hC : IsCompact C) {z : singularChain Y 3} (hz : IsOrientedFundamentalChain O' C z)
  {ψ Γ : singularCochain Y ℚ 1} (hψ : ψ ∈ cocyclesOn univ 1) (hΓ : Γ ∈ cocyclesOn Cᶜ 1)

include hO' hC hz hψ hΓ

/-- The product of a closed one-cochain with one that is closed off a compact set, on the boundary
of a fundamental chain of the set. -/
theorem linearCombination_cup_boundary_right :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 ψ Γ)
        (singularChainBoundary Y 3 z) =
      -Oriented.cupPairing O' univ ψ (singularCoboundary ℚ Y ℚ 1 Γ) := by
  have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 3 = 1 + 1 + 1 from rfl) ψ Γ z
  have hδ : singularCoboundary ℚ Y ℚ 1 ψ = 0 := funext fun σ => hψ σ fun _ => mem_univ _
  rw [hδ, map_zero, LinearMap.zero_apply, linearCombination_zero_cochain, zero_add, pow_one,
    neg_smul, one_smul] at h
  rw [Oriented.cupPairing_eq hO' isOpen_univ (show 1 + 2 = 3 from rfl) hψ
    (singularCoboundary_singularCoboundary 1 Γ) hC (subset_univ _) hΓ
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
  exact h

/-- The product of a one-cochain that is closed off a compact set with a closed one, on the boundary
of a fundamental chain of the set. -/
theorem linearCombination_cup_boundary_left [Nonempty Y] :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 Γ ψ)
        (singularChainBoundary Y 3 z) =
      Oriented.cupPairing O' univ ψ (singularCoboundary ℚ Y ℚ 1 Γ) := by
  have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (show 3 = 1 + 1 + 1 from rfl) Γ ψ z
  have hδ : singularCoboundary ℚ Y ℚ 1 ψ = 0 := funext fun σ => hψ σ fun _ => mem_univ _
  rw [hδ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
  rw [Oriented.cupPairing_eq hO' isOpen_univ (show 1 + 2 = 3 from rfl) hψ
    (singularCoboundary_singularCoboundary 1 Γ) hC (subset_univ _) hΓ
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz]
  refine h.trans ?_
  -- the two orders of the product differ by a relative coboundary
  obtain ⟨η, hη, hηe⟩ := mem_relativeCoboundaries_succ_iff.1
    (cochainCupAux_sub_mem_relativeCoboundaries_right (LinearMap.mul ℚ ℚ) (T := Cᶜ) hδ
      (ψ := singularCoboundary ℚ Y ℚ 1 Γ) ⟨mem_relativeCochains_iff_isVanishingOn.2 hΓ,
        singularCoboundary_singularCoboundary 1 Γ⟩)
  have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 2 η z
  rw [(mem_relativeCochains_iff_isVanishingOn.1 hη).linearCombination_eq_zero hz.1, hηe,
    show (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ by ext; simp, one_mul, neg_one_sq, one_smul,
    linearCombination_sub_cochain, sub_eq_zero] at h1
  exact h1.symm

end Products

/-- **Reciprocity.**  Let `τ i` and `ν` be disjoint solid tori with the same orientation in a closed
oriented three-manifold, `g` a one-cochain which is closed off the `τ i` and `θ` one which is closed
off `ν`.  The values of `θ` on the cores times those of `g` on the meridians of the `τ i` add up to
the value of `g` on the core of `ν` times that of `θ` on its meridian. -/
theorem sum_core_mul_meridian {O : singularChain M 3 → M → Prop} (hO : IsOrientation O)
    {O' : singularChain (Circle × ℂ) 3 → Circle × ℂ → Prop} (hO' : IsOrientation O')
    {τ : ι → C(Circle × ℂ, M)} {ν : C(Circle × ℂ, M)} (hτ : ∀ i, Function.Injective (τ i))
    (hν : Function.Injective ν) (hd : Pairwise fun i j => Disjoint (range (τ i)) (range (τ j)))
    (hdν : ∀ i, Disjoint (range (τ i)) (range ν))
    (hor : ∀ i, ∀ y ∈ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1, ∀ c, O' c y →
      O (singularChainPush 3 (τ i) c) (τ i y))
    (horν : MapsOrientation ν O' O) {g θ : singularCochain M ℚ 1}
    (hg : g ∈ cocyclesOn (⋃ i, τ i '' (univ ×ˢ closedBall 0 1))ᶜ 1)
    (hθ : θ ∈ cocyclesOn (ν '' (univ ×ˢ closedBall 0 1))ᶜ 1) :
    ∑ i, θ (ofPath (circleLoop ((τ i).comp tubeCore))) *
        g (ofPath (circleLoop ((τ i).comp (tubeMeridian 2)))) =
      g (ofPath (circleLoop (ν.comp tubeCore))) *
        θ (ofPath (circleLoop (ν.comp (tubeMeridian 2)))) := by
  set C : Set (Circle × ℂ) := univ ×ˢ closedBall 0 1
  have hC : IsCompact C := isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hC
  have hφ : cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 g θ ∈
      cocyclesOn (⋃ o : Option ι, (o.elim ν τ : C(Circle × ℂ, M)) '' C)ᶜ 2 := by
    have h := singularCoboundary_cochainCupAux (R := ℚ) (X := M) (LinearMap.mul ℚ ℚ) 1 1 g θ
    refine mem_cocyclesOn.2 (h ▸ IsVanishingOn.add ?_ (IsVanishingOn.smul _ ?_))
    · exact (IsVanishingOn.cochainCupAux_left _ 1 _ θ (mem_cocyclesOn.1 hg)).mono
        (compl_subset_compl.2 (iUnion_subset fun i =>
          subset_iUnion (fun o : Option ι => (o.elim ν τ : C(Circle × ℂ, M)) '' C) (some i)))
    · exact (IsVanishingOn.cochainCupAux_right _ 1 _ g (mem_cocyclesOn.1 hθ)).mono
        (compl_subset_compl.2
          (subset_iUnion (fun o : Option ι => (o.elim ν τ : C(Circle × ℂ, M)) '' C) none))
  have h := sum_linearCombination_boundary (σ := fun o : Option ι => o.elim ν τ) hO
    (by rintro (_ | i); exacts [hν, hτ i]) (by
      rintro (_ | i) (_ | j) hij
      exacts [(hij rfl).elim, (hdν j).symm, hdν i, hd fun h => hij (congrArg some h)])
    hC (by rintro (_ | i); exacts [fun y _ c => horν c y, hor i]) hz hφ
  rw [Fintype.sum_option] at h
  obtain ⟨c, hc⟩ := exists_mul_eq_cupPairing hO'
  have hνg : singularCochainMap ℚ ℚ 1 ν g ∈ cocyclesOn univ 1 :=
    cocyclesOn_anti (fun x _ hx => by
      obtain ⟨i, y, -, hy⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (hdν i) ⟨y, hy⟩ ⟨x, rfl⟩) 1 (singularCochainMap_mem_cocyclesOn ν hg)
  have hνθ : singularCochainMap ℚ ℚ 1 ν θ ∈ cocyclesOn Cᶜ 1 :=
    cocyclesOn_anti (fun x hx ⟨y, hy, h⟩ => hx (hν h ▸ hy)) 1
      (singularCochainMap_mem_cocyclesOn ν hθ)
  have hτg : ∀ i, singularCochainMap ℚ ℚ 1 (τ i) g ∈ cocyclesOn Cᶜ 1 := fun i =>
    cocyclesOn_anti (fun x hx hx' => by
      obtain ⟨j, y, hy, h⟩ := mem_iUnion.1 hx'
      rcases eq_or_ne j i with rfl | hji
      · exact hx (hτ j h ▸ hy)
      · exact disjoint_left.1 (hd hji) ⟨y, h⟩ ⟨x, rfl⟩) 1
        (singularCochainMap_mem_cocyclesOn (τ i) hg)
  have hτθ : ∀ i, singularCochainMap ℚ ℚ 1 (τ i) θ ∈ cocyclesOn univ 1 := fun i =>
    cocyclesOn_anti (fun x _ ⟨y, _, h⟩ => disjoint_left.1 (hdν i) ⟨x, rfl⟩ ⟨y, h⟩) 1
      (singularCochainMap_mem_cocyclesOn (τ i) hθ)
  have e0 := hc _ hνg _ hνθ
  have e1 := fun i => hc _ (hτθ i) _ (hτg i)
  simp only [singularCochainMap_circleLoop] at e0 e1
  simp only [e0, e1, Option.elim, singularCochainMap_cochainCupAux] at h ⊢
  rw [linearCombination_cup_boundary_right hO' hC hz hνg hνθ] at h
  simp only [linearCombination_cup_boundary_left hO' hC hz (hτθ _) (hτg _)] at h
  rw [← Finset.mul_sum, eq_of_sub_eq_zero ((neg_add_eq_sub _ _).symm.trans h)]

end FloerTheory.CobordismDegree

end
