/-
The value of a dual cocycle on a fibre of an embedded bidisc.
-/
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.BoxMap

/-!
# Products on an embedded bidisc

Let a bidisc `D² × D²` be embedded in an oriented manifold of dimension four.  Let `α` be a
two-cocycle with compact support, and `w` a two-cochain that near this support is a cocycle and
vanishes off the disc `0 × D²`.  The product `w ∪ α` has, on a chain that represents the orientation
along the support of `α`, the same value as on a box in the bidisc: the product of the value of `w`
on a triangle round the disc and of the value of `α` on a square parallel to it.

## Main definition and result

* `TransverseCount.IsPositiveBidisc O e`: the map `e` embeds the bidisc with its orientation.
* `TransverseCount.IsPositiveBidisc.linearCombination_cochainCup`: the value of the product.
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Metric Set
open SingularSimplex (affineSimplex)

noncomputable section

namespace TransverseCount

variable {Y : Type} [TopologicalSpace Y]

/-- A cochain that is a cocycle on `N` and vanishes on two open subsets `A` and `B` of `N` takes the
same value on two chains that differ in `N` by a chain of `A ∪ B`, if their boundaries are sums of a
chain of `A` and a chain of `B`. -/
theorem linearCombination_eq_of_boundary_eq {N A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hAN : A ⊆ N) (hBN : B ⊆ N) {n : ℕ} {φ : singularCochain Y ℤ n}
    (hφ : IsVanishingOn (singularCoboundary ℤ Y ℤ n φ) N) (hφA : IsVanishingOn φ A)
    (hφB : IsVanishingOn φ B) {z z' : singularChain Y n}
    (hz : singularChainBoundary Y n z ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1))
    (hz' : singularChainBoundary Y n z' ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1))
    {w : singularChain Y (n + 1)} (hw : w ∈ singularChainsIn Y N (n + 1)) {u : singularChain Y n}
    (hu : u ∈ singularChainsIn Y (A ∪ B) n) (h : singularChainBoundary Y (n + 1) w = z - z' - u) :
    Finsupp.linearCombination ℤ φ z = Finsupp.linearCombination ℤ φ z' := by
  have hdu : singularChainBoundary Y n u ∈
      singularChainsIn Y A (n - 1) ⊔ singularChainsIn Y B (n - 1) := by
    have h0 := congrArg (singularChainBoundary Y n) h
    rw [singularChainBoundary_singularChainBoundary_succ, map_sub, map_sub, eq_comm,
      sub_eq_zero] at h0
    rw [← h0]
    exact Submodule.sub_mem _ hz hz'
  obtain ⟨e, heAB, cA, hcA, cB, hcB, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA hB hu hdu
  have hbd : ∀ x ∈ singularChainsIn Y N (n + 1),
      Finsupp.linearCombination ℤ φ (singularChainBoundary Y (n + 1) x) = 0 := fun x hx => by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ)]
    exact hφ.linearCombination_eq_zero hx
  have h1 := hbd w hw
  have h2 := hbd e (singularChainsIn_mono (union_subset hAN hBN) _ heAB)
  rw [he, map_sub, map_sub, hφA.linearCombination_eq_zero hcA,
    hφB.linearCombination_eq_zero hcB, sub_zero, sub_zero] at h2
  rw [h, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
  exact h1

/-- Let a cochain near the compact set `K` be a cocycle that vanishes off `K` and off the closed set
`D`.  It has the same value on a fundamental chain of `K` as on a chain that represents the
orientation along `K ∩ D`, its boundary being the sum of a chain off `D` and a chain off `K`. -/
theorem linearCombination_eq_of_forall_mem_inter [T2Space Y] {n : ℕ}
    {O : singularChain Y n → Y → Prop} (hO : IsOrientation O) {N K D : Set Y} (hN : IsOpen N)
    (hK : IsCompact K) (hKN : K ⊆ N) (hD : IsClosed D) {φ : singularCochain Y ℤ n}
    (hφ : IsVanishingOn (singularCoboundary ℤ Y ℤ n φ) N) (hφD : IsVanishingOn φ (N ∩ Dᶜ))
    (hφK : IsVanishingOn φ (N ∩ Kᶜ)) {μ β : singularChain Y n} (hμN : μ ∈ singularChainsIn Y N n)
    (hμ : IsOrientedFundamentalChain O K μ) (hβN : β ∈ singularChainsIn Y N n)
    (hβ : singularChainBoundary Y n β ∈
      singularChainsIn Y Dᶜ (n - 1) ⊔ singularChainsIn Y Kᶜ (n - 1))
    (hβO : ∀ y ∈ K ∩ D, O β y) :
    Finsupp.linearCombination ℤ φ μ = Finsupp.linearCombination ℤ φ β := by
  have hbd' : singularChainBoundary Y n β ∈
      singularChainsIn Y (N ∩ Dᶜ) (n - 1) ⊔ singularChainsIn Y (N ∩ Kᶜ) (n - 1) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hβ
    exact mem_sup_inter_of_eq_add (singularChainBoundary_mem_singularChainsIn hβN) hx hy hxy.symm
  have hK₀ : IsCompact (K ∩ D) := hK.inter_right hD
  have hβ₀ : IsOrientedFundamentalChain O (K ∩ D) β :=
    ⟨sup_le (singularChainsIn_mono (fun y hy hy' => hy.2 hy'.2) _)
      (singularChainsIn_mono (fun y hy hy' => hy.2 hy'.1) _) hbd', hβO⟩
  obtain ⟨v, hv, u, hu, hvu⟩ := (hμ.mono inter_subset_left).exists_boundary_eq_of_mem hO hK₀ hN
    (inter_subset_left.trans hKN) hβ₀ hμN hβN
  have hU : N ∩ (K ∩ D)ᶜ ⊆ N ∩ Dᶜ ∪ N ∩ Kᶜ := by
    rintro y ⟨hy, hy'⟩
    by_cases h : y ∈ K
    · exact Or.inl ⟨hy, fun h' => hy' ⟨h, h'⟩⟩
    · exact Or.inr ⟨hy, h⟩
  have hμ' : singularChainBoundary Y n μ ∈
      singularChainsIn Y (N ∩ Dᶜ) (n - 1) ⊔ singularChainsIn Y (N ∩ Kᶜ) (n - 1) :=
    Submodule.mem_sup_right (mem_singularChainsIn_inter
      (singularChainBoundary_mem_singularChainsIn hμN) hμ.1)
  exact linearCombination_eq_of_boundary_eq (hN.inter hD.isOpen_compl)
    (hN.inter hK.isClosed.isOpen_compl) inter_subset_left inter_subset_left hφ hφD hφK hμ' hbd' hv
    (singularChainsIn_mono hU _ hu) hvu

/-- The product of a cocycle on `N` and of a cocycle is a cocycle on `N`. -/
theorem isVanishingOn_singularCoboundary_cochainCup {N : Set Y} (m : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ) {p q : ℕ}
    {w : singularCochain Y ℤ p} {α : singularCochain Y ℤ q}
    (hw : IsVanishingOn (singularCoboundary ℤ Y ℤ p w) N)
    (hα : α ∈ singularCocyclesB ℤ Y ℤ q) :
    IsVanishingOn (singularCoboundary ℤ Y ℤ (p + q) (cochainCup m p q w α)) N := by
  rw [mem_singularCocycles] at hα
  rw [cochainCup_eq_cochainCupAux, singularCoboundary_cochainCupAux, hα, map_zero, smul_zero,
    add_zero]
  exact hw.cochainCupAux_left m q (p + q + 1) α

/-- The map `e` embeds the closed bidisc in the manifold `Y` with the orientation `O`, as an open
set inside, and carries its orientation to `O`: the image of a box round the disc `0 × D²`
represents `O` along the part of the disc in the box. -/
structure IsPositiveBidisc (O : singularChain Y 4 → Y → Prop) (e : C(↥fullHandle, Y)) : Prop where
  injective : Function.Injective e
  isOpen_image : ∀ U : Set (Plane × Plane), IsOpen U → U ⊆ ball 0 1 ×ˢ ball 0 1 →
    IsOpen (e '' (Subtype.val ⁻¹' U))
  apply_boxChain : ∀ {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (q : ↥fullHandle),
    (q : Plane × Plane).1 = 0 → ‖(q : Plane × Plane).2‖ < r →
      O (boxChain (e.comp (boxMap hr))) (e q)

/-- The image of the disc `0 × D²`. -/
def middleDisc (e : C(↥fullHandle, Y)) : Set Y := e '' {q | (q : Plane × Plane).1 = 0}

theorem isClosed_middleDisc [T2Space Y] (e : C(↥fullHandle, Y)) : IsClosed (middleDisc e) := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  exact ((isClosed_eq (by fun_prop) continuous_const).isCompact.image e.continuous).isClosed

/-- The box lies in the part of the bidisc with `|v| ≤ r`. -/
theorem boxChain_comp_boxMap_mem {e : C(↥fullHandle, Y)} {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    {N : Set Y} (heN : ∀ q : ↥fullHandle, ‖(q : Plane × Plane).2‖ ≤ r → e q ∈ N) :
    boxChain (e.comp (boxMap hr)) ∈ singularChainsIn Y N 4 := by
  refine Submodule.sum_mem _ fun π _ => Submodule.smul_of_tower_mem _ _ ?_
  refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
  rw [affineSimplex, SingularSimplex.toMap_ofMap]
  exact heN _ (norm_clip_le (by linarith [hr.1]) _)

namespace IsPositiveBidisc

variable {O : singularChain Y 4 → Y → Prop} {e : C(↥fullHandle, Y)} {r : ℝ} {N K : Set Y}

/-- The sides of the box lie off the disc `0 × D²` or in the outer part of the bidisc. -/
theorem singularChainBoundary_boxChain_mem (he : IsPositiveBidisc O e) (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (heK : ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ → e q ∉ K) :
    singularChainBoundary Y 4 (boxChain (e.comp (boxMap hr))) ∈
      singularChainsIn Y (middleDisc e)ᶜ 3 ⊔ singularChainsIn Y Kᶜ 3 := by
  obtain ⟨Ω, -, -, -, -, -, h⟩ := exists_boxRegion hr he.injective he.isOpen_image
    (Z := (middleDisc e)ᶜ) (O := Kᶜ) (fun q hq => fun ⟨p, hp, hpq⟩ => hq (he.injective hpq ▸ hp))
    heK
  exact sup_le_sup (singularChainsIn_mono inter_subset_left _)
    (singularChainsIn_mono inter_subset_left _) h

/-- **The product on the box.**  Near the compact set `K` let the two-cochain `w` be a cocycle that
vanishes off the disc `0 × D²`, and let `α` be a two-cocycle with support in `K`.  The value of
`w ∪ α` on a fundamental chain of `K` is that of `w` on a triangle round the disc times that of `α`
on a square parallel to it. -/
theorem linearCombination_cochainCup [T2Space Y] (he : IsPositiveBidisc O e) (hO : IsOrientation O)
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (hN : IsOpen N) (hK : IsCompact K) (hKN : K ⊆ N)
    (heN : ∀ q : ↥fullHandle, ‖(q : Plane × Plane).2‖ ≤ r → e q ∈ N)
    (heK : ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ → e q ∉ K) {w α : singularCochain Y ℤ 2}
    (hw : IsVanishingOn (singularCoboundary ℤ Y ℤ 2 w) N)
    (hwD : IsVanishingOn w (N ∩ (middleDisc e)ᶜ)) (hα : α ∈ relativeCocycles ℤ Y ℤ Kᶜ 2)
    {μ : singularChain Y (2 + 2)} (hμN : μ ∈ singularChainsIn Y N (2 + 2))
    (hμ : IsOrientedFundamentalChain O K μ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 w α) μ =
      w (affineSimplex (e.comp (frontMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (α (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          α (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  have hαK : IsVanishingOn α Kᶜ := mem_relativeCochains_iff_isVanishingOn.1 hα.1
  have hδ := isVanishingOn_singularCoboundary_cochainCup (LinearMap.mul ℤ ℤ) hw hα.2
  have hA : IsVanishingOn (cochainCup (LinearMap.mul ℤ ℤ) 2 2 w α) (N ∩ (middleDisc e)ᶜ) :=
    hwD.cochainCupAux_left (LinearMap.mul ℤ ℤ) 2 (2 + 2) α
  have hB : IsVanishingOn (cochainCup (LinearMap.mul ℤ ℤ) 2 2 w α) (N ∩ Kᶜ) :=
    (hαK.mono inter_subset_right).cochainCupAux_right (LinearMap.mul ℤ ℤ) 2 (2 + 2) w
  refine (linearCombination_eq_of_forall_mem_inter hO hN hK hKN (isClosed_middleDisc e) hδ hA hB
    hμN hμ (boxChain_comp_boxMap_mem hr heN) (he.singularChainBoundary_boxChain_mem hr heK)
    fun y hy => ?_).trans ?_
  · obtain ⟨hy, q, hq, rfl⟩ := hy
    exact he.apply_boxChain hr q hq (not_le.1 fun hle => heK q hle hy)
  -- the box lies in the part of the bidisc where `w` is a cocycle
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  have hc : ∀ v, clip r (clip r v) = clip r v := fun v => clip_of_le hr0 (norm_clip_le hr0 v)
  let p : C(↥fullHandle, ↥fullHandle) :=
    ⟨fun q => ⟨((q : Plane × Plane).1, clip r (q : Plane × Plane).2),
      q.2.1, mem_closedBall_zero_iff.2 ((norm_clip_le hr0 _).trans hr.2.le)⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_clip hr0).comp (continuous_snd.comp continuous_subtype_val))) _⟩
  have h := linearCombination_cochainCup_boxMap hr (e.comp p) (Z := N ∩ (middleDisc e)ᶜ) (x := α)
    (fun q hq => ⟨heN _ (norm_clip_le hr0 _), fun ⟨q', hq', e'⟩ => hq
      ((congrArg (fun a : ↥fullHandle => (a : Plane × Plane).1) (he.injective e')).symm.trans hq')⟩)
    hwD
  have e1 : (e.comp p).comp (boxMap hr) = e.comp (boxMap hr) := ContinuousMap.ext fun q =>
    congrArg e (Subtype.ext (Prod.ext rfl (hc _)))
  have e2 : (e.comp p).comp (frontMap hr) = e.comp (frontMap hr) := ContinuousMap.ext fun q =>
    congrArg e (Subtype.ext (Prod.ext rfl (hc _)))
  have e3 : (e.comp p).comp (backMap hr) = e.comp (backMap hr) := ContinuousMap.ext fun q =>
    congrArg e (Subtype.ext (Prod.ext rfl (hc _)))
  rwa [e1, e2, e3] at h

end IsPositiveBidisc

end TransverseCount
