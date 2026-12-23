/-
The intersection form of a connected sum with a summand of nondegenerate form.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumForm

/-!
# The form of a connected sum, read through the collapses

The intersection form of a sum is the sum of the forms of the two images of a class under the
collapses onto the summands.  Only the form of one summand has to be nondegenerate, so the other
one need not be simply connected.

## Main results

* `HandleCalculus.Wall.exists_sumCollapses_form`: the form of the sum.
-/

open Set Function Filter Topology Metric CategoryTheory AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

open BordismB in
/-- **The form of an interior sum is the sum of the forms of the summands**, read through the two
collapses, if that of the second one is nondegenerate. -/
theorem exists_sumCollapses_form {S W W' : ClosedFour}
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → W.carrier}
    {i₂ : R4 → S.carrier} {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (hd : IsSumData o S W W' i₁ i₂ j₁ j₂)
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)} {P : LinearMap.BilinForm ℤ (H₂ S.carrier)}
    {Q' : LinearMap.BilinForm ℤ (H₂ W'.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q)
    (hP : IsHomologyIntersectionForm S.orientation P)
    (hQ' : IsHomologyIntersectionForm W'.orientation Q') (hPi : Injective P) :
    ∃ (c₁ : C(W'.carrier, W.carrier)) (c₂ : C(W'.carrier, S.carrier)),
      Bijective (fun z => (push₂ c₁ z, push₂ c₂ z)) ∧
      (∀ u v, push₂ c₁ (push₂ (isNeck_of_sumData hd).glueLeft u +
        push₂ (isNeck_of_sumData hd).symm.glueLeft v) = push₂ (inclCompl (i₁ 0)) u) ∧
      (∀ u v, push₂ c₂ (push₂ (isNeck_of_sumData hd).glueLeft u +
        push₂ (isNeck_of_sumData hd).symm.glueLeft v) = push₂ (inclCompl (i₂ 0)) v) ∧
      (∀ x, x ∉ i₁ '' closedBall 0 2 → c₁ (j₁ x) = x) ∧
      (∀ z, c₁ z ∉ i₁ '' closedBall 0 2 → z = j₁ (c₁ z)) ∧
      ∀ z w, Q' z w = Q (push₂ c₁ z) (push₂ c₁ w) + P (push₂ c₂ z) (push₂ c₂ w) := by
  have hn := isNeck_of_sumData hd
  obtain ⟨c₁, c₂, hbij, hread₁, hread₂, hz₁, hz₂, ho₁, ho₂, hp₁, hp₂⟩ := hn.exists_sumCollapses
  have : ContractibleSpace (range i₁) := hn.left.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : ContractibleSpace (range i₂) := hn.right.isEmbedding.toHomeomorph.symm.contractibleSpace
  -- every component of a summand leaves the ball
  have hout : ∀ {X : ClosedFour} {i : R4 → X.carrier}, IsOpenEmbedding i → ∀ y,
      ∃ p ∈ connectedComponent y, p ∉ i '' closedBall 0 2 := fun {X i} hi y => by
    by_cases hy : y ∈ i '' closedBall 0 2
    · refine ⟨i (EuclideanSpace.single 0 3),
        (isPreconnected_range hi.continuous).subset_connectedComponent
        (image_subset_range _ _ hy) (mem_range_self _), ?_⟩
      rw [hi.injective.mem_set_image, mem_closedBall_zero_iff]
      simp; norm_num
    · exact ⟨y, mem_connectedComponent, hy⟩
  have hclosed : ∀ {X : ClosedFour} {i : R4 → X.carrier}, IsOpenEmbedding i →
      IsClosed (i '' closedBall 0 2) := fun hi =>
    ((isCompact_closedBall 0 2).image hi.continuous).isClosed
  have hne : ∀ {X : ClosedFour} {i : R4 → X.carrier} {x}, x ∉ i '' closedBall 0 2 → x ≠ i 0 :=
    fun hx e => hx (e ▸ ⟨0, mem_closedBall_self zero_le_two, rfl⟩)
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) W.carrier
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) S.carrier
  -- a fine fundamental cycle of the sum and its images
  obtain ⟨μ₀, hμ₀⟩ := exists_fundamentalCycle W'.orientation
  obtain ⟨μ, hμ, hsmall, -⟩ := IsFundamentalCycle.exists_small (p := 2) (q := 1)
    (μ := μ₀) hμ₀ (𝒰 := {c₁ ⁻¹' range i₁, c₂ ⁻¹' range i₂}) (by
      refine eq_univ_of_forall fun z => ?_
      rw [biUnion_pair, (hn.left.isOpen_range.preimage c₁.continuous).interior_eq,
        (hn.right.isOpen_range.preimage c₂.continuous).interior_eq]
      by_cases hz : c₁ z ∈ range i₁
      · exact Or.inl hz
      · refine Or.inr ?_
        have e := hp₁ z fun h' => hz (image_subset_range _ _ h')
        rw [mem_preimage, e, hz₂ _ fun h' => hz (image_subset_range _ _ h')]
        exact mem_range_self _)
  have hμ₁ : IsFundamentalCycle W.orientation (singularChainPush (2 + 2) c₁ μ) :=
    isFundamentalCycle_push_collapse hμ c₁ j₁ (hclosed hn.left)
      (fun x hx => hd.smooth₁ ⟨x, hne hx⟩) (fun x hx => hd.preserves₁ x (hne hx)) ho₁ hp₁
      (hout hn.left)
  have hμ₂ : IsFundamentalCycle S.orientation (singularChainPush (2 + 2) c₂ μ) :=
    isFundamentalCycle_push_collapse hμ c₂ j₂ (hclosed hn.right)
      (fun x hx => hd.smooth₂ ⟨x, hne hx⟩) (fun x hx => hd.preserves₂ x (hne hx)) ho₂ hp₂
      (hout hn.right)
  -- a class of a summand lifted by a pulled-back dual cocycle
  have lift : ∀ {X : ClosedFour} {R : LinearMap.BilinForm ℤ (H₂ X.carrier)}
      (c : C(W'.carrier, X.carrier)), IsHomologyIntersectionForm X.orientation R →
      IsFundamentalCycle X.orientation (singularChainPush (2 + 2) c μ) →
      ∀ (D : Set X.carrier) [ContractibleSpace D] (x : H₂ X.carrier),
      ∃ (α : singularCocyclesB ℤ X.carrier ℤ 2) (z : H₂ W'.carrier),
        IsVanishingOn α.1 D ∧
        IsHomologyIntersectionForm.IsCapClass μ (singularCochainMap ℤ ℤ 2 c α.1) z ∧
        push₂ c z = x ∧ ∀ w, Q' z w = R x (push₂ c w) := by
    intro X R c hR hc D _ x
    obtain ⟨α₀, hα₀⟩ := exists_isCapClass hc x
    obtain ⟨α, hαD, hα⟩ := exists_isVanishingOn_isCapClass hc (α := ⟨α₀.1, α₀.2.2⟩) hα₀ D
      (subsingleton_singularCohomology_of_contractibleSpace ℤ ↥D ℤ two_ne_zero)
    have hpull : singularCochainMap ℤ ℤ 2 c α.1 ∈ singularCocyclesB ℤ W'.carrier ℤ 2 := by
      refine mem_singularCocycles_iff.2 ?_
      rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 α.2, map_zero]
    obtain ⟨z, hz⟩ := IsHomologyIntersectionForm.exists_isCapClass (p := 2)
      (mem_relativeCocycles_of_mem hpull) hμ.2.1
    exact ⟨α, z, hαD, hz, (IsHomologyIntersectionForm.IsCapClass.map c hz).eq hα, fun w => by
      rw [form_apply hQ' hμ (α := ⟨_, hpull⟩) hz w, singularCocycleEval_map c α hpull w,
        ← form_apply hR hc hα]⟩
  -- the lifts are orthogonal
  have key : ∀ x y, ∃ a b, push₂ c₁ a = x ∧ push₂ c₂ b = y ∧ (∀ w, Q' a w = Q x (push₂ c₁ w)) ∧
      (∀ w, Q' b w = P y (push₂ c₂ w)) ∧ Q' a b = 0 := by
    intro x y
    obtain ⟨α, a, hα, ha, hax, haw⟩ := lift c₁ hQ hμ₁ (range i₁) x
    obtain ⟨β, b, hβ, hb, hby, hbw⟩ := lift c₂ hP hμ₂ (range i₂) y
    refine ⟨a, b, hax, hby, haw, hbw, ?_⟩
    have hz : ∀ {X : ClosedFour} (c : C(W'.carrier, X.carrier))
        {φ : singularCocyclesB ℤ X.carrier ℤ 2}, singularCochainMap ℤ ℤ 2 c φ.1 ∈
          relativeCocycles ℤ W'.carrier ℤ ((𝓡∂ 4).boundary W'.carrier) 2 := fun {X} c {φ} =>
      mem_relativeCocycles_of_mem (mem_singularCocycles_iff.2 (by
        rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2, map_zero]))
    rw [hQ'.2 μ ⟨_, hz c₁⟩ ⟨_, hz c₂⟩ a b hμ ha hb, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    obtain ⟨V, hV, hτV⟩ := hsmall τ hτ
    rw [cochainCup_eq_cochainCupAux, cochainCupAux_apply]
    dsimp only
    rcases hV with rfl | rfl
    · rw [show singularCochainMap ℤ ℤ 2 c₁ α.1
          ((TopCat.toSSet.obj (TopCat.of W'.carrier)).map (frontFace 2 (2 + 2)).op τ) = 0 from
        hα _ fun t => hτV (stdSimplex.map (frontFace 2 (2 + 2)).toOrderHom t)]
      simp
    · rw [show singularCochainMap ℤ ℤ 2 c₂ β.1
          ((TopCat.toSSet.obj (TopCat.of W'.carrier)).map (backFace 2 (2 + 2)).op τ) = 0 from
        hβ _ fun t => hτV (stdSimplex.map (backFace 2 (2 + 2)).toOrderHom t)]
      simp
  -- so each lift dies in the other summand, up to the radical
  have cross₁ : ∀ {x a}, push₂ c₁ a = x → (∀ w, Q' a w = Q x (push₂ c₁ w)) → push₂ c₂ a = 0 := by
    intro x a _ haw
    refine hPi (LinearMap.ext fun y => ?_)
    obtain ⟨a', b, -, -, haw', hbw, hab⟩ := key x y
    rw [map_zero, LinearMap.zero_apply, form_symm hP, ← hbw a, form_symm hQ', haw b, ← haw' b, hab]
  have cross₂ : ∀ {y b}, (∀ w, Q' b w = P y (push₂ c₂ w)) → Q (push₂ c₁ b) = 0 := by
    intro y b hbw
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b', -, -, haw, hbw', hab⟩ := key x y
    rw [LinearMap.zero_apply, form_symm hQ, ← haw b, form_symm hQ', hbw a, ← hbw' a,
      form_symm hQ', hab]
  refine ⟨c₁, c₂, hbij, hread₁, hread₂, ho₁, hp₁, fun z w => ?_⟩
  obtain ⟨a, b, hax, hby, haw, hbw, -⟩ := key (push₂ c₁ z) (push₂ c₂ z)
  obtain ⟨r, -, hrx, -, hrw, -, -⟩ := key (-push₂ c₁ b) 0
  have e : z = a + b + r := hbij.1 <| by
    simp only [map_add, hax, hby, hrx, cross₁ hax haw, cross₁ hrx hrw, add_zero, zero_add,
      add_neg_cancel_right]
  conv_lhs => rw [e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, haw, hbw, hrw,
    map_neg, cross₂ hbw, neg_zero, LinearMap.zero_apply, add_zero]

end HandleCalculus.Wall

end
