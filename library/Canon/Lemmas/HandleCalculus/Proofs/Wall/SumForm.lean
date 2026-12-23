/-
The intersection form of a connected sum is the orthogonal sum.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumHomology
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmallFundamentalCycle

/-!
# The intersection form of a connected sum

The collapse of a sum onto a summand carries fundamental cycles to fundamental cycles.  A cocycle
may be made zero on a contractible part, so pull-backs of cocycles of the two summands cup to zero
on a fine fundamental cycle.  Hence the form of a sum is the orthogonal sum of the forms of the
summands, read through the two collapses.

## Main results

* `HandleCalculus.Wall.isFundamentalCycle_push_collapse`: collapses have degree one.
* `HandleCalculus.Wall.exists_isVanishingOn_isCapClass`: duals vanishing on a set without second
  cohomology.
* `HandleCalculus.Wall.exists_sumData_formEquiv`, `HandleCalculus.Wall.exists_sum_formEquiv`: the
  form of an interior sum.
-/

open Set Function Filter Topology Metric CategoryTheory AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

section Manifold

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) 1 M] [BoundarylessManifold (𝓡∂ 4) M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) ∞ N] [IsManifold (𝓡∂ 4) 1 N] [BoundarylessManifold (𝓡∂ 4) N]

omit [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ N] in
/-- **A collapse has degree one.**  If `c` is inverse to the positive local diffeomorphism `j`
off a set which every component misses somewhere, and takes no other value there, it carries
fundamental cycles to fundamental cycles. -/
theorem isFundamentalCycle_push_collapse [LocallyConnectedSpace M]
    {o : Orientation (𝓡∂ 4) M} {o' : Orientation (𝓡∂ 4) N}
    {μ : singularChain N (2 + 2)} (hμ : IsFundamentalCycle o' μ) (c : C(N, M)) (j : M → N)
    {K : Set M} (hKc : IsClosed K)
    (hjd : ∀ x ∉ K, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x)
    (hjo : ∀ x ∉ K, o.PreservesAt o' j x) (hcj : ∀ x ∉ K, c (j x) = x)
    (hu : ∀ z, c z ∉ K → z = j (c z)) (hK : ∀ y, ∃ p ∈ connectedComponent y, p ∉ K) :
    IsFundamentalCycle o (singularChainPush (2 + 2) c μ) := by
  obtain ⟨hn, -, hloc⟩ := isFundamentalCycle_iff.1 hμ
  have hb : singularChainBoundary M (2 + 2) (singularChainPush (2 + 2) c μ) = 0 := by
    rw [singularChainBoundary_singularChainPush (2 + 2) c μ]
    exact (congrArg _ (boundary_fundamentalCycle hμ)).trans (map_zero _)
  refine isFundamentalCycle_iff.2 ⟨hn, by rw [hb]; exact Submodule.zero_mem _, fun y _ => ?_⟩
  obtain ⟨p, hp, hpK⟩ := hK y
  have hd := hjd p hpK
  have hev : c ∘ j =ᶠ[𝓝 p] id :=
    eventually_of_mem (hKc.isOpen_compl.mem_nhds hpK) fun x hx => hcj x hx
  have hcd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) c (j p) := by
    have h1 : ∀ᶠ z in 𝓝 (j p), hd.localInverse z ∈ Kᶜ :=
      hd.localInverse_contMDiffAt.continuousAt.eventually_mem (hKc.isOpen_compl.mem_nhds
        (by rw [hd.localInverse_left_inv hd.localInverse_mem_target]; exact hpK))
    refine (hd.localInverse_contMDiffAt.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [h1, hd.localInverse_eventuallyEq_right] with z hz hz'
    conv_lhs => rw [show z = j (hd.localInverse z) from hz'.symm]
    exact hcj _ hz
  have ho : o'.PreservesAt o c (j p) :=
    Orientation.PreservesAt.of_comp_right (hjo p hpK)
      (Orientation.PreservesAt.congr_of_eventuallyEq (Orientation.Preserves.id o p) hev.symm)
      hcd (hd.contMDiffAt.mdifferentiableAt (by simp))
  have hfirst := IsLocalCycleAt.push (o := o') (o' := o) hn c
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint hcd ho
    (fun z hz => (hu z (by rw [hz, hcj p hpK]; exact hpK)).trans
      (congrArg j (hz.trans (hcj p hpK)))) (hloc (j p) BoundarylessManifold.isInteriorPoint)
  rw [hcj p hpK] at hfirst
  exact hfirst.of_isPreconnected hn isOpen_connectedComponent isPreconnected_connectedComponent
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by rw [hb]; exact Submodule.zero_mem _) hp
    mem_connectedComponent

omit [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] in
/-- A class has a dual cocycle which is zero on a given set without second cohomology. -/
theorem exists_isVanishingOn_isCapClass {o : Orientation (𝓡∂ 4) M}
    {μ : singularChain M (2 + 2)} (hμ : IsFundamentalCycle o μ) {x : H₂ M}
    {α : singularCocyclesB ℤ M ℤ 2} (hα : IsHomologyIntersectionForm.IsCapClass μ α.1 x)
    (D : Set M) (hD : Subsingleton (singularCohomologyB ℤ D ℤ 2)) :
    ∃ β : singularCocyclesB ℤ M ℤ 2, IsVanishingOn β.1 D ∧
      IsHomologyIntersectionForm.IsCapClass μ β.1 x := by
  let i : C(D, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoc : singularCochainMap ℤ ℤ 2 i α.1 ∈ singularCocyclesB ℤ D ℤ 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 α.2, map_zero]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((Submodule.Quotient.mk_eq_zero _).1 (hD.elim
      (Submodule.Quotient.mk (⟨_, hcoc⟩ : singularCocyclesB ℤ D ℤ 2) :
        singularCohomologyB ℤ D ℤ 2) 0))
  set ψ := singularCochainExtend ℤ ℤ 1 i η
  set β := α.1 - singularCoboundary ℤ M ℤ 1 ψ with hβdef
  have hβ : β ∈ singularCocyclesB ℤ M ℤ 2 := by
    rw [mem_singularCocycles_iff, hβdef, map_sub, mem_singularCocycles_iff.1 α.2,
      singularCoboundary_singularCoboundary, sub_zero]
  have hres : singularCochainMap ℤ ℤ 2 i β = 0 := by
    rw [hβdef, map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend (R := ℤ) (A := ℤ) 1 i Subtype.val_injective,
      sub_eq_zero]
    exact hη.symm
  refine ⟨⟨β, hβ⟩, fun σ hσ => ?_, ?_⟩
  · have h := congrFun hres (SingularSimplex.ofMap
      ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩, by fun_prop⟩)
    refine Eq.trans (congrArg β (SingularSimplex.ext_toMap fun t => ?_)) h
    rfl
  · have hμ0 := boundary_fundamentalCycle hμ
    refine (IsHomologyIntersectionForm.isCapClass_iff (mem_relativeCocycles_of_mem hβ) hμ.2.1).2 ?_
    rw [hα.eq_cycleClass]
    exact (cycleClass_symm_eq_iff _ _
      (singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl α.1 α.2 μ hμ0)
      (singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl β hβ μ hμ0)).2
      (exists_singularChainBoundary_eq_capChain_sub_left 2 2 (2 + 2) rfl
        (mem_singularCoboundaries_succ_iff.2 ⟨ψ, (sub_sub_cancel α.1 _).symm⟩) μ hμ0)

end Manifold

/-- Evaluation of a pulled-back cocycle is evaluation on the image of a class. -/
theorem singularCocycleEval_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (φ : singularCocyclesB ℤ Y ℤ 2)
    (hφ : singularCochainMap ℤ ℤ 2 f φ.1 ∈ singularCocyclesB ℤ X ℤ 2) (z : H₂ X) :
    singularCocycleEval ℤ 2 ⟨_, hφ⟩ z = singularCocycleEval ℤ 2 φ (push₂ f z) := by
  have h := singularCohomologyB.kronecker_map ℤ f (Submodule.Quotient.mk φ) z (n := 2)
  rw [singularCohomologyB.map_mk] at h
  exact h

open BordismB in
/-- **The form of an interior sum is the orthogonal sum**: there is an isomorphism of the second
homology of the sum with the product of those of the summands which carries the form to the sum
of the two forms; it is given by the collapses, so it reads a class of a summand less the centre
as that class. -/
theorem exists_sumData_formEquiv {S W W' : ClosedFour}
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → W.carrier}
    {i₂ : R4 → S.carrier} {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
    (hd : IsSumData o S W W' i₁ i₂ j₁ j₂)
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)} {P : LinearMap.BilinForm ℤ (H₂ S.carrier)}
    {Q' : LinearMap.BilinForm ℤ (H₂ W'.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q)
    (hP : IsHomologyIntersectionForm S.orientation P)
    (hQ' : IsHomologyIntersectionForm W'.orientation Q')
    (hQi : Injective Q) (hPi : Injective P) :
    ∃ Φ : H₂ W'.carrier ≃ₗ[ℤ] H₂ W.carrier × H₂ S.carrier,
      (∀ z z', Q' z z' = Q (Φ z).1 (Φ z').1 + P (Φ z).2 (Φ z').2) ∧
      (∀ u, Φ (push₂ (isNeck_of_sumData hd).glueLeft u) = (push₂ (inclCompl (i₁ 0)) u, 0)) ∧
      ∀ v, Φ (push₂ (isNeck_of_sumData hd).symm.glueLeft v) =
        (0, push₂ (inclCompl (i₂ 0)) v) := by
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
  -- so each lift dies in the other summand
  have cross₁ : ∀ x a, push₂ c₁ a = x → (∀ w, Q' a w = Q x (push₂ c₁ w)) → push₂ c₂ a = 0 := by
    intro x a _ haw
    refine hPi (LinearMap.ext fun y => ?_)
    obtain ⟨a', b, -, -, haw', hbw, hab⟩ := key x y
    rw [map_zero, LinearMap.zero_apply, form_symm hP, ← hbw a, form_symm hQ', haw b, ← haw' b, hab]
  have cross₂ : ∀ y b, (∀ w, Q' b w = P y (push₂ c₂ w)) → push₂ c₁ b = 0 := by
    intro y b hbw
    refine hQi (LinearMap.ext fun x => ?_)
    obtain ⟨a, b', -, -, haw, hbw', hab⟩ := key x y
    rw [map_zero, LinearMap.zero_apply, form_symm hQ, ← haw b, form_symm hQ', hbw a, ← hbw' a,
      form_symm hQ', hab]
  refine ⟨(AddEquiv.ofBijective ((push₂ c₁).toAddMonoidHom.prod (push₂ c₂).toAddMonoidHom)
    hbij).toIntLinearEquiv, fun z w => ?_, fun u => ?_, fun v => ?_⟩
  · obtain ⟨a, b, hax, hby, haw, hbw, -⟩ := key (push₂ c₁ z) (push₂ c₂ z)
    have e : z = a + b := hbij.1 <| by
      simp only [map_add, hax, hby, cross₁ _ a hax haw, cross₂ _ b hbw, add_zero, zero_add]
    conv_lhs => rw [e, map_add, LinearMap.add_apply, haw, hbw]
    rfl
  · refine Prod.ext ?_ ?_
    · show push₂ c₁ (push₂ hn.glueLeft u) = _
      simpa using hread₁ u 0
    · show push₂ c₂ (push₂ hn.glueLeft u) = _
      simpa using hread₂ u 0
  · refine Prod.ext ?_ ?_
    · show push₂ c₁ (push₂ hn.symm.glueLeft v) = _
      simpa using hread₁ 0 v
    · show push₂ c₂ (push₂ hn.symm.glueLeft v) = _
      simpa using hread₂ 0 v

open BordismB in
/-- The form of an interior sum, without the sum data. -/
theorem exists_sum_formEquiv {S W W' : ClosedFour} (h : IsInteriorSum S W W')
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)} {P : LinearMap.BilinForm ℤ (H₂ S.carrier)}
    {Q' : LinearMap.BilinForm ℤ (H₂ W'.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q)
    (hP : IsHomologyIntersectionForm S.orientation P)
    (hQ' : IsHomologyIntersectionForm W'.orientation Q')
    (hQi : Injective Q) (hPi : Injective P) :
    ∃ Φ : H₂ W'.carrier ≃ₗ[ℤ] H₂ W.carrier × H₂ S.carrier,
      ∀ z z', Q' z z' = Q (Φ z).1 (Φ z').1 + P (Φ z).2 (Φ z').2 := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  obtain ⟨Φ, hΦ, -, -⟩ := exists_sumData_formEquiv hd hQ hP hQ' hQi hPi
  exact ⟨Φ, hΦ⟩

end HandleCalculus.Wall
