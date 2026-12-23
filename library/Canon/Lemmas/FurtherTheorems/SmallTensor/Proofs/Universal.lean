import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FullEmbeddings
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.Generators
import Canon.FurtherTheorems.PerfectStacks.SmallTensor

/-!
# Relative tensor products of small stable infinity-categories

A relative tensor product of presentable stable infinity-categories restricts to one of small ones.
If the bar construction is a fibrewise Ind-completion, balanced functors out of it to a presentable
infinity-category are those out of the small bar construction that are exact in each variable; for
functors to a small infinity-category one passes to its Ind-completion.

## Main results

* `FurtherTheorems.SmallTensor.isEquivalenceBetween_pre_presentable`: functors to presentable targets.
* `FurtherTheorems.SmallTensor.isSmallStableTensor_of_isStableRelativeTensor`: the theorem.
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre)
open FurtherTheorems.PerfectStacks

noncomputable section

namespace FurtherTheorems.SmallTensor

section

variable {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The balanced functors that are exact in each variable. -/
theorem isBalancedExact_homVertexEquiv_symm_iff (G : ((ihom (pullback r l)).obj E) _⦋0⦌) :
    IsBalancedExact p r l ((homVertexEquiv (pullback r l) E).symm G) ↔
      G ∈ balancedWithin (barToBase p r l) (barEnds p r l)
        fun H => IsRightExactInEachVariable H := by
  rw [InfinityCat.homVertexEquiv_symm_eq_homOfVertex]
  refine and_congr (mem_invertingFunctors_iff_homOfVertex _ G).symm ?_
  exact ⟨fun ⟨H, h₁, h₂, h₃⟩ => ⟨H, ⟨h₁, h₂⟩, h₃⟩, fun ⟨H, ⟨h₁, h₂⟩, h₃⟩ => ⟨H, h₁, h₂, h₃⟩⟩

/-- The balanced functors that preserve colimits in each variable. -/
theorem isBalancedCocontinuous_homVertexEquiv_symm_iff
    (G : ((ihom (pullback r l)).obj E) _⦋0⦌) :
    IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm G) ↔
      G ∈ balancedWithin (barToBase p r l) (barEnds p r l)
        fun H => PreservesColimitsInEachVariable.{w} H := by
  rw [InfinityCat.homVertexEquiv_symm_eq_homOfVertex]
  exact and_congr (mem_invertingFunctors_iff_homOfVertex _ G).symm Iff.rfl

end

/-- A balanced functor that is exact in each variable stays one after an exact functor. -/
theorem mem_balancedWithin_pre {S Y U V T E : SSet.{u}} [Quasicategory U] [Quasicategory V]
    [Quasicategory T] [Quasicategory E] {q : Y ⟶ S} {s₀ : S _⦋0⦌}
    {e : (fibre q s₀ : SSet.{u}) ⟶ U ⊗ V} {P : Y ⟶ T}
    (hP : diagramVertex P ∈ balancedWithin q e fun H => IsRightExactInEachVariable H)
    {G : ((ihom T).obj E) _⦋0⦌} (hG : SSet.IsRightExact (homOfVertex G)) :
    ((pre P).app E).app _ G ∈ balancedWithin q e fun H => IsRightExactInEachVariable H := by
  rw [← diagramVertex_homOfVertex_eq G, pre_app_diagramVertex, ← ihom_map_app_diagramVertex]
  exact mem_balancedWithin_map hG hP

/-- Every vertex of `N(Δᵒᵖ)` has an edge to `[0]`. -/
theorem nonempty_edge_zero (s : (NDelta.{u} 1) _⦋0⦌) :
    Nonempty (Edge s (NDelta.pt fun _ => ⦋0⦌)) :=
  ⟨(nerve.edgeMk (Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ (nerveEquiv s).unop
    from fun _ => SimplexCategory.const ⦋0⦌ _ 0))).ofEq (nerveEquiv.symm_apply_apply s) rfl⟩

section

variable {A A' M M' N N' T T' E : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1}
  {p' : A' ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'}
  {P : pullback r l ⟶ T} {P' : pullback r' l' ⟶ T'} {b : pullback r' l' ⟶ pullback r l}
  {j : T' ⟶ T}
  {m : (tensoredUnderlying p' r' : SSet.{w + 1}) ⟶ (tensoredUnderlying p r : SSet.{w + 1})}
  {n : (tensoredUnderlying p' l' : SSet.{w + 1}) ⟶ (tensoredUnderlying p l : SSet.{w + 1})}
  (hP : IsStableRelativeTensor.{w} p r l P)
  (hb : IsFibrewiseIndCompletion.{w} (barToBase p' r' l') (barToBase p r l) b)
  (hs : ∀ s, ∃ (C₀ : SSet.{w + 1}) (e : C₀ ⟶ (fibre (barToBase p' r' l') s : SSet.{w + 1})),
    (∀ n, Small.{w} (C₀.obj n)) ∧ IsEquivalence e)
  (hm : IsIndCompletion.{w} m) (hn : IsIndCompletion.{w} n) (hj : IsIndCompletion.{w} j)
  (hM : IsSmallStable.{w} (tensoredUnderlying p' r' : SSet.{w + 1}))
  (hN : IsSmallStable.{w} (tensoredUnderlying p' l' : SSet.{w + 1}))
  (hT : IsSmallStable.{w} T') (he : IsEquivalence (barEnds p r l))
  (he' : IsEquivalence (barEnds p' r' l'))
  (hc : ∀ h : b ≫ barToBase p r l = barToBase p' r' l', AreNaturallyEquivalent
    (InfinityCat.fibreMap b h (NDelta.pt fun _ => ⦋0⦌) ≫ barEnds p r l)
    (barEnds p' r' l' ≫ (m ⊗ₘ n)))
  (hPb : AreNaturallyEquivalent (P' ≫ j) (b ≫ P))

include hb hs hm hn hM hN he hc in
/-- Balanced functors to a presentable infinity-category restrict to the small bar construction. -/
theorem isEquivalenceBetween_pre_bar [Quasicategory E] (hE : InfinityCat.IsPresentable.{w} E) :
    IsEquivalenceBetween ((pre b).app E)
      (balancedWithin (barToBase p r l) (barEnds p r l)
        fun H => PreservesColimitsInEachVariable.{w} H)
      (balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        fun H => IsRightExactInEachVariable H) := by
  have := quasicategory_nDelta_one.{w + 1}
  obtain ⟨hM, -, M₀, hM₀, m₀, hm₀⟩ := hM
  obtain ⟨hN, -, N₀, hN₀, n₀, hn₀⟩ := hN
  exact isEquivalenceBetween_balancedWithin nonempty_edge_zero hb hs hm hn hM hN
    ⟨M₀, m₀, hM₀, hm₀⟩ ⟨N₀, n₀, hN₀, hn₀⟩ he hc hE

include hP hb hs hm hn hj hM hN hT he he' hc hPb in
/-- The small functor is balanced and exact in each variable. -/
theorem mem_balancedWithin_small :
    diagramVertex P' ∈ balancedWithin (barToBase p' r' l') (barEnds p' r' l')
      fun H => IsRightExactInEachVariable H := by
  obtain ⟨⟨_, hTp⟩, hTs, hPB, -⟩ := hP
  obtain ⟨hT, -, T₀, hT₀, t₀, ht₀⟩ := hT
  have := hT.quasicategory
  have hjf : IsFullEmbedding j := by
    obtain ⟨_, _, -, hf, -⟩ := id hj
    exact isFullEmbedding_of_isFullyFaithful hf
  have hjr := (hj.hasColimitsOfShape_isRightExact ht₀ hT).2
  have := hM.1.quasicategory
  have := hN.1.quasicategory
  refine (mem_balancedWithin_comp_iff hjf hjr he' _).2 ?_
  rw [ihom_map_app_diagramVertex]
  have h := isEquivalenceBetween_pre_bar hb hs hm hn hM hN he hc hTp
  have hPB' : diagramVertex P ∈ balancedWithin (barToBase p r l) (barEnds p r l)
      fun H => PreservesColimitsInEachVariable.{w} H := by
    rw [← isBalancedCocontinuous_homVertexEquiv_symm_iff,
      InfinityCat.homVertexEquiv_symm_eq_homOfVertex, homOfVertex_diagramVertex_eq]
    exact hPB
  have h' := SatakeTheory.app_mem_of_isEquivalenceBetween h hPB'
  rw [pre_app_diagramVertex] at h'
  have := hb.1.1
  have := quasicategory_nDelta_one.{w + 1}
  have := quasicategory_of_innerFibration (barToBase p' r' l')
  refine mem_balancedWithin_of_vertexIso _ _ ?_ h'
  exact areNaturallyEquivalent_iff_natEquiv.1 hPb.symm

include hP hb hs hm hn hj hM hN hT he he' hc hPb in
/-- **The universal property at presentable infinity-categories.** -/
theorem isEquivalenceBetween_pre_presentable [Quasicategory E]
    (hE : InfinityCat.IsPresentable.{w} E) (hEs : IsStableCategory E) :
    IsEquivalenceBetween ((pre P').app E) {G | SSet.IsRightExact (homOfVertex G)}
      (balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        fun H => IsRightExactInEachVariable H) := by
  have hPs := mem_balancedWithin_small hP hb hs hm hn hj hM hN hT he he' hc hPb
  have h₂ := isEquivalenceBetween_pre_bar hb hs hm hn hM hN he hc hE
  obtain ⟨⟨_, hTp⟩, hTs, hPB, hPU⟩ := hP
  obtain ⟨hT, -, T₀, hT₀, t₀, ht₀⟩ := hT
  have := hT.quasicategory
  have := hb.1.1
  have := hb.2.1.1
  have := quasicategory_nDelta_one.{w + 1}
  have := quasicategory_of_innerFibration (barToBase p' r' l')
  have := quasicategory_of_innerFibration (barToBase p r l)
  have h₁ : IsEquivalenceBetween ((pre P).app E) (cocontinuousMaps.{w} T E)
      (balancedWithin (barToBase p r l) (barEnds p r l)
        fun H => PreservesColimitsInEachVariable.{w} H) := by
    obtain ⟨R, hR, hRe⟩ := hPU E ‹_› hE hEs
    rw [← show {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm x)} =
      balancedWithin (barToBase p r l) (barEnds p r l)
        (fun H => PreservesColimitsInEachVariable.{w} H) from
      Set.ext fun G => isBalancedCocontinuous_homVertexEquiv_symm_iff G]
    exact ⟨R, hR, hRe⟩
  have h₃ : IsEquivalenceBetween ((pre (P' ≫ j)).app E) (cocontinuousMaps.{w} T E)
      (balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        fun H => IsRightExactInEachVariable H) := by
    refine isEquivalenceBetween_of_areNaturallyEquivalent (F := (pre (b ≫ P)).app E)
      (AreNaturallyEquivalent.pre hPb.symm)
      (fun _ _ => mem_balancedWithin_of_vertexIso _ _) ?_
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
    exact SatakeTheory.isEquivalenceBetween_comp h₁ h₂
  refine FunctorFamilies.isEquivalenceBetween_of_square_left (Φ := (pre j).app E) (Ψ := 𝟙 _)
    (U := (pre (P' ≫ j)).app E) ?_ (isEquivalenceBetween_pre_rightExact hj hT₀ ht₀ hT hE)
    (SatakeTheory.isEquivalenceBetween_preimage_of_isIso (𝟙 _) fun _ => Iff.rfl) h₃ ?_
  · rw [Category.comp_id, MonoidalClosed.pre_map, NatTrans.comp_app]
  · have := hM.1.quasicategory
    have := hN.1.quasicategory
    exact fun G hG => mem_balancedWithin_pre hPs hG

include hP hb hs hm hn hj hM hN hT he he' hc hPb in
/-- **The universal property at small stable infinity-categories.** -/
theorem isEquivalenceBetween_pre_smallStable
    (hS : DetectsInvertible (Set.range ((P' ≫ j).app (op ⦋0⦌)))) (hE : IsSmallStable.{w} E) :
    IsEquivalenceBetween ((pre P').app E) {G | SSet.IsRightExact (homOfVertex G)}
      (balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        fun H => IsRightExactInEachVariable H) := by
  obtain ⟨hEs, hEi, E₀, hE₀, e₀, he₀⟩ := hE
  have := hEs.quasicategory
  obtain ⟨X, k, hk⟩ : ∃ (X : SSet.{w + 1}) (k : E ⟶ X), IsIndCompletion.{w} k := by
    obtain ⟨_, _, g, h₁, h₂⟩ := id he₀
    obtain ⟨X, k, hk⟩ := exists_isIndCompletion E₀
    exact ⟨X, g ≫ k, hk.equivalence_comp ⟨‹_›, ‹_›, e₀, h₂.symm, h₁.symm⟩⟩
  obtain ⟨hXs, _, hXp⟩ := hk.isStableCategory_isPresentable he₀ hEs
  have hkr := (hk.hasColimitsOfShape_isRightExact he₀ hEs).2
  have hkf : IsFullEmbedding k := by
    obtain ⟨_, _, -, hf, -⟩ := id hk
    exact isFullEmbedding_of_isFullyFaithful hf
  have h := isEquivalenceBetween_pre_presentable hP hb hs hm hn hj hM hN hT he he' hc hPb hXp hXs
  have := hb.1.1
  have := quasicategory_nDelta_one.{w + 1}
  have := quasicategory_of_innerFibration (barToBase p' r' l')
  have := hM.1.quasicategory
  have := hN.1.quasicategory
  have := hT.1.quasicategory
  have hPs := mem_balancedWithin_small hP hb hs hm hn hj hM hN hT he he' hc hPb
  have hb' : ∀ a c, ((ihom (pullback r' l')).obj X).VertexIso a c →
      a ∈ balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        (fun H => IsRightExactInEachVariable H) →
      c ∈ balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        fun H => IsRightExactInEachVariable H :=
    fun _ _ => mem_balancedWithin_of_vertexIso _ _
  have hnat : ∀ G : ((ihom T').obj E) _⦋0⦌, ((pre P').app X).app _ (((ihom T').map k).app _ G) =
      ((ihom _).map k).app _ (((pre P').app E).app _ G) := fun G => by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]
  have h' : IsEquivalenceBetween ((pre P').app X)
      {G | G ∈ {G | SSet.IsRightExact (homOfVertex G)} ∧ G ∈ imageClosure ((ihom T').map k)}
      {G | G ∈ balancedWithin (barToBase p' r' l') (barEnds p' r' l')
          (fun H => IsRightExactInEachVariable H) ∧
        G ∈ imageClosure ((ihom (pullback r' l')).map k)} := by
    refine isEquivalenceBetween_restrict h (fun x hx => hx.1) (fun x hx => hx.1)
      (fun G hG => ⟨fun hG' => ⟨SatakeTheory.app_mem_of_isEquivalenceBetween h hG, ?_⟩,
        fun hG' => ⟨hG, ?_⟩⟩) fun a c hac ha =>
          ⟨hb' a c hac ha.1, mem_imageClosure_of_vertexIso hac ha.2⟩
    · obtain ⟨-, G₀, hG₀⟩ := hG'
      have := nonempty_hoIso_map ((pre P').app X) hG₀
      exact ⟨((pre P').app E).app _ G₀, by rw [← hnat]; exact this⟩
    · obtain ⟨hT, -, T₀, hT₀, t₀, ht₀⟩ := hT
      obtain ⟨G₀, hG₀⟩ := hkf.exists_lift (g := homOfVertex G)
        (mem_imageClosure_of_generators hj hk hT₀ ht₀ hE₀ he₀ hT hEs hEi
          (S := Set.range (P'.app (op ⦋0⦌))) (by rwa [← Set.range_comp]) hG (by
            rintro _ ⟨x, rfl⟩
            obtain ⟨-, F, hF⟩ := hG'
            have h := nonempty_hoIso_map (evalAt X x) hF
            rw [evalAt_app_eq_homOfVertex_app, evalAt_app_eq_homOfVertex_app,
              InfinityCat.homOfVertex_map, homOfVertex_pre_app_vertex] at h
            exact ⟨(homOfVertex F).app _ x, h⟩))
      refine ⟨diagramVertex G₀, ?_⟩
      rw [ihom_map_app_diagramVertex, ← diagramVertex_homOfVertex_eq G]
      exact hG₀
  refine SatakeTheory.isEquivalenceBetween_of_square (Φ := (ihom T').map k) (Ψ := (ihom _).map k)
    (NatTrans.naturality _ _)
    (isEquivalenceBetween_of_isFullEmbedding (hkf.ihom_map T') (fun G => ?_) ?_)
    (isEquivalenceBetween_of_isFullEmbedding (hkf.ihom_map _)
      (mem_balancedWithin_comp_iff hkf hkr he') hb') h' fun G hG => ?_
  · rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, InfinityCat.homOfVertex_map]
    exact (isRightExact_comp_isFullEmbedding_iff hkf hkr).symm
  · intro a c hac ha
    have h := areNaturallyEquivalent_homOfVertex hac
    rw [InfinityCat.homVertexEquiv_symm_eq_homOfVertex,
      InfinityCat.homVertexEquiv_symm_eq_homOfVertex] at h
    exact FoundationalLemmas.isRightExact_of_areNaturallyEquivalent h.symm ha
  · exact mem_balancedWithin_pre hPs hG

include hP hb hs hm hn hj hM hN hT he he' hc hPb in
/-- **Small tensor products from large ones.**  Let `P` exhibit `T` as a relative tensor product of
presentable stable infinity-categories, let the bar construction be a fibrewise Ind-completion of
one of small stable infinity-categories, and let `P` restrict to a functor `P'` from that to a small
`T'` with Ind-completion `T`.  If the values of `P'` detect invertible edges of `T`, then `P'`
exhibits `T'` as the relative tensor product of small stable infinity-categories. -/
theorem isSmallStableTensor_of_isStableRelativeTensor
    (hS : DetectsInvertible (Set.range ((P' ≫ j).app (op ⦋0⦌)))) :
    IsSmallStableTensor.{w} p' r' l' P' := by
  refine ⟨⟨hM, hN, hT⟩, ?_, fun E hE => ?_⟩
  · rw [← homOfVertex_diagramVertex_eq P', ← InfinityCat.homVertexEquiv_symm_eq_homOfVertex]
    exact (isBalancedExact_homVertexEquiv_symm_iff _).2
      (mem_balancedWithin_small hP hb hs hm hn hj hM hN hT he he' hc hPb)
  · have h := isEquivalenceBetween_pre_smallStable hP hb hs hm hn hj hM hN hT he he' hc hPb hS hE
    rwa [← show {x | IsBalancedExact p' r' l' ((homVertexEquiv (pullback r' l') E).symm x)} =
      balancedWithin (barToBase p' r' l') (barEnds p' r' l')
        (fun H => IsRightExactInEachVariable H) from
      Set.ext fun G => isBalancedExact_homVertexEquiv_symm_iff G] at h

end

end FurtherTheorems.SmallTensor
