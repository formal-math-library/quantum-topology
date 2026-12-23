/-
Surfaces that meet in pairs give dual classes.
-/
import Canon.Lemmas.Knot.Solvable.DerivedCovering
import Canon.Lemmas.Knot.Solvable.DualClasses
import Canon.Lemmas.Knot.Solvable.LiftedNumber
import Canon.Lemmas.Knot.Solvable.PushNumber
import Canon.Lemmas.Knot.Solvable.WallNumber
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverOrientation
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses

/-!
# Dual classes from surfaces

Let the second homology of a compact 4-manifold `W` have a basis of framed surfaces `L_i` and `D_i`
that are disjoint except that `L_i` meets `D_i` transversely in one point.  Let the loops of the
`L_i` lie in the `a`-th and those of the `D_i` in the `b`-th derived subgroup of `π₁(W)`, for
`b ≤ a`.  The surfaces `L_i` lift to the covering of the `a`-th derived subgroup, and the `D_i` lift
to that of the `b`-th, where the image of the lift of `L_i` meets one of the translates of the lift
of `D_i`.  So the classes of the lifts are dual classes of the levels `a` and `b`.

The `D_i` may meet one another.

## Main results

* `Supplements.hasDualClasses_of_dualSurfaces`: the dual classes.
* `Supplements.hasDualClasses_of_surfaces`: the case of disjoint `D_i`.
-/

open Supplements AlgebraicTopology CategoryTheory Set Topology MixedLemmas MixedLemmas.HalfSolvable

noncomputable section

namespace TopManifold

/-- The class of a surface comes from the surface. -/
theorem exists_push_eq_of_isSurfaceClass {X : Type} [TopologicalSpace X] {S : Set X} {d : H₂ X}
    (h : IsSurfaceClass S d) : ∃ c : H₂ S, push₂ ⟨Subtype.val, continuous_subtype_val⟩ c = d := by
  obtain ⟨z, hz, hzS, rfl⟩ := FarTopology.Rho.exists_surfaceCycle h
  obtain ⟨w, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) IsEmbedding.subtypeVal
    (singularChainsIn_mono (by simp) 2 hzS)
  have hw : singularChainBoundary _ 2 w = 0 := singularChainPush_injective 1
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) Subtype.val_injective
    ((singularChainBoundary_singularChainPush 2 _ w).symm.trans (by rw [hz, map_zero]))
  exact ⟨_, homologyMap_cycleClass_symm _ w hw⟩

/-- Classes that come from spaces with disjoint images in the interior, one of them closed, have the
intersection number zero. -/
theorem isIntersectionNumber_zero_of_isClosed {P Q X : Type} [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace X] (hX : IsTopologicalManifold (2 + 2) X)
    (o : Orientation (2 + 2) X) {f : C(P, X)} {g : C(Q, X)} (hg : IsClosed (range g))
    (hf' : ∀ p, f p ∈ manifoldInterior (2 + 2) X) (hg' : ∀ q, g q ∈ manifoldInterior (2 + 2) X)
    (h : ∀ p q, f p ≠ g q) (x : H₂ P) (y : H₂ Q) :
    MixedLemmas.IsIntersectionNumber o (push₂ f x) (push₂ g y) 0 := by
  let U : Set ↥(manifoldInterior (2 + 2) X) := Subtype.val ⁻¹' (range g)ᶜ
  let u : C(U, ↥(manifoldInterior (2 + 2) X)) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 := isIntersectionNumber_zero_of_disjoint hX o (g := u)
    (h := ⟨fun q => ⟨g q, hg' q⟩, by fun_prop⟩)
    (by rw [show range u = U from Subtype.range_coe]; exact hg.isOpen_compl.preimage (by fun_prop))
    (disjoint_left.2 (by rintro _ ⟨z, rfl⟩ ⟨q, hq⟩; exact z.2 ⟨q, congrArg Subtype.val hq⟩))
    (push₂ ⟨fun p => ⟨⟨f p, hf' p⟩, fun ⟨q, hq⟩ => h p q hq.symm⟩, by fun_prop⟩ x) y
  rwa [← push_comp_apply] at h0

/-- **Surfaces with duals give dual classes.**  The duals may meet one another. -/
theorem _root_.Supplements.hasDualClasses_of_dualSurfaces {W : Type} [TopologicalSpace W]
    [CompactSpace W] [ConnectedSpace W] (hW : IsTopologicalManifold (2 + 2) W)
    (o : Orientation (2 + 2) W) {a b : ℕ} (hab : b ≤ a) {k : ℕ} {S : Fin k ⊕ Fin k → Set W}
    (B : Module.Basis (Fin k ⊕ Fin k) ℤ (H₂ W))
    (hL : ∀ j, IsFramedDerivedSurface a (S (.inl j)))
    (hD : ∀ j, IsFramedDerivedSurface b (S (.inr j)))
    (hd : ∀ j, IsSurfaceClass (S (.inr j)) (B (.inr j)))
    (hS : (∀ i, MeetOnceTransversely (S (.inl i)) (S (.inr i))) ∧
      ∀ i t, t ≠ .inl i → t ≠ .inr i → Disjoint (S (.inl i)) (S t)) :
    HasDualClasses a b W := by
  classical
  have := hW.2.1
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty W)
  -- the two coverings
  obtain ⟨E, _, q, e, he, hq, hqs, _, hqN, hql⟩ :=
    FurtherNotions.Wall.exists_derivedCovering hW.semilocallySimplyConnected b x₀
  obtain ⟨E', _, p, e', he', hp, hps, _, hpN, hpl⟩ :=
    FurtherNotions.Wall.exists_derivedCovering hW.semilocallySimplyConnected a x₀
  have hE : IsTopologicalManifold (2 + 2) E := isTopologicalManifold_of_isCoveringMap hW
    hq.isCoveringMap
  have hE' : IsTopologicalManifold (2 + 2) E' := isTopologicalManifold_of_isCoveringMap hW
    hp.isCoveringMap
  have := hE.2.1
  have := hE'.2.1
  have := hE'.locallyPathConnectedSpace
  obtain ⟨r, rfl, rfl⟩ := hql E' p e' e (he.trans he'.symm) (by
    rintro _ ⟨γ, rfl⟩
    have h : MulOpposite.op (FundamentalGroup.map p e' γ) ∈
        (FundamentalGroup.Concat.map p (rfl : p e' = p e')).range :=
      ⟨MulOpposite.op γ, congrArg MulOpposite.op (by simp [FundamentalGroup.mapOfEq_apply])⟩
    rw [hpN, FurtherNotions.Wall.op_mem_derivedSeries_iff] at h
    exact derivedSeries_antitone _ hab h)
  -- the orientations of the coverings
  obtain ⟨O, hO, hOo⟩ := o.exists_isOrientation (d := 3) hW
  have hOo' : ∀ z x, O z x → relChainClass {x}ᶜ (2 + 2) z = (o.toFun x).val :=
    fun z x h => ((hOo z x).1 h).2
  obtain ⟨π, o₁, hπp, hπ, hint, ho₁⟩ :=
    exists_orientation_pullback (d := 3) hW hp.isCoveringMap.isLocalHomeomorph hO
  obtain ⟨π', o₂, hπq, hπ', hint', ho₂⟩ :=
    exists_orientation_pullback (d := 3) hW hq.isCoveringMap.isLocalHomeomorph hO
  have hoq := exists_preservesOn_nhds hq.isCoveringMap.isLocalHomeomorph hO hOo' hπq hπ' ho₂
  -- the Lagrangian
  obtain ⟨l, u, hl, hu, hF⟩ := exists_tubeClasses hW.isOpen_manifoldInterior hO hOo' hπp hπ hint ho₁
    (fun T _ _ _ f s hf => have ⟨a, ha⟩ := hps (f s)
      have ⟨F, _, hF⟩ := hpl T f s a ha hf; ⟨F, hF⟩) hL hD hd hS
  choose F c hFp hFc using hF
  -- the duals
  have hG : ∀ j, CompactSpace (S (.inr j)) ∧ ∃ (G : C(S (.inr j), E)) (w : W) (h : w ∈ S (.inl j))
      (h' : w ∈ S (.inr j)), S (.inl j) ∩ S (.inr j) = {w} ∧ (∀ s, q (G s) = s) ∧
        G ⟨w, h'⟩ = r (F j ⟨w, h⟩) := fun j => by
    obtain ⟨⟨g, hg⟩, -, hN⟩ := hD j
    have := hg.connectedSpace
    have : LocallyPathConnectedSpace (S (.inr j)) :=
      hg.isTopologicalManifold.locallyPathConnectedSpace
    have : PathConnectedSpace (S (.inr j)) := hg.isTopologicalManifold.pathConnectedSpace
    obtain ⟨w, hw, -⟩ := hS.1 j
    have hw' : w ∈ S (.inl j) ∩ S (.inr j) := hw ▸ mem_singleton w
    obtain ⟨G, hG, hqG⟩ := hql (S (.inr j)) ⟨Subtype.val, continuous_subtype_val⟩ ⟨w, hw'.2⟩
      (r (F j ⟨w, hw'.1⟩)) (hFp j _) (hN _)
    exact ⟨hg.compactSpace, G, w, hw'.1, hw'.2, hw, fun s => congrArg (fun f => f s) hqG, hG⟩
  choose hDc G w hwL hwD hw hGq hGw using hG
  choose c' hc' using fun j => exists_push_eq_of_isSurfaceClass (hd j)
  let d : Fin k → H₂ E := fun j => push₂ (G j) (u j • c' j)
  have hqd : ∀ j, push₂ q (d j) = u j • B (.inr j) := fun j => by
    rw [← push_comp_apply, map_zsmul, ← hc']
    congr 3
    exact ContinuousMap.ext (hGq j)
  -- the Lagrangian is disjoint from the translates of the duals
  have h0 : ∀ i j (τ : deckTransformations q), ¬ (i = j ∧ τ = 1) →
      MixedLemmas.IsIntersectionNumber o₂ (push₂ r (l i)) (push₂ (τ.1 : C(E, E)) (d j)) 0 :=
    fun i j τ hne => by
    have hqτ : ∀ x, q (τ.1 x) = q x := congrFun τ.2
    rw [← hFc i, ← push_comp_apply, ← push_comp_apply]
    have := hDc j
    refine isIntersectionNumber_zero_of_isClosed hE o₂
      (isCompact_range (ContinuousMap.continuous _)).isClosed (fun s => hint' _ ?_)
      (fun s => hint' _ ?_) (fun s t h => ?_) _ _
    · exact (hFp i s).symm ▸ IsFramedSurface.subset_compl_boundary (hL i) s.2
    · show q (τ.1 (G j s)) ∈ _
      rw [hqτ, hGq]
      exact IsFramedSurface.subset_compl_boundary (hD j) s.2
    · have h1 : (s : W) = t := (hFp i s).symm.trans ((congrArg q h).trans ((hqτ _).trans (hGq j t)))
      by_cases hij : i = j
      · subst hij
        have h2 : (s : W) = w i := (hw i).subset ⟨s.2, h1 ▸ t.2⟩
        obtain rfl : s = ⟨w i, hwL i⟩ := Subtype.ext h2
        obtain rfl : t = ⟨w i, hwD i⟩ := Subtype.ext h1.symm
        refine hne ⟨rfl, Subtype.ext (Homeomorph.ext (congrFun (hq.isCoveringMap.eq_of_comp_eq
          τ.1.continuous continuous_id τ.2 (G i ⟨w i, hwD i⟩) (h.symm.trans (hGw i).symm))))⟩
      · exact disjoint_left.1 (hS.2 i (.inr j) Sum.inr_ne_inl fun h =>
          hij (Sum.inr_injective h).symm) s.2 (h1 ▸ t.2)
  have hid : ∀ z, push₂ ((1 : deckTransformations q).1 : C(E, E)) z = z := fun z => by
    rw [push₂, show ((1 : deckTransformations q).1 : C(E, E)) = .id E from rfl, TopCat.ofHom_id,
      CategoryTheory.Functor.map_id]
    rfl
  -- the value at the common point is found in the base
  have h1 : ∀ i, MixedLemmas.IsIntersectionNumber o₂ (push₂ r (l i)) (d i) 1 := fun i => by
    obtain ⟨m, hm⟩ := MixedLemmas.exists_isIntersectionNumber hE two_pos o₂ (push₂ r (l i)) (d i)
    have h2 := FurtherNotions.Wall.isIntersectionNumber_push_finsum hE hW hq hqs hoq
      (x := push₂ r (l i)) (y := d i) (c := fun τ => if τ = 1 then m else 0) fun τ => by
        split_ifs with hτ
        · rwa [hτ, hid]
        · exact h0 i i τ fun h => hτ h.2
    have h3 := hu i i
    rw [if_pos rfl, push_comp_apply, ← hqd] at h3
    rw [finsum_eq_single _ 1 fun τ hτ => if_neg hτ, if_pos rfl] at h2
    rwa [← h2.eq hW two_pos h3]
  refine ⟨E', E, inferInstance, inferInstance, r, q, e', o₁, o₂, k, l, d, fun i j => ?_,
    fun i j => ?_, ?_⟩
  · have h2 := FurtherNotions.Wall.isIntersectionNumber_of_deck (P := False) hp hps
      ⟨o, exists_preservesOn_nhds hp.isCoveringMap.isLocalHomeomorph hO hOo' hπp hπ ho₁⟩ hpN
      (x := l i) (y := l j) fun τ => by
        rw [if_neg fun h => h.1]
        refine hl i j τ.1 (congrFun τ.2) (or_iff_not_imp_left.2 fun hτ x hx => hτ ?_)
        exact Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq τ.1.continuous continuous_id
          τ.2 x hx))
    rwa [if_neg id] at h2
  · refine FurtherNotions.Wall.isIntersectionNumber_of_deck hq hqs ⟨o, hoq⟩ hqN fun τ => ?_
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (hid (d i)).symm ▸ h1 i
    · exact h0 i j τ h
  · rw [rank_eq_card_basis B]
    simp [two_mul]

/-- **Surfaces that meet in pairs give dual classes.** -/
theorem _root_.Supplements.hasDualClasses_of_surfaces {W : Type} [TopologicalSpace W]
    [CompactSpace W] [ConnectedSpace W] (hW : IsTopologicalManifold (2 + 2) W)
    (o : Orientation (2 + 2) W) {a b : ℕ} (hab : b ≤ a) {k : ℕ} {S : Fin k ⊕ Fin k → Set W}
    (B : Module.Basis (Fin k ⊕ Fin k) ℤ (H₂ W))
    (hL : ∀ j, IsFramedDerivedSurface a (S (.inl j)))
    (hD : ∀ j, IsFramedDerivedSurface b (S (.inr j)))
    (hd : ∀ j, IsSurfaceClass (S (.inr j)) (B (.inr j)))
    (hS : (∀ i, MeetOnceTransversely (S (.inl i)) (S (.inr i))) ∧
      ∀ s t : Fin k ⊕ Fin k, s ≠ t → s.swap ≠ t → Disjoint (S s) (S t)) :
    HasDualClasses a b W :=
  hasDualClasses_of_dualSurfaces hW o hab B hL hD hd
    ⟨hS.1, fun i t h h' => hS.2 (.inl i) t h.symm h'.symm⟩

end TopManifold
