/-
Dual classes in coverings of an H₁-bordism give a Lagrangian with duals.
-/
import Canon.Lemmas.Knot.Solvable.IsotropicDuals
import Canon.Lemmas.Knot.Solvable.LagrangianClasses
import Canon.Lemmas.Knot.Solvable.LagrangianTower
import Canon.Lemmas.Knot.Solvable.LiftedNumber
import Canon.Lemmas.Knot.Solvable.WallNumber
import Canon.Lemmas.MixedLemmas.Duality.DualLagrangian
import Canon.Lemmas.MixedLemmas.Duality.NoTorsion
import Canon.Lemmas.MixedLemmas.HalfSolvable.HyperbolicForm

/-!
# Dual classes give Lagrangians with duals

Let `W` be an `H₁`-bordism whose second homology has no torsion.  If `W` has dual classes of the
levels `a` and `b`, it contains an `(a)`-Lagrangian with `(b)`-duals: the duals can be chosen
isotropic, and then the images of all the classes are a hyperbolic basis of `H₂(W; ℤ)`.  If the
boundary of `W` is connected, the second homology has no torsion.

## Main results

* `Supplements.HasDualClasses.exists_dualLagrangians`: isotropic duals and a hyperbolic basis.
* `Supplements.HasDualClasses.hasLagrangianWithDuals`: dual classes give a Lagrangian with duals.
* `Supplements.isTorsionFree_of_isH1Bordism`: bordisms with connected boundary.
* `Supplements.hasLagrangianWithDuals_iff`: the two notions agree for connected boundary.
-/

open AlgebraicTopology CategoryTheory Set SingularHomology Topology TopManifold MixedLemmas
  MixedLemmas.HalfSolvable

noncomputable section

namespace Supplements

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)} {a b : ℕ}

/-- The first half of a hyperbolic basis generates a Lagrangian: a direct summand of half the rank
on which the form vanishes. -/
theorem isLagrangian_span_inl {k : ℕ} {H : Type} [AddCommGroup H] [Module ℤ H]
    (B : Module.Basis (Fin k ⊕ Fin k) ℤ H) {Q : H →ₗ[ℤ] H →ₗ[ℤ] ℤ}
    (hQ : ∀ i j, Q (B (.inl i)) (B (.inl j)) = 0) :
    IsComplemented (Submodule.span ℤ (range fun i => B (.inl i))) ∧
      Module.rank ℤ (Submodule.span ℤ (range fun i => B (.inl i))) = k ∧
      ∀ x ∈ Submodule.span ℤ (range fun i => B (.inl i)),
        ∀ y ∈ Submodule.span ℤ (range fun i => B (.inl i)), Q x y = 0 := by
  have hi : LinearIndependent ℤ fun i => B (.inl i) :=
    B.linearIndependent.comp _ Sum.inl_injective
  have hc := B.linearIndependent.isCompl_span_image B.span_eq isCompl_range_inl_range_inr
  rw [← range_comp] at hc
  refine ⟨⟨_, hc⟩, ?_, fun x hx y hy => ?_⟩
  · convert ((rank_span hi).trans (Cardinal.mk_range_eq _ hi.injective)).trans (Cardinal.mk_fin k)
    exact Subsingleton.elim _ _
  · induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy => obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.intro hx hy; exact hQ i j
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' => simp [h, h']
    | smul_left _ _ _ _ _ h | smul_right _ _ _ _ _ h => simp [h]

/-- **Dual Lagrangians.**  If the second homology of an `H₁`-bordism with dual classes has no
torsion, the duals can be chosen isotropic, and then the images of all the classes in the bordism
are a hyperbolic basis of its second homology. -/
theorem HasDualClasses.exists_dualLagrangians [Module.IsTorsionFree ℤ (integralH2 W)]
    (hL : HasDualClasses a b W) (hab : b ≤ a) (h : IsH1Bordism i) :
    ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E)) (q : C(E, W))
      (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E)
      (oW : Orientation (2 + 2) W),
      IsDerivedCovering a (q.comp r) e o' oW ∧ IsDerivedCovering b q (r e) o oW ∧
      ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E)
        (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r)
          (derivedSeries (FundamentalGroup.Concat W (q.comp r e)) a) (l i) (l j) 0) ∧
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
          (derivedSeries (FundamentalGroup.Concat W (q (r e))) b) (d i) (d j) 0) ∧
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
          (derivedSeries (FundamentalGroup.Concat W (q (r e))) b)
          (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
        (∀ i, B (.inl i) = integralH2Map (q.comp r) (l i)) ∧
        (∀ i, B (.inr i) = integralH2Map q (d i)) ∧
        (∀ i j, IsIntersectionNumber oW (B (.inl i)) (B (.inl j)) 0) ∧
        (∀ i j, IsIntersectionNumber oW (B (.inr i)) (B (.inr j)) 0) ∧
        ∀ i j, IsIntersectionNumber oW (B (.inl i)) (B (.inr j)) (if i = j then 1 else 0) := by
  classical
  have hW := h.1
  have := h.2.1
  have := hW.2.1
  have := hW.1.2.1
  let oW : Orientation (2 + 2) W := hW.2.2.1.some
  obtain ⟨E', E, _, _, r, q, e, o', o, -, _, _, hp, hps, hq, ha, hb, ho', ho⟩ :=
    exists_tower hW.1 oW hab (Classical.arbitrary W)
  have hs : Function.Surjective q := .of_comp hps
  obtain ⟨k, l, d, hll, hld, hk⟩ :=
    (hasDualClasses_iff hW.1 hp hps hq ha hb ⟨oW, ho'⟩ ⟨oW, ho⟩).1 hL
  -- the images of the generators in the lower covering
  have hll' (i j) : FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
      (integralH2Map r (l i)) (integralH2Map r (l j)) 0 := by
    obtain ⟨u, hu⟩ := exists_isIntersectionNumber_lift hW.1 hW.1 hp hq.isCoveringMap
      (f := .id W) hW.1.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal (J := r) rfl o' o
    have h1 := FurtherNotions.Wall.isIntersectionNumber_of_deck (P := False) hq hs ⟨oW, ho⟩ hb
      (x := integralH2Map r (l i)) (y := integralH2Map r (l j)) fun τ => by
        have h2 := hu ((τ.1 : C(E, E)).comp r) (ContinuousMap.ext fun c => congrFun τ.2 (r c))
          (l i) (l j) (fun _ => 0) fun σ => by
            have h3 := FurtherNotions.Wall.IsIntersectionNumber.deck (P := False)
              (by rw [if_neg not_false]; exact hll i j) σ
            rwa [if_neg fun h => h.1] at h3
        rw [if_neg fun h => h.1]
        simpa [push_comp_apply] using h2
    rwa [if_neg not_false] at h1
  obtain ⟨d', hld', hdd'⟩ := exists_isotropic_duals hW hll' hld
  -- the intersection numbers of the images in `W`
  have key {x y : integralH2 E} {P : Prop} [Decidable P]
      (h : FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b) x y
        (if P then 1 else 0)) :
      IsIntersectionNumber oW (integralH2Map q x) (integralH2Map q y) (if P then 1 else 0) := by
    have h1 := FurtherNotions.Wall.isIntersectionNumber_push_finsum
      (isTopologicalManifold_of_isCoveringMap hW.1 hq.isCoveringMap) hW.1 hq hs ho h.deck
    rw [finsum_eq_single _ 1 fun τ hτ => if_neg fun h => hτ h.2] at h1
    simpa using h1
  have key0 {x y : integralH2 E} (h : FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e)
      (derivedSeries _ b) x y 0) :
      IsIntersectionNumber oW (integralH2Map q x) (integralH2Map q y) 0 := by
    simpa using key (P := False) (by simpa using h)
  obtain ⟨Q, hQs, hQ⟩ := exists_intersectionForm hW.1 oW
  let B := Module.Basis.mk (linearIndependent_of_isIntersectionNumber hW.1
      (fun i j => key0 (hll' i j)) fun i j => key (hld' i j))
    (top_le_span_of_dual ⟨hQs⟩ (fun i j => ((hQ _ _ _).1 (key0 (hll' i j))).symm)
      (fun i j => ((hQ _ _ _).1 (key (hld' i j))).symm) hk
      fun i j => ((hQ _ _ _).1 (key0 (hdd' i j))).symm)
  have hB (i) : B (.inl i) = integralH2Map q (integralH2Map r (l i)) := Module.Basis.mk_apply _ _ _
  have hB' (i) : B (.inr i) = integralH2Map q (d' i) := Module.Basis.mk_apply _ _ _
  refine ⟨E', E, _, _, r, q, e, o', o, oW, ⟨hp, ‹_›, ha, ho'⟩, ⟨hq, ‹_›, hb, ho⟩, k, l, d', B, hll,
    hdd', hld', fun i => (hB i).trans (push_comp_apply q r (l i)).symm, hB', fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [hB, hB]
    exact key0 (hll' i j)
  · rw [hB', hB']
    exact key0 (hdd' i j)
  · rw [hB, hB']
    exact key (hld' i j)

/-- **Dual classes give a Lagrangian with duals**, if the second homology has no torsion. -/
theorem HasDualClasses.hasLagrangianWithDuals [Module.IsTorsionFree ℤ (integralH2 W)]
    (hL : HasDualClasses a b W) (hab : b ≤ a) (h : IsH1Bordism i) :
    HasLagrangianWithDuals a b h := by
  obtain ⟨E', E, _, _, r, q, e, o', o, oW, hp, hq, k, l, d, B, hll, -, hld, hl, -, h1, h2, h3⟩ :=
    hL.exists_dualLagrangians hab h
  obtain ⟨Q, -, hQ⟩ := exists_intersectionForm h.1.1 oW
  obtain ⟨hc, hr, h0⟩ := isLagrangian_span_inl B fun i j => ((hQ _ _ _).1 (h1 i j)).symm
  rw [funext hl] at hc hr h0
  refine ⟨E', E, _, _, r, q, e, o', o, oW, hp, hq, ⟨k, B, h1, h2, h3⟩, k, l, d, _, hll,
    fun i => ⟨0, 0, by simpa using hll i i, by simp⟩, rfl, hc, hr,
    fun x hx y hy => (hQ x y 0).2 (h0 x hx y hy).symm, hld, ?_⟩
  rw [← B.mk_eq_rank'']
  simp [two_mul]

/-- **No torsion.**  The second homology of an `H₁`-bordism with connected boundary has no
torsion. -/
theorem isTorsionFree_of_isH1Bordism [ConnectedSpace M] (h : IsH1Bordism i) :
    Module.IsTorsionFree ℤ (integralH2 W) := by
  obtain ⟨hW, _, hie, hir, hH⟩ := h
  have := hW.2.1
  have := hW.1.2.1
  obtain ⟨o⟩ := hW.2.2.1
  have hM : IsTopologicalManifold 3 M := (hW.1.boundary (n := 3)).1.of_homeomorph
    (hie.toHomeomorph.trans (Homeomorph.setCongr hir)).symm
  have := hM.pathConnectedSpace
  obtain ⟨O, hO, -⟩ := exists_isOrientation_manifoldInterior (k := 2) hW.1 two_pos o
  refine ⟨fun r hr x y hxy => sub_eq_zero.1 (Duality.eq_zero_of_zsmul_eq_zero (p := 2) hW.1 hie hir
    hH.2 hO hr.ne_zero ?_)⟩
  rw [zsmul_sub, sub_eq_zero]
  exact (int_smul_eq_zsmul _ r x).symm.trans (Eq.trans hxy (int_smul_eq_zsmul _ r y))

/-- **The two notions agree.**  An `H₁`-bordism with connected boundary contains an `(a)`-Lagrangian
with `(b)`-duals exactly if it has dual classes of the levels `a` and `b`. -/
theorem hasLagrangianWithDuals_iff [ConnectedSpace M] (hab : b ≤ a) (h : IsH1Bordism i) :
    HasLagrangianWithDuals a b h ↔ HasDualClasses a b W :=
  have := isTorsionFree_of_isH1Bordism h
  ⟨hasDualClasses_of_hasLagrangianWithDuals, fun hL => hL.hasLagrangianWithDuals hab h⟩

end Supplements
