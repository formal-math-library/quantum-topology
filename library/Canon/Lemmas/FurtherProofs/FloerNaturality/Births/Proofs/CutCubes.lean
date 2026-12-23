/-
Three disjoint circles of a surface, cut one after the other in all orders.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares

/-!
# Cubes of cuts

Three disjoint circles that do not separate a surface together can be cut one after the other in six
orders. The six surfaces are diffeomorphic by the identity of the surface without the circles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.isConnected_compl_image`: circles that do not separate a
  surface together do not separate it after surgery on one of them.
* `FurtherProofs.FloerNaturality.Cut.exists_cube`: the six orders.
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface}

/-- Sets that do not separate a surface together with a circle do not separate it after surgery on
the circle. -/
theorem isConnected_compl_image {K : Cut F} {B : Set F} (hB : IsClosed (K.cap.toFun '' B))
    (hoff : Disjoint B K.curve.range) (hc : IsConnected (K.curve.range ∪ B)ᶜ) :
    IsConnected (K.cap.toFun '' B)ᶜ := by
  have hA : K.cap.toFun '' (K.curve.range ∪ B)ᶜ = (K.cap.toFun '' B)ᶜ ∩ K.cap.centresᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, K.cap.mapsTo_toFun fun h => hx (.inl h)⟩
      rintro ⟨y, hy, hyx⟩
      exact hx (.inr (K.cap.leftInvOn.injOn (disjoint_left.1 hoff hy) (fun h => hx (.inl h)) hyx ▸
        hy))
    · rintro y ⟨hy, hy'⟩
      exact ⟨K.cap.invFun y, fun h => h.elim (K.cap.mapsTo_invFun hy') fun h => hy
        ⟨_, h, K.cap.rightInvOn hy'⟩, K.cap.rightInvOn hy'⟩
  have hAc : IsConnected ((K.cap.toFun '' B)ᶜ ∩ K.cap.centresᶜ) := hA ▸ hc.image _
    (K.cap.contMDiffOn_toFun.continuousOn.mono (compl_subset_compl.2 subset_union_left))
  exact hAc.subset_closure inter_subset_left ((dense_compl_of_finite (EuclideanSpace ℝ (Fin 2))
    CutAndCap.finite_centres).open_subset_closure_inter hB.isOpen_compl)

/-- Disjoint sets off a circle are disjoint after surgery on it. -/
theorem disjoint_image_toFun (K : Cut F) {A B : Set F} (hA : Disjoint A K.curve.range)
    (hB : Disjoint B K.curve.range) (h : Disjoint A B) :
    Disjoint (K.cap.toFun '' A) (K.cap.toFun '' B) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact disjoint_left.1 h hx
    (K.cap.leftInvOn.injOn (disjoint_left.1 hB hy) (disjoint_left.1 hA hx) hyx ▸ hy)

/-- A dense set is dense after surgery. -/
theorem dense_image_toFun (K : Cut F) {D : Set F} (hD : Dense D) :
    Dense (K.cap.toFun '' (D \ K.curve.range)) := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨y, hyU, hyc⟩ := (dense_compl_of_finite (EuclideanSpace ℝ (Fin 2))
    CutAndCap.finite_centres).inter_open_nonempty U hU hne
  obtain ⟨x, ⟨hx, hxU⟩, hxD⟩ := hD.inter_open_nonempty _
    (K.cap.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      K.curve.isCompact_range.isClosed.isOpen_compl hU)
    ⟨K.cap.invFun y, K.cap.mapsTo_invFun hyc, by
      rwa [mem_preimage, K.cap.rightInvOn hyc]⟩
  exact ⟨K.cap.toFun x, hxU, x, ⟨hxD, hx⟩, rfl⟩

/-- **Three disjoint circles that do not separate the surface together** are cut in all orders. -/
theorem exists_cube {K : Fin 3 → Cut F} (e : ∀ i, (K i).Dual)
    (hc : IsConnected (⋃ i, (K i).curve.range)ᶜ)
    (hd : Pairwise fun i j => Disjoint (K i).curve.range (K j).curve.range ∧
      Disjoint (e i).curve.range (K j).curve.range ∧
      Disjoint (e i).curve.range (e j).curve.range) :
    ∃ (L : ∀ i j, i ≠ j → Cut (K i).base) (d : ∀ i j hij, (L i j hij).Dual)
      (h : ∀ i j (hij : i ≠ j), Diffeo (L i j hij).base (L j i hij.symm).base)
      (M : ∀ i j k (hij : i ≠ j), i ≠ k → j ≠ k → Cut (L i j hij).base)
      (f : ∀ i j k hij hik hjk, (M i j k hij hik hjk).Dual)
      (b : ∀ i j k hij hik (hjk : j ≠ k),
        Diffeo (M i j k hij hik hjk).base (M i k j hik hij hjk.symm).base)
      (t : ∀ i j k (hij : i ≠ j) hik hjk,
        Diffeo (M i j k hij hik hjk).base (M j i k hij.symm hjk hik).base),
      (∀ i j hij, (K i).IsSquare (K j) (L i j hij) (L j i hij.symm) (h i j hij)) ∧
      (∀ i j hij, (e j).IsCarried (d i j hij)) ∧
      (∀ i j k hij hik hjk, (L i j hij).IsSquare (L i k hik) (M i j k hij hik hjk)
        (M i k j hik hij hjk.symm) (b i j k hij hik hjk)) ∧
      (∀ i j k hij hik hjk, (d i k hik).IsCarried (f i j k hij hik hjk)) ∧
      (∀ i j k hij hik hjk, (M i j k hij hik hjk).Induces (M j i k hij.symm hjk hik) (h i j hij)
        (t i j k hij hik hjk)) ∧
      (∀ i j k hij hik hjk, h i j hij '' (f i j k hij hik hjk).curve.range =
        (f j i k hij.symm hjk hik).curve.range) ∧
      ∀ i j k hij hik hjk x, t j k i hjk hij.symm hik.symm
          (b j i k hij.symm hjk hik (t i j k hij hik hjk x)) =
        b k i j hik.symm hjk.symm hij (t i k j hik hij hjk.symm (b i j k hij hik hjk x)) := by
  have hfin : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  have hex : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  have h3 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      IsConnected ((K i).curve.range ∪ ((K j).curve.range ∪ (K k).curve.range))ᶜ :=
    fun {i j k} hij hik hjk => by
      convert hc using 2
      have hs := subset_iUnion fun i => (K i).curve.range
      refine Subset.antisymm (union_subset (hs i) (union_subset (hs j) (hs k)))
        (iUnion_subset fun l => ?_)
      rcases hfin i j k hij hik hjk l with rfl | rfl | rfl
      exacts [subset_union_left, subset_union_left.trans subset_union_right,
        subset_union_right.trans subset_union_right]
  have h2 : ∀ {i j : Fin 3}, i ≠ j → IsConnected ((K i).curve.range ∪ (K j).curve.range)ᶜ :=
    fun {i j} hij => by
      obtain ⟨k, hik, hjk⟩ := hex i j
      have h := h3 hij hik hjk
      rw [← union_assoc, compl_union] at h
      have hU := ((K i).curve.isCompact_range.union (K j).curve.isCompact_range).isClosed
      exact h.subset_closure inter_subset_left
        ((dense_compl_range_curve _).open_subset_closure_inter hU.isOpen_compl)
  choose L r hL using fun i j (hij : i ≠ j) => exists_isAlong (hd hij).1 (h2 hij)
  choose h hh using fun i j hij => (hL i j hij).exists_isSquare (hL j i hij.symm)
  choose d hde using fun i j (hij : i ≠ j) => (e j).exists_isCarried (L := L i j hij)
    (hd hij.symm).2.1 (hd hij.symm).1 (hL i j hij).range_curve
  have hLd : ∀ i j k hij hik, j ≠ k →
      Disjoint (L i j hij).curve.range (L i k hik).curve.range := fun i j k hij hik hjk => by
    rw [(hL i j hij).range_curve, (hL i k hik).range_curve]
    exact (K i).disjoint_image_toFun (hd hij.symm).1 (hd hik.symm).1 (hd hjk).1
  have hLc : ∀ i j k hij hik, j ≠ k →
      IsConnected ((L i j hij).curve.range ∪ (L i k hik).curve.range)ᶜ := by
    intro i j k hij hik hjk
    have hB := ((L i j hij).curve.isCompact_range.union (L i k hik).curve.isCompact_range).isClosed
    have hU : (L i j hij).curve.range ∪ (L i k hik).curve.range =
        (K i).cap.toFun '' ((K j).curve.range ∪ (K k).curve.range) := by
      rw [(hL i j hij).range_curve, (hL i k hik).range_curve]
      exact (image_union ..).symm
    rw [hU] at hB ⊢
    exact isConnected_compl_image hB ((hd hij.symm).1.union_left (hd hik.symm).1) (h3 hij hik hjk)
  choose M s hM using fun i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) =>
    exists_isAlong (hLd i j k hij hik hjk) (hLc i j k hij hik hjk)
  choose b hb using fun i j k hij hik hjk =>
    (hM i j k hij hik hjk).exists_isSquare (hM i k j hik hij hjk.symm)
  choose f hf using fun i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) =>
    (d i k hik).exists_isCarried (K' := L i j hij) (L := M i j k hij hik hjk) (by
      rw [← (hde i k hik).image_curve, (hL i j hij).range_curve]
      exact (K i).disjoint_image_toFun (hd hik.symm).2.1 (hd hij.symm).1 (hd hjk.symm).2.1)
      (hLd i k j hik hij hjk.symm) (hM i j k hij hik hjk).range_curve
  have ht : ∀ i j k hij hik hjk, ∃ t : Diffeo (M i j k hij hik hjk).base
      (M j i k hij.symm hjk hik).base, (M i j k hij hik hjk).Induces (M j i k hij.symm hjk hik)
        (h i j hij) t := fun i j k hij hik hjk => by
    have hpos := lt_min (lt_min (hM i j k hij hik hjk).pos (hM j i k hij.symm hjk hik).pos)
      (lt_min (hL i k hik).pos (hL j k hjk).pos)
    refine exists_induces_of_band (h i j hij) (.inl rfl) (.inl rfl) hpos fun q hq => ?_
    simp only [lt_min_iff] at hq
    obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hq
    rw [one_mul, one_mul, (hM i j k hij hik hjk).band_eq q h1, (hL i k hik).band_eq q h2,
      (hM j i k hij.symm hjk hik).band_eq q h1', (hL j k hjk).band_eq q h2']
    exact (hh i j hij).apply_toFun _ fun h => h.elim ((hL i k hik).notMem q h2)
      ((hL j k hjk).notMem q h2')
  choose t ht using ht
  refine ⟨L, d, h, M, f, b, t, hh, hde, hb, hf, ht, fun i j k hij hik hjk => ?_,
    fun i j k hij hik hjk x => ?_⟩
  · rw [← (hf i j k hij hik hjk).image_curve, ← (hf j i k hij.symm hjk hik).image_curve,
      ← (hde i k hik).image_curve, ← (hde j k hjk).image_curve]
    have key : ∀ y ∈ (e k).curve.range, h i j hij ((L i j hij).cap.toFun ((K i).cap.toFun y)) =
        (L j i hij.symm).cap.toFun ((K j).cap.toFun y) := fun y hy =>
      (hh i j hij).apply_toFun y fun h =>
        h.elim (disjoint_left.1 (hd hik.symm).2.1 hy) (disjoint_left.1 (hd hjk.symm).2.1 hy)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (key y hy).symm⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, key y hy⟩
  · -- the points off the three circles are dense
    let τ : ∀ i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k), F → (M i j k hij hik hjk).base :=
      fun i j k hij hik hjk y =>
        (M i j k hij hik hjk).cap.toFun ((L i j hij).cap.toFun ((K i).cap.toFun y))
    have hLm : ∀ i j hij, ∀ y ∉ (K i).curve.range, y ∉ (K j).curve.range →
        (K i).cap.toFun y ∉ (L i j hij).curve.range := fun i j hij y hi hj h =>
      hj (((hL i j hij).toFun_mem_iff hi).1 h)
    have hτt : ∀ i j k hij hik hjk, ∀ y, (∀ i, y ∉ (K i).curve.range) →
        t i j k hij hik hjk (τ i j k hij hik hjk y) = τ j i k hij.symm hjk hik y :=
      fun i j k hij hik hjk y hy => by
        refine ((ht i j k hij hik hjk).apply_toFun _ fun h => ?_).trans
          (congrArg (M j i k hij.symm hjk hik).cap.toFun ((hh i j hij).apply_toFun y fun h =>
            h.elim (hy i) (hy j)))
        exact hLm i k hik y (hy i) (hy k) (((hM i j k hij hik hjk).toFun_mem_iff
          (hLm i j hij y (hy i) (hy j))).1 h)
    have hτb : ∀ i j k hij hik hjk, ∀ y, (∀ i, y ∉ (K i).curve.range) →
        b i j k hij hik hjk (τ i j k hij hik hjk y) = τ i k j hik hij hjk.symm y :=
      fun i j k hij hik hjk y hy => (hb i j k hij hik hjk).apply_toFun _ fun h =>
        h.elim (hLm i j hij y (hy i) (hy j)) (hLm i k hik y (hy i) (hy k))
    have hD := (M i j k hij hik hjk).dense_image_toFun ((L i j hij).dense_image_toFun
      ((K i).dense_image_toFun dense_univ))
    refine congrFun (Continuous.ext_on hD (f := fun x => t j k i hjk hij.symm hik.symm
      (b j i k hij.symm hjk hik (t i j k hij hik hjk x))) (g := fun x =>
        b k i j hik.symm hjk.symm hij (t i k j hik hij hjk.symm (b i j k hij hik hjk x)))
      ((t _ _ _ _ _ _).toDiffeomorph.continuous.comp ((b _ _ _ _ _ _).toDiffeomorph.continuous.comp
        (t _ _ _ _ _ _).toDiffeomorph.continuous))
      ((b _ _ _ _ _ _).toDiffeomorph.continuous.comp ((t _ _ _ _ _ _).toDiffeomorph.continuous.comp
        (b _ _ _ _ _ _).toDiffeomorph.continuous)) ?_) x
    rintro _ ⟨_, ⟨⟨_, ⟨⟨y, ⟨-, hyi⟩, rfl⟩, hyj⟩, rfl⟩, hyk⟩, rfl⟩
    have hj : y ∉ (K j).curve.range := fun h => hyj (((hL i j hij).toFun_mem_iff hyi).2 h)
    have hk : y ∉ (K k).curve.range := fun h => hyk (((hM i j k hij hik hjk).toFun_mem_iff hyj).2
      (((hL i k hik).toFun_mem_iff hyi).2 h))
    have hy : ∀ l, y ∉ (K l).curve.range := fun l => by
      rcases hfin i j k hij hik hjk l with rfl | rfl | rfl
      exacts [hyi, hj, hk]
    have h1 := (congrArg (t j k i hjk hij.symm hik.symm)
      ((congrArg (b j i k hij.symm hjk hik) (hτt i j k hij hik hjk y hy)).trans
        (hτb j i k hij.symm hjk hik y hy))).trans (hτt j k i hjk hij.symm hik.symm y hy)
    have h2 := (congrArg (b k i j hik.symm hjk.symm hij)
      ((congrArg (t i k j hik hij hjk.symm) (hτb i j k hij hik hjk y hy)).trans
        (hτt i k j hik hij hjk.symm y hy))).trans (hτb k i j hik.symm hjk.symm hij y hy)
    exact h1.trans h2.symm

end FurtherProofs.FloerNaturality.Cut

end
