/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.ComplexCochain
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SphereClasses

/-!
# Products of the classes of pushed curves

Products of the primitives of one folded class with the coboundaries of a lower one, on a small
fundamental cycle of the sphere.

## Main results

* `FurtherTheory.RhoInvariant.IsFoldedClass.cup`: the products with the class of the lower curve
  are values on this curve.
* `FurtherTheory.RhoInvariant.IsFoldedClass.cup_fold`: the products with its fold are zero.
* `FurtherTheory.RhoInvariant.IsFoldedClass.fold_value`: the value of the primitive of a fold on a
  lower curve is a difference of linking numbers.
-/

open Set Topology AlgebraicTopology FarTopology.Rank.Base Knot Knot.HalfSolvable
open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier StandardCut.level)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}
  {e : C(EuclideanSpace ℝ (Fin 3), Sphere₃)} {κ : ℚ} {γ : C(Circle, EuclideanSpace ℝ (Fin 3))}
  {p q : ℝ} {C D : Set (StandardCut.carrier g × ℝ)} {l m x : singularCochain Sphere₃ ℚ 1}

/-- On the open seam the band is injective. -/
theorem disjoint_image_bandSphere (hb : IsOpenEmbedding (seamSphere β)) (hC : C ⊆ seamInterior g)
    (hD : D ⊆ seamInterior g) (h : Disjoint C D) :
    Disjoint (bandSphere β '' C) (bandSphere β '' D) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ hD'
  exact disjoint_left.1 h hy (mem_of_seamSphere_mem hb hD (y := ⟨y, hC hy⟩) hD')

/-- The points below the support are in the open seam. -/
theorem IsFoldedClass.below_subset (h : IsFoldedClass β O e κ γ p q C l m) (hq : q ≤ 1) :
    below C ⊆ seamInterior g := fun _ ⟨_, hs, hy⟩ =>
  ⟨(h.mem _ hy).1, abs_lt.1 (hs.trans_lt ((h.mem _ hy).2.2.trans_le hq))⟩

/-- The support is over itself. -/
theorem IsFoldedClass.subset_folded (h : IsFoldedClass β O e κ γ p q C l m) (hp : 0 ≤ p) :
    C ⊆ folded C := fun y hy => by
  show (y.1, |y.2|) ∈ C
  rwa [abs_of_pos (hp.trans_lt (h.mem y hy).2.1)]

/-- The products with the class of a lower curve are values on this curve. -/
theorem IsFoldedClass.cup (h : IsFoldedClass β O e κ γ p q C l m) (hO : IsOrientation O)
    (hb : IsOpenEmbedding (seamSphere β)) (hp : 0 ≤ p) (hq : q ≤ 1) (hD : IsCompact D)
    (hDi : D ⊆ seamInterior g) (hDq : ∀ y ∈ D, q ≤ |y.2|)
    (hx : IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 x) (bandSphere β '' D)ᶜ)
    {c : singularChain Sphere₃ 3} (hc : IsOrientedFundamentalChain O univ c)
    (hcs : c ∈ singularChainsIn Sphere₃ (bandSphere β '' D)ᶜ 3 ⊔
      singularChainsIn Sphere₃ (bandSphere β '' folded C)ᶜ 3) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 x
        (singularCoboundary ℚ Sphere₃ ℚ 1 l)) c =
      κ * Finsupp.linearCombination ℤ x (loopChain (e.comp γ)) := by
  have hWL : seamLayer β p q ⊆ (bandSphere β '' D)ᶜ := by
    refine disjoint_left.1 (disjoint_image_bandSphere hb (fun y hy => ⟨hy.1, ?_, ?_⟩) hDi
      (disjoint_left.2 fun y hy hyD => ?_))
    · linarith [hy.2.1]
    · exact hy.2.2.trans_le hq
    · have := hDq y hyD
      rw [abs_of_pos (hp.trans_lt hy.2.1)] at this
      exact this.not_gt hy.2.2
  have hx' : x ∈ cocyclesOn (bandSphere β '' D)ᶜ 1 := mem_cocyclesOn.2 hx
  rw [linearCombination_cup_eq_cupPairing hO (show 1 + 2 = 3 from rfl)
    (isOpen_seamLayer hb (by linarith) hq) (h.isCompact.image (bandSphere β).continuous)
    (hD.image (bandSphere β).continuous).isClosed (image_mono h.mem) hWL hx'
    (singularCoboundary_singularCoboundary ..) h.support (hc.mono (subset_univ _))
    (sup_le_sup le_rfl (singularChainsIn_mono (compl_subset_compl.2
      (image_mono (h.subset_folded hp))) 3) hcs)]
  exact h.pairing x (cocyclesOn_anti hWL 1 hx')

/-- The products with the fold of a lower class are zero. -/
theorem IsFoldedClass.cup_fold (h : IsFoldedClass β O e κ γ p q C l m)
    (hb : IsOpenEmbedding (seamSphere β)) (hq : q ≤ 1) (hD : IsCompact D)
    (hDi : D ⊆ seamInterior g) (hDq : ∀ y ∈ D, q ≤ |y.2|)
    (hx : IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 x) (bandSphere β '' D)ᶜ)
    {c : singularChain Sphere₃ 3} (hc : singularChainBoundary Sphere₃ 3 c = 0)
    (hcs : c ∈ singularChainsIn Sphere₃ (bandSphere β '' D)ᶜ 3 ⊔
      singularChainsIn Sphere₃ (bandSphere β '' folded C)ᶜ 3) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 x
      (singularCoboundary ℚ Sphere₃ ℚ 1 m)) c = 0 := by
  have hdisj : Disjoint (bandSphere β '' D) (bandSphere β '' below C) :=
    disjoint_image_bandSphere hb hDi (h.below_subset hq) (disjoint_left.2 fun y hyD ⟨s, hs, hy⟩ =>
      ((hDq y hyD).trans hs).not_gt (h.mem _ hy).2.2)
  have hU : IsOpen (bandSphere β '' D)ᶜ :=
    (hD.image (bandSphere β).continuous).isClosed.isOpen_compl
  have hV : ∀ E : Set (StandardCut.carrier g × ℝ), IsCompact E → IsOpen (bandSphere β '' E)ᶜ :=
    fun E hE => (hE.image (bandSphere β).continuous).isClosed.isOpen_compl
  obtain ⟨z₁, hz₁, wU, hwU, wV, hwV, hw⟩ := exists_finer_cycle hU
    (hV _ (isCompact_folded h.isCompact)) hU (hV _ (isCompact_below h.isCompact))
    (eq_univ_iff_forall.2 fun y => by
      by_cases hy : y ∈ bandSphere β '' D
      · exact Or.inr (disjoint_left.1 hdisj hy)
      · exact Or.inl hy)
    Subset.rfl (compl_subset_compl.2 (image_mono (folded_subset_below C))) hc hcs
  have hz₁0 : singularChainBoundary Sphere₃ 3 z₁ = 0 := by
    have h0 : ∀ w : singularChain Sphere₃ 4,
        singularChainBoundary Sphere₃ 3 (singularChainBoundary Sphere₃ 4 w) = 0 :=
      singularChainBoundary_singularChainBoundary_succ 3
    have h1 := congrArg (singularChainBoundary Sphere₃ 3) hw
    rw [map_add, map_sub, hc, zero_sub, h0, h0, add_zero] at h1
    exact neg_eq_zero.1 h1.symm
  rw [linearCombination_cup_eq_of_small hx (singularCoboundary_singularCoboundary ..)
    h.support_fold (show 3 = 1 + 2 from rfl) hwU hwV hw]
  exact linearCombination_cup_coboundary_eq_zero hx h.support_below (show 3 = 1 + 1 + 1 from rfl)
    hz₁0 hz₁

/-- The value of the primitive of a fold on a curve is the change of the values of the primitive
when the curve goes down from the top. -/
theorem IsFoldedClass.fold_value (h : IsFoldedClass β O e κ γ p q C l m)
    (hb : IsOpenEmbedding (seamSphere β)) (hq : q ≤ 1) {a : C(Circle, StandardCut.carrier g)}
    (ha : ∀ w, (a w : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g) {s u : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hqu : q ≤ u)
    {c d : C(Circle, EuclideanSpace ℝ (Fin 3))} (hc : ∀ w, e (c w) = bandSphere β (a w, s))
    (hd : ∀ w, e (d w) = bandSphere β (a w, u)) :
    Finsupp.linearCombination ℤ m (loopChain (e.comp c)) =
      Finsupp.linearCombination ℤ l (loopChain (e.comp c)) -
        Finsupp.linearCombination ℤ l (loopChain (e.comp d)) := by
  have hpos : ∀ τ : unitInterval, (1 - (τ : ℝ)) * s + τ * u ∈ Ioo (0 : ℝ) 1 := fun τ =>
    (convex_Ioo (0 : ℝ) 1) hs hu (sub_nonneg.2 τ.2.2) τ.2.1 (by ring)
  let G : C(unitInterval × Circle, seamInterior g) :=
    ⟨fun y => ⟨(a y.2, (1 - (y.1 : ℝ)) * s + y.1 * u), ha y.2, by linarith [(hpos y.1).1],
      (hpos y.1).2⟩, by fun_prop⟩
  have hG : (seamFold g).comp G = G := by
    ext1 y
    exact Subtype.ext (Prod.ext rfl (abs_of_pos (hpos y.1).1))
  have key : ∀ x : singularCochain Sphere₃ ℚ 1,
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ 2 (seamSphere β)
          (singularCoboundary ℚ Sphere₃ ℚ 1 x)) (annulusChain G) =
        Finsupp.linearCombination ℤ x (loopChain (e.comp d)) -
          Finsupp.linearCombination ℤ x (loopChain (e.comp c)) := fun x => by
    have h1 := linearCombination_singularChainPush 2 (seamSphere β)
      (singularCoboundary ℚ Sphere₃ ℚ 1 x) (annulusChain G)
    refine h1.symm.trans ?_
    rw [singularChainPush, lmapDomain_annulusChain,
      linearCombination_singularCoboundary_eq (R := ℚ),
      singularChainBoundary_annulusChain _ (e.comp c) (e.comp d) (fun w => ?_) (fun w => ?_),
      map_sub]
    · refine Eq.trans ?_ (hc w).symm
      show bandSphere β (a w, (1 - 0) * s + 0 * u) = _
      rw [sub_zero, one_mul, zero_mul, add_zero]
    · refine Eq.trans ?_ (hd w).symm
      show bandSphere β (a w, (1 - 1) * s + 1 * u) = _
      rw [sub_self, one_mul, zero_mul, zero_add]
  have h1 := key m
  rw [h.fold] at h1
  have h2 := linearCombination_singularChainPush 2 (seamFold g)
    (singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 l)) (annulusChain G)
  rw [singularChainPush, lmapDomain_annulusChain, hG, key l] at h2
  have h3 := h2.trans h1
  have h4 : Finsupp.linearCombination ℤ m (loopChain (e.comp d)) = 0 :=
    h.support_below.linearCombination_eq_zero
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => by
        show e (d (Circle.loopSimplex t)) ∉ _
        rw [hd]
        refine disjoint_left.1 (disjoint_image_bandSphere hb (C := {y | y = (a _, u)}) ?_
          (h.below_subset hq) ?_) ⟨_, rfl, rfl⟩
        · rintro _ rfl
          exact ⟨ha _, by linarith [hu.1], hu.2⟩
        · refine disjoint_left.2 ?_
          rintro _ rfl ⟨v, hv, hy⟩
          exact (hqu.trans ((abs_of_pos hu.1).symm.le.trans hv)).not_gt (h.mem _ hy).2.2) 1)
  rw [h4] at h3
  linarith

end FurtherTheory.RhoInvariant
