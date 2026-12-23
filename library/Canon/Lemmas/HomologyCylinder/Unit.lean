/-
The trivial cylinder is a unit for the product of homology cylinders.
-/
import Canon.Lemmas.HomologyCylinder.Product
import Canon.Lemmas.TopManifold.BoundaryCollar
import Mathlib.Topology.TietzeExtension

/-!
# The trivial cylinder as a unit

Segments hanging over the boundary of a manifold are absorbed by a homeomorphism
(`TopManifold.exists_homeomorph_underGraph`); for the depth given by the height function of a
collar of `∂Σ` on one end and zero on the other, the segments form a trivial cylinder glued to that
end, so the product with the trivial cylinder is equivalent to the cylinder.

## Main results

* `HomologyCylinder.IsBoundaryPair.exists_absorb`: the absorbed collar.
* `HomologyCylinder.IsMappingCylinder.isProduct_bottom`, `..._top`: the unit laws.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- **A pinched collar absorbed at one end.** A copy `G` of `M` in itself which fixes the second
end, and a pinched product `Φ` which fills the rest, from the image of the first end to the first
end. -/
theorem IsBoundaryPair.exists_absorb {M : Type} [TopologicalSpace M] {i i' : C(S.carrier, M)}
    (h : IsBoundaryPair S i i') : ∃ (G : C(M, M)) (Φ : C(S.carrier × I, M)),
      Function.Injective G ∧ (∀ x, Φ (x, 0) = G (i x)) ∧ (∀ x, Φ (x, 1) = i x) ∧
      (∀ x, G (i' x) = i' x) ∧ range G ∪ range Φ = univ ∧
      (∀ x y s t, Φ (x, s) = Φ (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary)) ∧
      ∀ a x s, G a = Φ (x, s) → ∃ y, a = i y ∧ Φ (x, s) = Φ (y, 0) := by
  classical
  have := h.compactSpace
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, d, -, -, -, -, hd01, hd0⟩ := S.exists_depth
  -- the depth
  obtain ⟨f, hfc, hf, hfi, hfi'⟩ : ∃ f : M → ℝ, Continuous f ∧ (∀ z, f z ≤ 0) ∧
      (∀ x, f (i x) = -d x) ∧ ∀ x, f (i' x) = 0 := by
    let Z : Set M := range i ∪ range i'
    have hZ : IsClosed Z := ((isCompact_range i.continuous).union
      (isCompact_range i'.continuous)).isClosed
    let v : M → ℝ := Function.extend i (fun x => -d x) fun _ => 0
    have hv : ∀ x, v (i x) = -d x := fun x => h.isEmbedding.injective.extend_apply _ _ x
    have hv' : ∀ x, v (i' x) = 0 := fun x => by
      by_cases hx : i' x ∈ range i
      · obtain ⟨y, hy⟩ := hx
        obtain ⟨rfl, hb⟩ := h.eq_of_apply_eq hy
        rw [← hy, hv, (hd0 y).2 hb, neg_zero]
      · exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx ⟨y, hy⟩
    have h1 : ContinuousOn v (range i) := by
      rw [← image_univ, h.isEmbedding.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact d.continuous.neg.congr fun x => (hv x).symm
    have h2 : ContinuousOn v (range i') := by
      refine (continuousOn_const (c := (0 : ℝ))).congr ?_
      rintro _ ⟨x, rfl⟩
      exact hv' x
    obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hZ
      ⟨Z.domRestrict v, continuousOn_iff_continuous_domRestrict.1 (h1.union_of_isClosed h2
        (isCompact_range i.continuous).isClosed (isCompact_range i'.continuous).isClosed)⟩
    refine ⟨fun z => min (F z) 0, F.continuous.min continuous_const, fun z => min_le_right _ _,
      fun x => ?_, fun x => ?_⟩
    · show min (F (i x)) 0 = _
      rw [show F (i x) = v (i x) from DFunLike.congr_fun hF ⟨i x, Or.inl ⟨x, rfl⟩⟩, hv,
        min_eq_left (neg_nonpos.2 (hd01 x).1)]
    · show min (F (i' x)) 0 = _
      rw [show F (i' x) = v (i' x) from DFunLike.congr_fun hF ⟨i' x, Or.inr ⟨x, rfl⟩⟩, hv',
        min_self]
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph h.isTopologicalManifold hfc hf
  let G : C(M, M) := ⟨fun a => e ⟨(a, 0), Or.inl rfl⟩, by fun_prop⟩
  let low : C(S.carrier × I, underGraph (boundary 3 M) f) :=
    ⟨fun p => ⟨(i p.1, -((p.2 : ℝ) * d p.1)), Or.inr ⟨h.mem_boundary _,
      (hfi p.1).le.trans (neg_le_neg (mul_le_of_le_one_left (hd01 _).1 p.2.2.2)),
      neg_nonpos.2 (mul_nonneg p.2.2.1 (hd01 _).1)⟩⟩, by fun_prop⟩
  let Φ : C(S.carrier × I, M) := (e : C(underGraph (boundary 3 M) f, M)).comp low
  have hΦ : ∀ x y s t, Φ (x, s) = Φ (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary) := by
    intro x y s t
    constructor
    · intro e'
      obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (congrArg Subtype.val (e.injective e'))
      obtain rfl : x = y := h.isEmbedding.injective e₁
      refine ⟨rfl, ?_⟩
      by_cases hx : d x = 0
      · exact Or.inr ((hd0 x).1 hx)
      · exact Or.inl (Subtype.ext (mul_right_cancel₀ hx (neg_inj.1 e₂)))
    · rintro ⟨rfl, rfl | hx⟩
      · rfl
      · exact congrArg e (Subtype.ext (Prod.ext rfl (by simp [low, (hd0 x).2 hx])))
  refine ⟨G, Φ, fun a b e' => congrArg Prod.fst (congrArg Subtype.val (e.injective e')),
    fun x => congrArg e (Subtype.ext (Prod.ext rfl (by simp [low]))), fun x => ?_, fun x => ?_,
    ?_, hΦ, fun a x s e' => ?_⟩
  · exact he (low (x, 1)) (h.mem_boundary x) (by simp [low, hfi])
  · exact he ⟨(i' x, 0), Or.inl rfl⟩ (h.symm.mem_boundary x) (hfi' x).symm
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨⟨p, t⟩, hpt⟩, rfl⟩ := e.surjective z
    rcases hpt with ht | ⟨hp, ht, ht0⟩
    · obtain rfl : t = 0 := ht
      exact Or.inl ⟨p, rfl⟩
    · change f p ≤ t at ht
      change t ≤ 0 at ht0
      rcases h.range_union.symm.subset hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · by_cases hx : d x = 0
        · obtain rfl : t = 0 := le_antisymm ht0 (by rw [hfi, hx, neg_zero] at ht; exact ht)
          exact Or.inl ⟨i x, rfl⟩
        · have hpos : 0 < d x := (hd01 x).1.lt_of_ne (Ne.symm hx)
          rw [hfi] at ht
          refine Or.inr ⟨(x, ⟨-t / d x, div_nonneg (neg_nonneg.2 ht0) hpos.le,
            (div_le_one hpos).2 (neg_le.1 ht)⟩), congrArg e (Subtype.ext (Prod.ext rfl ?_))⟩
          show -(-t / d x * d x) = t
          rw [div_mul_cancel₀ _ hx, neg_neg]
      · rw [hfi'] at ht
        obtain rfl : t = 0 := le_antisymm ht0 ht
        exact Or.inl ⟨i' x, rfl⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk_inj.1 (congrArg Subtype.val (e.injective e'))
    exact ⟨x, e₁, congrArg e (Subtype.ext (Prod.ext rfl (by simpa [low] using e₂.symm)))⟩

/-- A map on `Σ × I` with the fibres of the projection to a pinched cylinder factors through it
by an injective map. -/
theorem exists_injective_lift {E M : Type} [TopologicalSpace E] [TopologicalSpace M] [T2Space E]
    {q : C(S.carrier × I, E)} (hq : Function.Surjective q) (Φ : C(S.carrier × I, M))
    (h : ∀ a b, q a = q b ↔ Φ a = Φ b) :
    ∃ F : C(E, M), Function.Injective F ∧ ∀ a, F (q a) = Φ a := by
  have hq' : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have hw : Function.FactorsThrough Φ q := fun a b e => (h a b).1 e
  have hF : ∀ a, hq'.lift Φ hw (q a) = Φ a := fun a => DFunLike.congr_fun (hq'.lift_comp Φ hw) a
  refine ⟨hq'.lift Φ hw, fun u v e => ?_, hF⟩
  obtain ⟨a, rfl⟩ := hq u
  obtain ⟨b, rfl⟩ := hq v
  rw [hF, hF] at e
  exact (h a b).2 e

/-- **The trivial cylinder is a unit at the bottom.** -/
theorem IsMappingCylinder.isProduct_bottom {E : HomologyCylinder S} (hE : IsMappingCylinder 1 E)
    (M : HomologyCylinder S) : IsProduct M E M := by
  obtain ⟨q, hq, hqe, hqp, hqm⟩ := hE
  obtain ⟨G, Φ, hG, hΦ0, hΦ1, hG', hun, hΦe, hmeet⟩ := M.isBoundaryPair.symm.exists_absorb
  have : T2Space E.carrier := E.isTopologicalManifold.t2Space
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  let Φ' : C(S.carrier × I, M.carrier) :=
    Φ.comp ((ContinuousMap.id S.carrier).prodMap ⟨σ, unitInterval.continuous_symm⟩)
  obtain ⟨F, hF, hFq⟩ := exists_injective_lift hq Φ' fun a b => by
    show q (a.1, a.2) = q (b.1, b.2) ↔ Φ (a.1, σ a.2) = Φ (b.1, σ b.2)
    rw [hqe, hΦe, unitInterval.symm_bijective.injective.eq_iff]
  have hp : ∀ x, E.plus x = q (x, 1) := fun x => by rw [hqp]; rfl
  refine IsGlued.isProduct (jM := F) (jN := G)
    ⟨inferInstance, hF, hG, ?_, fun x => ?_, fun a b e => ?_⟩ (fun x => ?_) fun x => (hG' x).symm
  · refine eq_univ_of_forall fun z => ?_
    rcases hun.symm.subset (mem_univ z) with hz | ⟨⟨x, s⟩, rfl⟩
    · exact Or.inr hz
    · exact Or.inl ⟨q (x, σ s), by rw [hFq]; exact congrArg (fun r => Φ (x, r)) (unitInterval.symm_symm s)⟩
  · rw [hp, hFq]
    exact (congrArg (fun r => Φ (x, r)) unitInterval.symm_one).trans (hΦ0 x)
  · obtain ⟨⟨x, s⟩, rfl⟩ := hq a
    rw [hFq] at e
    obtain ⟨y, rfl, hy⟩ := hmeet b x (σ s) e.symm
    refine ⟨y, hF ?_, rfl⟩
    rw [hFq, hp, hFq]
    exact hy.trans (congrArg (fun r => Φ (y, r)) unitInterval.symm_one.symm)
  · rw [hqm, hFq]
    exact ((congrArg (fun r => Φ (x, r)) unitInterval.symm_zero).trans (hΦ1 x)).symm

/-- **The trivial cylinder is a unit on top.** -/
theorem IsMappingCylinder.isProduct_top {E : HomologyCylinder S} (hE : IsMappingCylinder 1 E)
    (M : HomologyCylinder S) : IsProduct E M M := by
  obtain ⟨q, hq, hqe, hqp, hqm⟩ := hE
  obtain ⟨G, Φ, hG, hΦ0, hΦ1, hG', hun, hΦe, hmeet⟩ := M.isBoundaryPair.exists_absorb
  have : T2Space E.carrier := E.isTopologicalManifold.t2Space
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  obtain ⟨F, hF, hFq⟩ := exists_injective_lift hq Φ fun a b => by
    show q (a.1, a.2) = q (b.1, b.2) ↔ Φ (a.1, a.2) = Φ (b.1, b.2)
    rw [hqe, hΦe]
  refine IsGlued.isProduct (jM := G) (jN := F)
    ⟨inferInstance, hG, hF, ?_, fun x => ?_, fun a b e => ?_⟩ (fun x => (hG' x).symm) fun x => ?_
  · refine eq_univ_of_forall fun z => ?_
    rcases hun.symm.subset (mem_univ z) with hz | ⟨p, rfl⟩
    · exact Or.inl hz
    · exact Or.inr ⟨q p, hFq p⟩
  · rw [hqm, hFq, hΦ0]
  · obtain ⟨⟨x, s⟩, rfl⟩ := hq b
    rw [hFq] at e
    obtain ⟨y, rfl, hy⟩ := hmeet a x s e
    refine ⟨y, rfl, hF ?_⟩
    rw [hFq, hqm, hFq]
    exact hy
  · rw [hqp, hFq]
    exact (hΦ1 x).symm

end HomologyCylinder
