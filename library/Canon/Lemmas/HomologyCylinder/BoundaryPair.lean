/-
Collars adapted to two copies of the surface making up the boundary of a 3-manifold.
-/
import Canon.HomologyCylinder.Basic
import Canon.Lemmas.HomologyCylinder.SurfaceTop

/-!
# Two copies of the surface in the boundary

Let two embedded copies `i`, `i'` of `Σ` make up the boundary of a compact 3-manifold, agreeing on
`∂Σ` and meeting only there.  A collar of the boundary and a collar of `∂Σ` give coordinates
`∂Σ × [-1, 1] × [0, 1]` near the common circle, with `i` at the nonnegative and `i'` at the
nonpositive values of the middle coordinate, and an open neighbourhood of the image of `i` which
deforms onto it.

## Main definitions and results

* `HomologyCylinder.IsBoundaryPair`: the hypotheses on the two copies.
* `HomologyCylinder.IsBoundaryPair.exists_sideCollar`: product coordinates along one copy.
* `HomologyCylinder.IsBoundaryPair.exists_cornerCollar`: the coordinates near the circle.
* `HomologyCylinder.IsBoundaryPair.exists_deformation_nhds`: the deforming neighbourhood.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

/-- The image of an open set lying in a set with open image under a closed embedding is open. -/
theorem isOpen_image_of_subset_of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {k : X → Y} (hk : IsClosedEmbedding k) {O O₀ : Set X}
    (h₀ : IsOpen (k '' O₀)) (hO : IsOpen O) (h : O ⊆ O₀) : IsOpen (k '' O) := by
  have e : k '' O = (k '' O₀) \ k '' Oᶜ := by
    rw [← image_sdiff hk.injective, sdiff_compl, inter_eq_self_of_subset_right h]
  rw [e]
  exact h₀.sdiff (hk.isClosedMap _ hO.isClosed_compl)

namespace HomologyCylinder

variable {g : ℕ} (S : Surface.OneBoundary g) {M : Type} [TopologicalSpace M]

/-- Two embedded copies of the surface which make up the boundary of a compact 3-manifold, agree
on the boundary circle and meet only there. -/
structure IsBoundaryPair (i i' : C(S.carrier, M)) : Prop where
  /-- The space is a 3-manifold. -/
  isTopologicalManifold : IsTopologicalManifold 3 M
  /-- It is compact. -/
  compactSpace : CompactSpace M
  /-- The first copy is embedded. -/
  isEmbedding : IsEmbedding i
  /-- The second copy is embedded. -/
  isEmbedding' : IsEmbedding i'
  /-- The two copies cover the boundary. -/
  range_union : range i ∪ range i' = manifoldBoundary 3 M
  /-- They meet only in the image of the circle. -/
  range_inter : range i ∩ range i' = i '' S.boundary
  /-- They agree on the circle. -/
  eq_on_boundary : ∀ x ∈ S.boundary, i x = i' x

namespace IsBoundaryPair

variable {S} {i i' : C(S.carrier, M)} (h : IsBoundaryPair S i i')

include h

/-- The two copies can be interchanged. -/
theorem symm : IsBoundaryPair S i' i where
  isTopologicalManifold := h.isTopologicalManifold
  compactSpace := h.compactSpace
  isEmbedding := h.isEmbedding'
  isEmbedding' := h.isEmbedding
  range_union := by rw [union_comm, h.range_union]
  range_inter := by
    rw [inter_comm, h.range_inter]
    exact image_congr h.eq_on_boundary
  eq_on_boundary x hx := (h.eq_on_boundary x hx).symm

/-- The values of the first copy lie in the boundary. -/
theorem mem_boundary (x : S.carrier) : i x ∈ manifoldBoundary 3 M :=
  subset_left_of_union_eq h.range_union ⟨x, rfl⟩

/-- The two copies share only their common values on the circle. -/
theorem eq_of_apply_eq {x y : S.carrier} (e : i x = i' y) : x = y ∧ x ∈ S.boundary := by
  obtain ⟨z, hz, hzx⟩ := h.range_inter.subset ⟨mem_range_self x, y, e.symm⟩
  obtain rfl := h.isEmbedding.injective hzx
  exact ⟨h.isEmbedding'.injective ((h.eq_on_boundary z hz).symm.trans e), hz⟩

/-- **Product coordinates along the first copy.** -/
theorem exists_sideCollar : ∃ H : C(S.carrier × I, M), IsClosedEmbedding H ∧
    (∀ x, H (x, 0) = i x) ∧ (∀ p x, H p = i x → p.2 = 0) ∧
    IsOpen (H '' {p | p.1 ∉ S.boundary ∧ (p.2 : ℝ) < 1}) := by
  have := h.compactSpace
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  let ι : C(S.carrier, boundary 3 M) := ⟨fun x => ⟨i x, h.mem_boundary x⟩, by fun_prop⟩
  let H : C(S.carrier × I, M) := k.comp (ι.prodMap (ContinuousMap.id I))
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp ι.continuous continuous_subtype_val h.isEmbedding
  have hH : IsClosedEmbedding H := H.continuous.isClosedEmbedding
    (hk.injective.comp (hι.injective.prodMap Function.injective_id))
  refine ⟨H, hH, fun x => hk0 (ι x), fun p x e => hkY (ι p.1) p.2 ?_, ?_⟩
  · rw [show k (ι p.1, p.2) = i x from e]
    exact h.mem_boundary x
  · have hr : IsClosed (range i') := (isCompact_range i'.continuous).isClosed
    let O : Set (boundary 3 M × I) := {q | (q.1 : M) ∉ range i' ∧ (q.2 : ℝ) < 1}
    have hO : IsOpen O := (hr.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    convert isOpen_image_of_subset_of_isClosedEmbedding hk hop hO (fun q hq => hq.2) using 1
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(ι x, t), ⟨?_, ht⟩, rfl⟩
      rintro ⟨y, hy⟩
      exact hx (h.eq_of_apply_eq hy.symm).2
    · rintro ⟨⟨⟨q, hq⟩, t⟩, ⟨hq', ht⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (h.range_union.symm.subset hq).resolve_right hq'
      exact ⟨(x, t), ⟨fun hx => hq' ⟨x, (h.eq_on_boundary x hx).symm⟩, ht⟩, rfl⟩

/-- **Coordinates near the common circle**, over a collar `c` of `∂Σ`. -/
theorem exists_cornerCollar {c : C(S.boundary × I, S.carrier)} (hc : IsClosedEmbedding c)
    (hcY : ∀ y r, c (y, r) ∈ S.boundary → r = 0)
    (hcop : IsOpen (c '' {p | (p.2 : ℝ) < 1})) (hc0 : ∀ y, c (y, 0) = y) :
    ∃ G : C((S.boundary × Icc (-1 : ℝ) 1) × I, M), IsClosedEmbedding G ∧
      (∀ y b, (0 : ℝ) ≤ b.1 → G ((y, b), 0) = i (c (y, projIcc 0 1 zero_le_one b.1))) ∧
      (∀ p x, G p = i x → p.2 = 0 ∧ 0 ≤ (p.1.2 : ℝ)) ∧
      IsOpen (G '' {p | |(p.1.2 : ℝ)| < 1 ∧ (p.2 : ℝ) < 1}) := by
  have := h.compactSpace
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  let φ : C(S.boundary × Icc (-1 : ℝ) 1, boundary 3 M) :=
    ⟨fun p => if 0 ≤ (p.2 : ℝ) then ⟨i (c (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ))), h.mem_boundary _⟩
      else ⟨i' (c (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ)))), h.symm.mem_boundary _⟩, by
      refine continuous_if_le continuous_const (continuous_subtype_val.comp continuous_snd)
        (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) ?_
      · exact (i.continuous.comp (c.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
      · exact (i'.continuous.comp (c.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp (continuous_subtype_val.comp continuous_snd).neg)))).subtype_mk _
      · intro p hp
        refine Subtype.ext ?_
        simp only [← hp, neg_zero, projIcc_left]
        exact h.eq_on_boundary _ ((hc0 p.1).symm ▸ p.1.2)⟩
  have hpos : ∀ p : S.boundary × Icc (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) →
      (φ p : M) = i (c (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ))) := fun p hp => by
    simp only [φ, ContinuousMap.coe_mk, if_pos hp]
  have hneg : ∀ p : S.boundary × Icc (-1 : ℝ) 1, (p.2 : ℝ) < 0 →
      (φ p : M) = i' (c (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ)))) := fun p hp => by
    simp only [φ, ContinuousMap.coe_mk, if_neg (not_le.2 hp)]
  have hside : ∀ p x, (φ p : M) = i x → 0 ≤ (p.2 : ℝ) := fun p x e => by
    by_contra hp
    rw [hneg p (not_le.1 hp)] at e
    obtain ⟨-, hx⟩ := h.symm.eq_of_apply_eq e
    have := congrArg Subtype.val (hcY _ _ hx)
    rw [projIcc_of_mem _ ⟨by linarith [not_le.1 hp], by linarith [p.2.2.1]⟩] at this
    simp only [Icc.coe_zero] at this
    linarith [not_le.1 hp]
  have hφ : Function.Injective φ := by
    intro p q e
    have e' : (φ p : M) = φ q := congrArg Subtype.val e
    rcases le_or_gt 0 (p.2 : ℝ) with hp | hp
    · have hq := hside q _ (e'.symm.trans (hpos p hp))
      rw [hpos p hp, hpos q hq] at e'
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hc.injective (h.isEmbedding.injective e'))
      rw [projIcc_of_mem _ ⟨hp, p.2.2.2⟩, projIcc_of_mem _ ⟨hq, q.2.2.2⟩] at h2
      have h3 : (p.2 : ℝ) = (q.2 : ℝ) := Subtype.mk.inj h2
      exact Prod.ext h1 (Subtype.ext h3)
    · have hq : (q.2 : ℝ) < 0 := lt_of_not_ge fun hq =>
        absurd (hside p _ (e'.trans (hpos q hq))) (not_le.2 hp)
      rw [hneg p hp, hneg q hq] at e'
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hc.injective (h.isEmbedding'.injective e'))
      rw [projIcc_of_mem _ ⟨by linarith, by linarith [p.2.2.1]⟩,
        projIcc_of_mem _ ⟨by linarith, by linarith [q.2.2.1]⟩] at h2
      have h3 : -(p.2 : ℝ) = -(q.2 : ℝ) := Subtype.mk.inj h2
      exact Prod.ext h1 (Subtype.ext (neg_inj.1 h3))
  let G : C((S.boundary × Icc (-1 : ℝ) 1) × I, M) := k.comp (φ.prodMap (ContinuousMap.id I))
  have : CompactSpace S.boundary := isCompact_iff_compactSpace.1 S.isClosed_boundary.isCompact
  have hG : IsClosedEmbedding G := G.continuous.isClosedEmbedding
    (hk.injective.comp (hφ.prodMap Function.injective_id))
  refine ⟨G, hG, fun y b hb => (hk0 _).trans (hpos (y, b) hb), fun p x e => ?_, ?_⟩
  · have ht : p.2 = 0 := hkY (φ p.1) p.2 (by
      rw [show k (φ p.1, p.2) = i x from e]; exact h.mem_boundary x)
    refine ⟨ht, hside p.1 x ((hk0 _).symm.trans ?_)⟩
    rw [← ht]
    exact e
  · -- what the middle coordinate misses is the union of the two outer parts
    let C₀ : Set S.carrier := c '' {p | (p.2 : ℝ) < 1}
    have hcl : IsClosed (i '' C₀ᶜ ∪ i' '' C₀ᶜ) :=
      (hcop.isClosed_compl.isCompact.image i.continuous).isClosed.union
        (hcop.isClosed_compl.isCompact.image i'.continuous).isClosed
    let O : Set (boundary 3 M × I) :=
      {q | (q.1 : M) ∉ i '' C₀ᶜ ∪ i' '' C₀ᶜ ∧ (q.2 : ℝ) < 1}
    have hO : IsOpen O := (hcl.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    convert isOpen_image_of_subset_of_isClosedEmbedding hk hop hO (fun q hq => hq.2) using 1
    have hC₀ : ∀ y : S.boundary, (y : S.carrier) ∈ C₀ := fun y =>
      ⟨(y, 0), show ((0 : I) : ℝ) < 1 from one_pos, hc0 y⟩
    ext z
    constructor
    · rintro ⟨⟨p, t⟩, ⟨hb, ht⟩, rfl⟩
      refine ⟨(φ p, t), ⟨?_, ht⟩, rfl⟩
      rw [abs_lt] at hb
      rcases le_or_gt 0 (p.2 : ℝ) with hp | hp
      · have hin : c (p.1, projIcc 0 1 zero_le_one (p.2 : ℝ)) ∈ C₀ :=
          ⟨_, by rw [mem_ofPred_eq, projIcc_of_mem _ ⟨hp, p.2.2.2⟩]; exact hb.2, rfl⟩
        rw [hpos p hp]
        rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
        · exact hx (h.isEmbedding.injective e ▸ hin)
        · exact hx ((h.eq_of_apply_eq e.symm).1 ▸ hin)
      · have hin : c (p.1, projIcc 0 1 zero_le_one (-(p.2 : ℝ))) ∈ C₀ :=
          ⟨_, by
            rw [mem_ofPred_eq, projIcc_of_mem _ ⟨by linarith, by linarith⟩]
            exact neg_lt.1 hb.1, rfl⟩
        rw [hneg p hp]
        rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
        · exact hx ((h.symm.eq_of_apply_eq e.symm).1 ▸ hin)
        · exact hx (h.isEmbedding'.injective e ▸ hin)
    · rintro ⟨⟨⟨q, hq⟩, t⟩, ⟨hq', ht⟩, rfl⟩
      rcases h.range_union.symm.subset hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · obtain ⟨⟨y, r⟩, hr, rfl⟩ : x ∈ C₀ := by_contra fun hx => hq' (Or.inl ⟨x, hx, rfl⟩)
        refine ⟨((y, ⟨r, by linarith [r.2.1], r.2.2⟩), t), ⟨?_, ht⟩, ?_⟩
        · show |(r : ℝ)| < 1
          rwa [abs_of_nonneg r.2.1]
        · exact congrArg k (Prod.ext (Subtype.ext ((hpos _ r.2.1).trans (by
            rw [projIcc_val]))) rfl)
      · obtain ⟨⟨y, r⟩, hr, rfl⟩ : x ∈ C₀ := by_contra fun hx => hq' (Or.inr ⟨x, hx, rfl⟩)
        refine ⟨((y, ⟨-r, by linarith [r.2.2], by linarith [r.2.1]⟩), t), ⟨?_, ht⟩, ?_⟩
        · show |-(r : ℝ)| < 1
          rwa [abs_neg, abs_of_nonneg r.2.1]
        · refine congrArg k (Prod.ext (Subtype.ext ?_) rfl)
          rcases r.2.1.lt_or_eq with hr0 | hr0
          · refine (hneg _ (neg_lt_zero.2 hr0)).trans ?_
            simp only [neg_neg, projIcc_val]
          · obtain rfl : r = 0 := Subtype.ext hr0.symm
            refine (hpos _ (by simp)).trans ?_
            simp only [Icc.coe_zero, neg_zero, projIcc_left]
            exact h.eq_on_boundary _ ((hc0 y).symm ▸ y.2)

/-- **A neighbourhood of the first copy deforming onto it.** -/
theorem exists_deformation_nhds : ∃ (W : Set M) (D : C(W × I, W)), IsOpen W ∧ range i ⊆ W ∧
    (∀ w, D (w, 0) = w) ∧ (∀ w, (D (w, 1) : M) ∈ range i) ∧
    ∀ (w : W), (w : M) ∈ range i → ∀ s, D (w, s) = w := by
  have := h.compactSpace
  have := h.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar h.isTopologicalManifold
  obtain ⟨c, hc, hc0, -, hcop⟩ := exists_boundaryCollar S.isTopologicalManifold
  -- a push of the surface which carries the height below one half to the circle
  let ψ : C(I × I, I) := ⟨fun p => projIcc 0 1 zero_le_one
      (max ((1 - (p.2 : ℝ)) * p.1) (2 * (p.1 : ℝ) - 1)), continuous_projIcc.comp (by fun_prop)⟩
  have hψ1 : ∀ s, ψ (1, s) = 1 := fun s => by
    show projIcc 0 1 zero_le_one _ = _
    rw [show max ((1 - (s : ℝ)) * ((1 : I) : ℝ)) (2 * ((1 : I) : ℝ) - 1) = 1 by
      simp only [Icc.coe_one]; norm_num; exact s.2.1, projIcc_right]
    rfl
  obtain ⟨Q, hQ, hQout⟩ := exists_collarPush_map hc hcop ψ hψ1
  have hψ0 : ∀ r, ψ (r, 0) = r := fun r => by
    show projIcc 0 1 zero_le_one _ = _
    rw [show max ((1 - ((0 : I) : ℝ)) * (r : ℝ)) (2 * (r : ℝ) - 1) = (r : ℝ) by
      simp only [Icc.coe_zero]; norm_num; linarith [r.2.2], projIcc_val]
  have hψle : ∀ r s : I, (r : ℝ) < 1 / 2 → (ψ (r, s) : ℝ) < 1 / 2 ∧ (s = 1 → ψ (r, s) = 0) := by
    intro r s hr
    have hm : max ((1 - (s : ℝ)) * r) (2 * (r : ℝ) - 1) = (1 - (s : ℝ)) * r :=
      max_eq_left (by nlinarith [r.2.1, s.2.2])
    have he : ψ (r, s) = ⟨(1 - (s : ℝ)) * r, mul_nonneg (by linarith [s.2.2]) r.2.1,
        by nlinarith [r.2.1, r.2.2, s.2.1]⟩ := by
      show projIcc 0 1 zero_le_one _ = _
      rw [hm]
      exact projIcc_of_mem _ _
    refine ⟨?_, ?_⟩
    · rw [he]; show (1 - (s : ℝ)) * r < 1 / 2; nlinarith [r.2.1, s.2.1]
    · rintro rfl
      rw [he]
      exact Subtype.ext (by simp)
  have hQ0 : ∀ x, Q (x, 0) = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx; rw [hQ, hψ0]
    · exact hQout x hx 0
  have hQb : ∀ x ∈ S.boundary, ∀ s, Q (x, s) = x := fun x hx s => by
    conv_lhs => rw [show x = c (⟨x, hx⟩, 0) from (hc0 ⟨x, hx⟩).symm]
    rw [hQ]
    refine Eq.trans ?_ (hc0 ⟨x, hx⟩)
    congr 2
    show projIcc 0 1 zero_le_one _ = _
    simp
  -- its extension by the identity of the first copy to the boundary
  let C₁ : Set S.carrier := c '' {p | (p.2 : ℝ) < 1 / 2}
  have hC₁ : IsOpen C₁ := isOpen_image_collar_lt hc hcop (by norm_num)
  let V : Set (boundary 3 M) := {q | (q : M) ∉ i' '' C₁ᶜ}
  have hV : IsOpen V := (hC₁.isClosed_compl.isCompact.image i'.continuous).isClosed.isOpen_compl
    |>.preimage continuous_subtype_val
  obtain ⟨F, hFi, hFi'⟩ : ∃ F : C(boundary 3 M × I, boundary 3 M),
      (∀ (q : boundary 3 M) x s, (q : M) = i x → F (q, s) = q) ∧
      ∀ (q : boundary 3 M) x s, (q : M) = i' x → (F (q, s) : M) = i' (Q (x, s)) := by
    classical
    let F₀ : boundary 3 M × I → boundary 3 M := fun p =>
      if hp : (p.1 : M) ∈ range i' then ⟨i' (Q (hp.choose, p.2)), h.symm.mem_boundary _⟩ else p.1
    have e1 : ∀ (q : boundary 3 M) x s, (q : M) = i x → F₀ (q, s) = q := fun q x s e => by
      simp only [F₀]
      split_ifs with hp
      · obtain ⟨hxy, hxb⟩ := h.eq_of_apply_eq (e.symm.trans hp.choose_spec.symm)
        refine Subtype.ext ?_
        rw [← hxy, hQb x hxb, e, h.eq_on_boundary x hxb]
      · rfl
    have e2 : ∀ (q : boundary 3 M) x s, (q : M) = i' x → (F₀ (q, s) : M) = i' (Q (x, s)) := fun q x s e => by
      have hp : (q : M) ∈ range i' := ⟨x, e.symm⟩
      simp only [F₀, dif_pos hp]
      rw [h.isEmbedding'.injective (hp.choose_spec.trans e)]
    have h1 : ContinuousOn F₀ ((Subtype.val ⁻¹' range i) ×ˢ univ) :=
      continuous_fst.continuousOn.congr fun p hp => by
        obtain ⟨x, hx⟩ := hp.1
        exact e1 p.1 x p.2 hx.symm
    have h2 : ContinuousOn F₀ ((Subtype.val ⁻¹' range i') ×ˢ univ) := by
      let j : C(S.carrier × I, boundary 3 M × I) :=
        ⟨fun p => (⟨i' p.1, h.symm.mem_boundary _⟩, p.2), by fun_prop⟩
      have hj : IsClosedEmbedding j := j.continuous.isClosedEmbedding fun p q e => by
        obtain ⟨a, b⟩ := Prod.mk_inj.1 e
        exact Prod.ext (h.isEmbedding'.injective (congrArg Subtype.val a)) b
      have hr : (Subtype.val ⁻¹' range i' : Set (boundary 3 M)) ×ˢ univ = j '' univ := by
        rw [image_univ]
        ext ⟨q, s⟩
        simp only [mem_prod, mem_preimage, mem_univ, and_true, mem_range]
        exact ⟨fun ⟨x, hx⟩ => ⟨(x, s), Prod.ext (Subtype.ext hx) rfl⟩,
          fun ⟨p, hp⟩ => ⟨p.1, congrArg Subtype.val (congrArg Prod.fst hp)⟩⟩
      rw [hr, hj.isInducing.continuousOn_image_iff]
      exact ((i'.continuous.comp Q.continuous).subtype_mk
        fun p => h.symm.mem_boundary (Q p)).continuousOn.congr fun p _ =>
        Subtype.ext (e2 (j p).1 p.1 p.2 rfl)
    refine ⟨⟨F₀, continuousOn_univ.1 ((h1.union_of_isClosed h2
      (((isCompact_range i.continuous).isClosed.preimage continuous_subtype_val).prod
        isClosed_univ) (((isCompact_range i'.continuous).isClosed.preimage
          continuous_subtype_val).prod isClosed_univ)).mono fun p _ => ?_)⟩, e1, e2⟩
    exact (h.range_union.symm.subset p.1.2).imp (fun a => ⟨a, trivial⟩) fun a => ⟨a, trivial⟩
  have hF0 : ∀ q, F (q, 0) = q := fun q => by
    rcases h.range_union.symm.subset q.2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact hFi q x 0 hx.symm
    · exact Subtype.ext (by rw [hFi' q x 0 hx.symm, hQ0, hx])
  have hFV : ∀ q ∈ V, ∀ s, F (q, s) ∈ V ∧ (s = 1 → (F (q, s) : M) ∈ range i) := fun q hq s => by
    rcases h.range_union.symm.subset q.2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [hFi q x s hx.symm]
      exact ⟨hq, fun _ => ⟨x, hx⟩⟩
    · obtain ⟨⟨y, r⟩, hr, rfl⟩ : x ∈ C₁ := by_contra fun hxn => hq ⟨x, hxn, hx⟩
      have e : (F (q, s) : M) = i' (c (y, ψ (r, s))) := by rw [hFi' q _ s hx.symm, hQ]
      refine ⟨?_, fun hs => ⟨y, ?_⟩⟩
      · rintro ⟨z, hz, ez⟩
        exact hz (h.isEmbedding'.injective (ez.trans e) ▸ ⟨_, (hψle r s hr).1, rfl⟩)
      · rw [e, (hψle r s hr).2 hs, hc0, h.eq_on_boundary _ y.2]
  -- the neighbourhood, and the deformation in collar coordinates
  let O : Set (boundary 3 M × I) := {p | p.1 ∈ V ∧ (p.2 : ℝ) < 1}
  have hO : IsOpen O := (hV.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  let W : Set M := k '' O
  let e : C(W, boundary 3 M × I) :=
    ⟨fun w => hk.isEmbedding.toHomeomorph.symm ⟨w, image_subset_range _ _ w.2⟩,
      hk.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hke : ∀ w : W, k (e w) = w := fun w =>
    congrArg Subtype.val (hk.isEmbedding.toHomeomorph.apply_symm_apply _)
  have he : ∀ w : W, e w ∈ O := fun w => by
    obtain ⟨p, hp, hpw⟩ := w.2
    rwa [← hk.injective (hpw.trans (hke w).symm)]
  let low : C(I × I, I) := ⟨fun p => ⟨(1 - (p.2 : ℝ)) * p.1,
    mul_nonneg (by linarith [p.2.2.2]) p.1.2.1,
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1]⟩, by fun_prop⟩
  let D : C(W × I, W) := ⟨fun p => ⟨k (F ((e p.1).1, p.2), low ((e p.1).2, p.2)),
    _, ⟨(hFV _ (he p.1).1 p.2).1, by
      show (1 - (p.2 : ℝ)) * ((e p.1).2 : ℝ) < 1
      nlinarith [(he p.1).2, p.2.2.1, (e p.1).2.2.1]⟩, rfl⟩, by fun_prop⟩
  refine ⟨W, D, isOpen_image_of_subset_of_isClosedEmbedding hk hop hO (fun p hp => hp.2),
    ?_, fun w => ?_, fun w => ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨(⟨i x, h.mem_boundary x⟩, 0), ⟨?_, show ((0 : I) : ℝ) < 1 from one_pos⟩, hk0 _⟩
    rintro ⟨z, hz, ez⟩
    obtain ⟨rfl, hxb⟩ := h.eq_of_apply_eq ez.symm
    exact hz ⟨(⟨x, hxb⟩, 0), show ((0 : I) : ℝ) < 1 / 2 by norm_num, hc0 _⟩
  · refine Subtype.ext ?_
    show k (F (_, 0), low (_, 0)) = w
    rw [hF0, show low ((e w).2, 0) = (e w).2 from Subtype.ext (by simp [low]), Prod.mk.eta, hke]
  · show k (F (_, 1), low (_, 1)) ∈ range i
    obtain ⟨x, hx⟩ := (hFV _ (he w).1 1).2 rfl
    refine ⟨x, ?_⟩
    rw [show low ((e w).2, 1) = 0 from Subtype.ext (by simp [low]), hk0, hx]
  · rintro w ⟨x, hx⟩ s
    have hew : e w = (⟨i x, h.mem_boundary x⟩, 0) := hk.injective (by rw [hke, hk0]; exact hx.symm)
    refine Subtype.ext ?_
    show k (F ((e w).1, s), low ((e w).2, s)) = w
    rw [hew, hFi _ x s rfl, show low (0, s) = 0 from Subtype.ext (by simp [low]), hk0]
    exact hx

end IsBoundaryPair

/-- The two embeddings of a homology cylinder form a boundary pair. -/
theorem isBoundaryPair (M : HomologyCylinder S) : IsBoundaryPair S M.plus M.minus where
  isTopologicalManifold := M.isTopologicalManifold
  compactSpace := M.compactSpace
  isEmbedding := M.isEmbedding_plus
  isEmbedding' := M.isEmbedding_minus
  range_union := M.range_union_range
  range_inter := M.range_inter_range
  eq_on_boundary := M.eq_on_boundary

end HomologyCylinder
