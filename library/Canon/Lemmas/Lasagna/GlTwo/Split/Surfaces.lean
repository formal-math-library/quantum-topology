/-
Unions and products of cobordisms on the two sides of a plane.
-/
import Canon.Knot.CobordismReverse
import Canon.Lemmas.Knot.Cobordism.Relabel
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Path
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory

/-!
# Surfaces on the two sides of a plane

Cobordisms on the two sides of a plane `x₀ = c` have a union, unique up to isotopy, and the stack
of two unions is a union of the stacks.  Two products over a link with the same ends are isotopic.

## Main results

* `Lasagna.GlTwo.exists_isUnionOf`: the union.
* `Lasagna.GlTwo.IsUnionOf.cover`, `IsUnionOf.cover_assoc`: unions of the same parts have one
  orientation.
* `Lasagna.GlTwo.IsUnionOf.stack`.
* `Lasagna.GlTwo.IsProductOver.isotopicB`, `IsProductOver.stack`, `IsProductOver.union`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L L' L'' K K' K'' M M' U U' U'' V V' W W' : SpaceLink}

/-- A positive piece for one orientation is positive for another one that has a common positive
piece with it through every point. -/
theorem isPositiveChart_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}
    (hcov : ∀ p ∈ S, ∃ O ξ, Knot.IsPositiveChart S c O ξ ∧ Knot.IsPositiveChart S c' O ξ ∧
      p ∈ ξ '' O)
    (h : Knot.IsPositiveChart S c D φ) : Knot.IsPositiveChart S c' D φ := by
  refine ⟨h.isOpen, h.contDiffOn, h.injOn, fun D' hD' ho => h.exists_isOpen_image hD' ho,
    fun q hq => ?_⟩
  obtain ⟨O, ξ, hξ, hξ', r, hr, hrq⟩ := hcov _ (h.mapsTo hq)
  obtain ⟨a, b, c₁, d, hdet, e1, e2⟩ := h.exists_fderiv_eq hξ hq hr hrq.symm
  have hp := hξ'.wedge_pos hr
  rw [hrq] at hp
  rw [e1, e2]
  simp only [Knot.wedge, map_add, map_smul, smul_eq_mul] at hp ⊢
  nlinarith [mul_pos hdet hp]

/-- Two cobordisms with the same ends, points and orientation are isotopic. -/
theorem isotopicB_of_cover {T T' : Knot.LinkCobordism U.2 U'.2} (hcar : T.carrier = T'.carrier)
    (hcov : ∀ p ∈ T.carrier, ∃ O ξ, Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
      Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O) :
    T.IsotopicB T' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    by simpa using hcar, fun D φ hφ => ?_⟩
  show Knot.IsPositiveChart T'.carrier T'.coframe D φ
  rw [← hcar] at hcov ⊢
  exact isPositiveChart_of_cover hcov hφ

/-- The order of the parts of a union does not matter. -/
theorem IsUnionOf.symm {T : Knot.LinkCobordism U.2 U'.2} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} (h : IsUnionOf T S S') : IsUnionOf T S' S :=
  ⟨h.1.trans (union_comm _ _), h.2.2, h.2.1⟩

/-- Through every point of two unions of the same parts passes a common positive piece. -/
theorem IsUnionOf.cover {T : Knot.LinkCobordism U.2 U'.2} {T' : Knot.LinkCobordism V.2 V'.2}
    {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    (h : IsUnionOf T S S') (h' : IsUnionOf T' S S') :
    T.carrier = T'.carrier ∧ ∀ p ∈ T.carrier, ∃ O ξ,
      Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
        Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O := by
  refine ⟨h.1.trans h'.1.symm, fun p hp => ?_⟩
  rw [h.1] at hp
  rcases hp with hp | hp
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S.exists_chart' p hp
    exact ⟨O, ξ, h.2.1 O ξ hξ, h'.2.1 O ξ hξ, hpξ⟩
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S'.exists_chart' p hp
    exact ⟨O, ξ, h.2.2 O ξ hξ, h'.2.2 O ξ hξ, hpξ⟩

/-- The two groupings of three parts have one orientation. -/
theorem IsUnionOf.cover_assoc {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} {S'' : Knot.LinkCobordism M.2 M'.2}
    {X : Knot.LinkCobordism W.2 W'.2} {Y : Knot.LinkCobordism U''.2 L''.2}
    {T : Knot.LinkCobordism U.2 U'.2} {T' : Knot.LinkCobordism V.2 V'.2}
    (hX : IsUnionOf X S S') (hT : IsUnionOf T X S'') (hY : IsUnionOf Y S' S'')
    (hT' : IsUnionOf T' S Y) :
    T.carrier = T'.carrier ∧ ∀ p ∈ T.carrier, ∃ O ξ,
      Knot.IsPositiveChart T.carrier T.coframe O ξ ∧
        Knot.IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O := by
  refine ⟨by rw [hT.1, hX.1, hT'.1, hY.1, union_assoc], fun p hp => ?_⟩
  rw [hT.1, hX.1] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S.exists_chart' p hp
    exact ⟨O, ξ, hT.2.1 O ξ (hX.2.1 O ξ hξ), hT'.2.1 O ξ hξ, hpξ⟩
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S'.exists_chart' p hp
    exact ⟨O, ξ, hT.2.1 O ξ (hX.2.2 O ξ hξ), hT'.2.2 O ξ (hY.2.1 O ξ hξ), hpξ⟩
  · obtain ⟨O, ξ, hξ, hpξ⟩ := S''.exists_chart' p hp
    exact ⟨O, ξ, hT.2.2 O ξ hξ, hT'.2.2 O ξ (hY.2.2 O ξ hξ), hpξ⟩

/-- Both ends of a cobordism in a set of points of space lie there. -/
theorem ends_subset {S : Knot.LinkCobordism L.2 L'.2} {P : R3 → Prop}
    (hS : ∀ p ∈ S.carrier, P p.1) : (∀ x ∈ L.2.carrier, P x) ∧ ∀ x ∈ L'.2.carrier, P x := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  exact ⟨fun x hx => hS (x, 0) (((hb 0 hε).1 x).2 hx),
    fun x hx => hS (x, 1) (((ht 1 (by linarith)).1 x).2 hx)⟩

/-- Cobordisms on the two sides of a plane have separated ends. -/
theorem isSeparated_ends {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) : IsSeparated L K ∧ IsSeparated L' K' :=
  ⟨⟨c, (ends_subset (P := fun x => x 0 < c) hS).1, (ends_subset (P := fun x => c < x 0) hS').1⟩,
    ⟨c, (ends_subset (P := fun x => x 0 < c) hS).2, (ends_subset (P := fun x => c < x 0) hS').2⟩⟩

theorem SpaceLink.mem_carrier_join (L K : SpaceLink) (h : IsSeparated L K) (x : R3) :
    x ∈ (L.join K h).2.carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier := by
  show x ∈ (L.2.append K.2 h.disjoint).carrier ↔ _
  rw [Knot.Link.carrier_append, mem_union]

/-- The velocity of a union of disjoint links is that of its parts. -/
theorem velocityAt_append (L K : SpaceLink) (h : ∀ i j s t, L.2 i s ≠ K.2 j t) :
    (∀ x ∈ L.2.carrier, (L.2.append K.2 h).velocityAt x = L.2.velocityAt x) ∧
      ∀ x ∈ K.2.carrier, (L.2.append K.2 h).velocityAt x = K.2.velocityAt x := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    rw [L.2.velocityAt_apply, ← funext (Knot.Link.append_castAdd L.2 K.2 h i)]
    exact Knot.Link.velocityAt_apply _ _ s
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    rw [K.2.velocityAt_apply, ← funext (Knot.Link.append_natAdd L.2 K.2 h j)]
    exact Knot.Link.velocityAt_apply _ _ s

/-- The velocity of a union is that of its parts. -/
theorem SpaceLink.velocityAt_join (L K : SpaceLink) (h : IsSeparated L K) :
    (∀ x ∈ L.2.carrier, (L.join K h).2.velocityAt x = L.2.velocityAt x) ∧
      ∀ x ∈ K.2.carrier, (L.join K h).2.velocityAt x = K.2.velocityAt x :=
  velocityAt_append L K h.disjoint

/-- **Cobordisms in two disjoint open sets of space-time have a union.** -/
theorem exists_isUnionOf_of_open {O O' : Set (R3 × ℝ)} (hO : IsOpen O) (hO' : IsOpen O')
    (hd : Disjoint O O') (S : Knot.LinkCobordism L.2 L'.2) (S' : Knot.LinkCobordism K.2 K'.2)
    (hS : S.carrier ⊆ O) (hS' : S'.carrier ⊆ O') (h : ∀ i j s t, L.2 i s ≠ K.2 j t)
    (h' : ∀ i j s t, L'.2 i s ≠ K'.2 j t) :
    ∃ T : Knot.LinkCobordism (L.2.append K.2 h) (L'.2.append K'.2 h'),
      IsUnionOf (U := ⟨_, L.2.append K.2 h⟩) (U' := ⟨_, L'.2.append K'.2 h'⟩) T S S' := by
  classical
  set C : Set (R3 × ℝ) := S.carrier ∪ S'.carrier
  set F : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ) := fun p =>
    if p ∈ O then S.coframe p else S'.coframe p
  have hl : ∀ D φ, Knot.IsPositiveChart S.carrier S.coframe D φ →
      Knot.IsPositiveChart C F D φ := fun D φ hφ =>
    hφ.of_inter_eq hO (Subset.antisymm (inter_subset_inter_left _ subset_union_left)
      fun p hp => ⟨hp.1.resolve_right fun h₂ => disjoint_left.1 hd hp.2 (hS' h₂), hp.2⟩)
      (fun q hq => hS (hφ.mapsTo hq)) fun q hq => if_pos (hS (hφ.mapsTo hq))
  have hr : ∀ D φ, Knot.IsPositiveChart S'.carrier S'.coframe D φ →
      Knot.IsPositiveChart C F D φ := fun D φ hφ =>
    hφ.of_inter_eq hO' (Subset.antisymm (inter_subset_inter_left _ subset_union_right)
      fun p hp => ⟨hp.1.resolve_left fun h₂ => disjoint_left.1 hd (hS h₂) hp.2, hp.2⟩)
      (fun q hq => hS' (hφ.mapsTo hq)) fun q hq =>
        if_neg (disjoint_right.1 hd (hS' (hφ.mapsTo hq)))
  have hcol : ∀ {A B : SpaceLink} (hAB : ∀ i j s t, A.2 i s ≠ B.2 j t) {t : ℝ},
      ((∀ x, (x, t) ∈ S.carrier ↔ x ∈ A.2.carrier) ∧
        ∀ i s, S.coframe (A.2 i s, t) = Knot.collarCoframe (deriv (A.2 i) s)) →
      ((∀ x, (x, t) ∈ S'.carrier ↔ x ∈ B.2.carrier) ∧
        ∀ i s, S'.coframe (B.2 i s, t) = Knot.collarCoframe (deriv (B.2 i) s)) →
      (∀ x, (x, t) ∈ C ↔ x ∈ (A.2.append B.2 hAB).carrier) ∧
        ∀ i s, F ((A.2.append B.2 hAB) i s, t) =
          Knot.collarCoframe (deriv ((A.2.append B.2 hAB) i) s) := by
    intro A B hAB t hA hB
    refine ⟨fun x => by rw [Knot.Link.carrier_append]; exact or_congr (hA.1 x) (hB.1 x),
      fun k s => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [funext (Knot.Link.append_castAdd A.2 B.2 hAB i)]
      exact (if_pos (hS ((hA.1 _).2 (Knot.Link.apply_mem_carrier A.2 i s)))).trans (hA.2 i s)
    · rw [funext (Knot.Link.append_natAdd A.2 B.2 hAB j)]
      exact (if_neg (disjoint_right.1 hd (hS' ((hB.1 _).2 (Knot.Link.apply_mem_carrier B.2 j s))))).trans
        (hB.2 j s)
  refine ⟨⟨C, F, ?_, ?_, ?_, ?_⟩, rfl, hl, hr⟩
  · rintro p (hp | hp)
    · obtain ⟨D, φ, hφ, hpφ⟩ := S.exists_chart' p hp
      exact ⟨D, φ, hl D φ hφ, hpφ⟩
    · obtain ⟨D, φ, hφ, hpφ⟩ := S'.exists_chart' p hp
      exact ⟨D, φ, hr D φ hφ, hpφ⟩
  · rw [union_inter_distrib_right]
    exact S.isCompact'.union S'.isCompact'
  · obtain ⟨ε, hε, hb⟩ := S.bottom'
    obtain ⟨ε', hε', hb'⟩ := S'.bottom'
    exact ⟨min ε ε', lt_min hε hε', fun t ht =>
      hcol h (hb t (ht.trans_le (min_le_left _ _))) (hb' t (ht.trans_le (min_le_right _ _)))⟩
  · obtain ⟨ε, hε, hb⟩ := S.top'
    obtain ⟨ε', hε', hb'⟩ := S'.top'
    exact ⟨min ε ε', lt_min hε hε', fun t ht =>
      hcol h' (hb t (by linarith [min_le_left ε ε'])) (hb' t (by linarith [min_le_right ε ε']))⟩

/-- **Cobordisms on the two sides of a plane have a union.** -/
theorem exists_isUnionOf {c : ℝ} (S : Knot.LinkCobordism L.2 L'.2)
    (S' : Knot.LinkCobordism K.2 K'.2) (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (h : IsSeparated L K) (h' : IsSeparated L' K') :
    ∃ T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2, IsUnionOf T S S' :=
  exists_isUnionOf_of_open (O := {p : R3 × ℝ | p.1 0 < c}) (O' := {p | c < p.1 0})
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
    (disjoint_left.2 fun p h₁ h₂ => lt_asymm (show p.1 0 < c from h₁) h₂) S S' hS hS' h.disjoint h'.disjoint

/-- An orientation with the positive pieces of `X` is positive on what is positive for `X` at
doubled speed. -/
theorem wedge_double_pos {X : Knot.LinkCobordism L.2 L'.2} {Y : Knot.LinkCobordism U.2 U'.2}
    (hXY : ∀ D φ, Knot.IsPositiveChart X.carrier X.coframe D φ →
      Knot.IsPositiveChart Y.carrier Y.coframe D φ)
    {c : ℝ} {φ : ℝ × ℝ → R3 × ℝ} {q : ℝ × ℝ} (hd : DifferentiableAt ℝ φ q)
    (hev : ∀ᶠ x in 𝓝 q, doubleHeight c (φ x) ∈ X.carrier)
    (hw : 0 < Knot.wedge (Knot.rescaleCoframe 2 (X.coframe (doubleHeight c (φ q))))
      (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))) :
    0 < Knot.wedge (Knot.rescaleCoframe 2 (Y.coframe (doubleHeight c (φ q))))
      (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  set Φ := doubleHeight c ∘ φ
  have hΦ : DifferentiableAt ℝ Φ q := (hasFDerivAt_doubleHeight c _).differentiableAt.comp q hd
  have hΦd : ∀ v, fderiv ℝ Φ q v = ((fderiv ℝ φ q v).1, 2 * (fderiv ℝ φ q v).2) := fun v => by
    rw [fderiv_comp q (hasFDerivAt_doubleHeight c _).differentiableAt hd,
      (hasFDerivAt_doubleHeight c _).fderiv]
    simp
  obtain ⟨O, ξ, hξ, r, hr, hrq⟩ := X.exists_chart' (Φ q) hev.self_of_nhds
  obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul hΦ hev hr hrq.symm
  rw [wedge_rescaleCoframe_two, ← hΦd, ← hΦd, hm] at hw ⊢
  have h1 := hξ.wedge_pos hr
  have h2 := (hXY O ξ hξ).wedge_pos hr
  rw [hrq] at h1 h2
  have hm0 : 0 < m := (mul_pos_iff_of_pos_right h1).1 ((mul_pos_iff_of_pos_left (by norm_num)).1 hw)
  exact mul_pos (by norm_num) (mul_pos hm0 h2)

/-- A piece of a stack is one of a stack that has the positive pieces of both parts and the same
points near it. -/
theorem isPositiveChart_stack_of_part {X : Knot.LinkCobordism L.2 L'.2}
    {X' : Knot.LinkCobordism L'.2 L''.2} {Y : Knot.LinkCobordism U.2 U'.2}
    {Y' : Knot.LinkCobordism U'.2 U''.2}
    (h : ∀ D φ, Knot.IsPositiveChart X.carrier X.coframe D φ →
      Knot.IsPositiveChart Y.carrier Y.coframe D φ)
    (h' : ∀ D φ, Knot.IsPositiveChart X'.carrier X'.coframe D φ →
      Knot.IsPositiveChart Y'.carrier Y'.coframe D φ)
    (hmid : ∀ x ∈ L'.2.carrier, U'.2.velocityAt x = L'.2.velocityAt x) {O : Set (R3 × ℝ)}
    (hO : IsOpen O) (heq : (X.stack X').carrier ∩ O = (Y.stack Y').carrier ∩ O)
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ}
    (hφ : Knot.IsPositiveChart (X.stack X').carrier (X.stack X').coframe D φ)
    (hφO : ∀ q ∈ D, φ q ∈ O) :
    Knot.IsPositiveChart (Y.stack Y').carrier (Y.stack Y').coframe D φ := by
  have hset : Knot.IsPositiveChart (Y.stack Y').carrier (X.stack X').coframe D φ :=
    hφ.of_inter_eq hO heq hφO fun _ _ => rfl
  refine ⟨hset.isOpen, hset.contDiffOn, hset.injOn,
    fun D' hD' ho => hset.exists_isOpen_image hD' ho, fun q hq => ?_⟩
  have hd := hφ.differentiableAt hq
  have hw := hφ.wedge_pos hq
  have hmem : (φ q).2 ≤ 1 / 2 ∧ ((φ q).1, 2 * (φ q).2) ∈ X.carrier ∨
      1 / 2 ≤ (φ q).2 ∧ ((φ q).1, 2 * (φ q).2 - 1) ∈ X'.carrier := hφ.mapsTo hq
  have hcont : ContinuousAt (fun x => (φ x).2) q := continuous_snd.continuousAt.comp hd.continuousAt
  simp only [Knot.LinkCobordism.stack] at hw ⊢
  rcases lt_trichotomy (φ q).2 (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le] at hw ⊢
    have hev : ∀ᶠ x in 𝓝 q, doubleHeight 0 (φ x) ∈ X.carrier := by
      filter_upwards [hφ.isOpen.mem_nhds hq, hcont.eventually (Iio_mem_nhds ht)]
        with x hx (hxt : (φ x).2 < 1 / 2)
      rcases hφ.mapsTo hx with hm | hm
      · simpa [doubleHeight] using hm.2
      · exact absurd hm.1 (not_le.2 hxt)
    have := wedge_double_pos h hd hev (by simpa [doubleHeight] using hw)
    simpa [doubleHeight] using this
  · rw [if_pos ht.le] at hw ⊢
    obtain ⟨ε, hε, htop⟩ := X.top'
    obtain ⟨ε', hε', htop'⟩ := Y.top'
    have e : 2 * (φ q).2 = 1 := by rw [ht]; norm_num
    rw [e] at hw ⊢
    have hx : ((φ q).1, (1 : ℝ)) ∈ X.carrier := by
      rcases hmem with hm | hm
      · rw [e] at hm; exact hm.2
      · rw [e, sub_self] at hm; exact (Knot.mem_carrier_one_iff_mem_carrier_zero X X' _).2 hm.2
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((htop 1 (by linarith)).1 _).1 hx)
    have hxU : (L'.2 i s, (1 : ℝ)) ∈ Y.carrier := by
      obtain ⟨O₁, ξ, hξ, r, hr, hrq⟩ := X.exists_chart' _ hx
      rw [hs, ← hrq]
      exact (h O₁ ξ hξ).mapsTo hr
    obtain ⟨j, s', hs'⟩ := mem_iUnion.1 (((htop' 1 (by linarith)).1 _).1 hxU)
    rw [← hs, (htop 1 (by linarith)).2] at hw
    rw [← hs, ← hs', (htop' 1 (by linarith)).2, ← U'.2.velocityAt_apply, hs',
      hmid _ (Knot.Link.apply_mem_carrier _ i s), L'.2.velocityAt_apply]
    exact hw
  · rw [if_neg (not_le.2 ht)] at hw ⊢
    have hev : ∀ᶠ x in 𝓝 q, doubleHeight 1 (φ x) ∈ X'.carrier := by
      filter_upwards [hφ.isOpen.mem_nhds hq, hcont.eventually (Ioi_mem_nhds ht)]
        with x hx (hxt : 1 / 2 < (φ x).2)
      rcases hφ.mapsTo hx with hm | hm
      · exact absurd hm.1 (not_le.2 hxt)
      · exact hm.2
    exact wedge_double_pos h' hd hev hw

/-- **A stack of unions is the union of the stacks.** -/
theorem IsUnionOf.stack {c : ℝ} {S : Knot.LinkCobordism L.2 L'.2}
    {S₂ : Knot.LinkCobordism L'.2 L''.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {S₂' : Knot.LinkCobordism K'.2 K''.2} {h : IsSeparated L' K'}
    {T : Knot.LinkCobordism U.2 (L'.join K' h).2} {T₂ : Knot.LinkCobordism (L'.join K' h).2 U''.2}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS₂ : ∀ p ∈ S₂.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hS₂' : ∀ p ∈ S₂'.carrier, c < p.1 0)
    (hT : IsUnionOf T S S') (hT₂ : IsUnionOf T₂ S₂ S₂') :
    IsUnionOf (T.stack T₂) (S.stack S₂) (S'.stack S₂') := by
  have hcar : (T.stack T₂).carrier = (S.stack S₂).carrier ∪ (S'.stack S₂').carrier := by
    ext p
    simp only [Knot.LinkCobordism.stack, hT.1, hT₂.1, mem_union, mem_ofPred_eq]
    tauto
  have hl : ∀ p ∈ (S.stack S₂).carrier, p.1 0 < c := fun p hp =>
    hp.elim (fun h₁ => (hS _ h₁.2 :)) fun h₁ => (hS₂ _ h₁.2 :)
  have hr : ∀ p ∈ (S'.stack S₂').carrier, c < p.1 0 := fun p hp =>
    hp.elim (fun h₁ => (hS' _ h₁.2 :)) fun h₁ => (hS₂' _ h₁.2 :)
  have hv := SpaceLink.velocityAt_join L' K' h
  refine ⟨hcar, fun D φ hφ => ?_, fun D φ hφ => ?_⟩
  · refine isPositiveChart_stack_of_part hT.2.1 hT₂.2.1 hv.1
      (isOpen_lt (f := fun p : R3 × ℝ => p.1 0) (by fun_prop) continuous_const) ?_ hφ
      fun q hq => hl _ (hφ.mapsTo hq)
    rw [hcar]
    exact Subset.antisymm (inter_subset_inter_left _ subset_union_left)
      fun p hp => ⟨hp.1.resolve_right fun h₂ => lt_asymm hp.2 (hr p h₂), hp.2⟩
  · refine isPositiveChart_stack_of_part hT.2.2 hT₂.2.2 hv.2
      (isOpen_lt (g := fun p : R3 × ℝ => p.1 0) continuous_const (by fun_prop)) ?_ hφ
      fun q hq => hr _ (hφ.mapsTo hq)
    rw [hcar]
    exact Subset.antisymm (inter_subset_inter_left _ subset_union_right)
      fun p hp => ⟨hp.1.resolve_left fun h₂ => lt_asymm hp.2 (hl p h₂), hp.2⟩

/-- The far end of a product has the points of its first link. -/
theorem IsProductOver.carrier_eq {C : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C) :
    L'.2.carrier = L.2.carrier := by
  obtain ⟨ε, hε, ht⟩ := C.top'
  ext x
  rw [← (ht 1 (by linarith)).1 x, h 1 x]

/-- A cylinder is a product. -/
theorem isProductOver_cylinder (L : SpaceLink) :
    IsProductOver (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2) := fun _ _ => Iff.rfl

/-- Products compose. -/
theorem IsProductOver.stack {C : Knot.LinkCobordism L.2 L'.2}
    {C' : Knot.LinkCobordism L'.2 L''.2} (h : IsProductOver C) (h' : IsProductOver C') :
    IsProductOver (C.stack C') := fun t x => by
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ C'.carrier) ↔ _
  rw [h, h', h.carrier_eq, ← or_and_right]
  exact and_iff_right (le_total t (1 / 2))

/-- A product seen backwards is a product. -/
theorem IsProductOver.reverse {C : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C) :
    IsProductOver (L := L') (M := L) C.reverse := fun t x => by
  rw [Knot.LinkCobordism.mem_reverse_carrier, h, h.carrier_eq]

/-- A union of products is a product. -/
theorem IsProductOver.union {C : Knot.LinkCobordism L.2 L'.2} {C' : Knot.LinkCobordism K.2 K'.2}
    {T : Knot.LinkCobordism U.2 U'.2} (h : IsProductOver C) (h' : IsProductOver C')
    (hT : IsUnionOf T C C') : IsProductOver T := by
  have hm : ∀ t x, (x, t) ∈ T.carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier := fun t x => by
    rw [hT.1, mem_union, h, h']
  obtain ⟨ε, hε, hb⟩ := T.bottom'
  intro t x
  rw [hm, ← (hb 0 hε).1 x, hm]

/-- **Two products with the same ends are isotopic.** -/
theorem IsProductOver.isotopicB {C C' : Knot.LinkCobordism L.2 L'.2} (h : IsProductOver C)
    (h' : IsProductOver C') : C.IsotopicB C' :=
  Knot.LinkCobordism.isotopic_of_levels_of_relabelled (Φ := fun _ => L.2) C C'
    (fun i => (L.2.contDiff i).comp contDiff_snd) h h' fun _ _ i => ⟨i, fun _ => rfl⟩

/-- The two groupings of three separated links are joined by a product. -/
theorem exists_isProductOver_assoc (hLK : IsSeparated L K) (hKM : IsSeparated K M)
    (h₁ : IsSeparated (L.join K hLK) M) (h₂ : IsSeparated L (K.join M hKM)) :
    ∃ C : Knot.LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2,
      IsProductOver C := by
  set A := (L.join K hLK).join M h₁
  set B := L.join (K.join M hKM) h₂
  have hA : ∀ x, x ∈ A.2.carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier ∨ x ∈ M.2.carrier :=
    fun x => by rw [SpaceLink.mem_carrier_join, SpaceLink.mem_carrier_join, or_assoc]
  have hB : ∀ x, x ∈ B.2.carrier ↔ x ∈ L.2.carrier ∨ x ∈ K.2.carrier ∨ x ∈ M.2.carrier :=
    fun x => by rw [SpaceLink.mem_carrier_join, SpaceLink.mem_carrier_join]
  have hc : A.2.carrier = B.2.carrier := Set.ext fun x => (hA x).trans (hB x).symm
  refine ⟨Knot.LinkCobordism.cylinderTo A.2 B.2 hc fun x => ?_, fun _ _ => Iff.rfl⟩
  by_cases hx : x ∈ A.2.carrier
  · obtain ⟨vA, vA'⟩ := SpaceLink.velocityAt_join _ M h₁
    obtain ⟨vB, vB'⟩ := SpaceLink.velocityAt_join L _ h₂
    obtain ⟨hLe, hKe⟩ := SpaceLink.velocityAt_join L K hLK
    obtain ⟨hKe', hMe⟩ := SpaceLink.velocityAt_join K M hKM
    rcases (hA x).1 hx with hx | hx | hx
    · rw [vA x ((SpaceLink.mem_carrier_join L K hLK x).2 (Or.inl hx)), hLe x hx, vB x hx]
    · rw [vA x ((SpaceLink.mem_carrier_join L K hLK x).2 (Or.inr hx)), hKe x hx,
        vB' x ((SpaceLink.mem_carrier_join K M hKM x).2 (Or.inl hx)), hKe' x hx]
    · rw [vA' x hx, vB' x ((SpaceLink.mem_carrier_join K M hKM x).2 (Or.inr hx)), hMe x hx]
  · have hxA : ¬ ∃ i s, A.2 i s = x := fun ⟨i, s, e⟩ => hx (mem_iUnion.2 ⟨i, s, e⟩)
    have hxB : ¬ ∃ i s, B.2 i s = x := fun ⟨i, s, e⟩ => hx (hc ▸ mem_iUnion.2 ⟨i, s, e⟩)
    rw [Knot.Link.velocityAt, dif_neg hxA, Knot.Link.velocityAt, dif_neg hxB]

end Lasagna.GlTwo

end
