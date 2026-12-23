import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Isotopies of link cobordisms as chains of small isotopies

An isotopy of link cobordisms relative to the boundary is made of finitely many isotopies each of
which moves the points of its surface as little as one pleases.  The surfaces on the way of an
isotopy need not be products near the two ends, so they are first squeezed, with the isotopy,
into a slightly shorter interval of times; the squeeze itself is reached by small changes of time.

## Main results

* `FurtherTheory.MovedCobordism.exists_chain`: isotopic cobordisms are joined by a chain of small
  isotopies.
* `FurtherTheory.MovedCobordism.isotopicB_of_chain`: cobordisms joined by such a chain are
  isotopic.
-/

open scoped Manifold ContDiff Topology
open Knot Set

noncomputable section

namespace FurtherTheory.MovedCobordism

/-- Space times time. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The diffeomorphisms of space times time. -/
private abbrev Diffeo : Type := E4 ≃ₘ⟮𝓘(ℝ, E4), 𝓘(ℝ, E4)⟯ E4

variable {n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- `X` is the image of `S` under the diffeomorphism `Φ`, with the orientation. -/
def IsImage (Φ : Diffeo) (S X : LinkCobordism L₀ L₁) : Prop :=
  Φ '' S.carrier = X.carrier ∧
    ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart X.carrier X.coframe V (Φ ∘ φ)

/-- An isotopy from `S` to `S'` that moves no point of `S` as far as `ε`. -/
def IsSmall (ε : ℝ) (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ ψ : ℝ → Diffeo, ContDiff ℝ ∞ (fun p : ℝ × E4 => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
    (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧ IsImage (ψ 1) S S' ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ S.carrier, dist (ψ u p) p < ε

/-- A small isotopy is an isotopy. -/
theorem IsSmall.isotopicB {ε : ℝ} {S S' : LinkCobordism L₀ L₁} (h : IsSmall ε S S') :
    S.IsotopicB S' := by
  obtain ⟨ψ, h1, h2, h3, ⟨h4, h5⟩, -⟩ := h
  exact ⟨ψ, h1, h2, h3, h4, h5⟩

/-- A chain of small isotopies makes an isotopy. -/
theorem isotopicB_of_chain {ε : ℝ} {S S' : LinkCobordism L₀ L₁}
    (h : Relation.ReflTransGen (IsSmall ε) S S') : S.IsotopicB S' := by
  induction h with
  | refl =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      Set.image_id _, fun _ _ hφ => hφ⟩
  | tail _ hs ih =>
    obtain ⟨ψ, hψ, hψ0, hψfix, hψim, hψch⟩ := ih
    obtain ⟨χ, hχ, hχ0, hχfix, hχim, hχch⟩ := hs.isotopicB
    refine ⟨fun u => (ψ u).trans (χ u), hχ.comp (contDiff_fst.prodMk hψ), fun p => ?_,
      fun u p hp => ?_, ?_, fun V φ hφ => hχch V _ (hψch V φ hφ)⟩
    · show χ 0 (ψ 0 p) = p
      rw [hψ0, hχ0]
    · show χ u (ψ u p) = p
      rw [hψfix u p hp, hχfix u p hp]
    · show (fun p => χ 1 (ψ 1 p)) '' _ = _
      rw [← hχim, ← hψim, Set.image_image]

/-- The chart of `S` under an image chart of `X`. -/
theorem IsImage.chart_symm {Φ : Diffeo} {S X : LinkCobordism L₀ L₁} (h : IsImage Φ S X)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E4} (hφ : IsPositiveChart X.carrier X.coframe V φ) :
    IsPositiveChart S.carrier S.coframe V (Φ.symm ∘ φ) :=
  LinkCobordism.isPositiveChart_symm_comp Φ h.1 h.2 hφ

/-- Images compose: if `X` and `Y` are images of `S`, then `Y` is the image of `X`. -/
theorem IsImage.between {Φ Ψ : Diffeo} {S X Y : LinkCobordism L₀ L₁} (h : IsImage Φ S X)
    (h' : IsImage Ψ S Y) : IsImage (Φ.symm.trans Ψ) X Y := by
  refine ⟨?_, fun V φ hφ => h'.2 V _ (h.chart_symm hφ)⟩
  rw [← h.1, ← h'.1, Set.image_image]
  refine Set.image_congr fun p _ => ?_
  show Ψ (Φ.symm (Φ p)) = Ψ p
  rw [Φ.symm_apply_apply]

/-- The pair of forms that orients an image: the pull-back, with the second form multiplied by a
positive function. -/
def coframe (Φ : Diffeo) (f : E4 → ℝ) (c : E4 → (E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ)) (y : E4) :
    (E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ) :=
  ((c (Φ.symm y)).1.comp (fderiv ℝ Φ.symm y), f y • (c (Φ.symm y)).2.comp (fderiv ℝ Φ.symm y))

/-- On the images of two vectors the image pair has a positive multiple of the old value. -/
theorem wedge_coframe (Φ : Diffeo) (f : E4 → ℝ) (c : E4 → (E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ))
    (p u w : E4) :
    wedge (coframe Φ f c (Φ p)) (fderiv ℝ Φ p u) (fderiv ℝ Φ p w) = f (Φ p) * wedge (c p) u w := by
  have hv : ∀ v, fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := fun v => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p
        (Φ.symm.contMDiff.contDiff.differentiable (by simp) _)
        (Φ.contMDiff.contDiff.differentiable (by simp) p),
      show (Φ.symm ∘ Φ : _ → _) = id from funext Φ.symm_apply_apply, fderiv_id]
    rfl
  simp only [wedge, coframe, ContinuousLinearMap.comp_apply, smul_eq_mul,
    FunLike.coe_smul, Pi.smul_apply, Diffeomorph.symm_apply_apply, hv]
  ring

/-- Where the inverse diffeomorphism only changes the time, the image pair is a rescaled one. -/
theorem coframe_eq_rescale (Φ : Diffeo) (f : E4 → ℝ) (c : E4 → (E4 →L[ℝ] ℝ) × (E4 →L[ℝ] ℝ))
    {h : ℝ → ℝ} {a t : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    (heq : Φ.symm =ᶠ[𝓝 (x, t)] fun p => (p.1, h p.2)) (hd : HasDerivAt h a t)
    (hf : f (x, t) = a⁻¹) :
    coframe Φ f c (x, t) = rescaleCoframe a (c (x, h t)) := by
  have hD : fderiv ℝ Φ.symm (x, t) = timeScale a := by
    rw [heq.fderiv_eq]
    exact (hasFDerivAt_prodMk_fst_comp_snd (p := (x, t)) hd).fderiv
  have hv : Φ.symm (x, t) = (x, h t) := heq.eq_of_nhds
  rw [coframe, hD, hv, hf]
  rfl

/-- The data with which a diffeomorphism moves a cobordism to a cobordism between the same
links: near both ends it only changes the time, from times at which the surface is a product. -/
structure Data (S : LinkCobordism L₀ L₁) where
  /-- The diffeomorphism. -/
  Φ : Diffeo
  /-- The factor of the second form. -/
  f : E4 → ℝ
  /-- The factor is positive. -/
  pos : ∀ y, 0 < f y
  /-- The unit slab comes from a bounded slab. -/
  slab : ∃ a b : ℝ, Φ.symm '' {p : E4 | 0 ≤ p.2 ∧ p.2 ≤ 1} ⊆ {p | a ≤ p.2 ∧ p.2 ≤ b}
  /-- The width of the collars of the image. -/
  η : ℝ
  /-- The width is positive. -/
  η_pos : 0 < η
  /-- The change of time near the ends, from the image back. -/
  h : ℝ → ℝ
  /-- Its derivative. -/
  a : ℝ → ℝ
  /-- The derivative does not vanish. -/
  a_ne : ∀ t, a t ≠ 0
  /-- It is the derivative. -/
  deriv_h : ∀ t, HasDerivAt h (a t) t
  /-- The behaviour near the lower end. -/
  lo : ∀ t < η, (∀ x, Φ.symm (x, t) = (x, h t) ∧ f (x, t) = (a t)⁻¹) ∧
    (∀ x, (x, h t) ∈ S.carrier ↔ x ∈ L₀.carrier) ∧
    ∀ i s, S.coframe (L₀ i s, h t) = collarCoframe (deriv (L₀ i) s)
  /-- The behaviour near the upper end. -/
  hi : ∀ t > 1 - η, (∀ x, Φ.symm (x, t) = (x, h t) ∧ f (x, t) = (a t)⁻¹) ∧
    (∀ x, (x, h t) ∈ S.carrier ↔ x ∈ L₁.carrier) ∧
    ∀ i s, S.coframe (L₁ i s, h t) = collarCoframe (deriv (L₁ i) s)

/-- The part of the carrier over an interval of times is compact. -/
theorem isCompact_carrier_slab (S : LinkCobordism L₀ L₁) (a b : ℝ) :
    IsCompact (S.carrier ∩ {p | a ≤ p.2 ∧ p.2 ≤ b}) := by
  have hL : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      IsCompact L.carrier := fun L => L.isCompact_carrier
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  have e : S.carrier ∩ {p | a ≤ p.2 ∧ p.2 ≤ b} =
      (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) ∩ {p | a ≤ p.2 ∧ p.2 ≤ b} ∪
        (L₀.carrier ×ˢ Icc a (min b 0) ∪ L₁.carrier ×ˢ Icc (max a 1) b) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, hab⟩
      by_cases h0 : t ≤ 0
      · exact Or.inr (Or.inl ⟨((hb t (by linarith)).1 x).1 hx, hab.1, le_min hab.2 h0⟩)
      by_cases h1 : 1 ≤ t
      · exact Or.inr (Or.inr ⟨((ht t (by linarith)).1 x).1 hx, max_le hab.1 h1, hab.2⟩)
      exact Or.inl ⟨⟨hx, le_of_not_ge h0, le_of_not_ge h1⟩, hab⟩
    · rintro (⟨⟨hx, -⟩, hab⟩ | ⟨hx, ht1, ht2⟩ | ⟨hx, ht1, ht2⟩)
      · exact ⟨hx, hab⟩
      · exact ⟨((hb t (lt_of_le_of_lt (ht2.trans (min_le_right _ _)) hε₀)).1 x).2 hx, ht1,
          ht2.trans (min_le_left _ _)⟩
      · exact ⟨((ht t (by linarith [le_max_right a 1, ht1])).1 x).2 hx,
          (le_max_left _ _).trans ht1, ht2⟩
  rw [e]
  exact (S.isCompact'.inter_right ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const))).union
    (((hL L₀).prod isCompact_Icc).union ((hL L₁).prod isCompact_Icc))

/-- The image of a cobordism by the data. -/
def Data.toCobordism {S : LinkCobordism L₀ L₁} (D : Data S) : LinkCobordism L₀ L₁ where
  carrier := D.Φ '' S.carrier
  coframe := coframe D.Φ D.f S.coframe
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
    refine ⟨V, D.Φ ∘ φ, hφ.comp_homeomorph D.Φ.toHomeomorph D.Φ.contMDiff.contDiff
      (fun r hr => ?_), q, hq, rfl⟩
    show 0 < wedge (coframe D.Φ D.f S.coframe (D.Φ (φ r))) (fderiv ℝ D.Φ _ _)
      (fderiv ℝ D.Φ _ _)
    rw [wedge_coframe]
    exact mul_pos (D.pos _) (hφ.wedge_pos hr)
  isCompact' := by
    obtain ⟨a, b, hab⟩ := D.slab
    have e : D.Φ '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        D.Φ '' (S.carrier ∩ {p | a ≤ p.2 ∧ p.2 ≤ b}) ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        refine ⟨⟨q, ⟨hq, ?_⟩, rfl⟩, hp⟩
        have := hab ⟨_, hp, rfl⟩
        rwa [D.Φ.symm_apply_apply] at this
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        exact ⟨⟨q, hq.1, rfl⟩, hp⟩
    rw [e]
    exact ((isCompact_carrier_slab S a b).image D.Φ.continuous).inter_right
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  bottom' := by
    refine ⟨D.η, D.η_pos, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [← (D.lo t ht).2.1 x, ← ((D.lo t ht).1 x).1]
      exact ⟨fun ⟨q, hq, e⟩ => by rwa [← e, D.Φ.symm_apply_apply],
        fun hq => ⟨_, hq, D.Φ.apply_symm_apply _⟩⟩
    · have heq : D.Φ.symm =ᶠ[𝓝 (L₀ i s, t)] fun p : E4 => (p.1, D.h p.2) := by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds (show (L₀ i s, t) ∈
          Prod.snd ⁻¹' Iio D.η from ht)] with p hp
        exact ((D.lo p.2 hp).1 p.1).1
      rw [coframe_eq_rescale D.Φ D.f S.coframe _ heq (D.deriv_h t) ((D.lo t ht).1 _).2,
        (D.lo t ht).2.2 i s, rescaleCoframe_collarCoframe (D.a_ne t)]
  top' := by
    refine ⟨D.η, D.η_pos, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [← (D.hi t ht).2.1 x, ← ((D.hi t ht).1 x).1]
      exact ⟨fun ⟨q, hq, e⟩ => by rwa [← e, D.Φ.symm_apply_apply],
        fun hq => ⟨_, hq, D.Φ.apply_symm_apply _⟩⟩
    · have heq : D.Φ.symm =ᶠ[𝓝 (L₁ i s, t)] fun p : E4 => (p.1, D.h p.2) := by
        filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds (show (L₁ i s, t) ∈
          Prod.snd ⁻¹' Ioi (1 - D.η) from ht)] with p hp
        exact ((D.hi p.2 hp).1 p.1).1
      rw [coframe_eq_rescale D.Φ D.f S.coframe _ heq (D.deriv_h t) ((D.hi t ht).1 _).2,
        (D.hi t ht).2.2 i s, rescaleCoframe_collarCoframe (D.a_ne t)]

/-- The moved cobordism is the image, with the orientation. -/
theorem Data.isImage {S : LinkCobordism L₀ L₁} (D : Data S) : IsImage D.Φ S D.toCobordism := by
  refine ⟨rfl, fun V φ hφ => hφ.comp_homeomorph D.Φ.toHomeomorph D.Φ.contMDiff.contDiff
    fun r hr => ?_⟩
  show 0 < wedge (coframe D.Φ D.f S.coframe (D.Φ (φ r))) (fderiv ℝ D.Φ _ _) (fderiv ℝ D.Φ _ _)
  rw [wedge_coframe]
  exact mul_pos (D.pos _) (hφ.wedge_pos hr)

/-- The images along a smooth family are joined by small isotopies, when the family moves
nothing at the times outside the unit interval. -/
theorem chain_of_family {ε : ℝ} (hε : 0 < ε) (S : LinkCobordism L₀ L₁) (Φ : ℝ → Diffeo)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × E4 => Φ p.1 p.2)) (X : ℝ → LinkCobordism L₀ L₁)
    (hX : ∀ u, IsImage (Φ u) S (X u))
    (hsrc : ∀ u v p, p.2 ≤ 0 ∨ 1 ≤ p.2 → Φ u p = Φ v p)
    (himg : ∀ u v p, (Φ u p).2 ≤ 0 ∨ 1 ≤ (Φ u p).2 → Φ v p = Φ u p) (a b : ℝ) :
    Relation.ReflTransGen (IsSmall ε) (X a) (X b) := by
  have step : ∀ δ : ℝ, (∀ u ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc a b, |u - v| < δ →
      ∀ p ∈ S.carrier, dist (Φ u p) (Φ v p) < ε) →
      ∀ u ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc a b, |u - v| < δ → IsSmall ε (X u) (X v) := by
    intro δ hδ u hu v hv huv
    refine ⟨fun w => (Φ u).symm.trans (Φ (u + w * (v - u))), ?_, fun p => ?_, fun w p hp => ?_,
      ?_, ?_⟩
    · show ContDiff ℝ ∞ fun p : ℝ × E4 => Φ (u + p.1 * (v - u)) ((Φ u).symm p.2)
      exact hΦ.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
        ((Φ u).symm.contMDiff.contDiff.comp contDiff_snd))
    · show Φ (u + 0 * (v - u)) ((Φ u).symm p) = p
      rw [zero_mul, add_zero, Diffeomorph.apply_symm_apply]
    · show Φ (u + w * (v - u)) ((Φ u).symm p) = p
      rw [himg u _ _ (by rwa [Diffeomorph.apply_symm_apply]), Diffeomorph.apply_symm_apply]
    · show IsImage ((Φ u).symm.trans (Φ (u + 1 * (v - u)))) _ _
      rw [one_mul, add_sub_cancel]
      exact (hX u).between (hX v)
    · rintro w ⟨hw0, hw1⟩ p hp
      rw [← (hX u).1] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      show dist (Φ (u + w * (v - u)) ((Φ u).symm (Φ u q))) (Φ u q) < ε
      rw [Diffeomorph.symm_apply_apply]
      have hw : u + w * (v - u) ∈ Set.uIcc a b := by
        have := (convex_uIcc a b).add_smul_sub_mem hu hv ⟨hw0, hw1⟩
        simpa using this
      refine hδ _ hw _ hu ?_ q hq
      calc |u + w * (v - u) - u| = w * |u - v| := by
              rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hw0, abs_sub_comm]
        _ ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
        _ < δ := by rwa [one_mul]
  obtain ⟨δ, hδ, hclose⟩ : ∃ δ > 0, ∀ u ∈ Set.uIcc a b, ∀ v ∈ Set.uIcc a b, |u - v| < δ →
      ∀ p ∈ S.carrier, dist (Φ u p) (Φ v p) < ε := by
    have hK : IsCompact (Set.uIcc a b ×ˢ (S.carrier ∩ {p : E4 | 0 ≤ p.2 ∧ p.2 ≤ 1})) :=
      isCompact_uIcc.prod S.isCompact'
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hΦ.continuous.continuousOn) ε hε
    refine ⟨δ, hδ, fun u hu v hv huv p hp => ?_⟩
    by_cases h01 : 0 ≤ p.2 ∧ p.2 ≤ 1
    · refine h (u, p) ⟨hu, hp, h01⟩ (v, p) ⟨hv, hp, h01⟩ ?_
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt huv hδ
    · rw [hsrc u v p ?_, dist_self]
      · exact hε
      · rcases not_and_or.1 h01 with h | h
        · exact Or.inl (le_of_not_ge h)
        · exact Or.inr (le_of_not_ge h)
  obtain ⟨N, hN⟩ := exists_nat_gt (|b - a| / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hmem : ∀ k ≤ N, a + ((k : ℕ) : ℝ) / N * (b - a) ∈ Set.uIcc a b := fun k hk => by
    have := (convex_uIcc a b).add_smul_sub_mem Set.left_mem_uIcc Set.right_mem_uIcc
      (show (k : ℝ) / N ∈ Icc (0 : ℝ) 1 from
        ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hk)⟩)
    simpa using this
  have key : ∀ k ≤ N, Relation.ReflTransGen (IsSmall ε) (X a)
      (X (a + ((k : ℕ) : ℝ) / N * (b - a))) := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_div, zero_mul, add_zero]
    | succ k ih =>
      refine (ih (by omega)).tail
        (step δ hclose _ (hmem k (by omega)) _ (hmem (k + 1) hk) ?_)
      have e : a + (k : ℝ) / N * (b - a) - (a + ((k + 1 : ℕ) : ℝ) / N * (b - a)) =
          -((b - a) / N) := by
        push_cast
        field_simp
        ring
      rw [e, abs_neg, abs_div, Nat.abs_cast, div_lt_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN
      linarith
  have := key N le_rfl
  rwa [div_self hN0.ne', one_mul, add_sub_cancel] at this

/-- Two images with the same points and the same pair of forms on them, one step apart. -/
theorem isSmall_of_eq {ε : ℝ} (hε : 0 < ε) {X Y : LinkCobordism L₀ L₁}
    (h : ∀ V φ, IsPositiveChart X.carrier X.coframe V φ →
      IsPositiveChart Y.carrier Y.coframe V φ) (hc : X.carrier = Y.carrier) :
    IsSmall ε X Y :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    ⟨(Set.image_id _).trans hc, h⟩, fun _ _ p _ => by
      show dist p p < ε
      rwa [dist_self]⟩

/-- A change of the time that is the affine squeeze away from the ends, with its small multiples:
a smooth family `θ w` of changes of the time, all fixed outside the unit interval, with `θ 0` the
identity and `θ 1` the map `t ↦ t + δ (1 - 2 t)` between `c` and `1 - c`. -/
theorem exists_squeeze {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 4) :
    ∃ (δ : ℝ) (e : ℝ → ℝ ≃ ℝ), 0 < δ ∧ δ < 1 / 4 ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => e p.1 p.2) ∧ (∀ w, ContDiff ℝ ∞ (e w)) ∧
      (∀ w, ContDiff ℝ ∞ (e w).symm) ∧ (∀ w t, 0 < deriv (e w) t) ∧ (∀ t, e 0 t = t) ∧
      (∀ w t, t ≤ 0 ∨ 1 ≤ t → e w t = t) ∧
      ∀ t ∈ Icc c (1 - c), e 1 t = t + δ * (1 - 2 * t) := by
  let β : ℝ → ℝ := fun t => smoothStep 0 c t * (1 - smoothStep (1 - c) 1 t)
  let φ : ℝ → ℝ := fun t => (1 - 2 * t) * β t
  have hβ : ContDiff ℝ ∞ β :=
    (contDiff_smoothStep 0 c).mul (contDiff_const.sub (contDiff_smoothStep (1 - c) 1))
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul hβ
  have hout : ∀ t, t ≤ 0 ∨ 1 ≤ t → φ t = 0 := by
    rintro t (ht | ht)
    · simp [φ, β, smoothStep_of_le hc ht]
    · simp [φ, β, smoothStep_of_ge (show 1 - c < 1 by linarith) ht]
  have hderiv : ∀ t, t < 0 ∨ 1 < t → deriv φ t = 0 := by
    rintro t (ht | ht)
    · have : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
        exact hout u (Or.inl hu.le)
      rw [this.deriv_eq, deriv_const]
    · have : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
        exact hout u (Or.inr (le_of_lt hu))
      rw [this.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  have hbound : ∀ t, |deriv φ t| ≤ |M| := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hM t ht).trans (le_abs_self M)
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rw [hderiv t ht, abs_zero]
      exact abs_nonneg M
  set δ := 1 / (|M| + 5)
  have hδ : 0 < δ := by positivity
  have hδM : δ * |M| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  let g : ℝ → ℝ → ℝ := fun w t => t + Real.smoothTransition w * (δ * φ t)
  have hg : ∀ w, ContDiff ℝ ∞ (g w) := fun w =>
    contDiff_id.add (contDiff_const.mul (contDiff_const.mul hφ))
  have hgd : ∀ w t, 0 < deriv (g w) t := by
    intro w t
    have h : HasDerivAt (g w) (1 + Real.smoothTransition w * (δ * deriv φ t)) t :=
      (hasDerivAt_id t).add
        (((hφ.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul δ).const_mul _)
    rw [h.deriv]
    have h1 : |Real.smoothTransition w * (δ * deriv φ t)| ≤ 1 * (δ * |M|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg w), abs_of_pos hδ]
      exact mul_le_mul (Real.smoothTransition.le_one w)
        (mul_le_mul_of_nonneg_left (hbound t) hδ.le) (by positivity) zero_le_one
    linarith [(abs_le.1 h1).1]
  have hg0 : ∀ w t, t ≤ 0 ∨ 1 ≤ t → g w t = t := fun w t ht => by simp [g, hout t ht]
  have hsurj : ∀ w, Function.Surjective (g w) := fun w =>
    surjective_of_eq_id_outside (hg w).continuous (fun t ht => hg0 w t (Or.inl ht))
      (fun t ht => hg0 w t (Or.inr ht))
  choose e he hes using fun w => exists_equiv_of_deriv_pos (hg w) (hgd w) (hsurj w)
  have hfun : ∀ w, ⇑(e w) = g w := fun w => funext (he w)
  refine ⟨δ, e, hδ, ?_, ?_, fun w => hfun w ▸ hg w, hes, fun w t => hfun w ▸ hgd w t,
    fun t => ?_, fun w t ht => (he w t).trans (hg0 w t ht), fun t ht => ?_⟩
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [abs_nonneg M])
  · rw [show (fun p : ℝ × ℝ => e p.1 p.2) =
      fun p : ℝ × ℝ => p.2 + Real.smoothTransition p.1 * (δ * φ p.2) from funext fun p => he _ _]
    exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_const.mul (hφ.comp contDiff_snd)))
  · rw [he]
    simp [g, Real.smoothTransition.zero]
  · rw [he]
    simp [g, φ, β, Real.smoothTransition.one, smoothStep_of_ge hc ht.1,
      smoothStep_of_le (show 1 - c < 1 by linarith) ht.2]

/-- The squeezed cobordisms of a cobordism `S` moved by an isotopy `ψ`: there is a chain of small
isotopies from `S` to the image of `S` under `ψ 1` followed by the affine squeeze. -/
theorem exists_chain_squeeze {ε : ℝ} (hε : 0 < ε) (S : LinkCobordism L₀ L₁) {c : ℝ} (hc : 0 < c)
    (hc' : c < 1 / 4)
    (hlo : ∀ t < 2 * c, (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) ∧
      ∀ i s, S.coframe (L₀ i s, t) = collarCoframe (deriv (L₀ i) s))
    (hhi : ∀ t > 1 - 2 * c, (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L₁.carrier) ∧
      ∀ i s, S.coframe (L₁ i s, t) = collarCoframe (deriv (L₁ i) s))
    {δ : ℝ} {e : ℝ → ℝ ≃ ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hej : ContDiff ℝ ∞ (fun p : ℝ × ℝ => e p.1 p.2)) (hec : ∀ w, ContDiff ℝ ∞ (e w))
    (hes : ∀ w, ContDiff ℝ ∞ (e w).symm) (hepos : ∀ w t, 0 < deriv (e w) t)
    (he0 : ∀ t, e 0 t = t) (heout : ∀ w t, t ≤ 0 ∨ 1 ≤ t → e w t = t)
    (he1 : ∀ t ∈ Icc c (1 - c), e 1 t = t + δ * (1 - 2 * t))
    (ψ : ℝ → Diffeo) (hψ : ContDiff ℝ ∞ (fun p : ℝ × E4 => ψ p.1 p.2)) (hψ0 : ∀ p, ψ 0 p = p)
    (hψfix : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) :
    ∃ X : LinkCobordism L₀ L₁, Relation.ReflTransGen (IsSmall ε) S X ∧
      Relation.ReflTransGen (IsSmall ε) X S ∧
      IsImage ((ψ 1).trans (timeAffineDiffeo (1 - 2 * δ) δ (by linarith))) S X := by
  have ha : 0 < 1 - 2 * δ := by linarith
  set a := 1 - 2 * δ with hadef
  set R : Diffeo := timeAffineDiffeo a δ ha.ne' with hR
  have hRs : ∀ p : E4, R.symm p = (p.1, (p.2 - δ) / a) := fun p => rfl
  have hψs : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → (ψ u).symm p = p := fun u p hp => by
    conv_lhs => rw [← hψfix u p hp]
    exact (ψ u).symm_apply_apply p
  have hψslab : ∀ u (q : E4), 0 < q.2 → q.2 < 1 →
      0 < ((ψ u).symm q).2 ∧ ((ψ u).symm q).2 < 1 := by
    intro u q h0 h1
    by_contra hn
    have hor : ((ψ u).symm q).2 ≤ 0 ∨ 1 ≤ ((ψ u).symm q).2 := by
      rcases not_and_or.1 hn with h | h
      · exact Or.inl (le_of_not_gt h)
      · exact Or.inr (le_of_not_gt h)
    have := hψfix u _ hor
    rw [Diffeomorph.apply_symm_apply] at this
    rw [← this] at hor
    rcases hor with h | h <;> linarith
  -- the inverse changes of time
  have hinv : ∀ w t, HasDerivAt (e w).symm (deriv (e w) ((e w).symm t))⁻¹ t := fun w t =>
    HasDerivAt.of_local_left_inverse (hes w).continuous.continuousAt
      ((hec w).differentiable (by simp)).differentiableAt.hasDerivAt (hepos w _).ne'
      (Filter.Eventually.of_forall (e w).apply_symm_apply)
  have hmono : ∀ w, StrictMono (e w) := fun w => strictMono_of_deriv_pos (hepos w)
  have hlt : ∀ w t u, t < e w u → (e w).symm t < u := fun w t u h => by
    rw [← (hmono w).lt_iff_lt, (e w).apply_symm_apply]
    exact h
  have hgt : ∀ w t u, e w u < t → u < (e w).symm t := fun w t u h => by
    rw [← (hmono w).lt_iff_lt, (e w).apply_symm_apply]
    exact h
  have hTsymm : ∀ w (p : E4), (timeDiffeo (e w) (hec w) (hes w) : Diffeo).symm p =
      (p.1, (e w).symm p.2) := fun w p => rfl
  have hη : ∀ w, 0 < min (e w (2 * c)) (1 - e w (1 - 2 * c)) := fun w => by
    have h1 := hmono w (show (0 : ℝ) < 2 * c by linarith)
    have h2 := hmono w (show (1 - 2 * c : ℝ) < 1 by linarith)
    rw [heout w 0 (Or.inl le_rfl)] at h1
    rw [heout w 1 (Or.inr le_rfl)] at h2
    exact lt_min h1 (by linarith)
  let DA : ℝ → Data S := fun w =>
    { Φ := timeDiffeo (e w) (hec w) (hes w)
      f := fun y => deriv (e w) ((e w).symm y.2)
      pos := fun y => hepos w _
      slab := ⟨0, 1, by
        rintro _ ⟨p, hp, rfl⟩
        rw [hTsymm w p]
        constructor
        · by_contra h
          rw [not_le] at h
          have := hmono w h
          rw [(e w).apply_symm_apply, heout w 0 (Or.inl le_rfl)] at this
          linarith [hp.1]
        · by_contra h
          rw [not_le] at h
          have := hmono w h
          rw [(e w).apply_symm_apply, heout w 1 (Or.inr le_rfl)] at this
          linarith [hp.2]⟩
      η := min (e w (2 * c)) (1 - e w (1 - 2 * c))
      η_pos := hη w
      h := (e w).symm
      a := fun t => (deriv (e w) ((e w).symm t))⁻¹
      a_ne := fun t => inv_ne_zero (hepos w _).ne'
      deriv_h := hinv w
      lo := fun t ht => ⟨fun x => ⟨hTsymm w (x, t), (inv_inv _).symm⟩,
        hlo _ (hlt w t _ (lt_of_lt_of_le ht (min_le_left _ _)))⟩
      hi := fun t ht => ⟨fun x => ⟨hTsymm w (x, t), (inv_inv _).symm⟩,
        hhi _ (hgt w t _ (by linarith [min_le_right (e w (2 * c)) (1 - e w (1 - 2 * c)), ht]))⟩ }
  let DB : ℝ → Data S := fun u =>
    { Φ := (ψ u).trans R
      f := fun _ => a
      pos := fun _ => ha
      slab := ⟨min 0 ((0 - δ) / a), max 1 ((1 - δ) / a), by
        rintro _ ⟨p, hp, rfl⟩
        show min 0 ((0 - δ) / a) ≤ ((ψ u).symm (R.symm p)).2 ∧
          ((ψ u).symm (R.symm p)).2 ≤ max 1 ((1 - δ) / a)
        by_cases h : 0 < (R.symm p).2 ∧ (R.symm p).2 < 1
        · have := hψslab u _ h.1 h.2
          exact ⟨(min_le_left _ _).trans this.1.le, this.2.le.trans (le_max_left _ _)⟩
        · rw [hψs u _ (by
            rcases not_and_or.1 h with h | h
            · exact Or.inl (le_of_not_gt h)
            · exact Or.inr (le_of_not_gt h)), hRs]
          exact ⟨(min_le_right _ _).trans
              (div_le_div_of_nonneg_right (by linarith [hp.1]) ha.le),
            (div_le_div_of_nonneg_right (by linarith [hp.2]) ha.le).trans (le_max_right _ _)⟩⟩
      η := δ
      η_pos := hδ
      h := fun t => (t - δ) / a
      a := fun _ => a⁻¹
      a_ne := fun _ => inv_ne_zero ha.ne'
      deriv_h := fun t => by
        simpa [one_div] using ((hasDerivAt_id t).sub_const δ).div_const a
      lo := fun t ht => by
        have hneg : (t - δ) / a ≤ 0 := (div_neg_of_neg_of_pos (by linarith) ha).le
        exact ⟨fun x => ⟨hψs u (x, (t - δ) / a) (Or.inl hneg), (inv_inv a).symm⟩,
          hlo _ (by linarith)⟩
      hi := fun t ht => by
        have hone : 1 ≤ (t - δ) / a := by
          rw [le_div_iff₀ ha]
          linarith
        exact ⟨fun x => ⟨hψs u (x, (t - δ) / a) (Or.inr hone), (inv_inv a).symm⟩,
          hhi _ (by linarith)⟩ }
  -- the two families
  have hA : ∀ x y : ℝ, Relation.ReflTransGen (IsSmall ε) (DA x).toCobordism (DA y).toCobordism := by
    refine chain_of_family hε S (fun w => (DA w).Φ) ?_ _ (fun w => (DA w).isImage) ?_ ?_
    · show ContDiff ℝ ∞ fun p : ℝ × E4 => ((p.2.1, e p.1 p.2.2) : E4)
      exact (contDiff_fst.comp contDiff_snd).prodMk
        (hej.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    · intro u v p hp
      show ((p.1, e u p.2) : E4) = (p.1, e v p.2)
      rw [heout u _ hp, heout v _ hp]
    · intro u v p hp
      show ((p.1, e v p.2) : E4) = (p.1, e u p.2)
      have hout' : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
        change e u p.2 ≤ 0 ∨ 1 ≤ e u p.2 at hp
        rcases hp with h | h
        · exact Or.inl ((hmono u).le_iff_le.1 (by rwa [heout u 0 (Or.inl le_rfl)]))
        · exact Or.inr ((hmono u).le_iff_le.1 (by rwa [heout u 1 (Or.inr le_rfl)]))
      rw [heout u _ hout', heout v _ hout']
  have hB : ∀ x y : ℝ, Relation.ReflTransGen (IsSmall ε) (DB x).toCobordism (DB y).toCobordism := by
    refine chain_of_family hε S (fun u => (DB u).Φ) ?_ _ (fun u => (DB u).isImage) ?_ ?_
    · show ContDiff ℝ ∞ fun p : ℝ × E4 => R (ψ p.1 p.2)
      exact R.contMDiff.contDiff.comp hψ
    · intro u v p hp
      show R (ψ u p) = R (ψ v p)
      rw [hψfix u p hp, hψfix v p hp]
    · intro u v p hp
      show R (ψ v p) = R (ψ u p)
      have hp' : (ψ u p).2 ≤ 0 ∨ 1 ≤ (ψ u p).2 := by
        change a * (ψ u p).2 + δ ≤ 0 ∨ 1 ≤ a * (ψ u p).2 + δ at hp
        rcases hp with h | h
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)
      have hp'' : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
        have := hψs u _ hp'
        rw [Diffeomorph.symm_apply_apply] at this
        rwa [← this] at hp'
      rw [hψfix u p hp'', hψfix v p hp'']
  -- the identity, and the junction of the two families
  have h0 : ∀ (Φ : Diffeo) (T : LinkCobordism L₀ L₁), (∀ p, Φ p = p) → IsImage Φ S T →
      IsSmall ε S T ∧ IsSmall ε T S := by
    intro Φ T hid him
    have hcar : S.carrier = T.carrier := by
      rw [← him.1, Set.image_congr (g := id) fun p _ => hid p, Set.image_id]
    refine ⟨isSmall_of_eq hε (fun V φ hφ => ?_) hcar,
      isSmall_of_eq hε (fun V φ hφ => ?_) hcar.symm⟩
    · have := him.2 V φ hφ
      rwa [show (⇑Φ ∘ φ) = φ from funext fun q => hid (φ q)] at this
    · have := him.chart_symm hφ
      rwa [show (⇑Φ.symm ∘ φ) = φ from funext fun q => by
        conv_lhs => rw [Function.comp_apply, ← hid (φ q)]
        exact Φ.symm_apply_apply _] at this
  obtain ⟨hS0, h0S⟩ := h0 _ _ (fun p => by
    show ((p.1, e 0 p.2) : E4) = p
    rw [he0]) (DA 0).isImage
  have hcofA : ∀ x t, (DA 1).toCobordism.coframe (x, t) =
      rescaleCoframe (deriv (e 1) ((e 1).symm t))⁻¹ (S.coframe (x, (e 1).symm t)) := fun x t =>
    coframe_eq_rescale _ _ _ x
      (Filter.Eventually.of_forall fun p => hTsymm 1 p) (hinv 1 t) (inv_inv _).symm
  have hcofB : ∀ x t, (DB 0).toCobordism.coframe (x, t) =
      rescaleCoframe a⁻¹ (S.coframe (x, (t - δ) / a)) := fun x t =>
    coframe_eq_rescale _ _ _ x (h := fun t => (t - δ) / a)
      (Filter.Eventually.of_forall fun p => by
        show (ψ 0).symm (R.symm p) = _
        rw [hRs]
        conv_lhs => rw [← hψ0 ((p.1, (p.2 - δ) / a) : E4)]
        exact (ψ 0).symm_apply_apply _)
      (by simpa [one_div] using ((hasDerivAt_id t).sub_const δ).div_const a) (inv_inv a).symm
  have hRc : ∀ t, e 1 t = t + δ * (1 - 2 * t) → ((e 1 t) - δ) / a = t := fun t h => by
    rw [h, div_eq_iff ha.ne', hadef]
    ring
  -- at every time the two squeezes agree on the surface, or both are in a collar
  have hcase : ∀ t, (((e 1).symm t < 2 * c ∧ (t - δ) / a < 2 * c)) ∨
      (1 - 2 * c < (e 1).symm t ∧ 1 - 2 * c < (t - δ) / a) ∨
      (deriv (e 1) ((e 1).symm t) = a ∧ (e 1).symm t = (t - δ) / a) := by
    intro t
    set s := (e 1).symm t with hs
    have hts : t = e 1 s := ((e 1).apply_symm_apply t).symm
    by_cases h1 : s ≤ c
    · refine Or.inl ⟨by linarith, ?_⟩
      have : t ≤ e 1 c := hts ▸ (hmono 1).monotone h1
      have h2 : (t - δ) / a ≤ ((e 1 c) - δ) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      rw [hRc c (he1 c ⟨le_rfl, by linarith⟩)] at h2
      linarith
    by_cases h2 : 1 - c ≤ s
    · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
      have : e 1 (1 - c) ≤ t := hts ▸ (hmono 1).monotone h2
      have h3 : ((e 1 (1 - c)) - δ) / a ≤ (t - δ) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      rw [hRc (1 - c) (he1 _ ⟨by linarith, le_rfl⟩)] at h3
      linarith
    push Not at h1 h2
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · have heq : (⇑(e 1)) =ᶠ[𝓝 s] fun u => u + δ * (1 - 2 * u) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo c (1 - c) from ⟨h1, h2⟩)] with u hu
        exact he1 u ⟨hu.1.le, hu.2.le⟩
      have hd : HasDerivAt (fun u : ℝ => u + δ * (1 - 2 * u)) (1 + δ * -(2 * 1)) s :=
        (hasDerivAt_id s).add ((((hasDerivAt_id s).const_mul 2).const_sub 1).const_mul δ)
      rw [heq.deriv_eq, hd.deriv, hadef]
      ring
    · rw [hts, hRc s (he1 s ⟨h1.le, h2.le⟩)]
  have hmemA : ∀ x t, (x, t) ∈ (DA 1).toCobordism.carrier ↔ (x, (e 1).symm t) ∈ S.carrier :=
    fun x t => by
      show (x, t) ∈ (DA 1).Φ '' S.carrier ↔ _
      rw [← hTsymm 1 (x, t)]
      exact ⟨fun ⟨q, hq, h⟩ => by rw [← h, Diffeomorph.symm_apply_apply]; exact hq,
        fun hq => ⟨_, hq, Diffeomorph.apply_symm_apply _ _⟩⟩
  have hmemB : ∀ x t, (x, t) ∈ (DB 0).toCobordism.carrier ↔ (x, (t - δ) / a) ∈ S.carrier :=
    fun x t => by
      show (x, t) ∈ (fun p => R (ψ 0 p)) '' S.carrier ↔ _
      rw [show (fun p => R (ψ 0 p)) = ⇑R from funext fun p => by rw [hψ0]]
      rw [← hRs (x, t)]
      exact ⟨fun ⟨q, hq, h⟩ => by rw [← h, Diffeomorph.symm_apply_apply]; exact hq,
        fun hq => ⟨_, hq, Diffeomorph.apply_symm_apply _ _⟩⟩
  have hcar : (DA 1).toCobordism.carrier = (DB 0).toCobordism.carrier := by
    ext ⟨x, t⟩
    rw [hmemA, hmemB]
    rcases hcase t with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨-, h⟩
    · rw [(hlo _ h).1, (hlo _ h').1]
    · rw [(hhi _ h).1, (hhi _ h').1]
    · rw [h]
  have hcof : ∀ p ∈ (DA 1).toCobordism.carrier,
      (DA 1).toCobordism.coframe p = (DB 0).toCobordism.coframe p := by
    rintro ⟨x, t⟩ hp
    rw [hmemA] at hp
    rw [hcofA, hcofB]
    rcases hcase t with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨hd, h⟩
    · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hlo _ h).1 x).1 hp)
      rw [(hlo _ h).2, (hlo _ h').2, rescaleCoframe_collarCoframe (inv_ne_zero (hepos 1 _).ne'),
        rescaleCoframe_collarCoframe (inv_ne_zero ha.ne')]
    · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hhi _ h).1 x).1 hp)
      rw [(hhi _ h).2, (hhi _ h').2, rescaleCoframe_collarCoframe (inv_ne_zero (hepos 1 _).ne'),
        rescaleCoframe_collarCoframe (inv_ne_zero ha.ne')]
    · rw [hd, h]
  have hAB : IsSmall ε (DA 1).toCobordism (DB 0).toCobordism :=
    isSmall_of_eq hε (fun V φ hφ => hφ.of_inter_eq isOpen_univ (by rw [hcar])
      (fun _ _ => trivial) fun q hq => (hcof _ (hφ.mapsTo hq)).symm) hcar
  have hBA : IsSmall ε (DB 0).toCobordism (DA 1).toCobordism :=
    isSmall_of_eq hε (fun V φ hφ => hφ.of_inter_eq isOpen_univ (by rw [hcar])
      (fun _ _ => trivial) fun q hq => hcof _ (hcar ▸ hφ.mapsTo hq)) hcar.symm
  exact ⟨(DB 1).toCobordism,
    ((((Relation.ReflTransGen.single hS0).trans (hA 0 1)).tail hAB).trans (hB 0 1)),
    (((hB 1 0).tail hBA).trans (hA 1 0)).tail h0S, (DB 1).isImage⟩

/-- Isotopic link cobordisms are joined by a chain of isotopies each of which moves the points of
its surface less than `ε`. -/
theorem exists_chain {ε : ℝ} (hε : 0 < ε) {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    Relation.ReflTransGen (IsSmall ε) S S' := by
  obtain ⟨ψ, hψ, hψ0, hψfix, hψim, hψch⟩ := h
  obtain ⟨e₀, he₀, hb⟩ := S.bottom'
  obtain ⟨e₁, he₁, ht⟩ := S.top'
  obtain ⟨e₀', he₀', hb'⟩ := S'.bottom'
  obtain ⟨e₁', he₁', ht'⟩ := S'.top'
  set c := min (min (min e₀ e₁) (min e₀' e₁')) (1 / 4) / 3 with hcdef
  have hm : 0 < min (min (min e₀ e₁) (min e₀' e₁')) (1 / 4) :=
    lt_min (lt_min (lt_min he₀ he₁) (lt_min he₀' he₁')) (by norm_num)
  have hc : 0 < c := by rw [hcdef]; linarith
  have hle : 3 * c ≤ e₀ ∧ 3 * c ≤ e₁ ∧ 3 * c ≤ e₀' ∧ 3 * c ≤ e₁' ∧ 3 * c ≤ 1 / 4 := by
    have e : 3 * c = min (min (min e₀ e₁) (min e₀' e₁')) (1 / 4) := by rw [hcdef]; ring
    rw [e]
    exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _), min_le_right _ _⟩
  have hc' : c < 1 / 4 := by linarith [hle.2.2.2.2]
  obtain ⟨δ, e, hδ, hδ', hej, hec, hes, hepos, he0, heout, he1⟩ := exists_squeeze hc hc'
  obtain ⟨X, hX, -, hXim⟩ := exists_chain_squeeze hε S hc hc'
    (fun t h => hb t (by linarith [hle.1])) (fun t h => ht t (by linarith [hle.2.1]))
    hδ hδ' hej hec hes hepos he0 heout he1 ψ hψ hψ0 hψfix
  obtain ⟨Y, -, hY, hYim⟩ := exists_chain_squeeze hε S' hc hc'
    (fun t h => hb' t (by linarith [hle.2.2.1])) (fun t h => ht' t (by linarith [hle.2.2.2.1]))
    hδ hδ' hej hec hes hepos he0 heout he1 (fun _ => Diffeomorph.refl _ _ _) contDiff_snd
    (fun _ => rfl) (fun _ _ _ => rfl)
  have hcar : X.carrier = Y.carrier := by
    rw [← hXim.1, ← hYim.1, ← hψim, Set.image_image]
    rfl
  refine (hX.tail (isSmall_of_eq hε (fun V φ hφ => ?_) hcar)).trans hY
  have h1 := hYim.2 V _ (hψch V _ (hXim.chart_symm hφ))
  convert h1 using 1
  funext q
  show φ q = timeAffineDiffeo (1 - 2 * δ) δ (by linarith) (ψ 1 ((ψ 1).symm
    ((timeAffineDiffeo (1 - 2 * δ) δ (by linarith)).symm (φ q))))
  rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

end FurtherTheory.MovedCobordism

end
