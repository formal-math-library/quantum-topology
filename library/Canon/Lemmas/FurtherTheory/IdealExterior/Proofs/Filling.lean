/-
A compact space with torus boundary whose inside is a knot complement is an exterior of the knot.
-/
import Canon.Bridge.Proofs.Manifold3.TubeTorus.Core
import Canon.Lemmas.FurtherTheory.IdealExterior.Proofs.Tube
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# Compact spaces inside of which lies a knot complement

Let `M` be a compact space with a collared torus `Y`, and let `M ∖ Y` be embedded in the 3-sphere
as the complement of a smooth knot.  A level of the collar near `Y` is a bicollared torus around
the knot, so it bounds a topological tube of the knot.  Pushing `M` off `Y` along the collar makes
`M` the exterior of that tube, hence of a smooth one.

## Main results

* `FurtherTheory.IdealExterior.exists_homeomorph_exterior`
-/

noncomputable section

open Set Metric Topology Function Canon
open scoped Manifold unitInterval

namespace FurtherTheory.IdealExterior

/-- The line, embedded in the unit interval as the open interval from `0` to `2 s` in the reverse
order, with `0` at `s`. -/
theorem exists_levels {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) :
    ∃ c : ℝ → I, IsOpenEmbedding c ∧ range c = {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 2 * s} ∧
      (c 0 : ℝ) = s ∧ ∀ t, (c t : ℝ) ≤ s ↔ 0 ≤ t := by
  let u : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hu0 : (u 0 : ℝ) = 0 := by simp [u, orderIsoIooNegOneOne, Set.codRestrict]
  have hm : ∀ t, 0 < s * (1 - (u t : ℝ)) ∧ s * (1 - (u t : ℝ)) < 2 * s := fun t => by
    have h := (u t).2
    constructor <;> nlinarith [h.1, h.2]
  let c : ℝ → I := fun t => ⟨s * (1 - u t), (hm t).1.le, by linarith [(hm t).2]⟩
  have hc : IsOpenEmbedding fun t => (c t : ℝ) :=
    (Homeomorph.mulLeft₀ s hs.ne').isOpenEmbedding.comp
      ((Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp u.toHomeomorph.isOpenEmbedding))
  have hr : range c = {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 2 * s} := by
    refine Subset.antisymm (range_subset_iff.2 hm) fun r hr => ?_
    have h : 1 - (r : ℝ) / s ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [(div_lt_iff₀ hs).2 hr.2], by linarith [div_pos hr.1 hs]⟩
    refine ⟨u.symm ⟨_, h⟩, Subtype.ext ?_⟩
    show s * (1 - (u (u.symm ⟨_, h⟩) : ℝ)) = r
    rw [u.apply_symm_apply]
    field_simp
    ring
  refine ⟨c, ⟨.of_comp (hc.continuous.subtype_mk _) continuous_subtype_val hc.isEmbedding, ?_⟩, hr,
    ?_, fun t => ?_⟩
  · rw [hr]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  · show s * (1 - (u 0 : ℝ)) = s
    rw [hu0]
    ring
  · rw [← u.le_iff_le (x := 0), ← Subtype.coe_le_coe, hu0]
    show s * (1 - (u t : ℝ)) ≤ s ↔ _
    constructor <;> intro h <;> nlinarith

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {Y : Set M}
  {K : Knot.Link (𝓡 3) SphereThree 1}

/-- **A compact space inside of which lies a knot complement.** -/
theorem exists_homeomorph_exterior {k : C(Y × I, M)} (hk : IsClosedEmbedding k)
    (hk0 : ∀ q, k (q, 0) = q) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (θ : Torus ≃ₜ Y)
    {Φ : M → SphereThree} (hΦ : IsOpenEmbedding fun y : ↥Yᶜ => Φ y)
    (hr : Φ '' Yᶜ = K.carrierᶜ) :
    ∃ (T : Knot.Tube K) (h : M ≃ₜ T.exterior), ∀ y ∉ range k, (h y : SphereThree) = Φ y := by
  have hkY : ∀ p, k p ∈ Y ↔ p.2 = 0 := fun p => by
    refine ⟨fun h => congrArg Prod.snd (hk.injective (hk0 ⟨k p, h⟩).symm), fun h => ?_⟩
    rw [show p = (p.1, 0) from Prod.ext rfl h, hk0]
    exact p.1.2
  have hΦc : ContinuousOn Φ Yᶜ := continuousOn_iff_continuous_domRestrict.2 hΦ.continuous
  have hΦi : InjOn Φ Yᶜ := fun x hx y hy e =>
    congrArg Subtype.val (hΦ.injective e : (⟨x, hx⟩ : ↥Yᶜ) = ⟨y, hy⟩)
  -- the knot with the images of the collar up to some height
  have hmem : ∀ A : Set (Y × I), (∀ q, (q, 0) ∈ A) → ∀ x, x ∈ (Φ '' (k '' A)ᶜ)ᶜ ↔
      x ∈ K.carrier ∨ ∃ p ∈ A, p.2 ≠ 0 ∧ Φ (k p) = x := fun A hA x => by
    have hAY : (k '' A)ᶜ ⊆ Yᶜ := fun y hy hyY => hy ⟨(⟨y, hyY⟩, 0), hA _, hk0 _⟩
    constructor
    · intro hx
      refine or_iff_not_imp_left.2 fun hxK => ?_
      obtain ⟨y, hy, rfl⟩ := hr.ge hxK
      obtain ⟨p, hp, rfl⟩ := not_not.1 fun h => hx ⟨y, h, rfl⟩
      exact ⟨p, hp, fun h => hy ((hkY p).2 h), rfl⟩
    · rintro (hx | ⟨p, hp, hp0, rfl⟩) ⟨y, hy, e⟩
      · exact hr.le ⟨y, hAY hy, e⟩ hx
      · exact hy (hΦi (hAY hy) (fun h => hp0 ((hkY p).1 h)) e ▸ ⟨p, hp, rfl⟩)
  have hopen : ∀ A : Set (Y × I), (∀ q, (q, 0) ∈ A) → IsOpen (k '' A) →
      IsOpen (Φ '' (k '' A)ᶜ)ᶜ := fun A hA ho =>
    (ho.isClosed_compl.isCompact.image_of_continuousOn (hΦc.mono fun y hy hyY =>
      hy ⟨(⟨y, hyY⟩, 0), hA _, hk0 _⟩)).isClosed.isOpen_compl
  -- a tube of the knot in the open collar
  set O : Set SphereThree := (Φ '' (k '' {p | (p.2 : ℝ) < 1})ᶜ)ᶜ with hO
  have h01 : ∀ q : Y, (q, 0) ∈ {p : Y × I | (p.2 : ℝ) < 1} := fun q => by simp
  have hOo : IsOpen O := hopen _ h01 hop
  obtain ⟨g, hg, hgK, hgO⟩ : ∃ g : Circle × ℂ → SphereThree, IsOpenEmbedding g ∧
      (range fun z => g (z, 0)) = K.carrier ∧ range g ⊆ O := by
    obtain ⟨T, -, -, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
      (subset_univ _)
    have hT : (range fun z => T.circleTube 0 (z, 0)) = K.carrier :=
      (T.range_circleTube_core 0).trans (iSup_unique fun i : Fin 1 => range (K i)).symm
    obtain ⟨r, ⟨hr0, -⟩, hrO⟩ := exists_pos_image_subset (T.isOpenEmbedding_circleTube 0).continuous
      hOo fun z => (hmem _ h01 _).2 (Or.inl (hT.le ⟨z, rfl⟩))
    refine ⟨T.circleTube 0 ∘ squeezeTube r, (T.isOpenEmbedding_circleTube 0).comp
      (isOpenEmbedding_squeezeTube r), by simp [← hT], ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hrO ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt hr0 p).le⟩, rfl⟩
  -- a height below which the collar lies in the tube
  obtain ⟨s, hs, hs', hsg⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧
      ∀ p, (p.2 : ℝ) ≤ s → p.2 ≠ 0 → Φ (k p) ∈ range g := by
    have hC := hΦ.isInducing.isCompact_preimage' hg.isOpen_range.isClosed_compl.isCompact
      fun x hx => by
        obtain ⟨y, hy, e⟩ := hr.ge fun h => hx (by
          obtain ⟨z, hz⟩ := hgK.ge h
          exact ⟨_, hz⟩)
        exact ⟨⟨y, hy⟩, e⟩
    obtain ⟨a, ha, ha'⟩ := (hk.isCompact_preimage
      (hC.image continuous_subtype_val)).exists_forall_le'
      (f := fun p => (p.2 : ℝ)) (by fun_prop) (a := 0) (by
        rintro p ⟨y, -, e⟩
        refine lt_of_le_of_ne p.2.2.1 fun h => y.2 ?_
        rw [e]
        exact (hkY p).2 (Subtype.ext h.symm))
    refine ⟨min (a / 2) (1 / 4), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun p hp hp0 => ?_⟩
    by_contra h
    have := ha' p ⟨⟨k p, fun h => hp0 ((hkY p).1 h)⟩, h, rfl⟩
    linarith [hp.trans (min_le_left _ _)]
  obtain ⟨c, hc, hcr, hc0, hcs⟩ := exists_levels hs hs'
  have hcs' : ∀ t, (c t : ℝ) < s ↔ 0 < t := fun t => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hcs t, ← hc0]
    exact and_congr_right fun _ => not_congr
      ⟨fun h => (hc.injective (Subtype.ext h)).symm, fun h => h ▸ rfl⟩
  have hct : ∀ t, c t ≠ 0 := fun t h => by
    have h1 : 0 < (c t : ℝ) := (hcr.le ⟨t, rfl⟩).1
    rw [h] at h1
    exact lt_irrefl _ h1
  have hlev : ∀ p : Y × I, p.2 ≠ 0 → (p.2 : ℝ) ≤ s → ∃ q : Torus × ℝ, (θ q.1, c q.2) = p :=
    fun p hp hps => by
    obtain ⟨t, ht⟩ := hcr.ge (show p.2 ∈ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 2 * s} from
      ⟨lt_of_le_of_ne p.2.2.1 fun h => hp (Subtype.ext h.symm), by linarith⟩)
    exact ⟨(θ.symm p.1, t), Prod.ext (θ.apply_symm_apply _) ht⟩
  -- the bicollared torus at that height
  let e : Torus × ℝ → SphereThree := fun p => Φ (k (θ p.1, c p.2))
  have hYc : IsClosed Y := by
    rw [show Y = k '' {p | p.2 = 0} from Subset.antisymm
      (fun y hy => ⟨(⟨y, hy⟩, 0), rfl, hk0 _⟩) (image_subset_iff.2 fun p hp => (hkY p).2 hp)]
    exact hk.isClosedMap _ (isClosed_eq continuous_snd continuous_const)
  have he : IsOpenEmbedding e := by
    have hj : IsOpenEmbedding fun p : Torus × ℝ => k (θ p.1, c p.2) := by
      refine ⟨hk.isEmbedding.comp (θ.isEmbedding.prodMap hc.isEmbedding), ?_⟩
      rw [show (range fun p : Torus × ℝ => k (θ p.1, c p.2)) =
        k '' {p | (p.2 : ℝ) < 2 * s} \ Y from ?_]
      · exact (TopManifold.isOpen_image_collar_lt hk hop (by linarith)).sdiff hYc
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, rfl⟩
        exact ⟨⟨_, (hcr.le ⟨p.2, rfl⟩).2, rfl⟩, fun h => hct _ ((hkY _).1 h)⟩
      · rintro _ ⟨⟨p, hp, rfl⟩, hpY⟩
        obtain ⟨t, ht⟩ := hcr.ge (show p.2 ∈ {r : I | 0 < (r : ℝ) ∧ (r : ℝ) < 2 * s} from
          ⟨lt_of_le_of_ne p.2.2.1 fun h => hpY ((hkY p).2 (Subtype.ext h.symm)), hp⟩)
        exact ⟨(θ.symm p.1, t), congrArg k (Prod.ext (θ.apply_symm_apply _) ht)⟩
    exact hΦ.comp ((IsOpenEmbedding.of_comp_iff
      (fun p : Torus × ℝ => (⟨k (θ p.1, c p.2), fun h => hct _ ((hkY _).1 h)⟩ : ↥Yᶜ))
      hYc.isOpen_compl.isOpenEmbedding_subtypeVal).1 hj)
  have heK : ∀ p, e p ∉ K.carrier := fun p => hr.le ⟨_, fun h => hct _ ((hkY _).1 h), rfl⟩
  -- the knot with the part of the collar up to the torus, and without the torus
  set V : Set SphereThree := (Φ '' (k '' {p | (p.2 : ℝ) ≤ s})ᶜ)ᶜ with hVd
  set W : Set SphereThree := (Φ '' (k '' {p | (p.2 : ℝ) < s})ᶜ)ᶜ with hWd
  have hV : ∀ x, x ∈ V ↔ x ∈ K.carrier ∨ ∃ p, 0 ≤ p.2 ∧ e p = x := fun x => by
    rw [hVd, hmem _ fun _ => by simpa using hs.le]
    refine or_congr_right ⟨fun ⟨p, hp, hp0, h⟩ => ?_, fun ⟨p, hp, h⟩ =>
      ⟨_, (hcs _).2 hp, hct _, h⟩⟩
    obtain ⟨q, rfl⟩ := hlev p hp0 hp
    exact ⟨q, (hcs _).1 hp, h⟩
  have hW : ∀ x, x ∈ W ↔ x ∈ K.carrier ∨ ∃ p, 0 < p.2 ∧ e p = x := fun x => by
    rw [hWd, hmem _ fun _ => by simpa using hs]
    refine or_congr_right ⟨fun ⟨p, hp, hp0, h⟩ => ?_, fun ⟨p, hp, h⟩ =>
      ⟨_, (hcs' _).2 hp, hct _, h⟩⟩
    obtain ⟨q, rfl⟩ := hlev p hp0 (le_of_lt hp)
    exact ⟨q, (hcs' _).1 hp, h⟩
  have hWo : IsOpen W := hopen _ (fun _ => by simpa using hs)
    (TopManifold.isOpen_image_collar_lt hk hop (by linarith))
  have hWV : W ⊆ V := fun x hx => (hV x).2 (((hW x).1 hx).imp_right fun ⟨p, hp, h⟩ => ⟨p, hp.le, h⟩)
  have hVc : IsClosed V := by
    have hA : IsOpen (k '' {p | (p.2 : ℝ) ≤ s})ᶜ := (hk.isClosedMap _
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).isOpen_compl
    have := hΦ.isOpenMap _ (hA.preimage continuous_subtype_val)
    rw [show (fun y : ↥Yᶜ => Φ y) '' (Subtype.val ⁻¹' (k '' {p | (p.2 : ℝ) ≤ s})ᶜ) =
        Φ '' (k '' {p | (p.2 : ℝ) ≤ s})ᶜ from Subset.antisymm
      (fun x ⟨y, hy, e⟩ => ⟨y, hy, e⟩) fun x ⟨y, hy, e⟩ => ⟨⟨y, fun hyY =>
        hy ⟨(⟨y, hyY⟩, 0), by simpa using hs.le, hk0 _⟩⟩, hy, e⟩] at this
    exact this.isClosed_compl
  have hside : ∀ p, e p ∈ V ↔ 0 ≤ p.2 := fun p => by
    rw [hV, or_iff_right (heK p)]
    exact ⟨fun ⟨q, hq, h⟩ => he.injective h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have hi : ∀ x, e (x, 0) ∉ interior V := fun x h => by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage
      (he.continuous.comp (by fun_prop : Continuous fun t : ℝ => (x, t)))) 0 h
    have : -(δ / 2) ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ
    have := (hside _).1 (interior_subset (hball this))
    linarith
  have hint : interior V = W := by
    refine Subset.antisymm (fun x hx => ?_) (interior_maximal hWV hWo)
    rcases (hV x).1 (interior_subset hx) with h | ⟨⟨q, t⟩, ht, rfl⟩
    · exact (hW x).2 (Or.inl h)
    · refine (hW _).2 (Or.inr ⟨_, lt_of_le_of_ne ht fun h => hi q ?_, rfl⟩)
      rw [show (0 : ℝ) = t from h]
      exact hx
  have hfr : frontier V = range fun x => e (x, 0) := by
    rw [hVc.frontier_eq, hint]
    refine Subset.antisymm (fun x hx => ?_) ?_
    · rcases (hV x).1 hx.1 with h | ⟨⟨q, t⟩, ht, rfl⟩
      · exact absurd ((hW x).2 (Or.inl h)) hx.2
      · obtain rfl : 0 = t := le_antisymm ht (not_lt.1 fun h =>
          hx.2 ((hW _).2 (Or.inr ⟨_, h, rfl⟩)))
        exact ⟨q, rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨(hside _).2 le_rfl, hint ▸ hi q⟩
  have hVp : IsPreconnected V := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine ((isPreconnected_univ.prod isPreconnected_Ici).image e he.continuous.continuousOn
      (s := univ ×ˢ Ici (0 : ℝ))).subset_closure ?_ fun x hx => ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact (hside p).2 hp
    -- the knot has no interior
    rcases (hV x).1 hx with h | ⟨p, hp, rfl⟩
    swap
    · exact subset_closure ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
    refine mem_closure_iff.2 fun N hN hxN => ?_
    obtain ⟨z, rfl⟩ := hgK.ge h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hN.inter hWo).preimage
      (hg.continuous.comp (by fun_prop : Continuous fun w : ℂ => (z, w)))) 0
      ⟨hxN, (hW _).2 (Or.inl h)⟩
    have hw := hball (show ((δ / 2 : ℝ) : ℂ) ∈ ball 0 δ by simp [abs_of_pos hδ, hδ])
    refine ⟨_, hw.1, ?_⟩
    obtain ⟨p, hp, e⟩ := ((hV _).1 (hWV hw.2)).resolve_left fun h' => by
      obtain ⟨z', hz'⟩ := hgK.ge h'
      exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.1
        (congrArg Prod.snd (hg.injective hz')).symm)
    exact ⟨p, ⟨mem_univ _, hp⟩, e⟩
  -- the topological tube, inside the open collar
  have hVg : V ⊆ range g := fun x hx => by
    rcases (hV x).1 hx with h | ⟨p, hp, rfl⟩
    · obtain ⟨z, hz⟩ := hgK.ge h
      exact ⟨_, hz⟩
    · exact hsg _ ((hcs _).2 hp) (hct _)
  have hOe : ∀ p, e p ∈ O := fun p => (hmem _ h01 _).2 (Or.inr ⟨_, by
    have h : (c p.2 : ℝ) < 2 * s := (hcr.le ⟨p.2, rfl⟩).2
    show (c p.2 : ℝ) < 1
    linarith, hct _, rfl⟩)
  have hv := hOo.isOpenEmbedding_subtypeVal
  obtain ⟨f', hf', hf'V, hf'0⟩ := Manifold3.TubeTorus.exists_tube_core (N := O)
    (g := fun p => ⟨g p, hgO ⟨p, rfl⟩⟩) (e := fun p => ⟨e p, hOe p⟩) (V := Subtype.val ⁻¹' V)
    ((IsOpenEmbedding.of_comp_iff _ hv).1 hg) ((IsOpenEmbedding.of_comp_iff _ hv).1 he)
    (hv.isInducing.isCompact_preimage' hVc.isCompact (by
      rw [Subtype.range_coe]; exact hVg.trans hgO))
    (by rwa [← hv.isInducing.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (hVg.trans hgO)])
    (fun x hx => by
      obtain ⟨p, hp⟩ := hVg hx
      exact ⟨p, Subtype.ext hp⟩)
    (fun z => by
      rw [← hv.isOpenMap.preimage_interior_eq_interior_preimage hv.continuous, hint]
      exact (hW _).2 (Or.inl (hgK.le ⟨z, rfl⟩)))
    hside
    (by
      rw [← hv.isOpenMap.preimage_frontier_eq_frontier_preimage hv.continuous, hfr]
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩⟩)
  let f : Circle × ℂ → SphereThree := fun p => f' p
  have hf : IsOpenEmbedding f := hv.comp hf'
  have hfW : f '' (univ ×ˢ ball 0 1) = W := by
    have hfV : f '' (univ ×ˢ closedBall 0 1) = V := by
      rw [show f = Subtype.val ∘ f' from rfl, image_comp, hf'V, Subtype.image_preimage_coe,
        inter_eq_right.2 (hVg.trans hgO)]
    rw [← hint, ← hfV]
    refine Subset.antisymm (interior_maximal (image_mono (prod_mono_right ball_subset_closedBall))
      (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball))) fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := interior_subset hx
    have : p ∈ interior ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) :=
      mem_interior.2 ⟨_, fun q hq => (hf.injective.mem_set_image).1 (interior_subset hq),
        isOpen_interior.preimage hf.continuous, hx⟩
    rw [interior_prod_eq, interior_univ, interior_closedBall _ one_ne_zero] at this
    exact ⟨p, this, rfl⟩
  obtain ⟨T, Ψ, hΨ⟩ := exists_homeomorph_tube_exterior (K := K) hf (by
    rw [← hgK]
    exact congrArg range (funext fun z => congrArg Subtype.val (hf'0 z)))
  -- the space, pushed off its boundary along the collar
  obtain ⟨G, hG, hGo⟩ := TopManifold.exists_collarPush_map hk hop
    ⟨fun p => ⟨s + (1 - s) * p.1, by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩, by fun_prop⟩
    fun _ => Subtype.ext (by simp)
  have hGs : ∀ y, G (y, 0) ∉ k '' {p | (p.2 : ℝ) < s} := fun y => by
    by_cases hy : y ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hy
      rw [hG, hk.injective.mem_set_image]
      show ¬ s + (1 - s) * (r : ℝ) < s
      nlinarith [r.2.1]
    · rw [hGo y hy]
      exact fun h => hy (image_subset_range _ _ h)
  have hGY : ∀ y, G (y, 0) ∈ Yᶜ := fun y hy => hGs y ⟨(⟨_, hy⟩, 0), by simpa using hs, hk0 _⟩
  let P : M → ↥(f '' (univ ×ˢ ball 0 1))ᶜ := fun y => ⟨Φ (G (y, 0)), by
    rw [hfW, hWd, compl_compl]
    exact ⟨_, hGs y, rfl⟩⟩
  have hPc : Continuous P := (hΦc.comp_continuous (by fun_prop) hGY).subtype_mk _
  have hPi : Injective P := fun y y' h => by
    replace h := hΦi (hGY y) (hGY y') (congrArg Subtype.val h)
    by_cases hy : y ∈ range k <;> by_cases hy' : y' ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hy
      obtain ⟨⟨q', r'⟩, rfl⟩ := hy'
      rw [hG, hG] at h
      obtain ⟨rfl, h2⟩ := Prod.mk.inj (hk.injective h)
      have h3 : s + (1 - s) * (r : ℝ) = s + (1 - s) * r' := congrArg Subtype.val h2
      exact congrArg (fun r => k (q, r)) (Subtype.ext (mul_left_cancel₀ (by linarith : 1 - s ≠ 0)
        (add_left_cancel h3)))
    · obtain ⟨⟨q, r⟩, rfl⟩ := hy
      rw [hG, hGo y' hy'] at h
      exact absurd ⟨_, h⟩ hy'
    · obtain ⟨⟨q, r⟩, rfl⟩ := hy'
      rw [hG, hGo y hy] at h
      exact absurd ⟨_, h.symm⟩ hy
    · rwa [hGo y hy, hGo y' hy'] at h
  have hPs : Surjective P := fun ⟨x, hx⟩ => by
    rw [hfW, hWd, compl_compl] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hyk : y ∈ range k
    · obtain ⟨⟨q, r⟩, rfl⟩ := hyk
      have hr : s ≤ r := not_lt.1 fun h => hy ⟨_, h, rfl⟩
      have h1 : 0 < 1 - s := by linarith
      refine ⟨k (q, ⟨(r - s) / (1 - s), div_nonneg (by linarith) h1.le,
        (div_le_one h1).2 (by linarith [r.2.2])⟩), Subtype.ext ?_⟩
      show Φ (G (_, 0)) = _
      rw [hG]
      refine congrArg (fun r => Φ (k (q, r))) (Subtype.ext ?_)
      show s + (1 - s) * ((r - s) / (1 - s)) = r
      field_simp
      ring
    · exact ⟨y, Subtype.ext (congrArg Φ (hGo y hyk 0))⟩
  refine ⟨T, (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hPs⟩) hPc).trans Ψ,
    fun y hy => ?_⟩
  have hPy : (P y : SphereThree) = Φ y := congrArg Φ (hGo y hy 0)
  refine (hΨ (P y) fun ⟨p, hp⟩ => ?_).trans hPy
  exact (f' p).2 ⟨y, fun h => hy (image_subset_range _ _ h), (hp.trans hPy).symm⟩

end FurtherTheory.IdealExterior

end
