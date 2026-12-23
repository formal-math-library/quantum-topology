/-
Short curves of subdomains at typical points of a tiled domain.
-/
import Canon.Lemmas.Kleinian.Gluing.FrameDiscs
import Canon.Lemmas.Kleinian.Gluing.Short.Theorem
import Canon.Lemmas.Kleinian.Gluing.ThickPart

/-!
# Short curves at typical points

A group tiles a domain `V` with a tile of bounded area and on a subgroup of bounded index acts as
a subgroup `H` of a discrete torsion free group `Γ`.  A differential on `V` of mass at most one on
the tile is nearly aligned with an invariant coefficient.  At all but `κ` of that mass a point of
`V` has this property: a subdomain through it, precisely invariant under a non-commutative
subgroup that misses part of `H` and has bounded area, in which the point is not deep in a cusp,
has a short element of positive translation length that moves a point at bounded distance little.

## Main results

* `Kleinian.Gluing.card_le_of_semiconj`: packing passes along an isometry of actions.
* `Kleinian.Gluing.exists_short_plane`: the statement.
-/

open MeasureTheory Set Function Metric Complex Kleinian.PoincareSeries Kleinian.Deformation
  Kleinian.Univalent
open scoped Pointwise ENNReal NNReal UpperHalfPlane MatrixGroups ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- A discrete subgroup of `SL(2, ℂ)` is countable. -/
theorem countable_of_le {Γ G : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] (hG : G ≤ Γ) :
    Countable G := by
  refine Set.countable_coe_iff.2 (Set.Countable.mono ?_
    (countable_iUnion fun n : ℕ => (finite_setOf_entries_le Γ n).countable))
  intro g hg
  refine mem_iUnion.2 ⟨⌈∑ i, ∑ j, ‖g i j‖⌉₊, hG hg, fun i j => ?_⟩
  refine le_trans ?_ (Nat.le_ceil (∑ i, ∑ j, ‖g i j‖))
  exact (Finset.single_le_sum (f := fun j => ‖g i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖g i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

/-- **Packing along an isometry of actions.**  If every non-trivial element of `G` is seen through
an isometry as one of `G'`, a bound on packings for `G` bounds those for `G'`. -/
theorem card_le_of_semiconj {G G' : Type*} [Group G] [Group G'] [MulAction G ℍ] [MulAction G' ℍ]
    (n : ℍ ≃ᵢ ℍ) (hn : ∀ a : G, ∃ g : G', (a ≠ 1 → g ≠ 1) ∧ ∀ w, n (g • w) = a • n w) {e : ℝ}
    {N : ℕ}
    (hN : ∀ S : Finset ℍ, (∀ x ∈ S, ∀ a : G, a ≠ 1 → e ≤ dist x (a • x)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a : G, e ≤ dist x (a • y)) → S.card ≤ N) (s : Finset ℍ)
    (hs : ∀ x ∈ s, ∀ g : G', g ≠ 1 → e ≤ dist x (g • x))
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : G', e ≤ dist x (g • y)) : s.card ≤ N := by
  classical
  rw [← Finset.card_image_of_injective s n.injective]
  refine hN _ ?_ ?_ <;> simp only [Finset.forall_mem_image]
  · intro x hx a ha
    obtain ⟨g, hg1, hg⟩ := hn a
    rw [← hg, n.dist_eq]
    exact hs x hx g (hg1 ha)
  · intro x hx y hy hxy a
    obtain ⟨g, -, hg⟩ := hn a
    rw [← hg, n.dist_eq]
    exact hsep x hx y hy (fun h => hxy (h ▸ rfl)) g

/-- For bounds `κ` of the exceptional mass, `A` of areas, `N` of the index and `δ₀` of the depth
in cusps, and for each length `δ`, there are `R` and `η`: outside the exceptional set, in each
precisely invariant subdomain as above through the point some element of positive translation
length moves a point within `R` at most `δ`. -/
theorem exists_short_plane.{u} {κ : ℝ≥0} (hκ : κ ≠ 0) {A : ℝ≥0∞} (hA : A ≠ ∞) (N : ℕ) {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀) :
    ∃ R : ℝ, ∃ η > 0, ∀ (Γ : Subgroup SL(2, ℂ)), DiscreteTopology Γ →
      (∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) →
      ∀ (G : Type u) [Group G] [Countable G] (T : G → ℂ → ℂ) (V D : Set ℂ) (h φ μ : ℂ → ℂ)
        (K : Subgroup G) [K.FiniteIndex] (H : Subgroup SL(2, ℂ)),
      H ≤ Γ → K.index ≤ N → IsTiling T V D →
      (∀ a ∈ K, a ≠ 1 → ∃ b ∈ H, b ≠ 1 ∧ ∀ z ∈ V, moebiusMap b z = T a z) →
      (∀ b ∈ H, ∀ z ∈ V, b 1 0 * z + b 1 1 ≠ 0 ∧ moebiusMap b z ∈ V) →
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V →
      volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ A →
      DifferentiableOn ℂ φ V → (∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) →
      ∫⁻ z in D, ‖φ z‖ₑ ≤ 1 → Measurable μ → (∀ z, ‖μ z‖ ≤ 1) →
      (∀ a, ∀ᵐ z, z ∈ V → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z) →
      (∀ g ∈ Γ, μ =ᵐ[volume] beltramiPullback g μ) →
      ∫⁻ z in D, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤ ENNReal.ofReal η →
      ∃ B : Set ℍ, MeasurableSet B ∧ ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖φ z‖ₑ ≤ κ ∧
        ∀ τ ∉ B, ∀ (G' : Subgroup SL(2, ℂ)) [MulAction G' ℍ] (k : ℂ → ℂ) (σ : ℍ) (F : Set ℍ),
          G' ≤ Γ → DifferentiableOn ℂ k {z : ℂ | 0 < z.im} → InjOn k {z : ℂ | 0 < z.im} →
          k '' {z : ℂ | 0 < z.im} ⊆ V → k σ = h τ →
          (∀ (g : G') (w : ℍ), (g : SL(2, ℂ)) 1 0 * k w + (g : SL(2, ℂ)) 1 1 ≠ 0) →
          (∀ (g : G') (w : ℍ), moebiusMap g (k w) = k ↑(g • w)) →
          (∀ g : G', ∃ M : SL(2, ℝ), ∀ w : ℍ, g • w = M • w) →
          (∀ g ∈ Γ, ∀ w : ℍ, g 1 0 * k w + g 1 1 ≠ 0 →
            moebiusMap g (k w) ∈ k '' {z : ℂ | 0 < z.im} → g ∈ G') →
          (∃ b ∈ H, b ∉ G') → (∃ a b : G', ¬Commute a b) →
          IsFundamentalDomain G' F (volume : Measure ℍ) → volume F ≤ A →
          (∀ g : G', g ≠ 1 → (∀ c > 0, ∃ w : ℍ, dist w (g • w) < c) → δ₀ ≤ dist σ (g • σ)) →
          ∃ g : G', (∃ c > 0, ∀ w : ℍ, c ≤ dist w (g • w)) ∧
            ∃ w : ℍ, dist σ w ≤ R ∧ dist w (g • w) ≤ δ := by
  obtain ⟨C, -, hframe⟩ := exists_typicalFrame hκ
  choose Nf hNf using fun e : {e : ℝ // 0 < e} =>
    exists_card_le.{u} (A := max A (N * A)) (by finiteness) e.2
  choose Nf' hNf' using fun e : {e : ℝ // 0 < e} => exists_card_le.{0} hA e.2
  obtain ⟨R, η, hη, hshort⟩ :=
    exists_short hδ hδ₀ C fun e =>
    if he : 0 < e then max (Nf ⟨e, he⟩) (Nf' ⟨e, he⟩) else 0
  refine ⟨R, η, hη, fun Γ hdisc htf G _ _ T V D h φ μ K _ H hle hN htile hrep hHV hh hinj himage
    harea hφ hφT hφ1 hμ hμb hμT hμΓ hloss => ?_⟩
  obtain ⟨B, hBm, hBκ, hB⟩ := hframe G T V D h φ μ Γ η hη htile hh hinj himage hφ hφT hφ1 hμ hμb
    hμT hμΓ hloss
  refine ⟨B, hBm, hBκ, fun τ hτ G' _ k σ F hG' hk hki hksub hkσ hpole hact hreal hmem hout hnc hF hFA
    hdeep => ?_⟩
  have ha := frameScale_ne_zero hh hinj τ
  set c := frameConj (frameScale h τ) (h τ) ha
  obtain ⟨P, hP⟩ := exists_frameConj_eq_conj (b := h τ) ha
  have hdisc' : DiscreteTopology (Γ.map c) := by
    have := Hyperbolic.Jorgensen.discreteTopology_map_conj Γ P
    rwa [← hP] at this
  have htf' : ∀ g' ∈ Γ.map c, ∀ m : ℕ, 0 < m → g' ^ m = 1 → g' = 1 := by
    rintro _ ⟨b, hb, rfl⟩ m hm hpow
    rw [← map_pow, ← c.map_one] at hpow
    rw [htf b hb m hm (injective_frameConj ha hpow), map_one]
  obtain ⟨_, nU, hdU, hnU, hsU⟩ := exists_frameDisc htf hG' ha hk hki hpole hact σ
  -- the action of `H` on the plane of `V`
  obtain ⟨_, iK, mK, -, hsmul, hFK⟩ := exists_chartAction hh hinj himage htile
  have : IsIsometricSMul K ℍ := ⟨fun a => isometry_smul ℍ (a : G)⟩
  have : SMulInvariantMeasure K ℍ (volume : Measure ℍ) :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : G) hs⟩
  obtain ⟨FK, hFK', hFKA⟩ := hFK.exists_subgroup K
  have hVf : frameChart h τ h τ '' ball 0 1 = toFrame h τ '' V := himage ▸ image_frameChart
  obtain ⟨_, hdV⟩ := exists_invariantDisc (G := H.map c) htf' (Subgroup.map_mono hle)
    (differentiableOn_frameChart hh) (injOn_frameChart (σ := τ) ha hinj) (by
      rintro _ ⟨b, hb, rfl⟩ u hu
      obtain ⟨z, hz, hzu⟩ := hVf ▸ mem_image_of_mem (frameChart h τ h τ) hu
      rw [← hzu, hVf]
      obtain ⟨hd, hV⟩ := hHV b hb z hz
      rw [frameConj_denom, add_mul_toFrame ha]
      refine ⟨hd, ?_⟩
      rw [moebiusMap_frameConj ha b (by rwa [add_mul_toFrame ha]), add_mul_toFrame ha]
      exact mem_image_of_mem (toFrame h τ) hV)
  obtain ⟨nV, -, hnV⟩ := exists_isometryEquiv_discCoord τ
  have hsV : ∀ a : K, ∃ g : H.map c, (a ≠ 1 → g ≠ 1) ∧ ∀ w, nV (g • w) = a • nV w := by
    intro a
    by_cases ha1 : a = 1
    · exact ⟨1, absurd ha1, fun w => by rw [ha1, one_smul, one_smul]⟩
    obtain ⟨b, hb, hb1, hbV⟩ := hrep a a.2 fun e => ha1 (Subtype.ext e)
    refine ⟨⟨c b, Subgroup.mem_map_of_mem c hb⟩,
      fun _ e => hb1 (injective_frameConj ha ((congrArg Subtype.val e).trans c.map_one.symm)),
      fun w => UpperHalfPlane.ext ?_⟩
    have hmemV : h (nV w) ∈ V := himage ▸ mem_image_of_mem h (nV w).im_pos
    have h1 := hdV.apply_smul ⟨c b, Subgroup.mem_map_of_mem c hb⟩ w
    rw [← hnV, ← hnV, moebiusMap_frameConj_frameChart ha (hHV b hb _ hmemV).1
      ((hbV _ hmemV).trans (hsmul _ _).symm)] at h1
    have h2 := congrArg (discChart τ)
      (injOn_frameChart ha hinj (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) h1)
    rw [discChart_discCoord, discChart_discCoord] at h2
    rw [Subgroup.smul_def]
    exact h2
  -- the packings
  have : Countable G' := countable_of_le hG'
  have hsU' : ∀ a : G', ∃ g : G'.map c, (a ≠ 1 → g ≠ 1) ∧ ∀ w, nU (g • w) = a • nU w := fun a =>
    ⟨⟨_, Subgroup.mem_map_of_mem c a.2⟩, fun h1 e => h1 (Subtype.ext (injective_frameConj ha
      ((congrArg Subtype.val e).trans c.map_one.symm))), hsU a⟩
  have : IsIsometricSMul G' ℍ := ⟨fun g => by
    obtain ⟨M, hM⟩ := hreal g
    rw [show (fun w : ℍ => g • w) = fun w => M • w from funext hM]
    exact isometry_smul ℍ M⟩
  have : SMulInvariantMeasure G' ℍ (volume : Measure ℍ) := ⟨fun g s hs => by
    obtain ⟨M, hM⟩ := hreal g
    rw [show (fun w : ℍ => g • w) = fun w => (M : GL (Fin 2) ℝ) • w from funext hM]
    exact SMulInvariantMeasure.measure_preimage_smul _ hs⟩
  obtain ⟨g, ⟨d, hd, hlow⟩, w, hwR, hwδ⟩ := hshort (Γ.map c) hdisc' htf' (H.map c) (G'.map c)
    (frameChart h τ h τ) (frameChart h τ k σ) (frameForm h τ φ) (frameCoefficient h τ φ μ)
    (Subgroup.map_mono hle) (Subgroup.map_mono hG') hdV hdU (frameChart_zero hkσ)
    (by rw [image_frameChart, image_frameChart]; exact image_mono (himage ▸ hksub))
    ((hB τ hτ).2 ha)
    (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨u, hu, rfl⟩ hd hm
      obtain ⟨w, rfl⟩ := exists_discCoord_eq σ hu
      rw [frameChart_discCoord, frameConj_denom, add_mul_toFrame ha] at hd
      obtain ⟨v, hv, he⟩ := hm
      obtain ⟨w', rfl⟩ := exists_discCoord_eq σ hv
      rw [frameChart_discCoord, frameChart_discCoord, moebiusMap_frameConj ha g
        (by rwa [add_mul_toFrame ha]), add_mul_toFrame ha, toFrame, div_left_inj' ha,
        sub_left_inj] at he
      exact Subgroup.mem_map_of_mem c (hmem g hg w hd ⟨_, w'.im_pos, he⟩))
    (by
      obtain ⟨b, hb, hb'⟩ := hout
      exact ⟨c b, Subgroup.mem_map_of_mem c hb,
        fun h => hb' ((Subgroup.mem_map_iff_mem (injective_frameConj ha)).1 h)⟩)
    (by
      obtain ⟨a, b, hab⟩ := hnc
      exact ⟨⟨_, Subgroup.mem_map_of_mem c a.2⟩, ⟨_, Subgroup.mem_map_of_mem c b.2⟩,
        fun h => hab ((commute_map_iff (f := G'.subtype) G'.subtype_injective).1
          ((h.map (G'.map c).subtype).of_map (injective_frameConj ha)))⟩)
    (fun e he s h1 h2 => by
      rw [dif_pos he]
      exact (card_le_of_semiconj nV hsV (hNf ⟨e, he⟩ K FK hFK'
        (hFKA.trans (le_trans (by gcongr) (le_max_right _ _)))) s h1 h2).trans (le_max_left _ _))
    (fun e he s h1 h2 => by
      rw [dif_pos he]
      exact (card_le_of_semiconj nU hsU' (hNf' ⟨e, he⟩ G' F hF hFA) s h1 h2).trans
        (le_max_right _ _))
    (by
      rintro ⟨_, g, hg, rfl⟩ h1 hsmall
      have h := hdeep ⟨g, hg⟩ (fun e => h1 (Subtype.ext (by
        simpa using congrArg c (congrArg Subtype.val e)))) fun e he => by
        obtain ⟨w, hw⟩ := hsmall e he
        exact ⟨nU w, by rwa [← hsU, nU.dist_eq]⟩
      rwa [← hnU, ← hsU, nU.dist_eq] at h)
  obtain ⟨_, g, hg, rfl⟩ := g
  exact ⟨⟨g, hg⟩, ⟨d, hd, fun v => by
      rw [← nU.apply_symm_apply v, ← hsU, nU.dist_eq]; exact hlow _⟩,
    nU w, by rwa [← hnU, nU.dist_eq], by rwa [← hsU, nU.dist_eq]⟩

end Kleinian.Gluing
