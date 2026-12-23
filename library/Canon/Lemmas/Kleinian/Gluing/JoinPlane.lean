/-
Short translations at typical points of a tiled domain.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.Gluing.JoinHalfPlane
import Canon.Lemmas.Kleinian.Gluing.ShortLoop
import Canon.Lemmas.Kleinian.Gluing.TypicalPointFrame

/-!
# Short translations at typical points

A group tiles a domain `V` with a tile of bounded area, and on a subgroup of bounded index it acts
as a set `H` of matrices in a discrete torsion free group `Γ`.  A differential of mass at most one
on the tile is nearly aligned with a coefficient invariant under the tiling group and under `Γ`.  At all but `κ` of that mass a point of `V` has this property: an element of
the group which acts on a subdomain through the point as a short translation, moving the point a
bounded distance, commutes with a non-trivial element of `H`.  The point is moved to the origin of
its frame and the two charts are read in the half plane with base point `i`.

## Main results

* `Kleinian.Gluing.exists_loop`: every point has a short loop of a subgroup of bounded index.
* `Kleinian.Gluing.exists_isometryEquiv_discCoord`: recentring the half plane.
* `Kleinian.Gluing.exists_frameConj_eq_conj`: the passage to a frame is a conjugation.
* `Kleinian.Gluing.exists_join_plane`: the statement.
-/

open MeasureTheory Set Function Metric Complex Kleinian.PoincareSeries Kleinian.Deformation
  Kleinian.Univalent
open scoped Pointwise ENNReal NNReal UpperHalfPlane MatrixGroups ComplexConjugate

noncomputable section

namespace MeasureTheory.IsFundamentalDomain

variable {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
  [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {F : Set α}

/-- A subgroup of finite index has a fundamental domain of measure at most the index times that of
a fundamental domain of the group. -/
theorem exists_subgroup (hF : IsFundamentalDomain G F μ) (K : Subgroup G) [K.FiniteIndex] :
    ∃ F', IsFundamentalDomain K F' μ ∧ μ F' ≤ K.index * μ F := by
  classical
  have : Fintype (G ⧸ K) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨⋃ q : G ⧸ K, (q.out⁻¹ : G) • F,
    ⟨.iUnion fun q => hF.nullMeasurableSet_smul _, ?_, ?_⟩, ?_⟩
  · filter_upwards [hF.ae_covers] with x ⟨g, hg⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    refine ⟨k⁻¹, mem_iUnion.2 ⟨g, mem_smul_set_iff_inv_smul_mem.2 ?_⟩⟩
    rw [inv_inv, hk, Subgroup.smul_def, smul_smul, Subgroup.coe_inv, mul_inv_cancel_right]
    exact hg
  · intro k k' hne
    simp only [Function.onFun, Subgroup.smul_def, smul_set_iUnion, smul_smul]
    rw [AEDisjoint.iUnion_left_iff]
    refine fun q => AEDisjoint.iUnion_right_iff.2 fun q' => hF.aedisjoint fun heq => hne ?_
    have hq : q = q' := by
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq,
        show q.out⁻¹ * q'.out = (k : G)⁻¹ * k' by
          rw [← inv_mul_cancel_left (k : G) q.out⁻¹, heq]
          group]
      exact K.mul_mem (K.inv_mem k.2) k'.2
    exact Subtype.ext (mul_right_cancel (hq ▸ heq))
  · refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
    simp [measure_smul, Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end MeasureTheory.IsFundamentalDomain

namespace Kleinian.Gluing

/-- An isometry of the half plane takes `i` to `σ` and disc coordinates about `i` to those about
`σ`. -/
theorem exists_isometryEquiv_discCoord (σ : ℍ) :
    ∃ m : ℍ ≃ᵢ ℍ, m UpperHalfPlane.I = σ ∧
      ∀ w, discCoord σ (m w) = discCoord UpperHalfPlane.I w := by
  let p : {x : ℝ // 0 < x} := ⟨σ.im, σ.im_pos⟩
  let q : {x : ℝ // 0 < x} := ⟨σ.im⁻¹, inv_pos.2 σ.im_pos⟩
  let m : ℍ ≃ᵢ ℍ :=
    { toFun := fun w => σ.re +ᵥ p • w
      invFun := fun w => q • (-σ.re +ᵥ w)
      left_inv := fun w => UpperHalfPlane.ext (by simp [p, q, σ.im_ne_zero])
      right_inv := fun w => UpperHalfPlane.ext (by simp [p, q, σ.im_ne_zero])
      isometry_toFun :=
        (UpperHalfPlane.isometry_real_vadd _).comp (UpperHalfPlane.isometry_pos_mul _) }
  have hm : ∀ w, ((m w : ℍ) : ℂ) = σ.re + σ.im * w := fun w => by simp [m, p]
  have hσ : (σ : ℂ) = σ.re + σ.im * I := (Complex.re_add_im _).symm
  refine ⟨m, UpperHalfPlane.ext (by rw [hm, UpperHalfPlane.coe_I, ← hσ]), fun w => ?_⟩
  have hy : (σ.im : ℂ) ≠ 0 := ofReal_ne_zero.2 σ.im_ne_zero
  rw [discCoord, discCoord, hm, UpperHalfPlane.coe_I, conj_I, hσ]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  rw [← mul_div_mul_left ((w : ℂ) - I) ((w : ℂ) - -I) hy]
  congr 1 <;> ring

/-- The passage to a frame is the conjugation by a matrix. -/
theorem exists_frameConj_eq_conj {a b : ℂ} (ha : a ≠ 0) :
    ∃ P : SL(2, ℂ), frameConj a b ha = (MulAut.conj P).toMonoidHom := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self a
  have hs0 : s ≠ 0 := fun e => ha (by simp [hs, e])
  obtain ⟨P, hP⟩ : ∃ P : SL(2, ℂ), (P : Matrix (Fin 2) (Fin 2) ℂ) = !![s⁻¹, -b / s; 0, s] :=
    ⟨⟨_, by simp [Matrix.det_fin_two_of, hs0]⟩, rfl⟩
  refine ⟨P, MonoidHom.ext fun g => ?_⟩
  show frameConj a b ha g = P * g * P⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hP, coe_frameConj, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hs] <;> field_simp <;> ring

/-- For bounds `A` of the area of a tile and `N` of an index there is a bound `L`: in a domain
tiled by a group every point is moved at most `L`, in a half-plane chart, by a non-trivial element
of any subgroup of index at most `N`. -/
theorem exists_loop {A : ℝ≥0∞} (hA : A ≠ ∞) (N : ℕ) :
    ∃ L : ℝ, ∀ (G : Type*) [Group G] [Countable G] (T : G → ℂ → ℂ) (V D : Set ℂ) (h : ℂ → ℂ)
      (K : Subgroup G) [K.FiniteIndex], K.index ≤ N → IsTiling T V D →
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V → volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ A →
      ∀ w : ℍ, ∃ a ∈ K, a ≠ 1 ∧ ∃ w', dist w w' ≤ L ∧ T a (h w) = h w' := by
  obtain ⟨L, hL⟩ := exists_short_loop (A := N * A) (by finiteness)
  refine ⟨L, fun G _ _ T V D h K _ hN htile hh hinj himage harea w => ?_⟩
  obtain ⟨_, _, _, -, hsmul, hF⟩ := exists_chartAction hh hinj himage htile
  have : IsIsometricSMul K ℍ := ⟨fun a => isometry_smul ℍ (a : G)⟩
  have : SMulInvariantMeasure K ℍ (volume : Measure ℍ) :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : G) hs⟩
  obtain ⟨F, hF', hFA⟩ := hF.exists_subgroup K
  obtain ⟨a, ha, had⟩ := hL K F hF' (hFA.trans (by gcongr)) w
  exact ⟨a, a.2, fun e => ha (Subtype.ext e), (a : G) • w, had, (hsmul _ _).symm⟩

/-- For bounds `κ` of the exceptional mass, `A` of the area of the tile, `N` of the index and `R`
of displacements there are thresholds `ε` and `η`: outside the exceptional set an element of `Γ`
which acts on a subdomain through a point as a non-trivial translation of length at most `ε`,
moving the point by at most `R`, commutes with a non-trivial element of `H`. -/
theorem exists_join_plane {κ : ℝ≥0} (hκ : κ ≠ 0) {A : ℝ≥0∞} (hA : A ≠ ∞) (N : ℕ) (R : ℝ) :
    ∃ ε > 0, ∃ η > 0, ∀ (Γ : Subgroup SL(2, ℂ)), DiscreteTopology Γ →
      (∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) →
      ∀ (G : Type*) [Group G] [Countable G] (T : G → ℂ → ℂ) (V D : Set ℂ) (h φ μ : ℂ → ℂ)
        (K : Subgroup G) [K.FiniteIndex] (H : Set SL(2, ℂ)),
      H ⊆ Γ → K.index ≤ N → IsTiling T V D →
      (∀ a ∈ K, a ≠ 1 → ∃ b ∈ H, b ≠ 1 ∧
        ∀ z ∈ V, b 1 0 * z + b 1 1 ≠ 0 ∧ moebiusMap b z = T a z) →
      DifferentiableOn ℂ h {z : ℂ | 0 < z.im} → InjOn h {z : ℂ | 0 < z.im} →
      h '' {z : ℂ | 0 < z.im} = V →
      volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ A →
      DifferentiableOn ℂ φ V → (∀ a, ∀ z ∈ V, pullback (T a) φ z = φ z) →
      ∫⁻ z in D, ‖φ z‖ₑ ≤ 1 → Measurable μ → (∀ z, ‖μ z‖ ≤ 1) →
      (∀ a, ∀ᵐ z, z ∈ V → μ (T a z) * conj (deriv (T a) z) = μ z * deriv (T a) z) →
      (∀ g ∈ Γ, μ =ᵐ[volume] beltramiPullback g μ) →
      ∫⁻ z in D, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤ ENNReal.ofReal η →
      ∃ B : Set ℍ, MeasurableSet B ∧ ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖φ z‖ₑ ≤ κ ∧
        ∀ τ ∉ B, ∀ g ∈ Γ, ∀ (k : ℂ → ℂ) (σ : ℍ) (act : ℍ → ℍ) (e : ℍ ≃ᵢ ℍ)
          (a : {x : ℝ // 0 < x}),
          DifferentiableOn ℂ k {z : ℂ | 0 < z.im} → InjOn k {z : ℂ | 0 < z.im} →
          k '' {z : ℂ | 0 < z.im} ⊆ V → k σ = h τ →
          (∀ w : ℍ, g 1 0 * k w + g 1 1 ≠ 0) →
          (∀ w : ℍ, moebiusMap g (k w) = k (act w)) →
          (∀ w, e (act w) = a • e w) → (a : ℝ) ≠ 1 → |Real.log a| ≤ ε →
          dist σ (act σ) ≤ R → ∃ b ∈ H, b ≠ 1 ∧ Commute g b := by
  obtain ⟨C, -, hframe⟩ := exists_typicalFrame hκ
  obtain ⟨L, hL⟩ := exists_loop hA N
  obtain ⟨ε, hε, η, hη, hjoin⟩ := exists_join_halfPlane C L R
  refine ⟨ε, hε, η, hη, fun Γ hdisc htf G _ _ T V D h φ μ K _ H hle hN htile hrep hh hinj himage
    harea hφ hφT hφ1 hμ hμb hμT hμΓ hloss => ?_⟩
  obtain ⟨B, hBm, hBκ, hB⟩ := hframe G T V D h φ μ Γ η hη htile hh hinj himage hφ hφT hφ1 hμ hμb
    hμT hμΓ hloss
  refine ⟨B, hBm, hBκ, fun τ hτ g hg k σ act e a hk hki hksub hkσ hgp hact hconj ha1 hlog
    hmove => ?_⟩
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
  obtain ⟨m, hm, hmc⟩ := exists_isometryEquiv_discCoord τ
  obtain ⟨n, hn, hnc⟩ := exists_isometryEquiv_discCoord σ
  have hVf : frameChart h τ h τ '' ball 0 1 = toFrame h τ '' V := himage ▸ image_frameChart
  have hloop : ∀ w : ℍ, ∃ h' ∈ c '' H, h' ≠ 1 ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, h' 1 0 * frameChart h τ h τ ζ + h' 1 1 ≠ 0) ∧
      moebiusMap h' '' (frameChart h τ h τ '' ball 0 1) = frameChart h τ h τ '' ball 0 1 ∧
      ∃ w', dist w w' ≤ L ∧
        moebiusMap h' (frameChart h τ h τ (discCoord UpperHalfPlane.I w)) =
          frameChart h τ h τ (discCoord UpperHalfPlane.I w') := fun w => by
    obtain ⟨x, hx, hx1, w', hd, hw'⟩ := hL G T V D h K hN htile hh hinj himage harea (m w)
    obtain ⟨b, hb, hb1, hbV⟩ := hrep x hx hx1
    have hden : ∀ ζ ∈ ball (0 : ℂ) 1,
        c b 1 0 * frameChart h τ h τ ζ + c b 1 1 ≠ 0 := fun ζ hζ => by
      rw [frameConj_denom, frameChart, comp_apply, comp_apply, add_mul_toFrame ha]
      exact (hbV _ (himage ▸ mem_image_of_mem h (mapsTo_discChart τ hζ))).1
    refine ⟨c b, mem_image_of_mem _ hb, fun h1 => hb1 (injective_frameConj ha
      (h1.trans c.map_one.symm)), hden, ?_, m.symm w', ?_, ?_⟩
    · have key : ∀ z ∈ V, moebiusMap (c b) (toFrame h τ z) = toFrame h τ (T x z) :=
        fun z hz => (moebiusMap_frameConj ha b (by
          rw [add_mul_toFrame ha]
          exact (hbV z hz).1)).trans (by rw [add_mul_toFrame ha, (hbV z hz).2, toFrame])
      rw [hVf, image_image, image_congr key, ← image_image (toFrame h τ)]
      refine congrArg _ (Subset.antisymm (htile.mapsTo x).image_subset fun z hz =>
        ⟨T x⁻¹ z, htile.mapsTo _ hz, ?_⟩)
      rw [← htile.map_mul _ _ z hz, mul_inv_cancel, htile.map_one z hz]
    · rw [← m.dist_eq, m.apply_symm_apply]
      exact hd
    · rw [← hmc, ← hmc, m.apply_symm_apply]
      exact moebiusMap_frameConj_frameChart ha (hbV _ (himage ▸ mem_image_of_mem h (m w).im_pos)).1
        ((hbV _ (himage ▸ mem_image_of_mem h (m w).im_pos)).2.trans hw')
  obtain ⟨_, ⟨b, hb, rfl⟩, hb1, hcomm⟩ := hjoin (Γ.map c) hdisc' htf' (c '' H)
    (frameChart h τ h τ) (frameChart h τ k σ) (frameForm h τ φ) (frameCoefficient h τ φ μ) (c g)
    (fun w => n.symm (act (n w))) (n.trans e) a (image_mono hle) ((hB τ hτ).2 ha) hloop
    (Subgroup.mem_map_of_mem c hg) (differentiableOn_frameChart hk) (injOn_frameChart ha hki)
    (frameChart_zero hkσ) (by rw [image_frameChart, image_frameChart]
                              exact image_mono (himage ▸ hksub))
    (fun ζ hζ => by
      rw [frameConj_denom, frameChart, comp_apply, comp_apply, add_mul_toFrame ha]
      exact hgp ⟨_, mapsTo_discChart σ hζ⟩)
    (fun w => by
      rw [← hnc, ← hnc, n.apply_symm_apply]
      exact moebiusMap_frameConj_frameChart ha (hgp _) (hact _))
    (fun w => by simp [hconj]) ha1 hlog (by rw [← n.dist_eq, n.apply_symm_apply, hn]; exact hmove)
  exact ⟨b, hb, fun h1 => hb1 (by rw [h1, map_one]), hcomm.of_map (injective_frameConj ha)⟩

end Kleinian.Gluing
