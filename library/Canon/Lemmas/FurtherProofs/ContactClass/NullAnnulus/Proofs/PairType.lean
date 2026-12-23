/-
The type of the page of an open book with two more binding circles.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBinding
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundMap
import Canon.Lemmas.Surface.PeripheralAroundChart

/-!
# The type of the new page

The open new page is a graph over the open old page less two points.  So its Euler characteristic
is two less, and as it has two more ends its genus is the old one.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.openPage_surface`: the open page is a surface.
* `FurtherProofs.ContactClass.IsPairBook.exists_pageMap`: the map from the open new page.
* `FurtherProofs.ContactClass.IsPairBook.isOfType`: the type of the new page.
-/

open Set Filter Function Topology Metric AlgebraicTopology FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- A surface that maps injectively to another one, onto the complement of two points, has an Euler
characteristic which is two less. -/
theorem eulerCharacteristic_of_range_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] (hX : ∀ x : X, Surface.IsPlanarAt x) (hY : ∀ y : Y, Surface.IsPlanarAt y) {N : ℕ}
    (hN : IsHomologyFinite Y N) {f : X → Y} (hf : Continuous f) (hi : Injective f) {p : Bool → Y}
    (hp : Injective p) (hr : range f = (range p)ᶜ) :
    eulerCharacteristic X = eulerCharacteristic Y - 2 := by
  have hfo : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap hf hi fun U hU => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, rfl⟩ := (hX x).exists_isOpenEmbedding
    have h1 : IsOpenEmbedding (f ∘ e ∘ Complex.orthonormalBasisOneI.repr) :=
      Surface.isOpenEmbedding_of_injective_of_isPlanarAt hY
        (hf.comp (he.continuous.comp Complex.orthonormalBasisOneI.repr.continuous))
        (hi.comp (he.injective.comp Complex.orthonormalBasisOneI.repr.injective))
    refine mem_of_superset ((h1.isOpenMap _ (hU.preimage
      (he.continuous.comp Complex.orthonormalBasisOneI.repr.continuous))).mem_nhds
        ⟨0, by simpa using hx, by simp⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  have h2 (b : Bool) : ∃ e : ℂ → Y, IsOpenEmbedding e ∧ e 0 = p b ∧ p (!b) ∉ range e := by
    obtain ⟨e, he, he0, her⟩ := (hY (p b)).exists_isOpenEmbedding_subset
      (isOpen_compl_singleton.mem_nhds fun h => by simpa using hp h : {p (!b)}ᶜ ∈ 𝓝 (p b))
    exact ⟨e ∘ Complex.orthonormalBasisOneI.repr,
      he.comp Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding, by simpa using he0,
      fun h => her (range_comp_subset_range _ _ h) rfl⟩
  choose e he he0 hne using h2
  have h3 := (Surface.eulerCharacteristic_compl_points e he (fun b c hbc => by
    rw [he0, show c = !b by cases b <;> cases c <;> simp_all]
    exact hne b) hN).2
  rw [funext he0] at h3
  rw [eulerCharacteristic_eq_of_homeomorph
    (hfo.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)), h3]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'}
  {ρ ρ' : M → ℂ} {t₀ σ : ℝ} {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'}
  {a b : Fin n'}

/-- The open page is a surface, and its Euler characteristic is given by the type of the closed
page. -/
theorem IsTurnedBook.openPage_surface [CompactSpace M] [ConnectedSpace M]
    (hT : IsTurnedBook o T ρ H) (hn : 0 < n) :
    (∀ x : openPage L ρ, Surface.IsPlanarAt x) ∧ (∃ N, IsHomologyFinite (openPage L ρ) N) ∧
      (∃ g, Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0) ∧
      ∀ g, Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0 →
        eulerCharacteristic (openPage L ρ) = 2 - 2 * g - n := by
  obtain ⟨P, _, _, _, _, _, _, oP, ι, hι, -, -, hr, hb, hc, -⟩ :=
    exists_pageSurface o hn hT.isOpenBook.1 hT.angle_tube
  have h1 : range (ι ∘ ((↑) : (𝓡∂ 2).interior P → P)) = openPage L ρ := by
    rw [range_comp, Subtype.range_coe, ← ModelWithCorners.compl_boundary, hb, ← preimage_compl,
      image_preimage_eq_inter_range, hr, openPage]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_ofPred_eq, Set.mem_sdiff]
    tauto
  let E : (𝓡∂ 2).interior P ≃ₜ openPage L ρ :=
    (hι.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr h1)
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) P
  obtain ⟨K, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := P)
  obtain ⟨g₀, hg₀⟩ := exists_isOfType_of_orientation oP
  rw [hc] at hg₀
  have F := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨fun x => ?_, ⟨N, (hN.of_homotopyEquiv K).of_homotopyEquiv E.symm.toHomotopyEquiv⟩,
    ⟨g₀, hg₀.of_homeomorph F⟩, fun g hg => ?_⟩
  · have h2 : IsOpen ((𝓡∂ 2).interior P) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
    exact (Surface.isPlanarAt_homeomorph_iff E.symm).1 (.comap h2.isOpenEmbedding_subtypeVal
      ((Surface.interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin).le (E.symm x).2))
  · have h2 := ((hg.of_homeomorph F.symm).interior (𝓡∂ 2)
      finrank_euclideanSpace_fin).eulerCharacteristic_eq_of_punctured
    rw [← eulerCharacteristic_eq_of_homeomorph E, h2, Nat.add_zero]

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- Turned back by less than a full turn, the new open page is the old one less two points. -/
theorem exists_pageMap (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) :
    ∃ G : M → M, ContinuousOn G (openPage L' ρ') ∧ InjOn G (openPage L' ρ') ∧
      G '' openPage L' ρ' = openPage L ρ \ range fun c : Bool =>
        roundMap T j t₀ σ (if c then Complex.I else -Complex.I) π := by
  have hbox : ∀ ζ : ℂ, ‖ζ‖ ≤ 5 → |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧ ζ.im < 36 := fun ζ hζ => by
    have h1 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
    exact ⟨((Complex.abs_re_le_norm ζ).trans hζ).trans (by norm_num), lt_of_lt_of_le (by norm_num)
        h1.1, h1.2.trans_lt
        (by norm_num)⟩
  let G : M → M := fun x => H (π - (ρ x).arg) x
  have hG : ∀ s (w : ℂ), ‖w‖ ≤ 1 → G (T j (s, w)) = T j (s, -‖w‖) := fun s w hw => by
    show H _ _ = _
    rw [hT.turn_tube _ _ hw]
    rcases eq_or_ne w 0 with rfl | h0
    · simp
    · rw [hT.angle_tube _ _ _ h0, div_eq_mul_inv, ← Complex.ofReal_inv,
        Complex.arg_mul_real (inv_pos.2 (norm_pos_iff.2 h0)), Circle.coe_exp]
      congr 2
      nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I w]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      field_simp [Complex.exp_ne_zero]
  have hGr : ∀ ζ : ℂ, ‖ζ‖ ≤ 5 → ∀ θ, G (roundMap T j t₀ σ ζ θ) = roundMap T j t₀ σ ζ π :=
    fun ζ hζ θ => by
      obtain ⟨-, h1, h2⟩ := hbox ζ hζ
      have h3 : ‖((σ * (40 + ζ.im) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = σ * (40 + ζ.im) := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hσ.le (neg_le_iff_add_nonneg'.1 h1.le))]
      rw [roundMap, hG _ _ (by rw [h3]; nlinarith), h3, roundMap, Complex.exp_pi_mul_I, mul_neg_one]
  have hGo : ∀ x, (∀ ζ θ, ‖ζ‖ ≤ 5 → roundMap T j t₀ σ ζ θ ≠ x) →
      (x ∈ openPage L' ρ' ↔ x ∈ openPage L ρ) ∧ (x ∈ openPage L ρ → G x = x) := fun x hx => by
    refine ⟨?_, fun h1 => ?_⟩
    · rw [openPage, openPage, Set.mem_sdiff, Set.mem_sdiff, h.mem_binding_iff, mem_ofPred_eq,
        mem_ofPred_eq, h.angle_eq x hx, or_iff_left]
      rintro ⟨ζ, θ, hζ, h1⟩
      exact hx ζ θ (by rcases hζ with rfl | rfl <;> norm_num) h1
    · show H _ x = x
      rw [show ρ x = -1 from h1.1, Complex.arg_neg_one, sub_self, hT.turn_zero]
  have hGm : ∀ ζ : ℂ, ‖ζ‖ ≤ 5 → ∀ θ, roundMap T j t₀ σ ζ θ ∉ ⋃ i, range (L i) := fun ζ hζ θ =>
    notMem_iUnion_range_of_ne_zero T j _ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 ((mul_pos hσ (neg_lt_iff_pos_add'.1 (hbox ζ hζ).2.1)).ne'))
          (Complex.exp_ne_zero _))
  have hGi : ∀ ζ : ℂ, ‖ζ‖ ≤ 5 → ∀ θ, roundMap T j t₀ σ ζ θ ∈ openPage L' ρ' ↔ pairFunction ζ ≠ 0 ∧
      Complex.exp (θ * Complex.I) * pairFunction ζ / (‖pairFunction ζ‖ : ℂ) = -1 := fun ζ hζ θ => by
    obtain ⟨h1, h2, h3⟩ := hbox ζ hζ
    have h4 : roundMap T j t₀ σ ζ θ ∈ ⋃ i, range (L' i) ↔ pairFunction ζ = 0 := by
      rw [h.mem_binding_iff, or_iff_right (hGm ζ hζ θ), pairFunction_eq_zero_iff]
      constructor
      · rintro ⟨ζ', θ', hζ', h5⟩
        obtain ⟨h6, h7, h8⟩ := hbox ζ' (by rcases hζ' with rfl | rfl <;> norm_num)
        rwa [← ((roundMap_eq_iff hσ hσ1 h6 h1 h7 h2).1 h5).1]
      · exact fun h5 => ⟨ζ, θ, h5, rfl⟩
    rw [openPage, Set.mem_sdiff, h4, and_comm]
    refine and_congr_right fun h5 => ?_
    rw [mem_ofPred_eq, h.angle_ring ζ θ (hζ.trans_lt (by norm_num)) h5]
  have hcases : ∀ x, (∃ ζ θ, ‖ζ‖ ≤ 5 ∧ roundMap T j t₀ σ ζ θ = x) ∨
      ∀ ζ θ, ‖ζ‖ ≤ 5 → roundMap T j t₀ σ ζ θ ≠ x := fun x => by
    by_cases hx : ∃ ζ θ, ‖ζ‖ ≤ 5 ∧ roundMap T j t₀ σ ζ θ = x
    · exact Or.inl hx
    · exact Or.inr fun ζ θ hζ h1 => hx ⟨ζ, θ, hζ, h1⟩
  refine ⟨G, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · rcases hcases x with ⟨ζ, θ, hζ, rfl⟩ | hx'
    · obtain ⟨-, h1, h2⟩ := hbox ζ hζ
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, roundMap, ← (T.isOpenMap j).map_nhds_eq (T.continuous j).continuousAt,
        tendsto_map'_iff]
      have h3 : Continuous fun q : ℝ × ℂ => T j (q.1, -(‖q.2‖ : ℂ)) :=
        (T.continuous j).comp (by fun_prop)
      have h4 : ‖((σ * (40 + ζ.im) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hσ.le (neg_le_iff_add_nonneg'.1 h1.le))]
        nlinarith
      refine (h3.continuousAt.congr ?_ : ContinuousAt (G ∘ T j) _)
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h4] with q hq
      exact (hG q.1 q.2 (le_of_lt hq)).symm
    · have h1 : ∀ᶠ y in 𝓝 x, y ∉ roundImage T j t₀ σ (closedBall 0 5) :=
        (isCompact_roundImage T j t₀ σ (isCompact_closedBall 0 5)).isClosed.isOpen_compl.mem_nhds
          fun ⟨ζ, hζ, θ, h1⟩ => hx' ζ θ (mem_closedBall_zero_iff.1 hζ) h1
      have h2 : ∀ y ∈ openPage L' ρ', y ∉ roundImage T j t₀ σ (closedBall 0 5) → G y = y :=
        fun y hy h2 => by
          have h3 := hGo y fun ζ θ hζ h3 => h2 ⟨ζ, mem_closedBall_zero_iff.2 hζ, θ, h3⟩
          exact h3.2 (h3.1.1 hy)
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (h2 x hx h1.self_of_nhds)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with y hy h3
      exact h2 y hy h3
  · rcases hcases x with ⟨ζ, θ, hζ, rfl⟩ | hx' <;> rcases hcases y with ⟨ζ', θ', hζ', rfl⟩ | hy'
    · obtain ⟨h1, h2, -⟩ := hbox ζ hζ
      obtain ⟨h3, h4, -⟩ := hbox ζ' hζ'
      rw [hGr ζ hζ, hGr ζ' hζ', roundMap_eq_iff hσ hσ1 h1 h3 h2 h4] at hxy
      obtain ⟨rfl, -⟩ := hxy
      obtain ⟨h5, h6⟩ := (hGi ζ hζ θ).1 hx
      obtain ⟨-, h7⟩ := (hGi ζ hζ θ').1 hy
      refine (roundMap_eq_iff hσ hσ1 h1 h1 h2 h2).2 ⟨rfl, ?_⟩
      rw [← h7, mul_div_assoc, mul_div_assoc] at h6
      exact mul_right_cancel₀ (div_ne_zero h5 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h5))) h6
    · rw [hGr ζ hζ, (hGo y hy').2 ((hGo y hy').1.1 hy)] at hxy
      exact absurd hxy (hy' ζ π hζ)
    · rw [hGr ζ' hζ', (hGo x hx').2 ((hGo x hx').1.1 hx)] at hxy
      exact absurd hxy.symm (hx' ζ' π hζ')
    · rwa [(hGo x hx').2 ((hGo x hx').1.1 hx), (hGo y hy').2 ((hGo y hy').1.1 hy)] at hxy
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hcases x with ⟨ζ, θ, hζ, rfl⟩ | hx'
      · obtain ⟨h1, h2, -⟩ := hbox ζ hζ
        rw [hGr ζ hζ]
        refine ⟨⟨?_, hGm ζ hζ π⟩, ?_⟩
        · rw [mem_ofPred_eq, hT.angle_roundMap hσ h2, Complex.exp_pi_mul_I]
        · rintro ⟨c, hc⟩
          obtain ⟨h3, h4, -⟩ := hbox (if c then Complex.I else -Complex.I) (by cases c <;> norm_num)
          refine ((hGi ζ hζ θ).1 hx).1 (pairFunction_eq_zero_iff.2 ?_)
          rw [← ((roundMap_eq_iff hσ hσ1 h3 h1 h4 h2).1 hc).1]
          cases c <;> simp
      · rw [(hGo x hx').2 ((hGo x hx').1.1 hx)]
        refine ⟨(hGo x hx').1.1 hx, ?_⟩
        rintro ⟨c, hc⟩
        exact hx' _ _ (by cases c <;> norm_num) hc
    · rintro ⟨hy, hy'⟩
      rcases hcases y with ⟨ζ, θ, hζ, rfl⟩ | hy''
      · obtain ⟨h1, h2, -⟩ := hbox ζ hζ
        have h3 : roundMap T j t₀ σ ζ π = roundMap T j t₀ σ ζ θ := by
          rw [roundMap_eq_iff hσ hσ1 h1 h1 h2 h2, ← hT.angle_roundMap hσ h2 θ, hy.1,
            Complex.exp_pi_mul_I]
          exact ⟨rfl, rfl⟩
        have h4 : pairFunction ζ ≠ 0 := fun h4 => hy' <| by
          rcases pairFunction_eq_zero_iff.1 h4 with rfl | rfl
          · exact ⟨true, h3⟩
          · exact ⟨false, h3⟩
        refine ⟨roundMap T j t₀ σ ζ (π - (pairFunction ζ).arg), (hGi ζ hζ _).2 ⟨h4, ?_⟩, ?_⟩
        · nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I (pairFunction ζ)]
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          field_simp [Complex.exp_ne_zero]
          rw [div_self (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h4))]
        · rw [hGr ζ hζ, h3]
      · exact ⟨y, (hGo y hy'').1.2 hy, (hGo y hy'').2 hy⟩

/-- **The type of the new page.**  There are two more binding circles and the genus stays. -/
theorem isOfType [CompactSpace M] [ConnectedSpace M] (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) (hn : 0 < n) {g : ℕ}
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0) :
    n' = n + 2 ∧ Surface.IsOfType ↥((⋃ i, range (L' i)) ∪ {q | ρ' q = -1}) g n' 0 := by
  refine ⟨h.card_eq, ?_⟩
  obtain ⟨hp, ⟨N, hN⟩, -, h1⟩ := hT.openPage_surface hn
  obtain ⟨hp', -, ⟨g', hg'⟩, h1'⟩ := h.isTurnedBook.openPage_surface (by rw [h.card_eq]; omega)
  obtain ⟨G, hGc, hGi, hGr⟩ := h.exists_pageMap hT hσ hσ1
  have h2 : ∀ x : openPage L' ρ', G x ∈ openPage L ρ := fun x =>
    (hGr.le (mem_image_of_mem G x.2)).1
  let f : openPage L' ρ' → openPage L ρ := fun x => ⟨G x, h2 x⟩
  let q : Bool → ℂ := fun c => if c then Complex.I else -Complex.I
  have hq : ∀ c, |(q c).re| ≤ 36 ∧ -40 < (q c).im := fun c => by cases c <;> norm_num [q]
  let p : Bool → openPage L ρ := fun c => ⟨roundMap T j t₀ σ (q c) π,
    by rw [mem_ofPred_eq, hT.angle_roundMap hσ (hq c).2, Complex.exp_pi_mul_I],
    notMem_iUnion_range_of_ne_zero T j _ (mul_ne_zero
      (Complex.ofReal_ne_zero.2 ((mul_pos hσ (neg_lt_iff_pos_add'.1 (hq c).2)).ne'))
          (Complex.exp_ne_zero _))⟩
  have h3 := eulerCharacteristic_of_range_eq hp' hp hN (f := f) (p := p)
    (hGc.domRestrict.subtype_mk _)
    (fun x y hxy => Subtype.ext (hGi x.2 y.2 (congrArg Subtype.val hxy))) (fun c d hcd => ?_) ?_
  · rw [h1 g hg, h1' g' hg', h.card_eq] at h3
    obtain rfl : g' = g := by omega
    exact hg'
  · have h4 := ((roundMap_eq_iff hσ hσ1 (hq c).1 (hq d).1 (hq c).2 (hq d).2).1
      (congrArg Subtype.val hcd)).1
    cases c <;> cases d <;> first | rfl | norm_num [q, Complex.ext_iff] at h4
  · refine Subtype.val_injective.image_injective ?_
    rw [← range_comp, image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe,
      ← range_comp]
    exact (image_eq_range G _).symm.trans hGr

end IsPairBook

end FurtherProofs.ContactClass
