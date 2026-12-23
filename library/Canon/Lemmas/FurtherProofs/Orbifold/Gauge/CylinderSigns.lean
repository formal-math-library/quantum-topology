/-
Isomorphisms of bundles over cylinders as conjugations with unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitSigns

/-!
# Lifts of isomorphisms over cylinders

An isomorphism between a product and a bundle of quaternion algebras, which both have lifts to the
unit quaternions, lifts to the unit quaternions if it does so at late times: the signs are carried
along the lines.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_continuousOn_cylinder`
-/

open scoped Manifold Quaternion Topology RealInnerProductSpace
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Unit quaternions which are continuous along lines** are continuous if they are so near one
point of each line, and if they are continuous up to signs. -/
private theorem continuousAt_of_lines {Y μ : Type*} [TopologicalSpace Y] {A : μ → Set (ℝ × Y)}
    {M : μ → ℝ × Y → ℍ[ℝ]} (hA : ∀ l, IsOpen (A l)) (hM : ∀ l q, ‖M l q‖ = 1)
    (hMM : ∀ l l', ContinuousOn (fun q => (M l q)⁻¹ * M l' q) (A l ∩ A l')) {g : ℝ × Y → ℍ[ℝ]}
    (hg : ∀ q, ‖g q‖ = 1) {Θ : Set ℝ} (hc : Convex ℝ Θ) {O : Set Y} (hO : IsOpen O)
    (hAO : ∀ q, q.1 ∈ Θ → q.2 ∈ O → ∃ l, q ∈ A l)
    (hgM : ∀ l, ∀ q ∈ A l, q.2 ∈ O → ∀ a, ContinuousAt
      (fun z => (M l z)⁻¹ * g z * a * ((M l z)⁻¹ * g z)⁻¹) q)
    (hl : ∀ l, ∀ q ∈ A l, q.2 ∈ O → ContinuousAt (fun t => (M l (t, q.2))⁻¹ * g (t, q.2)) q.1)
    {y : Y} (hy : y ∈ O) {t₁ : ℝ} (ht₁ : t₁ ∈ Θ)
    (h₁ : ∀ᶠ q in 𝓝 (t₁, y), ∀ l, q ∈ A l → ContinuousAt (fun q => (M l q)⁻¹ * g q) q)
    {l : μ} {t : ℝ} (ht : t ∈ Θ) (htl : (t, y) ∈ A l) :
    ContinuousAt (fun q => (M l q)⁻¹ * g q) (t, y) := by
  have h0 (l : μ) (q : ℝ × Y) : M l q ≠ 0 := norm_ne_zero_iff.1 (by simp [hM])
  let G : Set ℝ := {t | ∀ᶠ q in 𝓝 (t, y), ∀ l, q ∈ A l → ContinuousAt (fun q => (M l q)⁻¹ * g q) q}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds.preimage (.prodMk_left y)
  refine ((hc.isPreconnected.subset_of_closure_inter_subset hG ⟨t₁, ht₁, h₁⟩ ?_ ht).self_of_nhds l
    htl)
  rintro s ⟨hs, hsΘ⟩
  obtain ⟨k, hk⟩ := hAO (s, y) hsΘ hy
  let r (q : ℝ × Y) : ℍ[ℝ] := (M k q)⁻¹ * g q
  have hr (q : ℝ × Y) : ‖r q‖ = 1 := by simp [r, hM, hg]
  have h2 : ∀ᶠ q in 𝓝 (s, y), q ∈ A k ∧ q.2 ∈ O :=
    ((hA k).eventually_mem hk).and ((hO.preimage continuous_snd).eventually_mem hy)
  obtain ⟨c, hcr⟩ := exists_continuousAt_of_conj hr (h2.mono fun q h3 => hgM k q h3.1 h3.2)
  -- near the point `(s, y)` the quaternions `r` are `ρ • c` for signs `ρ`
  let ρ (q : ℝ × Y) : ℝ := ⟪c q, r q⟫
  obtain ⟨T, hT, B, hB, hTB⟩ := mem_nhds_prod_iff.1 (h2.and hcr)
  obtain ⟨δ, hδ, hT'⟩ := Metric.mem_nhds_iff.1 hT
  have hTB' {t : ℝ} {z : Y} (ht : t ∈ Metric.ball s δ) (hz : z ∈ B) := hTB (mk_mem_prod (hT' ht) hz)
  have hρ {t : ℝ} {z : Y} (ht : t ∈ Metric.ball s δ) (hz : z ∈ B) :
      ρ (t, z) ^ 2 = 1 ∧ r (t, z) = ρ (t, z) • c (t, z) := by
    have h3 := hr (t, z)
    rcases (hTB' ht hz).2.2 with h4 | h4 <;> simp only [ρ, h4, norm_neg] at h3 ⊢ <;> simp [h3]
  obtain ⟨t', ht', htG⟩ := Metric.mem_closure_iff.1 hs δ hδ
  rw [dist_comm] at htG
  have h3 : ContinuousAt ρ (t', y) := (hTB' htG (mem_of_mem_nhds hB)).2.1.inner
    (ht'.self_of_nhds k (hTB' htG (mem_of_mem_nhds hB)).1.1)
  have hρ1 : ρ (t', y) ^ 2 = 1 := (hρ htG (mem_of_mem_nhds hB)).1
  have hρ0 : ρ (t', y) ≠ 0 := fun h4 => by simp [h4] at hρ1
  have h4 : ∀ᶠ z in 𝓝 y, z ∈ B ∧ ρ (t', z) = ρ (t', y) := by
    filter_upwards [hB, (h3.comp (f := fun z => (t', z))
      (Continuous.prodMk_right t').continuousAt).eventually_ne (self_ne_neg.2 hρ0)] with z hz h5
      using ⟨hz, (sq_eq_sq_iff_eq_or_eq_neg.1 ((hρ htG hz).1.trans hρ1.symm)).resolve_right h5⟩
  have h5 : ∀ᶠ q in 𝓝 (s, y), r q = ρ (t', y) • c q := by
    rw [nhds_prod_eq]
    filter_upwards [(Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hδ)).prod_inl _,
      h4.prod_inr _] with ⟨t, z⟩ ht hz
    have h6 : ρ (t, z) = ρ (t', y) := (convex_ball s δ).isPreconnected.eq_of_sq_eq
      (f := fun t => ρ (t, z)) (g := fun _ => ρ (t', y)) (fun t ht => ?_) continuousOn_const
      (fun t ht => (hρ ht hz.1).1.trans hρ1.symm) (fun _ => hρ0) htG hz.2 ht
    · rw [← h6]
      exact (hρ ht hz.1).2
    · have h7 := hTB' ht hz.1
      exact (h7.2.1.comp (f := fun t => (t, z)) (Continuous.prodMk_left z).continuousAt).inner
        (hl k (t, z) h7.1.1 h7.1.2) |>.continuousWithinAt
  filter_upwards [h5.eventually_nhds, hcr, h2] with q h6 h7 h8 l hl
  have h9 := ((hMM l k).continuousAt (((hA l).inter (hA k)).mem_nhds ⟨hl, h8.1⟩)).mul
    ((h7.1.const_smul (ρ (t', y))).congr (h6.mono fun _ => Eq.symm))
  refine h9.congr (.of_forall fun z => ?_)
  simp [r, mul_assoc, h0]

/-- **Signs along a line**, which are one on the set `L`. -/
private theorem exists_signs_on_line {μ : Type*} {A : μ → Set ℝ} {m : μ → ℝ → ℍ[ℝ]}
    (hA : ∀ l, IsOpen (A l)) (hm : ∀ l t, ‖m l t‖ = 1)
    (hmm : ∀ k l, ContinuousOn (fun t => (m k t)⁻¹ * m l t) (A k ∩ A l)) {e : ℝ → ℍ[ℝ]}
    (he : ∀ t, ‖e t‖ = 1)
    (hme : ∀ l, ∀ t ∈ A l, ∀ a, ContinuousAt (fun t => (m l t)⁻¹ * e t * a * ((m l t)⁻¹ * e t)⁻¹) t)
    {Θ : Set ℝ} (hΘ : IsOpen Θ) (hc : Convex ℝ Θ) (hΘA : ∀ t ∈ Θ, ∃ l, t ∈ A l) {L : Set ℝ}
    (hL : IsPreconnected L) (hL' : L.Nonempty) (hLΘ : L ⊆ Θ) (heL : ∀ t ∈ L, e t = 1) {p : ℍ[ℝ]}
    (hp : p ≠ 0) (hpL : ∀ l, ContinuousOn (fun t => (m l t)⁻¹ * p) (L ∩ A l)) :
    ∃ s : ℝ → ℍ[ℝ], (∀ t, s t = e t ∨ s t = -e t) ∧ (∀ t ∈ L, s t = 1) ∧
      ∀ l, ∀ t ∈ Θ ∩ A l, ContinuousAt (fun t => (m l t)⁻¹ * s t) t := by
  obtain ⟨t₀, ht₀⟩ := hL'
  have : ContractibleSpace Θ := hc.contractibleSpace ⟨t₀, hLΘ ht₀⟩
  have : LocallyPathConnectedSpace Θ := hc.locallyPathConnectedSpace
  obtain ⟨s, hs, hsc⟩ := exists_continuousOn_signs (C := Θ) (O := fun l => Subtype.val ⁻¹' A l)
    (p := fun l t => m l t) (e := fun t => e t) (fun l => (hA l).preimage continuous_subtype_val)
    (fun t => hΘA t t.2) (fun l t => hm l t)
    (fun k l => (hmm k l).comp continuous_subtype_val.continuousOn fun t ht => ht) (fun t => he t)
    fun l t ht a => (hme l t ht a).comp (f := Subtype.val) continuous_subtype_val.continuousAt
  classical
  let S (t : ℝ) : ℍ[ℝ] := if h : t ∈ Θ then s ⟨t, h⟩ else e t
  have hS (t : ℝ) : S t = e t ∨ S t = -e t := by
    simp only [S]
    split_ifs with h
    exacts [hs ⟨t, h⟩, .inl rfl]
  have hSc (l) (t) (ht : t ∈ Θ ∩ A l) : ContinuousAt (fun t => (m l t)⁻¹ * S t) t := by
    refine (hΘ.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨t, ht.1⟩)).1 ?_
    refine ((hsc l).continuousAt (((hA l).preimage continuous_subtype_val).mem_nhds ht.2)).congr
      (.of_forall fun t => ?_)
    simp [S]
  have hm0 (l t) : m l t ≠ 0 := norm_ne_zero_iff.1 (by simp [hm])
  have hSL : ContinuousOn S L := fun t ht => by
    obtain ⟨l, hl⟩ := hΘA t (hLΘ ht)
    have h1 : ContinuousWithinAt (fun t => (m l t)⁻¹ * p) L t :=
      ((hpL l) t ⟨ht, hl⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hA l).mem_nhds hl)))
    refine ((continuousWithinAt_const (b := p)).mul ((h1.inv₀ (mul_ne_zero (inv_ne_zero (hm0 l t))
      hp)).mul (hSc l t ⟨hLΘ ht, hl⟩).continuousWithinAt)).congr (fun t _ => ?_) ?_ <;>
      simp [← mul_assoc, hp, hm0]
  have h1 (t : ℝ) (ht : t ∈ L) : S t ∈ ({1, -1} : Set ℍ[ℝ]) := heL t ht ▸ hS t
  have h2 (t : ℝ) (ht : t ∈ L) : S t = S t₀ :=
    hL.constant_of_mapsTo (toFinite _).isDiscrete hSL h1 ht ht₀
  rcases h1 t₀ ht₀ with h3 | h3
  · exact ⟨S, hS, fun t ht => (h2 t ht).trans h3, hSc⟩
  · refine ⟨-S, fun t => ?_, fun t ht => ?_, fun l t ht => ?_⟩
    · rcases hS t with h | h <;> simp [h]
    · rw [Pi.neg_apply, h2 t ht, h3, neg_neg]
    · simp only [Pi.neg_apply, mul_neg]
      exact (hSc l t ht).neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I Y] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  [I₄.Boundaryless] {Z : Type*} [TopologicalSpace Z] [OrbifoldSpace I₄ Z] {n : ℕ}
  {T : MetricFrame I Y n} {T₄ : MetricFrame I₄ Z (n + 1)} {F : QuaternionBundle T}
  {F₄ : QuaternionBundle T₄} {κ μ : Type*} {O : κ → Set Y} {p : κ → Y → ℍ[ℝ]} {N : μ → Set Z}
  {m : μ → Z → ℍ[ℝ]} {V : Set Y} {V₄ : Set Z}

/-- An isomorphism over a cylinder is continuous in frames, up to signs. -/
private theorem continuousAt_conj (hF : F.IsUnitLift V O p) (hF₄ : F₄.IsUnitLift V₄ N m)
    {j : OpenPartialHomeomorph (ℝ × Y) Z} {U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hUj : F.cylinder.IsCovered F₄.toMetricBundle j U) {e : ℝ × Y → ℍ[ℝ]} (he : ∀ q, ‖e q‖ = 1)
    (hUe : ∀ q a, U q a = e q * a * (e q)⁻¹) {k : κ} {l : μ} {q : ℝ × Y} (hq : q ∈ j.source)
    (hqO : q.2 ∈ O k) (hqN : j q ∈ N l) (a : ℍ[ℝ]) : ContinuousAt (fun z =>
      (m l (j z))⁻¹ * e z * p k z.2 * a * ((m l (j z))⁻¹ * e z * p k z.2)⁻¹) q := by
  have h0 (q) : e q ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  have h1 : F.cylinder.IsUnitFrame (j.source ∩ j ⁻¹' N l) fun z => (e z)⁻¹ * m l (j z) := by
    refine ⟨fun z => by simp [he, (hF₄.isUnitFrame l).1], fun z hz b => ?_⟩
    refine (hUj.isFibreMap.isSmoothAt hz.1 ((hF₄.isUnitFrame l).2 _ hz.2 b)).congr_of_eventuallyEq
      (.of_forall fun y => ((U y).symm_apply_eq.2 ?_).symm)
    simp [hUe, mul_assoc, h0]
  have h2 := h1.continuousAt_conj (hF.cylinder.isUnitFrame k) ⟨⟨hq, hqN⟩, mem_univ _, hqO⟩ a
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using h2

/-- **Lifts of isomorphisms over cylinders**: an isomorphism `U` of bundles with lifts to the unit
quaternions is the conjugation with unit quaternions which fit to the lifts, if it is so with the
constant one at late times. -/
theorem QuaternionBundle.exists_continuousOn_cylinder (hF : F.IsUnitLift V O p)
    (hF₄ : F₄.IsUnitLift V₄ N m) {j : OpenPartialHomeomorph (ℝ × Y) Z} {Θ : Set ℝ}
    (hj : j.source = Θ ×ˢ univ) (hΘ : Convex ℝ Θ) (hV : ∀ q ∈ j.source, j q ∈ V₄ ↔ q.2 ∈ V)
    {U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ q a b, U q (a * b) = U q a * U q b)
    (hUj : F.cylinder.IsCovered F₄.toMetricBundle j U) {σ r : ℝ} (hσ : σ * σ = 1)
    (hσΘ : ∀ t, r ≤ σ * t → t ∈ Θ) (hU1 : ∀ q : ℝ × Y, r ≤ σ * q.1 → q.2 ∈ V → U q = .refl ℝ ℍ[ℝ])
    (hp : ∀ k l, ContinuousOn (fun q : ℝ × Y => (m l (j q))⁻¹ * p k q.2)
      {q | r ≤ σ * q.1 ∧ q.2 ∈ O k ∧ j q ∈ N l}) :
    ∃ u : ℝ × Y → ℍ[ℝ], (∀ q, ‖u q‖ = 1) ∧
      (∀ q ∈ j.source, q.2 ∈ V → ∀ a, U q a = u q * a * (u q)⁻¹) ∧
      (∀ k l, ContinuousOn (fun q : ℝ × Y => (m l (j q))⁻¹ * u q * p k q.2)
        {q ∈ j.source | q.2 ∈ O k ∧ j q ∈ N l}) ∧
      ∀ q : ℝ × Y, r ≤ σ * q.1 → u q = 1 := by
  have h1 (q : ℝ × Y) : ∃ e : ℍ[ℝ], ‖e‖ = 1 ∧ (∀ a, U q a = e * a * e⁻¹) ∧
      (r ≤ σ * q.1 → q.2 ∈ V → e = 1) := by
    by_cases hq : r ≤ σ * q.1 ∧ q.2 ∈ V
    · exact ⟨1, norm_one, fun a => by simp [hU1 q hq.1 hq.2], fun _ _ => rfl⟩
    · obtain ⟨e, -, he⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => U q) (fun _ => hU q) fun a => contDiffOn_const
      exact ⟨e 0, (he 0 (mem_univ _)).1, (he 0 (mem_univ _)).2, fun h h' => (hq ⟨h, h'⟩).elim⟩
  choose e he hUe he1 using h1
  have hpn (k y) : ‖p k y‖ = 1 := (hF.isUnitFrame k).1 y
  have hmn (l z) : ‖m l z‖ = 1 := (hF₄.isUnitFrame l).1 z
  have hp0 (k y) : p k y ≠ 0 := norm_ne_zero_iff.1 (by simp [hpn])
  have hsrc {q : ℝ × Y} : q ∈ j.source ↔ q.1 ∈ Θ := by simp [hj]
  have hN (l : μ) : IsOpen (j.source ∩ j ⁻¹' N l) := j.isOpen_inter_preimage (hF₄.isOpen l)
  have hNex {q : ℝ × Y} (hq : q.1 ∈ Θ) (hqV : q.2 ∈ V) : ∃ l, q ∈ j.source ∩ j ⁻¹' N l := by
    have h2 := (hV q (hsrc.2 hq)).2 hqV
    rw [← hF₄.iUnion_eq, mem_iUnion] at h2
    exact h2.imp fun l hl => ⟨hsrc.2 hq, hl⟩
  have hmm (l l' : μ) : ContinuousOn (fun q => (m l (j q))⁻¹ * m l' (j q))
      ((j.source ∩ j ⁻¹' N l) ∩ (j.source ∩ j ⁻¹' N l')) :=
    (hF₄.continuousOn l l').comp (j.continuousOn.mono fun q hq => hq.1.1) fun q hq =>
      ⟨hq.1.2, hq.2.2⟩
  -- the signs along each line
  have h2 (y : Y) : ∃ s : ℝ → ℍ[ℝ], (∀ t, ‖s t‖ = 1) ∧ (∀ t, r ≤ σ * t → s t = 1) ∧
      (y ∈ V → (∀ t, s t = e (t, y) ∨ s t = -e (t, y)) ∧ ∀ l t, (t, y) ∈ j.source ∩ j ⁻¹' N l →
        ContinuousAt (fun t => (m l (j (t, y)))⁻¹ * s t) t) := by
    by_cases hy : y ∈ V
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.iUnion_eq.ge hy)
      have hc : Continuous fun t : ℝ => (t, y) := .prodMk_left y
      have hΘo : IsOpen Θ := by simpa [hj] using j.open_source.preimage hc
      have hme (l : μ) (t : ℝ) (ht : (t, y) ∈ j.source ∩ j ⁻¹' N l) (a : ℍ[ℝ]) : ContinuousAt
          (fun t => (m l (j (t, y)))⁻¹ * e (t, y) * a * ((m l (j (t, y)))⁻¹ * e (t, y))⁻¹) t := by
        refine ((continuousAt_conj hF hF₄ hUj he hUe ht.1 hk ht.2
          ((p k y)⁻¹ * a * p k y)).comp (f := fun t => (t, y)) hc.continuousAt).congr
            (.of_forall fun t => ?_)
        simp [mul_assoc, hp0]
      obtain ⟨s, hs, hs1, hsc⟩ := exists_signs_on_line (A := fun l => (fun t => (t, y)) ⁻¹'
        (j.source ∩ j ⁻¹' N l)) (m := fun l t => m l (j (t, y))) (e := fun t => e (t, y))
        (L := {t | r ≤ σ * t}) (fun l => (hN l).preimage hc) (fun l t => hmn _ _)
        (fun l l' => (hmm l l').comp hc.continuousOn fun t ht => ht) (fun t => he _)
        hme hΘo hΘ (fun t ht => hNex ht hy)
        (convex_halfSpace_ge (LinearMap.mulLeft ℝ σ).isLinear r).isPreconnected
        ⟨σ * r, by simp [← mul_assoc, hσ]⟩ hσΘ (fun t ht => he1 _ ht hy) (hp0 k y)
        fun l => (hp k l).comp hc.continuousOn fun t ht => ⟨ht.1, hk, ht.2.2⟩
      exact ⟨s, fun t => by rcases hs t with h | h <;> simp [h, he], hs1, fun _ =>
        ⟨hs, fun l t ht => hsc l t ⟨hsrc.1 ht.1, ht⟩⟩⟩
    · exact ⟨1, fun _ => norm_one, fun _ _ => rfl, fun h => (hy h).elim⟩
  choose s hs hs1 hs' using h2
  refine ⟨fun q => s q.2 q.1, fun q => hs _ _, fun q hq hqV a => ?_, fun k l q hq => ?_,
    fun q hq => hs1 _ _ hq⟩
  · rcases (hs' q.2 hqV).1 q.1 with h | h <;> simp [h, hUe]
  · have hO {y : Y} (hy : y ∈ O k) : y ∈ V := hF.iUnion_eq.le (mem_iUnion.2 ⟨k, hy⟩)
    have ht₁ : σ * (σ * (r + 1)) = r + 1 := by rw [← mul_assoc, hσ, one_mul]
    have h3 : ∀ᶠ z in 𝓝 (σ * (r + 1), q.2), ∀ l, z ∈ j.source ∩ j ⁻¹' N l →
        ContinuousAt (fun q => (m l (j q))⁻¹ * (s q.2 q.1 * p k q.2)) z := by
      have h4 : IsOpen {z : ℝ × Y | r < σ * z.1} :=
        isOpen_lt continuous_const (continuous_const.mul continuous_fst)
      filter_upwards [h4.mem_nhds (by simp [ht₁]), ((hF.isOpen k).preimage continuous_snd).mem_nhds
        hq.2.1] with z hz hzO l hl
      refine ((hp k l).continuousAt ?_).congr ?_
      · filter_upwards [h4.mem_nhds hz, ((hF.isOpen k).preimage continuous_snd).mem_nhds hzO,
          (hN l).mem_nhds hl] with w h5 h6 h7 using ⟨h5.le, h6, h7.2⟩
      · filter_upwards [h4.mem_nhds hz] with w h5
        rw [hs1 _ _ h5.le, one_mul]
    refine ((continuousAt_of_lines (A := fun l => j.source ∩ j ⁻¹' N l)
      (M := fun l q => m l (j q)) (g := fun q => s q.2 q.1 * p k q.2) hN (fun l q => hmn _ _) hmm
      (fun q => by simp [hs, hpn]) hΘ (hF.isOpen k) (fun q hq hqO => hNex hq (hO hqO))
      (fun l q hq hqO a => ?_) (fun l q hq hqO => ?_) hq.2.1 (hσΘ _ (by linarith)) h3 (hsrc.1 hq.1)
      (l := l) ⟨hq.1, hq.2.2⟩).congr (.of_forall fun z => ?_)).continuousWithinAt
    · refine (continuousAt_conj hF hF₄ hUj he hUe hq.1 hqO hq.2 a).congr ?_
      filter_upwards [((hF.isOpen k).preimage continuous_snd).mem_nhds hqO] with z hz
      rcases (hs' z.2 (hO hz)).1 z.1 with h | h <;> simp [h, mul_assoc, inv_neg]
    · simpa only [mul_assoc] using ((hs' q.2 (hO hqO)).2 l q.1 hq).mul_const (p k q.2)
    · exact (mul_assoc _ _ _).symm

end FurtherProofs.Orbifold
