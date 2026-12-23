/-
Infinitely many families of unit quaternions which are given up to their signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedNear

/-!
# Finitely many signs

Isomorphisms of a bundle of quaternion algebras which is marked by a set `w` are conjugations by
unit quaternions.  These are given up to their signs, and they are continuous up to their signs off
the singular set and `w`.  A turn about these sets may change the signs.  There are only finitely
many ways to do this near a compact set, so that among infinitely many families there are two whose
ratio becomes continuous if its signs are chosen well.

## Main definitions

* `FurtherProofs.Orbifold.HasSignsNear V r x`: the signs can be chosen near a point.
* `FurtherProofs.Orbifold.TurnsBy V b r σ`: the change of the signs after a turn.

## Main results

* `FurtherProofs.Orbifold.IsMarking.exists_hasSignsNear`: **two families with the same signs**
  near a compact set.
* `FurtherProofs.Orbifold.IsMarking.exists_continuousOn_ratio`: two families with a continuous
  ratio.
-/

open scoped Manifold Quaternion
open Complex (exp log)
open Filter Set Topology

namespace FurtherProofs.Orbifold

section Signs

variable {M : Type*} [TopologicalSpace M] {V : Set M} {r r' : M → ℍ[ℝ]} {x : M}

/-- Near the point `x` the quaternions `r` become continuous on `V` if their signs are changed. -/
def HasSignsNear (V : Set M) (r : M → ℍ[ℝ]) (x : M) : Prop :=
  ∃ u : M → ℍ[ℝ], ∀ᶠ y in 𝓝 x, y ∈ V → (u y = r y ∨ u y = -r y) ∧ ContinuousAt u y

theorem HasSignsNear.eventually (h : HasSignsNear V r x) : ∀ᶠ y in 𝓝 x, HasSignsNear V r y := by
  obtain ⟨u, hu⟩ := h
  exact hu.eventually_nhds.mono fun y hy => ⟨u, hy⟩

private theorem HasSignsNear.exists_isSignedNear (h : HasSignsNear V r x) :
    ∃ u, IsSignedNear V (fun _ : Unit => V) (fun _ _ => 1) r u x := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, hu.mono fun y hy hyV => ⟨(hy hyV).1, fun _ _ => ?_⟩⟩
  simpa using (hy hyV).2

/-- The ratio of two families. -/
theorem HasSignsNear.mul_inv (h : HasSignsNear V r x) (h' : HasSignsNear V r' x)
    (hr : ∀ y, r y ≠ 0) : HasSignsNear V (fun y => r' y * (r y)⁻¹) x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  refine ⟨fun y => u' y * (u y)⁻¹, ?_⟩
  filter_upwards [hu, hu'] with y h1 h2 hy
  obtain ⟨h3, h4⟩ := h1 hy
  obtain ⟨h5, h6⟩ := h2 hy
  refine ⟨?_, h6.mul (h4.inv₀ ?_)⟩
  · rcases h3 with h3 | h3 <;> rcases h5 with h5 | h5 <;> simp [h3, h5, inv_neg]
  · rcases h3 with h3 | h3 <;> simp [h3, hr]

variable {m : ℕ} {b : ℂ × EuclideanSpace ℝ (Fin m) → M} {σ : ℝ}

/-- In polar coordinates the signs of the quaternions `r` can be chosen continuously on `V`, and
after a turn they are multiplied with `σ`. -/
def TurnsBy (V : Set M) (b : ℂ × EuclideanSpace ℝ (Fin m) → M) (r : M → ℍ[ℝ]) (σ : ℝ) : Prop :=
  ∃ s : ℂ × EuclideanSpace ℝ (Fin m) → ℍ[ℝ],
    (∀ z, s z = r (b (exp z.1, z.2)) ∨ s z = -r (b (exp z.1, z.2))) ∧
      ∀ z, b (exp z.1, z.2) ∈ V →
        ContinuousAt s z ∧ s (z.1 + 2 * Real.pi * Complex.I, z.2) = σ • s z

/-- If the signs of two families change alike, then those of their ratio do not change. -/
private theorem TurnsBy.hasSignsNear (hb : IsOpenEmbedding b) (hV : IsOpen V)
    (hbV : ∀ z, b z ∈ V → z.1 ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hr : ∀ y, r y ≠ 0)
    (h : TurnsBy V b r σ) (h' : TurnsBy V b r' σ) (z : ℂ × EuclideanSpace ℝ (Fin m)) :
    HasSignsNear V (fun y => r' y * (r y)⁻¹) (b z) := by
  classical
  obtain ⟨s, hs, hsc⟩ := h
  obtain ⟨s', hs', hsc'⟩ := h'
  have hbc : Continuous fun z : ℂ × EuclideanSpace ℝ (Fin m) => b (exp z.1, z.2) :=
    hb.continuous.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd)
  let f (z : ℂ × EuclideanSpace ℝ (Fin m)) : ℍ[ℝ] :=
    if b (exp z.1, z.2) ∈ V then s' z * (s z)⁻¹ else 0
  have hf := factorsThrough_polar hb (f := f) fun z => by
    simp only [f, Complex.exp_periodic z.1]
    split_ifs with h
    · rw [(hsc z h).2, (hsc' z h).2]
      rcases hσ with rfl | rfl <;> simp [inv_neg]
    · rfl
  have hs0 (z) : s z ≠ 0 := by rcases hs z with h | h <;> simp [h, hr]
  refine ⟨Function.extend (fun z => b (exp z.1, z.2)) f 0, ?_⟩
  filter_upwards [hb.isOpen_range.mem_nhds (mem_range_self z)]
  rintro _ ⟨⟨w, e⟩, rfl⟩ hw
  obtain ⟨c, rfl⟩ : ∃ c, exp c = w := ⟨log w, Complex.exp_log (hbV _ hw)⟩
  rw [hf.extend_apply 0 (c, e)]
  refine ⟨?_, continuousAt_polar hb (z := (c, e)) ?_⟩
  · simp only [f, if_pos hw]
    rcases hs (c, e) with h | h <;> rcases hs' (c, e) with h' | h' <;> simp [h, h', inv_neg]
  · refine ((hsc' (c, e) hw).1.mul ((hsc (c, e) hw).1.inv₀ (hs0 _))).congr ?_
    filter_upwards [hbc.continuousAt.eventually_mem (hV.mem_nhds hw)] with y hy
    simp only [hf.extend_apply 0 y, f, if_pos hy]
    rfl

/-- If the signs can be chosen continuously near a point of the axis, then they do not change. -/
private theorem TurnsBy.eq_one (hb : Continuous b) (hbV : ∀ z, z.1 ≠ 0 → b z ∈ V)
    (hr : ∀ y, r y ≠ 0) (h : TurnsBy V b r σ) {e : EuclideanSpace ℝ (Fin m)}
    (he : HasSignsNear V r (b (0, e))) : σ = 1 := by
  obtain ⟨s, hs, hsc⟩ := h
  obtain ⟨u, hu⟩ := he
  have h1 : Tendsto (fun w : ℂ => b (w, e)) (𝓝 0) (𝓝 (b (0, e))) :=
    (hb.comp (continuous_id.prodMk continuous_const)).tendsto 0
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually hu)
  let γ (t : ℝ) : ℂ := Real.log (δ / 2) + t * (2 * Real.pi * Complex.I)
  have hγ : Continuous γ := by fun_prop
  have hγδ (t : ℝ) : dist (exp (γ t)) 0 < δ := by
    have : (γ t).re = Real.log (δ / 2) := by simp [γ]
    rw [dist_zero_right, Complex.norm_exp, this, Real.exp_log (half_pos hδ)]
    exact half_lt_self hδ
  have hγV (t : ℝ) : b (exp (γ t), e) ∈ V := hbV _ (Complex.exp_ne_zero _)
  have hu0 (t) : u (b (exp (γ t), e)) ≠ 0 := by
    rcases (h2 (hγδ t) (hγV t)).1 with h | h <;> simp [h, hr]
  have h3 := isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
    (f := fun t : ℝ => s (γ t, e) * (u (b (exp (γ t), e)))⁻¹) (Continuous.continuousOn
      (continuous_iff_continuousAt.2 fun t => ((hsc (γ t, e) (hγV t)).1.comp
        (f := fun t => (γ t, e)) (hγ.prodMk continuous_const).continuousAt).mul
          (((h2 (hγδ t) (hγV t)).2.comp (f := fun t => b (exp (γ t), e)) (by fun_prop)).inv₀
            (hu0 t)))) fun t _ => by
      rcases hs (γ t, e) with h | h <;> rcases (h2 (hγδ t) (hγV t)).1 with h' | h' <;>
        simp [h, h', hr, inv_neg]
  have h4 : s (γ 1, e) * (u (b (exp (γ 1), e)))⁻¹ = s (γ 0, e) * (u (b (exp (γ 0), e)))⁻¹ := by
    rcases h3 with h | h <;> exact (h (mem_univ 1)).trans (h (mem_univ 0)).symm
  have h5 : γ 1 = γ 0 + 2 * Real.pi * Complex.I := by simp [γ]
  have h6 : s (γ 0, e) ≠ 0 := by rcases hs (γ 0, e) with h | h <;> simp [h, hr]
  rw [h5, Complex.exp_periodic (γ 0), (hsc (γ 0, e) (hγV 0)).2] at h4
  have h7 := mul_right_cancel₀ (inv_ne_zero (hu0 0)) h4
  exact smul_left_injective ℝ h6 (h7.trans (one_smul ℝ _).symm)

end Signs

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {w : Set X} (hw : IsMarking I w) (hwc : IsClosed w)
include hw hwc

/-- After a turn the signs of a family change everywhere, or nowhere. -/
private theorem IsMarking.exists_turnsBy {m : ℕ} {b : ℂ × EuclideanSpace ℝ (Fin m) → X}
    (hb : Continuous b) {r : X → ℍ[ℝ]} (hr : ∀ y, r y ≠ 0)
    (h : ∀ z, z.1 ≠ 0 → HasSignsNear (singularSet I X ∪ w)ᶜ r (b z)) :
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ TurnsBy (singularSet I X ∪ w)ᶜ b r σ := by
  obtain ⟨s, σ, hσ, hs, hsc, hsτ⟩ := exists_signs_of_deck (κ := Unit)
    (O := fun _ => (singularSet I X ∪ w)ᶜ) (p := fun _ _ => 1)
    (isClosed_singularSet.union hwc).isOpen_compl (fun y hy => mem_iUnion.2 ⟨(), hy⟩)
    (fun _ _ => one_ne_zero) hr
    (β := fun z : ℂ × EuclideanSpace ℝ (Fin m) => b (exp z.1, z.2))
    (τ := fun z => (z.1 + 2 * Real.pi * Complex.I, z.2))
    (hb.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd))
    ((continuous_fst.add continuous_const).prodMk continuous_snd)
    (fun z => by simp only [Complex.exp_periodic z.1]) (fun z => hw.dense_compl _)
    (fun z _ => hw.exists_isPreconnected _)
    fun z => (h _ (Complex.exp_ne_zero _)).exists_isSignedNear
  exact ⟨σ, hσ, s, hs, fun z hz => ⟨by simpa using hsc () z hz hz, hsτ z hz⟩⟩

/-- **Two families with the same signs.**  The set `w` is closed and connected near each singular
point.  Unit quaternions are given up to their signs off the singular set and `w`.  Among infinitely
many families there are two, such that the signs of their ratio can be chosen continuously near each
point of a compact set. -/
theorem IsMarking.exists_hasSignsNear
    (hwS : ∀ x ∈ singularSet I X, ∃ N ∈ 𝓝 x, IsPreconnected ((N ∩ w) \ singularSet I X))
    {ι : Type*} [Infinite ι] {r : ι → X → ℍ[ℝ]} (hr : ∀ i x, r i x ≠ 0)
    (hrc : ∀ i, ∀ x ∈ (singularSet I X ∪ w)ᶜ, HasSignsNear (singularSet I X ∪ w)ᶜ (r i) x)
    {K : Set X} (hK : IsCompact K) : ∃ i j, i ≠ j ∧
      ∀ x ∈ K, HasSignsNear (singularSet I X ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) x := by
  set S := singularSet I X
  have hS : IsClosed S := isClosed_singularSet
  have hV : IsOpen (S ∪ w)ᶜ := (hS.union hwc).isOpen_compl
  -- colours at the points of an axis
  have h1 {m : ℕ} {b : ℂ × EuclideanSpace ℝ (Fin m) → X} (hb : IsOpenEmbedding b)
      (hbV : ∀ z, b z ∈ (S ∪ w)ᶜ → z.1 ≠ 0) {r : ι → X → ℍ[ℝ]} (hr : ∀ i x, r i x ≠ 0)
      (h : ∀ i z, z.1 ≠ 0 → HasSignsNear (S ∪ w)ᶜ (r i) (b z)) : ∃ c : ι → Prop, ∀ i j,
        c i = c j → ∀ z, HasSignsNear (S ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) (b z) := by
    choose σ hσ hσr using fun i => hw.exists_turnsBy hwc hb.continuous (hr i) (h i)
    refine ⟨fun i => σ i = 1, fun i j hij => ?_⟩
    have h2 : σ j = σ i := by
      have h2 : σ i = 1 ↔ σ j = 1 := .of_eq hij
      rcases hσ i with h | h <;> rcases hσ j with h' | h' <;> simp_all
    exact (hσr i).hasSignsNear hb hV hbV (hσ i) (hr i) (h2 ▸ hσr j)
  have hR0 (i j x) : r j x * (r i x)⁻¹ ≠ 0 := mul_ne_zero (hr j x) (inv_ne_zero (hr i x))
  have hR (i j : ι) {x : X} (hx : x ∈ (S ∪ w)ᶜ) :
      HasSignsNear (S ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) x :=
    (hrc i x hx).mul_inv (hrc j x hx) (hr i)
  have h2 {x : X} (hx : x ∈ w \ S) : ∃ (m : ℕ) (b : ℂ × EuclideanSpace ℝ (Fin m) → X),
      IsOpenEmbedding b ∧ b 0 = x ∧ (∀ z, b z ∈ w \ S ↔ z.1 = 0) ∧
        ∀ z, b z ∈ (S ∪ w)ᶜ ↔ z.1 ≠ 0 := by
    obtain ⟨m, b, hb, hb0, hbS, hbw⟩ :=
      (hw.isFlatAt hx.1 hx.2).exists_isOpenEmbedding hx.1 (hS.isOpen_compl.mem_nhds hx.2)
    have h3 (z) : b z ∉ S := hbS (mem_range_self z)
    exact ⟨m, b, hb, hb0, fun z => (and_iff_left (h3 z)).trans (hbw z), fun z => by
      simp [h3, hbw]⟩
  -- colours of a connected part of `w`
  have h3 {W : Set X} (hW : IsPreconnected W) (hWw : W ⊆ w \ S) : ∃ c : ι → Prop, ∀ i j,
      c i = c j → ∀ x ∈ W, HasSignsNear (S ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) x := by
    obtain rfl | ⟨x₀, hx₀⟩ := W.eq_empty_or_nonempty
    · exact ⟨fun _ => True, by simp⟩
    obtain ⟨m, b, hb, hb0, -, hbV⟩ := h2 (hWw hx₀)
    obtain ⟨c, hc⟩ := h1 hb (fun z => (hbV z).1) hr fun i z hz => hrc i _ ((hbV z).2 hz)
    refine ⟨c, fun i j hij => ?_⟩
    set R := fun y => r j y * (r i y)⁻¹
    refine (isPreconnected_iff_subset_of_disjoint.1 hW {x | HasSignsNear (S ∪ w)ᶜ R x}
      {x | ∀ᶠ y in 𝓝 x, y ∈ w \ S → ¬HasSignsNear (S ∪ w)ᶜ R y}
      (isOpen_iff_eventually.2 fun x hx => hx.eventually) isOpen_setOfPred_eventually_nhds
      (fun x hx => ?_) ?_).resolve_right fun h => ?_
    · refine or_iff_not_imp_left.2 fun hxR => ?_
      obtain ⟨m, b, hb, rfl, hbw, hbV⟩ := h2 (hWw hx)
      filter_upwards [hb.isOpen_range.mem_nhds (mem_range_self 0)]
      rintro _ ⟨⟨v, e⟩, rfl⟩ he he'
      obtain rfl : v = 0 := (hbw _).1 he
      obtain ⟨σ, -, hσ⟩ := hw.exists_turnsBy hwc hb.continuous (hR0 i j)
        fun z hz => hR i j ((hbV z).2 hz)
      obtain rfl := hσ.eq_one hb.continuous (fun z => (hbV z).2) (hR0 i j) he'
      have h4 : TurnsBy (S ∪ w)ᶜ b (fun _ => 1) 1 :=
        ⟨fun _ => 1, fun _ => .inl rfl, fun _ _ => ⟨continuousAt_const, (one_smul ℝ _).symm⟩⟩
      have h5 := h4.hasSignsNear hb hV (fun z => (hbV z).1) (.inl rfl) (fun _ => one_ne_zero) hσ 0
      simp only [inv_one, mul_one] at h5
      exact hxR h5
    · exact eq_empty_of_forall_notMem fun x hx => hx.2.2.self_of_nhds (hWw hx.1) hx.2.1
    · exact (h hx₀).self_of_nhds (hWw hx₀) (hb0 ▸ hc i j hij 0)
  -- colours near a point
  have h4 (x : X) : ∃ N ∈ 𝓝 x, ∃ c : ι → Prop × Prop, ∀ i j, c i = c j → ∀ y ∈ N,
      HasSignsNear (S ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) y := by
    by_cases hxS : x ∈ S
    · obtain ⟨N, hN, hNc⟩ := hwS x hxS
      obtain ⟨c, hc⟩ := h3 hNc (sdiff_subset_sdiff_left inter_subset_right)
      obtain ⟨m, b, hb, rfl, hbN, hbS⟩ :=
        (hw.isFlatAt_singularSet hxS).exists_isOpenEmbedding hxS hN
      -- divide by a fixed family of the same colour
      let g (i : ι) : ι := Function.invFun c (c i)
      have hg (i) : c (g i) = c i := Function.invFun_eq ⟨i, rfl⟩
      obtain ⟨c', hc'⟩ := h1 hb (fun z hz h => hz (.inl ((hbS z).2 h)))
        (r := fun i y => r i y * (r (g i) y)⁻¹) (fun i => hR0 (g i) i) fun i z hz => by
          have hzS : b z ∉ S := (hbS z).not.2 hz
          by_cases hzw : b z ∈ w
          · exact hc _ _ (hg i) _ ⟨⟨hbN (mem_range_self z), hzw⟩, hzS⟩
          · exact hR _ _ (by simp [hzS, hzw])
      refine ⟨range b, hb.isOpen_range.mem_nhds (mem_range_self 0), fun i => (c i, c' i), ?_⟩
      rintro i j hij _ ⟨z, rfl⟩
      obtain ⟨h5, h6⟩ := Prod.mk.inj hij
      have h7 : g j = g i := congrArg (Function.invFun c) h5.symm
      simpa [h7, mul_inv_rev, mul_assoc, hr] using hc' i j h6 z
    · by_cases hxw : x ∈ w
      · obtain ⟨m, b, hb, rfl, -, hbV⟩ := h2 ⟨hxw, hxS⟩
        obtain ⟨c, hc⟩ := h1 hb (fun z => (hbV z).1) hr fun i z hz => hrc i _ ((hbV z).2 hz)
        refine ⟨range b, hb.isOpen_range.mem_nhds (mem_range_self 0), fun i => (c i, True), ?_⟩
        rintro i j hij _ ⟨z, rfl⟩
        exact hc i j (Prod.mk.inj hij).1 z
      · exact ⟨_, hV.mem_nhds (by simp [hxS, hxw]), fun _ => (True, True), fun i j _ y => hR i j⟩
  choose N hN c hc using h4
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover N fun x _ => hN x
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun i (x : t) => c x i
  refine ⟨i, j, hij, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact hc y i j (congrFun h ⟨y, hy⟩) x hxy

/-- **Two families with a continuous ratio.**  The underlying space is simply connected, and the
conjugations by the unit quaternions are continuous off the singular set and `w`.  If the signs of
the ratios can be chosen continuously off a compact set, then among infinitely many families there
are two for which this can be done everywhere. -/
theorem IsMarking.exists_continuousOn_ratio [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hwS : ∀ x ∈ singularSet I X, ∃ N ∈ 𝓝 x, IsPreconnected ((N ∩ w) \ singularSet I X))
    {ι : Type*} [Infinite ι] {r : ι → X → ℍ[ℝ]} (hr : ∀ i x, ‖r i x‖ = 1)
    (hrc : ∀ i q, ContinuousOn (fun x => r i x * q * (r i x)⁻¹) (singularSet I X ∪ w)ᶜ) {K : Set X}
    (hK : IsCompact K) (hrK : ∀ i j, ∀ x ∉ K,
      HasSignsNear (singularSet I X ∪ w)ᶜ (fun y => r j y * (r i y)⁻¹) x) :
    ∃ i j, i ≠ j ∧ ∃ u : X → ℍ[ℝ],
      (∀ x, u x = r j x * (r i x)⁻¹ ∨ u x = -(r j x * (r i x)⁻¹)) ∧
        ContinuousOn u (singularSet I X ∪ w)ᶜ := by
  have h0 (i x) : r i x ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have hV : IsOpen (singularSet I X ∪ w)ᶜ := (isClosed_singularSet.union hwc).isOpen_compl
  obtain ⟨i, j, hij, h⟩ := hw.exists_hasSignsNear hwc hwS h0 (fun i x hx => by
    obtain ⟨u, hu⟩ := exists_continuousAt_of_conj (hr i) (x := x)
      ((hV.eventually_mem hx).mono fun y hy q => (hrc i q).continuousAt (hV.mem_nhds hy))
    refine ⟨u, hu.mono fun y hy _ => ⟨?_, hy.1⟩⟩
    rcases hy.2 with h | h <;> simp [h]) hK
  obtain ⟨u, -, -, hu, huc, -⟩ := exists_signs_of_deck (κ := Unit)
    (O := fun _ => (singularSet I X ∪ w)ᶜ) (p := fun _ _ => 1) hV
    (fun y hy => mem_iUnion.2 ⟨(), hy⟩) (fun _ _ => one_ne_zero)
    (fun x => mul_ne_zero (h0 j x) (inv_ne_zero (h0 i x))) (β := id) continuous_id (τ := id)
    continuous_id (fun _ => rfl) (fun x => hw.dense_compl _)
    (fun x _ => hw.exists_isPreconnected _) fun x =>
      ((em (x ∈ K)).elim (h x) (hrK i j x)).exists_isSignedNear
  exact ⟨i, j, hij, u, hu, fun x hx => by simpa using (huc () x hx hx).continuousWithinAt⟩

end FurtherProofs.Orbifold
