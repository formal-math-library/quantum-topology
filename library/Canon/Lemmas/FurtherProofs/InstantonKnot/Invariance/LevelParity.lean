/-
The parity of the number of classes of solutions on the levels of a function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Translates
import Canon.Lemmas.Topology.FreeCurveParity

/-!
# The parity of the number of classes on a level

If the linearised equations are onto with kernels of dimension one, the classes of solutions form a
curve.  So the numbers of classes on two levels of a function have the same parity, if the function
is regular on the levels and the classes between them are compact.  If a finite group acts freely on
the classes, the numbers agree modulo twice its order.  No signs enter.

## Main definition

* `FurtherProofs.InstantonKnot.ActsOnOrbits`: the free actions on the classes.

## Main results

* `FurtherProofs.InstantonKnot.IsTranslateChart.exists_isArc`: the arc of classes through a
  solution.
* `FurtherProofs.InstantonKnot.exists_card_level_modEq_of_free`: **the numbers of classes** on two
  levels.
-/

open Set Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Invariance

section Arcs

variable {Z : Type*} [TopologicalSpace Z]

/-- A space with arcs through all points is Hausdorff, if points which can be told apart by open
sets have disjoint neighbourhoods. -/
theorem t2Space_of_isArc [R1Space Z] (h : ∀ z : Z, ∃ φ δ, IsArc φ δ z) : T2Space Z := by
  have : T0Space Z := ⟨fun x y hxy => by
    obtain ⟨φ, δ, hφ⟩ := h x
    have key : ∀ η > 0, ∃ s ∈ Ioo (-η) η, φ s = y := fun η hη => by
      have h1 := hφ.image_mem_nhds η hη
      rw [hxy.nhds_eq] at h1
      exact (mem_image _ _ _).1 (mem_of_mem_nhds h1)
    obtain ⟨s, hs, hsy⟩ := key δ hφ.pos
    by_contra hne
    have hs0 : s ≠ 0 := fun h0 => hne (by rw [← hsy, h0, hφ.centre])
    obtain ⟨s', hs', hsy'⟩ := key (min δ |s|) (lt_min hφ.pos (abs_pos.2 hs0))
    have hlt : |s'| < min δ |s| := abs_lt.2 hs'
    have h1 := hφ.injOn (abs_lt.1 (hlt.trans_le (min_le_left _ _))) hs (hsy'.trans hsy.symm)
    exact absurd (hlt.trans_le (min_le_right _ _)) (by rw [h1]; exact lt_irrefl _)⟩
  infer_instance

/-- An arc is a chart, when there are arcs everywhere. -/
theorem exists_chart_of_isArc [T2Space Z] (h : ∀ z : Z, ∃ φ δ, IsArc φ δ z) {φ : ℝ → Z} {δ : ℝ}
    {z : Z} (hφ : IsArc φ δ z) :
    ∃ e : OpenPartialHomeomorph ℝ Z, e.source = Ioo (-δ) δ ∧ ⇑e = φ := by
  have hopen : IsOpenMap ((Ioo (-δ) δ).domRestrict φ) := by
    refine isOpenMap_iff_nhds_le.2 fun s => ?_
    obtain ⟨ψ, δ', hψ⟩ := h (φ s)
    have h1 : map φ (𝓝 (s : ℝ)) = map ((Ioo (-δ) δ).domRestrict φ) (𝓝 s) := by
      rw [← map_nhds_subtype_coe_eq_nhds s.2 (isOpen_Ioo.mem_nhds s.2), map_map]
      rfl
    rw [← h1]
    exact hφ.nhds_le_map s.2 hψ
  exact ⟨.ofContinuousOpenRestrict (hφ.injOn.toPartialEquiv φ (Ioo (-δ) δ)) hφ.continuousOn hopen
    isOpen_Ioo, rfl, rfl⟩

end Arcs

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace X] [CompleteSpace F] {G S : Type*} [Group G] [MulAction G S]
  [PseudoEMetricSpace S]

/-- **The arc of classes through a regular solution.**  Its solutions are sums of `z` with the
vectors of a curve with velocity `k` at `z`. -/
theorem IsTranslateChart.exists_isArc [IsIsometricSMul G S] {t : X → S → Prop} {z : S} {Ψ : X → F}
    {U : Set X} (h : IsTranslateChart G t z Ψ U) (ht0 : t 0 z)
    (ht : ∀ x y y', t x y → t x y' → ∃ g : G, g • y = y')
    (hreg : Invariance.IsRegular (fderiv ℝ Ψ 0)) :
    ∃ (γ : ℝ → X) (y : ℝ → S) (δ : ℝ) (k : X),
      IsArc (fun s => (.mk (y s) : OrbitSpace G S)) δ (.mk z) ∧ γ 0 = 0 ∧ HasDerivAt γ k 0 ∧
        fderiv ℝ Ψ 0 k = 0 ∧ k ≠ 0 ∧ ∀ s ∈ Ioo (-δ) δ, t (γ s) (y s) := by
  have hΨ0 : Ψ 0 = 0 := by
    by_contra h0
    obtain ⟨x, hx, hx0, -⟩ :=
      (h.eventually_exists _ (h.differentiableAt.continuousAt.eventually_ne h0)).self_of_nhds
    exact hx hx0
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.1 hreg.2
  have hv0' : (v : X) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0'
  obtain ⟨γ, c, δ, V, hδ, hV, h0V, hVU, hγ0, hγ, hc, hmem, hzero⟩ :=
    OrientedZeroCount.exists_levelCurve h.isOpen h.contDiffOn h.zero_mem hΨ0 hreg.1 hreg.2
      (Ω := fun _ => m) continuousAt_const fun w hw hw0 h0 => by
        obtain ⟨r, rfl⟩ := hreg.exists_smul_eq v.2 hv0' hw
        rw [map_smul, hm, smul_eq_mul, mul_one] at h0
        exact hw0 (by rw [h0, zero_smul])
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have : Nonempty S := ⟨z⟩
  choose! y hy using fun s (hs : s ∈ Ioo (-δ) δ) =>
    h.exists_of_eq_zero (γ s) (hVU (hmem s hs).1) (hmem s hs).2.1
  have hyc : ∀ x ∈ {x | x ∈ V ∧ Ψ x = 0}, t x (y (c x)) := fun x hx => by
    have h1 := hy _ (hzero x hx.1 hx.2).1
    rwa [(hzero x hx.1 hx.2).2] at h1
  obtain ⟨C, hC⟩ := h.edist_le
  have hlip : LipschitzOnWith C (y ∘ c) {x | x ∈ V ∧ Ψ x = 0} := fun x hx x' hx' =>
    hC _ (hVU hx.1) _ (hVU hx'.1) _ _ (hyc x hx) (hyc x' hx')
  have hc0 : c 0 = 0 := by simpa [hγ0] using (hmem 0 h0).2.2.1
  obtain ⟨-, -, -, hpos, hker⟩ := hmem 0 h0
  rw [hγ0] at hker
  refine ⟨γ, y, δ, deriv γ 0, ⟨hδ, ?_, ?_, fun s hs s' hs' he => ?_, fun η hη => ?_⟩, hγ0,
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt one_ne_zero).hasDerivAt, hker,
    fun h1 => by rw [h1, map_zero] at hpos; exact lt_irrefl _ hpos, hy⟩
  · exact OrbitSpace.mk_eq_iff.2 (ht _ _ _ (hγ0 ▸ hy 0 h0) ht0)
  · refine OrbitSpace.continuous_mk.comp_continuousOn ((hlip.continuousOn.comp hγ.continuousOn
      fun s hs => ⟨(hmem s hs).1, (hmem s hs).2.1⟩).congr fun s hs => ?_)
    rw [Function.comp_apply, Function.comp_apply, (hmem s hs).2.2.1]
  · obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 he
    have h1 := h.eq_of_smul _ (hVU (hmem s hs).1) _ (hVU (hmem s' hs').1) (hmem s hs).2.1
      (hmem s' hs').2.1 g _ (hy s hs) (hg ▸ hy s' hs')
    rw [← (hmem s hs).2.2.1, ← (hmem s' hs').2.2.1, h1]
  · have hN : V ∩ c ⁻¹' Ioo (-η) η ∈ 𝓝 (0 : X) := inter_mem (hV.mem_nhds h0V)
      ((hc.continuousOn.continuousAt (hV.mem_nhds h0V)).preimage_mem_nhds
        (by rw [hc0]; exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hη, hη⟩))
    rw [← OrbitSpace.map_mk_nhds, mem_map]
    filter_upwards [h.eventually_exists _ hN] with w ⟨x, hx, hx0, g, hg⟩
    obtain ⟨g', hg'⟩ := ht _ _ _ (hyc x ⟨hx.1, hx0⟩) hg
    exact ⟨c x, hx.2, OrbitSpace.mk_eq_iff.2 ⟨g⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩⟩

/-- The maps `θ` carry orbits of `G` to orbits, and so the group `Γ` acts freely on the space of
orbits. -/
structure ActsOnOrbits {S : Type*} [TopologicalSpace S] (G : Type*) [Group G] [MulAction G S]
    {Γ : Type*} [Group Γ] (θ : Γ → S → S) : Prop where
  continuous (c : Γ) : Continuous (θ c)
  exists_smul_eq_smul (c : Γ) (g : G) (y : S) : ∃ g' : G, g' • θ c y = θ c (g • y)
  exists_smul_eq_one (y : S) : ∃ g : G, g • y = θ 1 y
  exists_smul_eq_mul (c d : Γ) (y : S) : ∃ g : G, g • θ c (θ d y) = θ (c * d) y
  eq_one {c : Γ} {y : S} : (∃ g : G, g • y = θ c y) → c = 1

/-- The trivial group. -/
theorem ActsOnOrbits.id {S : Type*} [TopologicalSpace S] {G : Type*} [Group G] [MulAction G S] :
    ActsOnOrbits G fun _ : Unit => (_root_.id : S → S) where
  continuous _ := continuous_id
  exists_smul_eq_smul _ g _ := ⟨g, rfl⟩
  exists_smul_eq_one _ := ⟨1, one_smul _ _⟩
  exists_smul_eq_mul _ _ _ := ⟨1, one_smul _ _⟩
  eq_one _ := rfl

variable {t : S → X → S → Prop} {Ψ : S → X → F} {U : S → Set X} {τ : S → ℝ} {κ : S → X → ℝ}

/-- **The numbers of classes on two levels of a function** agree modulo twice the order of a finite
group which acts freely on the classes, if the translates are charts and the linearised equations
are onto with kernels of dimension one. -/
theorem exists_card_level_modEq_of_free [IsIsometricSMul G S] {Γ : Type*} [Group Γ] [Finite Γ]
    {θ : Γ → S → S} (hθ : ActsOnOrbits G θ) (hτθ : ∀ c y, τ (θ c y) = τ y)
    (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z)) (ht0 : ∀ z, t z 0 z)
    (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y')
    (hreg : ∀ z, Invariance.IsRegular (fderiv ℝ (Ψ z) 0)) (hκ : ∀ z, ContDiff ℝ 1 (κ z))
    (hτκ : ∀ z x y, t z x y → τ y - τ z = κ z x) (hτc : Continuous τ)
    (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b →
      ((fderiv ℝ (Ψ z) 0).prod (fderiv ℝ (κ z) 0)).IsInvertible) :
    ∃ Ra Rb : Finset S,
      ((∀ r ∈ Ra, τ r = a) ∧ ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r) ∧
      ((∀ r ∈ Rb, τ r = b) ∧ ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) ∧
      Ra.card ≡ Rb.card [MOD 2 * Nat.card Γ] := by
  have hfin (e : ℝ) (he : e = a ∨ e = b) : ∃ R : Finset S, (∀ r ∈ R, τ r = e) ∧
      ∀ y, τ y = e → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r := by
    refine exists_finset_representatives hτ hτc (fun y hy => hcompact y fun n => ?_) fun z hz =>
      (hchart z).eventually_exists_smul_eq (ht0 z) (ht z) hτ (hκ z) (hτκ z) (hend z (hz ▸ he))
    rw [hy n]
    rcases he with rfl | rfl
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
  obtain ⟨Ra, hRa⟩ := hfin a (.inl rfl)
  obtain ⟨Rb, hRb⟩ := hfin b (.inr rfl)
  refine ⟨Ra, Rb, hRa, hRb, ?_⟩
  choose γ y δ k harc hγ0 hγ hkΨ hk hty using fun z =>
    (hchart z).exists_isArc (ht0 z) (ht z) (hreg z)
  have hall : ∀ ζ : OrbitSpace G S, ∃ φ δ, IsArc φ δ ζ := fun ζ => by
    obtain ⟨z, rfl⟩ := ζ.exists_mk_eq
    exact ⟨_, _, harc z⟩
  have := t2Space_of_isArc hall
  -- the function on the space of orbits
  set T : OrbitSpace G S → ℝ := Quotient.lift τ fun y y' ⟨g, hg⟩ => hg ▸ hτ g y'
  have hT : ∀ y : S, T (.mk y) = τ y := fun y => rfl
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun ζ => by
    obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
    rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff]
    exact hτc.tendsto y
  have hC : IsCompact (T ⁻¹' Icc a b) := OrbitSpace.isCompact_of_seq fun y hy => by
    obtain ⟨z, ψ, g, hψ, hlim⟩ := hcompact y hy
    exact ⟨z, ψ, g, isClosed_Icc.mem_of_tendsto ((hτc.tendsto z).comp hlim)
      (Eventually.of_forall fun n => by rw [Function.comp_apply, hτ]; exact hy _), hψ, hlim⟩
  have hcard : ∀ (R : Finset S) (v : ℝ), (∀ r ∈ R, τ r = v) →
      (∀ y, τ y = v → ∃! r, r ∈ R ∧ ∃ g : G, g • y = r) → (T ⁻¹' {v}).ncard = R.card := by
    intro R v hR hR'
    have himage : T ⁻¹' {v} = OrbitSpace.mk '' (R : Set S) := by
      ext ζ
      constructor
      · intro hζ
        obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
        obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR' y hζ
        exact ⟨r, hr, (OrbitSpace.mk_eq_iff.2 hg).symm⟩
      · rintro ⟨r, hr, rfl⟩
        exact hR r hr
    rw [himage, InjOn.ncard_image fun r hr r' hr' he => ?_, ncard_coe_finset]
    exact (hR' r (hR r hr)).unique ⟨hr, 1, one_smul _ _⟩ ⟨hr', OrbitSpace.mk_eq_iff.1 he⟩
  -- the action on the space of orbits
  let : MulAction Γ (OrbitSpace G S) :=
    { smul := fun c => Quotient.lift (fun y => .mk (θ c y)) fun y y' ⟨g, hg⟩ => by
        obtain ⟨g', hg'⟩ := hθ.exists_smul_eq_smul c g y'
        exact (OrbitSpace.mk_eq_iff.2 ⟨g', hg'.trans (congrArg (θ c) hg)⟩).symm
      one_smul := fun ζ => by
        obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
        exact (OrbitSpace.mk_eq_iff.2 (hθ.exists_smul_eq_one y)).symm
      mul_smul := fun c d ζ => by
        obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
        exact (OrbitSpace.mk_eq_iff.2 (hθ.exists_smul_eq_mul c d y)).symm }
  have hΓ : ContinuousConstSMul Γ (OrbitSpace G S) :=
    ⟨fun c => continuous_iff_continuousAt.2 fun ζ => by
      obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
      rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff]
      exact (OrbitSpace.continuous_mk.comp (hθ.continuous c)).tendsto y⟩
  have hfree (c : Γ) (ζ : OrbitSpace G S) (hc : c • ζ = ζ) : c = 1 := by
    obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
    exact hθ.eq_one (OrbitSpace.mk_eq_iff.1 hc.symm)
  have hTΓ (c : Γ) (ζ : OrbitSpace G S) : T (c • ζ) = T ζ := by
    obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
    exact hτθ c y
  have h := Topology.ncard_fibre_modEq_of_free hfree (fun ζ => by
    obtain ⟨φ, δ, hφ⟩ := hall ζ
    obtain ⟨e, he, rfl⟩ := exists_chart_of_isArc hall hφ
    exact ⟨e, hφ.centre ▸ e.map_source (he ▸ ⟨neg_lt_zero.2 hφ.pos, hφ.pos⟩)⟩) hTc hTΓ hab hC
    fun ζ hζ => by
      obtain ⟨z, rfl⟩ := ζ.exists_mk_eq
      obtain ⟨e, he, he'⟩ := exists_chart_of_isArc hall (harc z)
      have h0 : (0 : ℝ) ∈ Ioo (-δ z) (δ z) := ⟨neg_lt_zero.2 (harc z).pos, (harc z).pos⟩
      refine ⟨e, 0, he ▸ h0, he' ▸ (harc z).centre, ?_⟩
      have hd : HasDerivAt (T ∘ e) (fderiv ℝ (κ z) 0 (k z)) 0 := by
        have h1 := ((hκ z).differentiable one_ne_zero (γ z 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ z)
        rw [hγ0] at h1
        refine (h1.add_const (τ z)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
        rw [Function.comp_apply, he', hT, ← sub_eq_iff_eq_add]
        exact hτκ z _ _ (hty z s hs)
      have hne : fderiv ℝ (κ z) 0 (k z) ≠ 0 := fun h1 =>
        hk z ((hend z hζ).injective (by simp [h1, hkΨ z]))
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact .inr (eventually_lt_of_hasDerivAt_pos hd.neg (neg_pos.2 h1))
      · exact .inl (eventually_lt_of_hasDerivAt_pos hd h1)
  rwa [hcard Ra a hRa.1 hRa.2, hcard Rb b hRb.1 hRb.2] at h

end FurtherProofs.InstantonKnot
