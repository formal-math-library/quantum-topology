import Canon.Lemmas.FurtherNotions.FermionTwist.Clock
import Canon.Lemmas.FurtherNotions.FermionTwist.Ends
import Canon.Lemmas.FurtherNotions.FermionTwist.Times

/-!
# Times near the ends of a bordism

Near each of its points the core of a bordism is, on each fibre, an interval, which begins or stops
at the ends.

## Main definitions

* `FurtherNotions.endPoints B s η`: the points that are ends of the sign `η`.
* `FurtherNotions.fibreClock B s`: the time on the fibre of the core over the parameter `s`.

## Main results

* `FurtherNotions.eventually_mem_core_iff`: the core near an end.
* `FurtherNotions.End.eq_of_sign_eq`: there is at most one end of a given sign at a point.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S}

/-- Near a point, the points of a neighbourhood of the core that an isometry maps to it are near
points of the core that it maps to the point. -/
theorem exists_nhds_core (Y : LineObject S) {Z : LineFamily S} {φ : LocalHom Y.total Z.total}
    (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ) (h : range Y.incl ⊆ φ.domain)
    {x : Z.total.space} {W : Set φ.domain}
    (hW : ∀ y : φ.domain, y.1 ∈ range Y.incl → φ.map y = x → W ∈ 𝓝 y) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧
      ∀ᶠ q in 𝓝 x, ∀ z : φ.domain, z.1 ∈ V → φ.map z = q → z ∈ W := by
  let i (y : Y.core.space) : φ.domain := ⟨Y.incl y, h ⟨y, rfl⟩⟩
  have hT : IsClosed ((fun y => φ.map (i y)) '' {y | i y ∉ interior W}) :=
    (Y.isProperMap_image hφ h).isClosedMap _ (isOpen_interior.isClosed_compl.preimage
      (Y.incl.toContinuousMap.continuous.subtype_mk _))
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1 (RegularSpace.regular hT (a := x) (by
    rintro ⟨y, hy, hx⟩
    exact hy (mem_interior_iff_mem_nhds.2 (hW _ ⟨y, rfl⟩ hx))))
  obtain ⟨O, hO, hTO, hOs⟩ := mem_nhdsSet_iff_exists.1 hs
  refine ⟨subImage (⟨interior W, isOpen_interior⟩ ⊔ Opens.comap φ.map.toContinuousMap ⟨O, hO⟩), ?_,
    ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨i y, ?_, rfl⟩
    by_cases h : i y ∈ interior W
    · exact .inl h
    · exact .inr (hTO ⟨y, h, rfl⟩)
  · filter_upwards [ht] with q hq z ⟨z', hz, e⟩ hzq
    obtain rfl := Subtype.ext e
    exact hz.elim (fun h => interior_subset h) fun h =>
      (disjoint_left.1 hst (hOs h) (hzq ▸ hq)).elim

/-- The sides of an object are given by the difference of the time to that of a point of the
core. -/
theorem eventually_mem_side (Y : LineObject S) (y : range Y.incl) : ∀ᶠ z in 𝓝 y.1,
    (z ∈ Y.plus ↔ 0 < (sideSign Y y : ℤ) * timeSub Y.toLineFamily y.1 z) ∧
      (z ∈ Y.minus ↔ (sideSign Y y : ℤ) * timeSub Y.toLineFamily y.1 z < 0) := by
  have hy := mem_nearChart Y.toLineFamily y.1
  have h₀ : ((nearChart Y.toLineFamily y.1).position Y.proj ⟨y.1, hy⟩).2 = 0 := by
    obtain ⟨_, y, rfl⟩ := y
    exact Y.evalAt_time (nearChart_mem _ _) hy
  filter_upwards [eventually_mem_side_iff Y y (nearChart_mem Y.toLineFamily y.1) hy,
    (nearChart Y.toLineFamily y.1).domain.2.mem_nhds hy] with z hz hz'
  rw [timeSub_eq hz', h₀, sub_zero]
  exact hz hz'

section Outer

variable {Y : LineObject S} {Z : LineFamily S} {φ : LocalHom Y.total Z.total}
  (hφ : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ) {U : Opens Y.total.space}

include hφ

/-- An isometry maps a side of an object to the points of positive or to those of negative time. -/
theorem eventually_mem_iff_map {σ : ℤˣ} {y : φ.domain} (hU : ∀ᶠ z in 𝓝 y.1,
    (z ∈ U ↔ (σ : ℤ) * timeSub Y.toLineFamily y.1 z < 0)) : ∀ᶠ z in 𝓝 y,
      Z.proj (φ.map z) = Z.proj (φ.map y) →
        (z.1 ∈ U ↔ (σ : ℤ) * timeSub Z (φ.map y) (φ.map z) < 0) := by
  filter_upwards [eventually_timeSub_map hφ y, continuous_subtype_val.continuousAt.eventually hU]
    with z h₁ h₂ h
  rw [h₁ ((hφ.proj_apply z).symm.trans (h.trans (hφ.proj_apply y)))]
  exact h₂

theorem eventually_mem_image {σ : ℤˣ} {y : φ.domain} (hU : ∀ᶠ z in 𝓝 y.1,
    (z ∈ U ↔ (σ : ℤ) * timeSub Y.toLineFamily y.1 z < 0)) {A : Set φ.domain} (hA : A ∈ 𝓝 y) :
      ∀ᶠ q in 𝓝 (φ.map y), Z.proj q = Z.proj (φ.map y) → (σ : ℤ) * timeSub Z (φ.map y) q < 0 →
        ∃ z ∈ A, z.1 ∈ U ∧ φ.map z = q := by
  refine hφ.isOpenMap.nhds_le y (eventually_map.2 ?_)
  filter_upwards [eventually_mem_iff_map hφ hU, hA] with z hz hzA hp hs
  exact ⟨z, hzA, (hz hp).2 hs, rfl⟩

theorem exists_nhds_core_side (h : range Y.incl ⊆ φ.domain) {σ : range Y.incl → ℤˣ}
    (hU : ∀ y : range Y.incl, ∀ᶠ z in 𝓝 y.1,
      (z ∈ U ↔ (σ y : ℤ) * timeSub Y.toLineFamily y.1 z < 0)) (x : Z.total.space) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ ∀ᶠ q in 𝓝 x, Z.proj q = Z.proj x →
      q ∈ φ.image (V ∩ U) →
        ∃ y : range Y.incl, φ.map ⟨y, h y.2⟩ = x ∧ (σ y : ℤ) * timeSub Z x q < 0 := by
  obtain ⟨V, hV, hq⟩ := exists_nhds_core Y hφ h (x := x) (W := {z | ∃ y : range Y.incl,
    φ.map ⟨y, h y.2⟩ = x ∧ (Z.proj (φ.map z) = Z.proj x → z.1 ∈ U →
      (σ y : ℤ) * timeSub Z x (φ.map z) < 0)}) fun y hy hx => by
    subst hx
    filter_upwards [eventually_mem_iff_map hφ (y := y) (hU ⟨y.1, hy⟩)] with z hz
    exact ⟨⟨y.1, hy⟩, rfl, fun hp hz' => (hz hp).1 hz'⟩
  refine ⟨V, hV, ?_⟩
  filter_upwards [hq] with q hq hp
  rintro ⟨z, hz, rfl⟩
  obtain ⟨y, hy, h⟩ := hq z hz.1 rfl
  exact ⟨y, hy, h hp hz.2⟩

end Outer

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

/-- The points of a fibre of the core that are ends of a given sign. -/
def endPoints (s : S.space) (η : ℤˣ) : Set {x : B.core // B.family.proj x.1 = s} :=
  {x | ∃ e : End B s, e.point = x ∧ e.sign = η}

theorem eventually_mem_plus (y : range Y₀.incl) : ∀ᶠ z in 𝓝 y.1, (z ∈ Y₀.plus ↔
    ((-sideSign Y₀ y : ℤˣ) : ℤ) * timeSub Y₀.toLineFamily y.1 z < 0) :=
  (eventually_mem_side Y₀ y).mono fun _ hz => hz.1.trans (by simp)

theorem eventually_mem_minus (y : range Y₁.incl) : ∀ᶠ z in 𝓝 y.1, (z ∈ Y₁.minus ↔
    ((sideSign Y₁ y : ℤˣ) : ℤ) * timeSub Y₁.toLineFamily y.1 z < 0) :=
  (eventually_mem_side Y₁ y).mono fun _ hz => hz.2

/-- Near an end the core is, on each fibre, a half line. -/
theorem eventually_mem_core_iff {s : S.space} (x : {x : B.core // B.family.proj x.1 = s}) :
    ∀ᶠ q in 𝓝 x.1.1, B.family.proj q = s →
      (q ∈ B.core ↔ ∀ η, x ∈ endPoints B s η → 0 ≤ ((η : ℤ) : ℝ) * timeSub B.family x.1.1 q) := by
  have h₁ (η : ℤˣ) : ∀ᶠ q in 𝓝 x.1.1, B.family.proj q = s → q ∈ B.core → x ∈ endPoints B s η →
      0 ≤ ((η : ℤ) : ℝ) * timeSub B.family x.1.1 q := by
    by_cases hη : x ∈ endPoints B s η
    · obtain ⟨e, rfl, rfl⟩ := hη
      have hs := e.point.2
      rcases e with y | y
      · filter_upwards [eventually_mem_image B.isIsometry_source
          (y := ⟨y.1.1, B.core_subset_source y.1.2⟩) (eventually_mem_plus y.1) univ_mem]
          with q hq hp hc _
        by_contra hn
        obtain ⟨z, -, hz, rfl⟩ := hq (hp.trans hs.symm) (not_le.1 hn)
        exact hc (.inl ⟨z, hz, rfl⟩)
      · filter_upwards [eventually_mem_image B.isIsometry_target
          (y := ⟨y.1.1, B.core_subset_target y.1.2⟩) (eventually_mem_minus y.1) univ_mem]
          with q hq hp hc _
        by_contra hn
        obtain ⟨z, -, hz, rfl⟩ := hq (hp.trans hs.symm) (not_le.1 hn)
        exact hc (.inr ⟨z, hz, rfl⟩)
    · exact .of_forall fun _ _ _ h => (hη h).elim
  obtain ⟨V₀, hV₀, h₂⟩ := exists_nhds_core_side B.isIsometry_source B.core_subset_source
    eventually_mem_plus x.1.1
  obtain ⟨V₁, hV₁, h₃⟩ := exists_nhds_core_side B.isIsometry_target B.core_subset_target
    eventually_mem_minus x.1.1
  filter_upwards [eventually_all.2 h₁, h₂, h₃,
    mem_interior_iff_mem_nhds.1 (B.isThickening V₀ V₁ hV₀ hV₁ x.1.2)] with q h₁ h₂ h₃ h₄ hp
  refine ⟨fun hq η => h₁ η hp hq, fun hq => ?_⟩
  rcases h₄ with (h₄ | h₄) | h₄
  · exact h₄
  · obtain ⟨y, hy, h⟩ := h₂ (hp.trans x.2.symm) h₄
    exact (h.not_ge (hq _ ⟨.inl ⟨y, (B.proj_incoming y).symm.trans
      ((congrArg B.family.proj hy).trans x.2)⟩, Subtype.ext (Subtype.ext hy), rfl⟩)).elim
  · obtain ⟨y, hy, h⟩ := h₃ (hp.trans x.2.symm) h₄
    exact (h.not_ge (hq _ ⟨.inr ⟨y, (B.proj_outgoing y).symm.trans
      ((congrArg B.family.proj hy).trans x.2)⟩, Subtype.ext (Subtype.ext hy), rfl⟩)).elim

/-- The time on a fibre of the core of a bordism. -/
def fibreClock (s : S.space) : Clock (endPoints B s) where
  time x y := timeSub B.family x.1.1 y.1.1
  time_add x := by
    have hι : Continuous fun x : {x : B.core // B.family.proj x.1 = s} => x.1.1 := by fun_prop
    filter_upwards [hι.continuousAt.eventually (timeSub_add (Y := B.family) x.1.1)] with y hy
    filter_upwards [hι.continuousAt.eventually hy] with z hz
    exact hz (z.2.trans y.2.symm)
  exists_curve x N hN := by
    classical
    have hι : IsInducing fun x : {x : B.core // B.family.proj x.1 = s} => x.1.1 :=
      IsInducing.subtypeVal.comp .subtypeVal
    rw [hι.nhds_eq_comap] at hN
    obtain ⟨N', hN', hNN'⟩ := hN
    obtain ⟨r, hr, g, hg, hgt, hgx⟩ := exists_timeCurve B.family x.1.1
      (P := fun q => q ∈ N' ∧ (B.family.proj q = s → (q ∈ B.core ↔ ∀ η, x ∈ endPoints B s η →
        0 ≤ ((η : ℤ) : ℝ) * timeSub B.family x.1.1 q)))
          (.and hN' (eventually_mem_core_iff B x))
    have key (t : ℝ) : ∃ y : {x : B.core // B.family.proj x.1 = s},
        t ∈ timesNear (endPoints B s) x r → y.1.1 = g t := by
      by_cases ht : t ∈ timesNear (endPoints B s) x r
      · obtain ⟨h₁, h₂, h₃⟩ := hgt t ht.1
        exact ⟨⟨⟨g t, (h₁.2 (h₂.trans x.2)).2 (h₃.symm ▸ ht.2)⟩, h₂.trans x.2⟩, fun _ => rfl⟩
      · exact ⟨x, fun h => (ht h).elim⟩
    choose q hq using key
    refine ⟨r, hr, q, hι.continuousOn_iff.2 ((hg.mono fun t ht => ht.1).congr hq), fun t ht =>
      ⟨hNN' (mem_preimage.2 (hq t ht ▸ (hgt t ht.1).1.1)), hq t ht ▸ (hgt t ht.1).2.2⟩, ?_⟩
    · filter_upwards [hι.continuous.continuousAt.eventually hgx,
        hι.continuous.continuousAt.eventually (eventually_mem_core_iff B x)] with y h₁ h₂
      obtain ⟨h₃, h₄⟩ := h₁ (y.2.trans x.2.symm)
      have h : timeSub B.family x.1.1 y.1.1 ∈ timesNear (endPoints B s) x r :=
        ⟨h₃.le, (h₂ y.2).1 y.1.2⟩
      exact ⟨h, h₃, Subtype.ext (Subtype.ext ((hq _ h).trans h₄))⟩

variable {B} {s : S.space}

/-- There is at most one end of a given sign at a point. -/
theorem End.eq_of_sign_eq {e e' : End B s} (h : e.point = e'.point) (hs : e.sign = e'.sign) :
    e = e' := by
  have h₀ (y : {y : range Y₀.incl // Y₀.proj y.1 = s}) {A}
      (hA : A ∈ 𝓝 (⟨y.1.1, B.core_subset_source y.1.2⟩ : B.source.domain)) :=
    eventually_mem_image B.isIsometry_source (y := ⟨y.1.1, B.core_subset_source y.1.2⟩)
      (eventually_mem_plus y.1) hA
  have hm (y : {y : range Y₀.incl // Y₀.proj y.1 = s}) (y' : {y : range Y₁.incl // Y₁.proj y.1 = s})
      (h : End.point (B := B) (.inl y) = End.point (B := B) (.inr y'))
      (hs : End.sign (B := B) (.inl y) = End.sign (B := B) (.inr y')) : False := by
    have h₁ := eventually_mem_image B.isIsometry_target
      (y := ⟨y'.1.1, B.core_subset_target y'.1.2⟩) (eventually_mem_minus y'.1) univ_mem
    have hx : B.target.map ⟨y'.1.1, B.core_subset_target y'.1.2⟩ =
      B.source.map ⟨y.1.1, B.core_subset_source y.1.2⟩ := congrArg (fun x => x.1.1) h.symm
    have hs' : sideSign Y₁ y'.1 = -sideSign Y₀ y.1 := hs.symm
    rw [hx, hs'] at h₁
    obtain ⟨q, ⟨h₂, h₃⟩, hp, ht⟩ := exists_timeSub_neg B.family _ ((h₀ y univ_mem).and h₁) _
    obtain ⟨z, -, hz, hzq⟩ := h₂ hp ht
    obtain ⟨z', -, hz', hzq'⟩ := h₃ hp ht
    exact disjoint_left.1 B.disjoint_source ⟨z, hz, hzq⟩ ⟨z', .inl hz', hzq'⟩
  rcases e with y | y <;> rcases e' with y' | y'
  · by_contra hne
    obtain ⟨A, A', hA, hA', hy, hy', hAA'⟩ := t2_separation (X := B.source.domain)
      (x := ⟨y.1.1, B.core_subset_source y.1.2⟩) (y := ⟨y'.1.1, B.core_subset_source y'.1.2⟩)
        fun h => hne (congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))))
    have h₁ := h₀ y' (hA'.mem_nhds hy')
    have hx : B.source.map ⟨y'.1.1, B.core_subset_source y'.1.2⟩ =
      B.source.map ⟨y.1.1, B.core_subset_source y.1.2⟩ := congrArg (fun x => x.1.1) h.symm
    have hs' : -sideSign Y₀ y'.1 = -sideSign Y₀ y.1 := hs.symm
    rw [hx, hs'] at h₁
    obtain ⟨q, ⟨h₂, h₃⟩, hp, ht⟩ :=
      exists_timeSub_neg B.family _ ((h₀ y (hA.mem_nhds hy)).and h₁) _
    obtain ⟨z, hzA, hz, hzq⟩ := h₂ hp ht
    obtain ⟨z', hzA', hz', hzq'⟩ := h₃ hp ht
    exact disjoint_left.1 hAA' hzA (B.injOn_source hz hz' (hzq.trans hzq'.symm) ▸ hzA')
  · exact (hm _ _ h hs).elim
  · exact (hm _ _ h.symm hs.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (B.injective_outgoing (congrArg Subtype.val h)))

end FurtherNotions

end
