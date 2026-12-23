import Canon.Lemmas.FurtherTheory.StolzTeichner.FibreComponents

/-!
# Transport of the components of fibres

The components of the fibres of a proper map whose fibres are connected locally form a local system.

## Main definitions

* `FurtherTheory.FibreComponents p s`: the components of the fibre of `p` over `s`.
* `FurtherTheory.IsNear x y`: the component `y` of a fibre near that of `x` is the transport of `x`.

## Main results

* `FurtherTheory.eventually_existsUnique_isNear`: the transport is a bijection near each point.
* `FurtherTheory.eventually_isNear_trans`: it composes.
* `FurtherTheory.eventually_isNear_mapFibre`: continuous maps commute with it.
-/

open TopologicalSpace Set Filter Topology

namespace FurtherTheory

variable {X' X S' S : Type*} [TopologicalSpace X'] [TopologicalSpace X] {p' : X' → S'} {p : X → S}

/-- The components of the fibre over a point. -/
abbrev FibreComponents (p : X → S) (s : S) : Type _ := ConnectedComponents (p ⁻¹' {s})

/-- The component of a point in its fibre. -/
def fibreComponent {s : S} (x : X) (h : p x = s) : FibreComponents p s :=
  ConnectedComponents.mk (⟨x, h⟩ : p ⁻¹' {s})

theorem exists_fibreComponent_eq {s : S} (c : FibreComponents p s) :
    ∃ x, ∃ h : p x = s, fibreComponent x h = c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x.1, x.2, rfl⟩

/-- A continuous map over a map of the bases maps the components of the fibres. -/
def mapFibre {F : X' → X} {f : S' → S} (hF : Continuous F) (h : ∀ x, p (F x) = f (p' x)) (t : S') :
    FibreComponents p' t → FibreComponents p (f t) :=
  Continuous.connectedComponentsMap (f := fun x : p' ⁻¹' {t} =>
    (⟨F x, (h x).trans (congrArg f x.2)⟩ : p ⁻¹' {f t}))
    ((hF.comp continuous_subtype_val).subtype_mk _)

theorem mapFibre_fibreComponent {F : X' → X} {f : S' → S} (hF : Continuous F)
    (h : ∀ x, p (F x) = f (p' x)) {t : S'} (x : X') (hx : p' x = t) :
    mapFibre hF h t (fibreComponent x hx) =
      fibreComponent (F x) ((h x).trans (congrArg f hx)) :=
  rfl

/-- The function `g` is constant near each point of the fibre over `s`. -/
def IsConstantNear {T : Type*} (p : X → S) (g : X → T) (s : S) : Prop :=
  ∀ x, p x = s → ∀ᶠ y in 𝓝 x, g y = g x

theorem IsConstantNear.eq {T : Type*} {g : X → T} {s : S} (hg : IsConstantNear p g s) {x y : X}
    {hx : p x = s} {hy : p y = s} (h : fibreComponent x hx = fibreComponent y hy) : g x = g y := by
  have hg' : IsLocallyConstant fun z : p ⁻¹' {s} => g z.1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      continuous_subtype_val.continuousAt.eventually (hg z.1 z.2)
  exact hg'.apply_eq_of_isPreconnected (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    isPreconnected_connectedComponent (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent

/-- The values of the function `κ`, which are the numbers below `n`, tell the components of the
fibre over `t` apart. -/
def Classifies (p : X → S) (κ : X → ℕ) (n : ℕ) (t : S) : Prop :=
  IsConstantNear p κ t ∧ (∀ x, p x = t → κ x < n) ∧ ∀ k < n, IsConnected {x | p x = t ∧ κ x = k}

theorem Classifies.eq_iff {κ : X → ℕ} {n : ℕ} {t : S} (h : Classifies p κ n t) {x y : X}
    {hx : p x = t} {hy : p y = t} : fibreComponent x hx = fibreComponent y hy ↔ κ x = κ y := by
  refine ⟨h.1.eq, fun e => ConnectedComponents.coe_eq_coe'.2 ?_⟩
  have hc : IsPreconnected (((↑) : p ⁻¹' {t} → X) ⁻¹' {z | p z = t ∧ κ z = κ y}) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun z hz => hz.1]
    exact (h.2.2 _ (h.2.1 y hy)).isPreconnected
  exact hc.subset_connectedComponent ⟨hy, rfl⟩ ⟨hx, e⟩

variable [TopologicalSpace S'] [TopologicalSpace S]

theorem IsFibrewiseConnected.exists_classifies [T2Space X] (h : IsFibrewiseConnected p)
    (hp : IsProperMap p) (s : S) : ∃ κ n, ∀ᶠ t in 𝓝 s, Classifies p κ n t := by
  classical
  obtain ⟨V, hs, n, κ, hκ⟩ := h.exists_locallyConstant hp s
  let κ' (x : X) : ℕ := if hx : p x ∈ V then κ ⟨x, hx⟩ else 0
  have e (x : p ⁻¹' V) : κ' x.1 = κ x := dif_pos x.2
  refine ⟨κ', n, ?_⟩
  filter_upwards [V.2.mem_nhds hs] with t ht
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun k hk => ?_⟩
  · subst hx
    rw [← (V.2.preimage hp.continuous).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, ht⟩,
      eventually_map]
    filter_upwards [κ.isLocallyConstant.eventually_eq ⟨x, ht⟩] with y hy
    exact (e y).trans ((congrArg Fin.val hy).trans (e ⟨x, ht⟩).symm)
  · subst hx
    exact (e ⟨x, ht⟩).trans_lt (κ _).2
  · refine (congrArg IsConnected (ext fun x => ?_)).mp
      ((hκ t ht ⟨k, hk⟩).image _ continuous_subtype_val.continuousOn)
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨hy, (e y).trans (congrArg Fin.val hy')⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨⟨x, ht⟩, ⟨rfl, Fin.ext ((e ⟨x, ht⟩).symm.trans hx)⟩, rfl⟩

/-- A function, chosen for the point `s`, that tells the components of the fibres near `s` apart. -/
noncomputable def classify (p : X → S) (s : S) : X → ℕ :=
  Classical.epsilon fun κ => ∃ n, ∀ᶠ t in 𝓝 s, Classifies p κ n t

theorem IsFibrewiseConnected.exists_classify [T2Space X] (h : IsFibrewiseConnected p)
    (hp : IsProperMap p) (s : S) : ∃ n, ∀ᶠ t in 𝓝 s, Classifies p (classify p s) n t :=
  Classical.epsilon_spec (p := fun κ => ∃ n, ∀ᶠ t in 𝓝 s, Classifies p κ n t)
    (h.exists_classifies hp s)

/-- The component `y` of a fibre near that of the component `x` is the transport of `x`: a fixed
function, chosen for the fibre of `x`, whose values tell the components of the fibres near it apart,
has the same value on `x` and on `y`. -/
def IsNear {s t : S} (x : FibreComponents p s) (y : FibreComponents p t) : Prop :=
  ∃ a b, ∃ (ha : p a = s) (hb : p b = t), fibreComponent a ha = x ∧ fibreComponent b hb = y ∧
    classify p s a = classify p s b

theorem Classifies.isNear_iff {s t : S} {n m : ℕ} (hs : Classifies p (classify p s) n s)
    (ht : Classifies p (classify p s) m t) {a b : X} {ha : p a = s} {hb : p b = t} :
    IsNear (fibreComponent a ha) (fibreComponent b hb) ↔ classify p s a = classify p s b := by
  refine ⟨?_, fun e => ⟨a, b, ha, hb, rfl, rfl, e⟩⟩
  rintro ⟨a', b', ha', hb', e₁, e₂, e⟩
  rw [← hs.eq_iff.1 e₁, e, ht.eq_iff.1 e₂]

variable [T2Space X]

theorem finite_fibreComponents (h : IsFibrewiseConnected p) (hp : IsProperMap p) (s : S) :
    Finite (FibreComponents p s) := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s
  have hs := hn.self_of_nhds
  refine Finite.of_surjective (α := Fin n)
    (fun k => fibreComponent _ (hs.2.2 k k.2).nonempty.some_mem.1) fun c => ?_
  obtain ⟨x, hx, rfl⟩ := exists_fibreComponent_eq c
  exact ⟨⟨_, hs.2.1 x hx⟩, hs.eq_iff.2 (hs.2.2 _ (hs.2.1 x hx)).nonempty.some_mem.2⟩

/-- Near each point the transport is a bijection of the components. -/
theorem eventually_existsUnique_isNear (h : IsFibrewiseConnected p) (hp : IsProperMap p) (s : S) :
    ∀ᶠ t in 𝓝 s, (∀ x : FibreComponents p s, ∃! y : FibreComponents p t, IsNear x y) ∧
      ∀ y : FibreComponents p t, ∃! x : FibreComponents p s, IsNear x y := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s
  have hs := hn.self_of_nhds
  filter_upwards [hn] with t ht
  constructor
  · intro x
    obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
    obtain ⟨b, hb, e⟩ := (ht.2.2 _ (hs.2.1 a ha)).nonempty
    refine ⟨fibreComponent b hb, (hs.isNear_iff ht).2 e.symm, fun y hy => ?_⟩
    obtain ⟨b', hb', rfl⟩ := exists_fibreComponent_eq y
    exact ht.eq_iff.2 (((hs.isNear_iff ht).1 hy).symm.trans e.symm)
  · intro y
    obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq y
    obtain ⟨a, ha, e⟩ := (hs.2.2 _ (ht.2.1 b hb)).nonempty
    refine ⟨fibreComponent a ha, (hs.isNear_iff ht).2 e, fun x hx => ?_⟩
    obtain ⟨a', ha', rfl⟩ := exists_fibreComponent_eq x
    exact hs.eq_iff.2 (((hs.isNear_iff ht).1 hx).trans e.symm)

theorem isNear_self (h : IsFibrewiseConnected p) (hp : IsProperMap p) {s : S}
    {x y : FibreComponents p s} : IsNear x y ↔ x = y := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s
  have hs := hn.self_of_nhds
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq y
  exact (hs.isNear_iff hs).trans hs.eq_iff.symm

/-- Functions that are constant near the points of a fibre have the same value on a component and on
its transport. -/
theorem IsConstantNear.eventually_eq_of_isNear (h : IsFibrewiseConnected p) (hp : IsProperMap p)
    {T : Type*} {g : X → T} {s : S} (hg : IsConstantNear p g s) : ∀ᶠ t in 𝓝 s, ∀ x y (hx : p x = s)
      (hy : p y = t), IsNear (fibreComponent x hx) (fibreComponent y hy) → g x = g y := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s
  have hs := hn.self_of_nhds
  have key := hp.isClosedMap.eventually_nhds_fiber s
    (p := fun y => ∃ z, p z = s ∧ classify p s y = classify p s z ∧ g y = g z) fun x hx => by
      filter_upwards [hs.1 x hx, hg x hx] with y h₁ h₂
      exact ⟨x, hx, h₁, h₂⟩
  filter_upwards [hn, key] with t ht hk x y hx hy e
  obtain ⟨z, hz, e₁, e₂⟩ := hk y hy
  exact (hg.eq (hs.eq_iff (hx := hx) (hy := hz).2 (((hs.isNear_iff ht).1 e).trans e₁))).trans
    e₂.symm

theorem eventually_isNear_trans (h : IsFibrewiseConnected p) (hp : IsProperMap p) (s : S) :
    ∀ᶠ t in 𝓝 s, ∀ᶠ u in 𝓝 t, ∀ (x : FibreComponents p s) (y : FibreComponents p t)
      (z : FibreComponents p u), IsNear x y → IsNear y z → IsNear x z := by
  obtain ⟨n, hn⟩ := h.exists_classify hp s
  have hs := hn.self_of_nhds
  filter_upwards [hn.eventually_nhds] with t ht
  filter_upwards [ht, ht.self_of_nhds.1.eventually_eq_of_isNear h hp] with u hu hk x y z hxy hyz
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq y
  obtain ⟨c, hc, rfl⟩ := exists_fibreComponent_eq z
  exact (hs.isNear_iff hu).2 (((hs.isNear_iff ht.self_of_nhds).1 hxy).trans (hk b c hb hc hyz))

/-- Locally constant functions have the same value on a component and on its transport. -/
theorem eventually_eq_of_isNear (h : IsFibrewiseConnected p) (hp : IsProperMap p) {T : Type*}
    {g : X → T} (hg : IsLocallyConstant g) (s : S) : ∀ᶠ t in 𝓝 s, ∀ x y (hx : p x = s)
      (hy : p y = t), IsNear (fibreComponent x hx) (fibreComponent y hy) → g x = g y :=
  IsConstantNear.eventually_eq_of_isNear h hp fun x _ => hg.eventually_eq x

/-- Continuous maps commute with the transport. -/
theorem eventually_isNear_mapFibre (h' : IsFibrewiseConnected p') (hp' : IsProperMap p')
    [T2Space X'] (h : IsFibrewiseConnected p) (hp : IsProperMap p) {F : X' → X} {f : S' → S}
    (hF : Continuous F) (hf : Continuous f) (hFf : ∀ x, p (F x) = f (p' x)) (t : S') :
    ∀ᶠ t' in 𝓝 t, ∀ (x : FibreComponents p' t) (y : FibreComponents p' t'), IsNear x y →
      IsNear (mapFibre hF hFf t x) (mapFibre hF hFf t' y) := by
  obtain ⟨n, hn⟩ := h.exists_classify hp (f t)
  have hs := hn.self_of_nhds
  have hg : IsConstantNear p' (classify p (f t) ∘ F) t := fun x hx =>
    hF.continuousAt.eventually (hs.1 (F x) ((hFf x).trans (congrArg f hx)))
  filter_upwards [hf.continuousAt.eventually hn, hg.eventually_eq_of_isNear h' hp']
    with t' ht hk x y hxy
  obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq x
  obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq y
  exact (hs.isNear_iff ht).2 (hk a b ha hb hxy)

end FurtherTheory
