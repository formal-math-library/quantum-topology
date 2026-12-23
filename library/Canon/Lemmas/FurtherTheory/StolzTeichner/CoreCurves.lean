import Canon.Lemmas.FurtherTheory.StolzTeichner.HalfPlane
import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitSpeed

/-!
# Curves through the core of a collar

The core of a collar over a point consists of finitely many closed curves of unit speed that have
the positive side on their left.

## Main results

* `FurtherTheory.Collar.exists_closedCurves`
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace FurtherTheory

open CSManifold

/-- An open embedding of an open subset, as a partial homeomorphism. -/
theorem exists_openPartialHomeomorph_opens {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {U : Opens X} {f : U → Z} (hf : IsOpenEmbedding f) (x : U) :
    ∃ e : OpenPartialHomeomorph X Z, e.source = U ∧ ∀ x : U, e x = f x := by
  have : Nonempty U := ⟨x⟩
  let i := U.openPartialHomeomorphSubtypeCoe this
  refine ⟨i.symm.trans (hf.toOpenPartialHomeomorph f), by simp [i], fun x => ?_⟩
  exact congrArg f (i.left_inv (mem_univ x))

variable {S : CSManifold.{0}}

/-- Over a point the coordinates `z` of two charts differ by an affine map. -/
theorem PlaneIsometry.Sends.exists_eq_add [Subsingleton S.space] {M : CSManifold.{0}}
    {p : Hom M S} {c c' : PlaneChart M} {V : Opens S.space} {g : PlaneIsometry S V}
    {W : Opens M.space} {hW : W ≤ c.domain} {hW' : W ≤ c'.domain}
    {hV : W ≤ Opens.comap p.toContinuousMap V}
    (e : g.Sends p hV (c.coords.restrict hW) (c'.coords.restrict hW')) {y : M.space} (hy : y ∈ W)
    {v : ℂ} (hv : S.HasValue (g.spin : S.functions V) (p y) v) :
    ∃ α, ∀ x ∈ W, ∀ w w', M.HasValue c.coords.z x w → M.HasValue c'.coords.z x w' →
      w' = α + v ^ 2 * w := by
  obtain ⟨α, hα⟩ := exists_hasValue (show p y ∈ V from hV hy) g.shift.z
  refine ⟨α, fun x hx w w' hw hw' => ?_⟩
  have hp : p x = p y := Subsingleton.elim _ _
  exact (hw'.restrict hW' hx).unique hx (e.hasValue hx (hp ▸ hα) (hp ▸ hv) (hw.restrict hW hx))

/-- At the point `y` of the core the positive side of the collar lies to the left of the direction
in which `ε x` grows in the chart `c`. -/
def Collar.HasSign (Y : Collar S) (c : PlaneChart Y.total) (y : Y.core.space) (ε : ℝ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ᶠ x in 𝓝 (Y.incl y), x ∈ Y.plus → ∃ w, Y.total.HasValue c.coords.z x w ∧
    0 < ε * w.im

namespace Collar

variable (Y : Collar S) {c c' : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas)
  {y : Y.core.space}

include hc

theorem exists_hasValue_core (hy : Y.incl y ∈ c.domain) :
    ∃ r : ℝ, Y.total.HasValue c.coords.z (Y.incl y) r := by
  obtain ⟨w, hw⟩ := exists_hasValue hy c.coords.z
  have h := Y.im_position hc hy
  rw [c.position_eq _ hw] at h
  exact ⟨w.re, by rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl h.symm]⟩

theorem exists_hasSign (hy : Y.incl y ∈ c.domain) : ∃ ε, ∀ᶠ x in 𝓝 y, Y.HasSign c x ε := by
  obtain ⟨σ, hσ, h⟩ := Y.exists_sign ⟨y, rfl⟩ hc hy
  refine ⟨σ, ?_⟩
  filter_upwards [Y.incl.toContinuousMap.continuous.continuousAt.eventually
    (h.and (c.domain.2.mem_nhds hy)).eventually_nhds] with x hx
  refine ⟨hσ, hx.mono fun x hx hxp => ?_⟩
  obtain ⟨w, hw⟩ := exists_hasValue hx.2 c.coords.z
  exact ⟨w, hw, (hx.1 w hw).1.1 hxp⟩

/-- Near each point of the core there are others with another coordinate. -/
theorem frequently_ne (hy : Y.incl y ∈ c.domain) (r : ℝ) :
    ∃ᶠ x in 𝓝 y, ∃ s : ℝ, s ≠ r ∧ Y.total.HasValue c.coords.z (Y.incl x) s := fun h => by
  have hf := (isOpenMap_snd.comp (Y.isOpenEmbedding_position hc).isOpenMap).image_mem_nhds
    (x := ⟨y, hy⟩) (continuous_subtype_val.continuousAt.preimage_mem_nhds h)
  refine infinite_of_mem_nhds _ hf ((finite_singleton r).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs⟩ := Y.exists_hasValue_core hc x.2
  have h : (c.position Y.proj ⟨Y.incl x, x.2⟩).2.re = s := by
    rw [c.position_eq _ hs, Complex.ofReal_re]
  exact h.trans (not_not.1 fun h => hx ⟨s, h, hs⟩)

include hc' in
/-- The positive side lies on the left of the same direction in all charts. -/
theorem spin_sq [Subsingleton S.space] {ε ε' : ℝ} (h : Y.HasSign c y ε)
    (h' : Y.HasSign c' y ε') {V : Opens S.space} {g : PlaneIsometry S V} {W : Opens Y.total.space}
    {hW : W ≤ c.domain} {hW' : W ≤ c'.domain} {hV : W ≤ Opens.comap Y.proj.toContinuousMap V}
    (hy : Y.incl y ∈ W)
    (e : g.Sends Y.proj hV (c.coords.restrict hW) (c'.coords.restrict hW')) {v : ℂ}
    (hv : S.HasValue (g.spin : S.functions V) (Y.proj (Y.incl y)) v) : v ^ 2 = ε * ε' := by
  have hyV : Y.proj (Y.incl y) ∈ V := hV hy
  obtain ⟨α, hα⟩ := e.exists_eq_add hy hv
  obtain ⟨r, hr⟩ := Y.exists_hasValue_core hc (hW hy)
  obtain ⟨r', hr'⟩ := Y.exists_hasValue_core hc' (hW' hy)
  obtain ⟨x, ⟨s, hsr, hs⟩, hx⟩ := ((Y.frequently_ne hc (hW hy) r).and_eventually
    ((W.2.preimage Y.incl.toContinuousMap.continuous).mem_nhds hy)).exists
  obtain ⟨s', hs'⟩ := Y.exists_hasValue_core hc' (hW' hx)
  have h₁ := hα _ hy _ _ hr hr'
  have h₂ := hα _ hx _ _ hs hs'
  have hb : v ^ 2 = ((s' - r') / (s - r) : ℝ) := by
    push_cast
    rw [eq_div_iff (by rwa [sub_ne_zero, Complex.ofReal_inj.ne]), h₁, h₂]
    ring
  obtain ⟨v', hv', hv''⟩ := g.norm_spin _ hyV
  obtain rfl := hv.unique hyV hv''
  have hb' : |(s' - r') / (s - r)| = 1 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hb, norm_pow, hv', one_pow]
  generalize (s' - r') / (s - r) = b at hb hb'
  have hcl := (Y.core_subset_closure ⟨y, rfl⟩).1
  rw [mem_closure_iff_frequently] at hcl
  obtain ⟨z, hzp, ⟨hz₀, hz₀'⟩, hzW⟩ :=
    (hcl.and_eventually ((h.2.and h'.2).and (W.2.mem_nhds hy))).exists
  obtain ⟨w, hw, hw₀⟩ := hz₀ hzp
  obtain ⟨w', hw', hw₀'⟩ := hz₀' hzp
  have h₃ : w'.im = b * w.im := by
    rw [hα _ hzW _ _ hw hw', eq_sub_of_add_eq h₁.symm, hb]
    simp
  rw [hb]
  rw [h₃] at hw₀'
  norm_cast
  rcases h.1 with rfl | rfl <;> rcases h'.1 with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hb' with rfl | rfl <;> linarith

/-- Near each point of its domain a chart gives a coordinate on the core that grows in the direction
that has the positive side on the left. -/
theorem exists_orientedChart [Subsingleton S.space] (hy : Y.incl y ∈ c.domain) :
    ∃ (ε : ℝ) (e : OpenPartialHomeomorph Y.core.space ℝ), y ∈ e.source ∧ ∀ x ∈ e.source,
      Y.HasSign c x ε ∧ Y.incl x ∈ c.domain ∧
        Y.total.HasValue c.coords.z (Y.incl x) ↑(ε * e x) := by
  obtain ⟨ε, h⟩ := Y.exists_hasSign hc hy
  obtain ⟨A, hA, hAo, hyA⟩ := mem_nhds_iff.1 (inter_mem h
    ((c.domain.2.preimage Y.incl.toContinuousMap.continuous).mem_nhds hy))
  have hε : ε * ε = 1 := by rcases (hA hyA).1.1 with rfl | rfl <;> norm_num
  let : Unique S.space := uniqueOfSubsingleton (Y.proj (Y.incl y))
  have hf : IsOpenEmbedding fun x : (⟨A, hAo⟩ : Opens Y.core.space) =>
      ε * (c.position Y.proj ⟨Y.incl x, (hA x.2).2⟩).2.re :=
    (Homeomorph.mulLeft₀ ε (left_ne_zero_of_mul_eq_one hε)).isOpenEmbedding.comp
      ((Homeomorph.uniqueProd S.space ℝ).isOpenEmbedding.comp ((Y.isOpenEmbedding_position hc).comp
        (Opens.isOpenEmbedding_of_le fun x hx => (hA hx).2)))
  obtain ⟨e, he, hef⟩ := exists_openPartialHomeomorph_opens hf ⟨y, hyA⟩
  refine ⟨ε, e, he.superset hyA, fun x hx => ?_⟩
  have hxA : x ∈ A := he.subset hx
  refine ⟨(hA hxA).1, (hA hxA).2, ?_⟩
  obtain ⟨r, hr⟩ := Y.exists_hasValue_core hc (hA hxA).2
  rw [hef ⟨x, hxA⟩, c.position_eq _ hr, Complex.ofReal_re, ← mul_assoc, hε, one_mul]
  exact hr

/-- The coordinates on the core that grow in the direction that has the positive side on the
left. -/
def orientedCharts : Set (OpenPartialHomeomorph Y.core.space ℝ) :=
  {e | ∃ c ∈ Y.atlas, ∃ ε, ∀ x ∈ e.source, Y.HasSign c x ε ∧ Y.incl x ∈ c.domain ∧
    Y.total.HasValue c.coords.z (Y.incl x) ↑(ε * e x)}

omit hc in
theorem differByTranslations [Subsingleton S.space] :
    DifferByTranslations fun e : Y.orientedCharts => e.1 := by
  rintro ⟨e, c, hc, ε, h⟩ ⟨e', c', hc', ε', h'⟩ y (hy : y ∈ e.source) (hy' : y ∈ e'.source)
  obtain ⟨V, g, W, hW, hW', hV, hyW, E⟩ := Y.isometricAt c hc c' hc' _ (h y hy).2.1 (h' y hy').2.1
  have hyV : Y.proj (Y.incl y) ∈ V := hV hyW
  obtain ⟨v, hv⟩ := exists_hasValue hyV (g.spin : S.functions V)
  obtain ⟨α, hα⟩ := E.exists_eq_add hyW hv
  rw [Y.spin_sq hc hc' (h y hy).1 (h' y hy').1 hyW E hv] at hα
  filter_upwards [e.open_source.mem_nhds hy, e'.open_source.mem_nhds hy',
    (W.2.preimage Y.incl.toContinuousMap.continuous).mem_nhds hyW] with x hx hx' hxW
  have h₁ := hα _ hyW _ _ (h y hy).2.2 (h' y hy').2.2
  have h₂ := hα _ hxW _ _ (h x hx).2.2 (h' x hx').2.2
  have h₃ : ε' * e' x - ε' * e' y = ε * ε' * (ε * e x) - ε * ε' * (ε * e y) := by
    rw [← Complex.ofReal_inj, Complex.ofReal_sub, h₁, h₂]
    push_cast
    ring
  change e' x - e x = e' y - e y
  rcases (h y hy).1.1 with rfl | rfl <;> rcases (h' y hy').1.1 with rfl | rfl <;> linarith

omit hc in
/-- The core of a collar over a point consists of finitely many closed curves of unit speed that
have the positive side on their left: in a chart they are `x = v + ε t`, with a sign `ε`. -/
theorem exists_closedCurves [Subsingleton S.space] : ∃ (k : ℕ) (ℓ : Fin k → ℝ)
    (γ : Fin k → ℝ → Y.core.space), (∀ i t, map (γ i) (𝓝 t) = 𝓝 (γ i t)) ∧
      (∀ i, 0 < ℓ i ∧ ∀ t, γ i (t + ℓ i) = γ i t) ∧
      BijOn (fun p : Fin k × ℝ => γ p.1 p.2) {p | p.2 ∈ Ico 0 (ℓ p.1)} univ ∧
        ∀ i t, ∀ c ∈ Y.atlas, Y.incl (γ i t) ∈ c.domain → ∃ ε v : ℝ, Y.HasSign c (γ i t) ε ∧
          ∀ᶠ r in 𝓝 t, Y.total.HasValue c.coords.z (Y.incl (γ i r)) ↑(v + ε * r) := by
  have : CompactSpace Y.core.space :=
    isCompact_univ_iff.1 (Y.isProperMap_core.isCompact_preimage isCompact_univ)
  have hX (y : Y.core.space) : ∃ e : Y.orientedCharts, y ∈ e.1.source := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
    obtain ⟨ε, e, he, h⟩ := Y.exists_orientedChart hc hy
    exact ⟨⟨e, c, hc, ε, h⟩, he⟩
  obtain ⟨k, ℓ, γ, h₁, h₂, h₃⟩ := Y.differByTranslations.exists_closedCurves hX
  refine ⟨k, ℓ, γ, fun i t => let ⟨e, he⟩ := hX (γ i t)
    map_nhds_eq_of_eventually he (h₃ i t e he), h₁, h₂, fun i t c hc hy => ?_⟩
  obtain ⟨ε, e, he, h⟩ := Y.exists_orientedChart hc hy
  refine ⟨ε, ε * (e (γ i t) - t), (h _ he).1, ?_⟩
  filter_upwards [h₃ i t ⟨e, c, hc, ε, h⟩ he] with r hr
  have hr' : e (γ i r) = e (γ i t) + (r - t) := hr.2
  have e' : ε * (e (γ i t) - t) + ε * r = ε * e (γ i r) := by rw [hr']; ring
  exact e' ▸ (h _ hr.1).2.2

end Collar

end FurtherTheory

end
