import Canon.Lemmas.FurtherTheory.StolzTeichner.Rigidity

/-!
# Transition isometries of families of super Euclidean surfaces

The charts of a family of super Euclidean surfaces differ near each point by an isometry of the
plane.  Small discs meet in connected parts of the fibres.  Hence each family has an atlas whose
charts differ by isometries over the whole images of their intersections in the parameters, with the
cocycle identity.

## Main results

* `FurtherTheory.EuclideanFamily.exists_isPreconnected_atlas`: the atlas of discs.
* `FurtherTheory.EuclideanFamily.exists_transitions`: its transition isometries.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherTheory

/-- Affine maps of `ℂ` that agree near a point are equal. -/
theorem eq_of_eventually_affine_eq {a u b v z : ℂ} (h : ∀ᶠ x in 𝓝 z, a + u * x = b + v * x) :
    a = b ∧ u = v := by
  obtain ⟨x, hx, hxz⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {z}ᶜ))).exists
  have h0 := h.self_of_nhds
  have huv : u = v := by
    have : (u - v) * (x - z) = 0 := by linear_combination hx - h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hxz))
  subst huv
  exact ⟨add_right_cancel h0, rfl⟩

/-- Let two charts with values in `S × ℂ` differ on the fibres, near each point, by an isometry of
`ℂ`.  If the image of the first contains the disc of three times the radius, then a disc of the
first chart meets a disc of the second one, of no larger radius, in a connected part of the
fibre. -/
theorem isPreconnected_inter_discs {M S : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace S] {p : M → S} {e e' : OpenPartialHomeomorph M (S × ℂ)}
    (he : ∀ x ∈ e.source, (e x).1 = p x) (he' : ∀ x ∈ e'.source, (e' x).1 = p x)
    (h : ∀ x ∈ e.source, x ∈ e'.source → ∃ a u : ℂ, ‖u‖ = 1 ∧
      ∀ᶠ y in 𝓝 x, p y = p x → (e y).2 = a + u * (e' y).2)
    {s : S} {w w' : ℂ} {r r' : ℝ} (hr : r' ≤ r)
    (hw : ∀ z ∈ Metric.ball w (3 * r), (s, z) ∈ e.target)
    (hw' : ∀ z ∈ Metric.ball w' r', (s, z) ∈ e'.target) :
    IsPreconnected {x | p x = s ∧ (x ∈ e.source ∧ (e x).2 ∈ Metric.ball w r) ∧
      x ∈ e'.source ∧ (e' x).2 ∈ Metric.ball w' r'} := by
  obtain h0 | ⟨q, rfl, ⟨hq, hqr⟩, hq', hqr'⟩ := eq_empty_or_nonempty {x | p x = s ∧
    (x ∈ e.source ∧ (e x).2 ∈ Metric.ball w r) ∧ x ∈ e'.source ∧ (e' x).2 ∈ Metric.ball w' r'}
  · rw [h0]
    exact isPreconnected_empty
  have hs : ∀ {x}, x ∈ e.source → p x = p q → e x = (p q, (e x).2) := fun hx hxq =>
    Prod.ext ((he _ hx).trans hxq) rfl
  have hs' : ∀ {x}, x ∈ e'.source → p x = p q → e' x = (p q, (e' x).2) := fun hx hxq =>
    Prod.ext ((he' _ hx).trans hxq) rfl
  have hc : ∀ z : ℂ, Tendsto (fun z => (p q, z)) (𝓝 z) (𝓝 (p q, z)) := fun z =>
    (Continuous.prodMk_right (p q)).continuousAt
  have ha : ∀ a u z : ℂ, Tendsto (fun z => a + u * z) (𝓝 z) (𝓝 (a + u * z)) := fun a u z =>
    (by fun_prop : Continuous fun z => a + u * z).continuousAt
  have hp' : ∀ {z}, (p q, z) ∈ e'.target → p (e'.symm (p q, z)) = p q := fun hz => by
    rw [← he' _ (e'.map_target hz), e'.right_inv hz]
  -- near a point of the fibre the charts differ by an isometry
  have key : ∀ {x}, x ∈ e.source → x ∈ e'.source → p x = p q → ∃ a u : ℂ, ‖u‖ = 1 ∧
      (e x).2 = a + u * (e' x).2 ∧
      ∀ᶠ z in 𝓝 (e' x).2, e.symm (p q, a + u * z) = e'.symm (p q, z) := by
    intro x hx hx' hxq
    obtain ⟨a, u, hu, hau⟩ := h x hx hx'
    refine ⟨a, u, hu, hau.self_of_nhds rfl, ?_⟩
    have ht : (p q, (e' x).2) ∈ e'.target := hs' hx' hxq ▸ e'.map_source hx'
    have hc' : Tendsto (fun z => e'.symm (p q, z)) (𝓝 (e' x).2) (𝓝 x) := by
      have := (e'.symm.continuousAt ht).tendsto.comp (hc _)
      rwa [← hs' hx' hxq, e'.left_inv hx'] at this
    filter_upwards [(hc _).eventually (e'.open_target.mem_nhds ht), hc'.eventually hau,
      hc'.eventually (e.open_source.mem_nhds hx)] with z hz hz' hz''
    have e1 := hz' ((hp' hz).trans hxq.symm)
    rw [e'.right_inv hz] at e1
    rw [← e1, ← hs hz'' (hp' hz), e.left_inv hz'']
  obtain ⟨a, u, hu, hau, hq0⟩ := key hq hq' rfl
  have hball : ∀ z ∈ Metric.ball w' r', a + u * z ∈ Metric.ball w (3 * r) := fun z hz => by
    rw [Metric.mem_ball] at hz hqr hqr' ⊢
    have h1 : dist (a + u * z) (e q).2 = dist z (e' q).2 := by
      rw [hau, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]
    linarith [dist_triangle (a + u * z) (e q).2 w, dist_triangle_right z (e' q).2 w']
  -- hence on the disc of the second chart they differ by one isometry
  have hsub : Metric.ball w' r' ⊆
      {z | ∀ᶠ z' in 𝓝 z, e.symm (p q, a + u * z') = e'.symm (p q, z')} := by
    refine (convex_ball w' r').isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨_, hqr', hq0⟩ ?_
    rintro z ⟨hz, hzr⟩
    have ht := hw _ (hball z hzr)
    have ht' := hw' z hzr
    have hf := mem_closure_iff_frequently.1 hz
    have heq : e.symm (p q, a + u * z) = e'.symm (p q, z) :=
      tendsto_nhds_unique_of_frequently_eq
        ((e.symm.continuousAt ht).tendsto.comp ((hc _).comp (ha a u z)))
        ((e'.symm.continuousAt ht').tendsto.comp (hc z)) (hf.mono fun _ h => h.self_of_nhds)
    obtain ⟨b, v, -, hbv, hq1⟩ := key (heq ▸ e.map_target ht) (e'.map_target ht') (hp' ht')
    rw [e'.right_inv ht'] at hbv hq1
    have ht₁ : (p q, b + v * z) ∈ e.target := by
      rw [← hbv, ← hs (heq ▸ e.map_target ht) (hp' ht')]
      exact e.map_source (heq ▸ e.map_target ht)
    obtain ⟨z₁, hz₁, hz₁', hz₂, hz₃⟩ := (hf.and_eventually (hq1.eventually_nhds.and
      ((((hc _).comp (ha a u z)).eventually (e.open_target.mem_nhds ht)).eventually_nhds.and
      (((hc _).comp (ha b v z)).eventually (e.open_target.mem_nhds ht₁)).eventually_nhds))).exists
    have hab : ∀ᶠ x in 𝓝 z₁, a + u * x = b + v * x := by
      filter_upwards [hz₁, hz₁', hz₂, hz₃] with x hx hx' h₂ h₃
      exact congrArg Prod.snd (e.symm.injOn h₂ h₃ (hx.trans hx'.symm))
    obtain ⟨rfl, rfl⟩ := eq_of_eventually_affine_eq hab
    exact hq1
  -- so the intersection is the image of the intersection of two discs
  have himage : {x | p x = p q ∧ (x ∈ e.source ∧ (e x).2 ∈ Metric.ball w r) ∧
      x ∈ e'.source ∧ (e' x).2 ∈ Metric.ball w' r'} =
      (fun z => e'.symm (p q, z)) '' (Metric.ball w' r' ∩ {z | a + u * z ∈ Metric.ball w r}) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨hxe, hxr⟩, hxe', hxr'⟩
      have h1 := (hsub hxr').self_of_nhds
      rw [← hs' hxe' hx, e'.left_inv hxe'] at h1
      refine ⟨(e' x).2, ⟨hxr', ?_⟩, by simp only [← hs' hxe' hx, e'.left_inv hxe']⟩
      have h2 := congrArg e h1
      rw [e.right_inv (hw _ (hball _ hxr'))] at h2
      change a + u * (e' x).2 ∈ Metric.ball w r
      rwa [show a + u * (e' x).2 = (e x).2 from congrArg Prod.snd h2]
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have h1 := (hsub hz).self_of_nhds
      have ht := hw _ (hball z hz)
      refine ⟨hp' (hw' z hz), ⟨mem_of_eq_of_mem h1.symm (e.map_target ht), ?_⟩,
        e'.map_target (hw' z hz), ?_⟩
      · simp only [← h1, e.right_inv ht]
        exact hz'
      · simp only [e'.right_inv (hw' z hz)]
        exact hz
  rw [himage]
  exact ((convex_ball w' r').inter (((convex_ball w r).translate_preimage_right
    a).linear_preimage (LinearMap.mulLeft ℝ u))).isPreconnected.image _
      fun z hz => ((e'.symm.continuousAt (hw' z hz.1)).comp (hc z)).continuousWithinAt

open CSManifold

variable {M S T : CSManifold.{0}} {p : Hom M S}

/-- Charts that are open embeddings remain so on smaller open sets. -/
theorem PlaneChart.IsOpenEmbedding.restrict {c : PlaneChart M} (hc : c.IsOpenEmbedding p)
    {U : Opens M.space} (hU : U ≤ c.domain) :
    PlaneChart.IsOpenEmbedding p ⟨U, c.coords.restrict hU⟩ := by
  refine ⟨c.position p '' {y | y.1 ∈ U},
    hc.isOpenEmbedding_position.isOpenMap _ (U.2.preimage continuous_subtype_val),
    fun y hy => ?_, fun T f m h => ?_⟩
  · obtain ⟨w, hw⟩ := exists_hasValue (hU hy) c.coords.z
    exact ⟨w, hw.restrict hU hy, ⟨y, hU hy⟩, hy, c.position_eq _ hw⟩
  · obtain ⟨k, hkU, ⟨-, hkp, hkm⟩, hu⟩ := hc.existsUnique_hom (U := U) (f := f) (m := m)
      fun t => by
        obtain ⟨w, hw, y, hy, hyw⟩ := h t
        obtain ⟨w', hw'⟩ := exists_hasValue y.2 c.coords.z
        rw [c.position_eq y hw', Prod.mk.injEq] at hyw
        exact ⟨y.1, hy, y.2, hyw.1, w, hyw.2 ▸ hw', hw⟩
    have key : ∀ {g : Hom T M} (_ : ∀ t, g t ∈ U), (c.coords.restrict hU).pullback g =
        m.restrict le_top ↔ c.coords.pullback g = m.restrict le_top := fun {g} hg => by
      refine (pullback_eq_restrict_iff _ g hg m).trans (Iff.trans ?_
        (pullback_eq_restrict_iff _ g (fun t => hU (hg t)) m).symm)
      exact iff_of_eq (congrArg₂ _ (congrArg (· = m.z) (Hom.onOpen_restrict' hU hg _))
        (congrArg₂ _ (congrArg (· = m.zbar) (Hom.onOpen_restrict' hU hg _))
          (congrArg (· = m.θ) (Hom.onOpen_restrict' hU hg _))))
    exact ⟨k, ⟨hkU, hkp, (key hkU).2 hkm⟩, fun k' hk' =>
      hu k' (fun t => hU (hk'.1 t)) hk'.2.1 ((key hk'.1).1 hk'.2.2)⟩

theorem PlaneChart.IsOpenEmbedding.exists_openPartialHomeomorph {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {y : M.space} (hy : y ∈ c.domain) :
    ∃ e : OpenPartialHomeomorph M.space (S.space × ℂ), e.source = c.domain ∧
      ∀ x ∈ e.source, ∀ w, M.HasValue c.coords.z x w → e x = (p x, w) := by
  have : Nonempty c.domain := ⟨⟨y, hy⟩⟩
  let i := c.domain.openPartialHomeomorphSubtypeCoe this
  refine ⟨i.symm.trans (hc.isOpenEmbedding_position.toOpenPartialHomeomorph _), by simp [i],
    fun x hx w hw => ?_⟩
  have e : (i.symm x).1 = x := i.right_inv (by simpa [i] using hx)
  exact (c.position_eq (i.symm x) (e.symm ▸ hw)).trans (by rw [e])

/-- Charts that are isometric near a point differ on its fibre by an isometry of `ℂ`. -/
theorem PlaneChart.IsometricAt.exists_hasValue {c c' : PlaneChart M} {y : M.space}
    (h : IsometricAt p c c' y) : ∃ a u : ℂ, ‖u‖ = 1 ∧ ∀ᶠ x in 𝓝 y, p x = p y →
      ∀ w, M.HasValue c.coords.z x w → M.HasValue c'.coords.z x (a + u * w) := by
  obtain ⟨V, g, W, hW, hW', hV, hy, e⟩ := h
  obtain ⟨a, ha, -⟩ := g.shift.conj (p y) (hV hy)
  obtain ⟨v, hv, hv'⟩ := g.norm_spin (p y) (hV hy)
  refine ⟨a, v ^ 2, by rw [norm_pow, hv, one_pow], ?_⟩
  filter_upwards [W.2.mem_nhds hy] with x hx hxy w hw
  exact (hasValue_restrict_iff hW' hx).1
    (e.hasValue hx (hxy ▸ ha) (hxy ▸ hv') (hw.restrict hW hx))

/-- The restriction of a chart to an open set is isometric to the chart. -/
theorem PlaneChart.isometricAt_restrict (p : Hom M S) (c : PlaneChart M) {U : Opens M.space}
    (hU : U ≤ c.domain) {y : M.space} (hy : y ∈ U) :
    IsometricAt p ⟨U, c.coords.restrict hU⟩ c y :=
  ⟨⊤, 1, U, le_rfl, hU, fun _ _ => trivial, hy, PlaneIsometry.sends_iff.2
    (((congrArg (PlaneIsometry.act · _) (PlaneIsometry.along_one _ _)).trans
      (PlaneIsometry.one_act _)).trans (PlanePoint.restrict_refl _)).symm⟩

namespace EuclideanFamily

variable (Y : EuclideanFamily S)

/-- A family has an atlas of charts that meet in connected parts of the fibres. -/
theorem exists_isPreconnected_atlas : ∃ A : Set (PlaneChart Y.total),
    (∀ c ∈ A, c.IsOpenEmbedding Y.proj) ∧ (∀ y, ∃ c ∈ A, y ∈ c.domain) ∧
      (∀ c ∈ A, ∀ c' ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ c'.domain → c.IsometricAt Y.proj c' y) ∧
        ∀ c ∈ A, ∀ c' ∈ A, ∀ s, IsPreconnected {y | y ∈ c.domain ⊓ c'.domain ∧ Y.proj y = s} := by
  choose c hc hy using Y.exists_chart
  choose e he he' using fun y => (Y.isOpenEmbedding _ (hc y)).exists_openPartialHomeomorph (hy y)
  have hp : ∀ y, ∀ x ∈ (e y).source, (e y x).1 = Y.proj x := fun y x hx => by
    obtain ⟨w, hw⟩ := exists_hasValue ((he y).subset hx) (c y).coords.z
    rw [he' y x hx w hw]
  have hV : ∀ y, ∃ (V : Opens S.space) (r : ℝ), Y.proj y ∈ V ∧ 0 < r ∧
      (V : Set S.space) ×ˢ Metric.ball (e y y).2 (3 * r) ⊆ (e y).target := fun y => by
    have h := (he y).symm.subset (hy y)
    have ht : e y y ∈ (e y).target := (e y).map_source h
    obtain ⟨V, hV, B, hB, hVB⟩ := (mem_nhds_prod_iff (x := (e y y).1) (y := (e y y).2)).1
      ((e y).open_target.mem_nhds ht)
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    rw [hp y y h] at hV
    refine ⟨⟨interior V, isOpen_interior⟩, r / 3, mem_interior_iff_mem_nhds.2 hV, by positivity, ?_⟩
    rw [mul_div_cancel₀ r three_ne_zero]
    exact (Set.prod_mono interior_subset hrB).trans hVB
  choose V r hyV hr hVr using hV
  let U : Y.total.space → Opens Y.total.space := fun y =>
    ⟨(e y).source ∩ e y ⁻¹' (V y ×ˢ Metric.ball (e y y).2 (r y)),
      (e y).isOpen_inter_preimage ((V y).2.prod Metric.isOpen_ball)⟩
  have hU : ∀ y, U y ≤ (c y).domain := fun y x hx => (he y).subset hx.1
  refine ⟨range fun y => ⟨U y, (c y).coords.restrict (hU y)⟩, ?_, fun y => ⟨_, ⟨y, rfl⟩, ?_⟩, ?_,
    ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (Y.isOpenEmbedding _ (hc y)).restrict (hU y)
  · have h := (he y).symm.subset (hy y)
    exact ⟨h, mem_of_eq_of_mem (hp y y h) (hyV y), Metric.mem_ball_self (hr y)⟩
  · rintro _ ⟨y, rfl⟩ c' hc' x hx hx'
    exact (PlaneChart.isometricAt_restrict Y.proj (c y) (hU y) hx).trans
      (Y.isometricAt _ (hc y) c' hc' x (hU y hx) hx')
  · suffices h : ∀ y y', r y' ≤ r y → ∀ s, IsPreconnected {x | x ∈ U y ⊓ U y' ∧ Y.proj x = s} by
      rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ s
      obtain h' | h' := le_total (r y') (r y)
      · exact h y y' h' s
      · have := h y' y h' s
        rwa [inf_comm] at this
    intro y y' hyy s
    obtain h0 | ⟨q, ⟨hq, hq'⟩, rfl⟩ := eq_empty_or_nonempty {x | x ∈ U y ⊓ U y' ∧ Y.proj x = s}
    · rw [h0]
      exact isPreconnected_empty
    have h₁ : Y.proj q ∈ V y := mem_of_eq_of_mem (hp y q hq.1).symm hq.2.1
    have h₂ : Y.proj q ∈ V y' := mem_of_eq_of_mem (hp y' q hq'.1).symm hq'.2.1
    have key := isPreconnected_inter_discs (hp y) (hp y') (fun x hx hx' => ?_) hyy
      (fun z hz => hVr y ⟨h₁, hz⟩) (fun z hz => hVr y' ⟨h₂, Metric.ball_subset_ball (by
        linarith [hr y']) hz⟩)
    · convert key using 1
      ext x
      constructor
      · rintro ⟨⟨hx, hx'⟩, hxq⟩
        exact ⟨hxq, ⟨hx.1, hx.2.2⟩, hx'.1, hx'.2.2⟩
      · rintro ⟨hxq, hx, hx'⟩
        exact ⟨⟨⟨hx.1, mem_of_eq_of_mem ((hp y x hx.1).trans hxq) h₁, hx.2⟩,
          hx'.1, mem_of_eq_of_mem ((hp y' x hx'.1).trans hxq) h₂, hx'.2⟩, hxq⟩
    · obtain ⟨a, u, hu, h⟩ := (Y.isometricAt _ (hc y') _ (hc y) x ((he y').subset hx')
        ((he y).subset hx)).exists_hasValue
      refine ⟨a, u, hu, ?_⟩
      filter_upwards [h, (e y).open_source.mem_nhds hx, (e y').open_source.mem_nhds hx']
        with x' h' hxy hxy' hxx
      obtain ⟨w, hw⟩ := exists_hasValue ((he y').subset hxy') (c y').coords.z
      rw [he' y x' hxy _ (h' hxx w hw), he' y' x' hxy' w hw]

/-- The image of an open set of the total space in the parameters. -/
def image (U : Opens Y.total.space) : Opens S.space :=
  ⟨Y.proj '' U, Y.isOpenMap_proj _ U.2⟩

theorem image_mono {U U' : Opens Y.total.space} (h : U ≤ U') : Y.image U ≤ Y.image U' :=
  Set.image_mono h

theorem le_comap_image (U : Opens Y.total.space) :
    U ≤ Opens.comap Y.proj.toContinuousMap (Y.image U) := fun y hy => ⟨y, hy, rfl⟩

/-- A family has an atlas with **transition isometries**: for each two of its charts an isometry of
the plane over the whole image of their intersection in the parameters, which sends the second chart
to the first.  They are unique and satisfy the cocycle identity. -/
theorem exists_transitions : ∃ A : Set (PlaneChart Y.total),
    (∀ c ∈ A, c.IsOpenEmbedding Y.proj) ∧ (∀ y, ∃ c ∈ A, y ∈ c.domain) ∧
      (∀ c ∈ A, ∀ c' ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ c'.domain → c.IsometricAt Y.proj c' y) ∧
        ∃! g : ∀ c c' : A, PlaneIsometry S (Y.image (c.1.domain ⊓ c'.1.domain)),
          (∀ c c', (g c c').Sends Y.proj (Y.le_comap_image _) (c'.1.coords.restrict inf_le_right)
            (c.1.coords.restrict inf_le_left)) ∧
          ∀ c c' c'' : A, (g c c').restrict (Y.image_mono inf_le_left) *
            (g c' c'').restrict (Y.image_mono (inf_le_inf_right _ inf_le_right)) =
              (g c c'').restrict (Y.image_mono (inf_le_inf_right c''.1.domain inf_le_left)) := by
  obtain ⟨A, hA, hcov, hiso, hconn⟩ := Y.exists_isPreconnected_atlas
  refine ⟨A, hA, hcov, hiso, ?_⟩
  have hiso' : ∀ c ∈ A, ∀ c' ∈ A, ∀ y ∈ c.domain, y ∈ c'.domain → c.IsometricAt Y.proj c' y :=
    fun c hc c' hc' y hy hy' => by
      obtain ⟨d, hd, hyd⟩ := Y.exists_chart y
      exact (hiso c hc d hd y hy hyd).trans (hiso c' hc' d hd y hy' hyd).symm
  have key := fun c c' : A => (hA _ c'.2).existsUnique_isometry (c' := c.1)
    (U := c.1.domain ⊓ c'.1.domain) inf_le_right (Y.le_comap_image _)
    (fun s ⟨y, hy, hys⟩ => ⟨⟨y, hy, hys⟩, hconn c.1 c.2 c'.1 c'.2 s⟩)
    fun y hy => hiso' c'.1 c'.2 c.1 c.2 y hy.2 hy.1
  choose g hg using fun c c' => (key c c').exists
  refine ⟨g, ⟨fun c c' => (hg c c').2, fun c c' c'' => ?_⟩, fun g' hg' => funext fun c =>
    funext fun c' => (key c c').unique ⟨inf_le_left, hg'.1 c c'⟩ (hg c c')⟩
  have hs : ∀ {c c' : A} {U : Opens Y.total.space} (hU : U ≤ c.1.domain ⊓ c'.1.domain),
      c.1.coords.restrict (hU.trans inf_le_left) = (((g c c').restrict (Y.image_mono hU)).along
        Y.proj (Y.le_comap_image U)).act (c'.1.coords.restrict (hU.trans inf_le_right)) :=
    fun {c c' U} hU => by
      have h := congrArg (PlanePoint.restrict · hU) (PlaneIsometry.sends_iff.1 (hg c c').2)
      simp only [PlaneIsometry.act_restrict, PlanePoint.restrict_restrict,
        PlaneIsometry.restrict_along] at h
      rw [PlaneIsometry.along_restrict]
      exact h
  refine PlaneIsometry.eq_of_locally_eq ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨V, hV, hV', hyV, e⟩ := PlaneChart.SendsAt.unique (hA _ c''.2) (c' := c.1) (y := y)
    (g := (g c c').restrict (Y.image_mono inf_le_left) *
      (g c' c'').restrict (Y.image_mono (inf_le_inf_right _ inf_le_right)))
    ⟨_, inf_le_right, inf_le_left.trans inf_le_left, Y.le_comap_image _, hy, by
      rw [PlaneIsometry.along_mul, PlaneIsometry.mul_act, ← hs (inf_le_inf_right _ inf_le_right),
        ← hs inf_le_left]⟩
    ⟨_, inf_le_right, inf_le_left.trans inf_le_left, Y.le_comap_image _, hy,
      hs (inf_le_inf_right _ inf_le_left)⟩
  exact ⟨V, hV, hyV, e⟩

end EuclideanFamily

end FurtherTheory

end
