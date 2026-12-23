import Canon.Lemmas.Links2.HalfTranslation.PolygonPresentation
import Canon.Lemmas.Links2.PlanePolygon.LocalSide

/-!
# Natural charts of a surface glued from polygons

A chart of the surface of a polygonal presentation is natural if on each polygon it is
`z ↦ ± z + c` locally.  Two natural charts differ by such maps, and away from the corners of the
polygons, and from the midpoints of folded sides, every point lies in a natural chart.
-/

open Set Filter
open scoped Topology

namespace Published2.HalfTranslation.PolygonPresentation

variable {P : PolygonPresentation}

/-- The chart `e` of the surface is natural: on each polygon it is `z ↦ ± z + c` locally. -/
def IsNatural (e : OpenPartialHomeomorph P.Surface ℂ) : Prop :=
  ∀ b : Σ f, P.region f, P.toSurface b ∈ e.source → ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ b' in 𝓝 b, e (P.toSurface b') = ((σ : ℤ) : ℂ) * (b'.2 : ℂ) + c

theorem isClosedMap_toSurface : IsClosedMap P.toSurface :=
  P.isQuotientMap_toSurface.isClosedMap_of_isClosed_ker isClosed_setOf_toSurface_eq

/-- Near a point of a side a natural chart takes a second value on the side. -/
theorem exists_ne_of_eventually {e : P.Surface → ℂ} {s : Σ f, Fin (P.numSides f)}
    {t : unitInterval} {σ : ℤˣ} {c : ℂ}
    (h : ∀ᶠ b in 𝓝 (P.sidePoint s t), e (P.toSurface b) = ((σ : ℤ) : ℂ) * (b.2 : ℂ) + c)
    {p : unitInterval → Prop} (hp : ∀ᶠ u in 𝓝 t, p u) :
    ∃ u, p u ∧ e (P.toSurface (P.sidePoint s u)) ≠ e (P.toSurface (P.sidePoint s t)) := by
  have h1 := ((continuous_sidePoint s).continuousAt.eventually h).and hp
  obtain ⟨u, ⟨hu, hpu⟩, hut⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := t) (s := {t}ᶜ))).exists
  refine ⟨u, hpu, fun he => hut (sidePoint_injective s ?_)⟩
  rw [hu, h1.self_of_nhds.1] at he
  have hσ : ((σ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast σ.ne_zero
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (mul_left_cancel₀ hσ (add_right_cancel he))))

/-- On a polygon two natural charts differ by a map `z ↦ ± z + c`. -/
theorem IsNatural.exists_eventually {e e' : OpenPartialHomeomorph P.Surface ℂ} (he : IsNatural e)
    (he' : IsNatural e') {b : Σ f, P.region f} (hb : P.toSurface b ∈ e.source)
    (hb' : P.toSurface b ∈ e'.source) : ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ b' in 𝓝 b, e' (P.toSurface b') = ((σ : ℤ) : ℂ) * e (P.toSurface b') + c := by
  obtain ⟨σ, c, h⟩ := he b hb
  obtain ⟨σ', c', h'⟩ := he' b hb'
  refine ⟨σ' * σ, c' - ((σ' : ℤ) : ℂ) * ((σ : ℤ) : ℂ) * c, ?_⟩
  filter_upwards [h, h'] with a h h'
  have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  rw [h, h']
  push_cast
  linear_combination -((σ' : ℤ) : ℂ) * (a.2 : ℂ) * hσ

/-- On paired sides two natural charts differ by the same map. -/
theorem IsNatural.eq_of_pair {e e' : OpenPartialHomeomorph P.Surface ℂ} (he : IsNatural e)
    {s : Σ f, Fin (P.numSides f)} {t : unitInterval}
    (hs : P.toSurface (P.sidePoint s t) ∈ e.source) {σ σ' : ℤˣ} {c c' : ℂ}
    (h : ∀ᶠ b in 𝓝 (P.sidePoint s t), e' (P.toSurface b) = ((σ : ℤ) : ℂ) * e (P.toSurface b) + c)
    (h' : ∀ᶠ b in 𝓝 (P.sidePoint (P.pair s) (unitInterval.symm t)),
      e' (P.toSurface b) = ((σ' : ℤ) : ℂ) * e (P.toSurface b) + c') : σ = σ' ∧ c = c' := by
  have h1 := (continuous_sidePoint s).continuousAt.eventually h
  have h2 := ((continuous_sidePoint (P.pair s)).comp unitInterval.continuous_symm).continuousAt
    |>.eventually h'
  have h3 := h1.and h2
  simp only [Function.comp_apply, toSurface_pair] at h3
  obtain ⟨ε, d, hd⟩ := he _ hs
  obtain ⟨u, ⟨hu, hu'⟩, hne⟩ := exists_ne_of_eventually hd h3
  obtain ⟨ht, ht'⟩ := h3.self_of_nhds
  have h4 : ((σ : ℤ) : ℂ) = ((σ' : ℤ) : ℂ) :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hu' - hu - ht' + ht)
  refine ⟨Units.ext (by exact_mod_cast h4), ?_⟩
  rw [ht, h4] at ht'
  exact add_left_cancel ht'

/-- Any two natural charts differ by maps `z ↦ ± z + c`. -/
theorem IsNatural.compatible {e e' : OpenPartialHomeomorph P.Surface ℂ} (he : IsNatural e)
    (he' : IsNatural e') {x : P.Surface} (hx : x ∈ e.source ∩ e'.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ y in 𝓝 x, e' y = ((σ : ℤ) : ℂ) * e y + c := by
  obtain ⟨b, rfl⟩ := P.isQuotientMap_toSurface.surjective x
  obtain ⟨σ, c, h⟩ := he.exists_eventually he' hx.1 hx.2
  have key : ∀ b₁ b₂, Relation.EqvGen (fun a b : Σ f, P.region f => ∃ s t, a = P.sidePoint s t ∧
      b = P.sidePoint (P.pair s) (unitInterval.symm t)) b₁ b₂ → P.toSurface b₁ = P.toSurface b →
      ((∀ᶠ a in 𝓝 b₁, e' (P.toSurface a) = ((σ : ℤ) : ℂ) * e (P.toSurface a) + c) ↔
        ∀ᶠ a in 𝓝 b₂, e' (P.toSurface a) = ((σ : ℤ) : ℂ) * e (P.toSurface a) + c) := by
    intro b₁ b₂ h
    induction h with
    | rel a a' h =>
      obtain ⟨s, t, rfl, rfl⟩ := h
      intro h
      have h' := (toSurface_pair s t).trans h
      constructor <;> intro h1
      · obtain ⟨σ', c', h2⟩ := he.exists_eventually he' (h' ▸ hx.1) (h' ▸ hx.2)
        obtain ⟨rfl, rfl⟩ := he.eq_of_pair (h ▸ hx.1) h1 h2
        exact h2
      · obtain ⟨σ', c', h2⟩ := he.exists_eventually he' (h ▸ hx.1) (h ▸ hx.2)
        obtain ⟨rfl, rfl⟩ := he.eq_of_pair (h ▸ hx.1) h2 h1
        exact h2
    | refl a => exact fun _ => Iff.rfl
    | symm a a' h ih => exact fun h' => (ih ((Quot.eqvGen_sound h).trans h')).symm
    | trans a a' a'' h₁ h₂ ih₁ ih₂ =>
      exact fun h => (ih₁ h).trans (ih₂ ((Quot.eqvGen_sound h₁).symm.trans h))
  refine ⟨σ, c, ?_⟩
  refine (isClosedMap_toSurface.eventually_nhds_fiber (P.toSurface b) (p := fun a =>
    e' (P.toSurface a) = ((σ : ℤ) : ℂ) * e (P.toSurface a) + c) fun a ha => ?_).mono fun y hy => ?_
  · exact (key b a (Quot.eqvGen_exact (Eq.symm ha)) rfl).1 h
  · obtain ⟨a, rfl⟩ := P.isQuotientMap_toSurface.surjective y
    exact hy a rfl

/-- A continuous injective map on an open set `B` that maps the open subsets of `B` to open sets is
the inverse of a chart. -/
theorem exists_openPartialHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {ψ : X → Y} {B : Set X} (hB : IsOpen B) (hc : ContinuousOn ψ B)
    (hinj : InjOn ψ B) (hopen : ∀ W ⊆ B, IsOpen W → IsOpen (ψ '' W)) :
    ∃ e : OpenPartialHomeomorph Y X, e.source = ψ '' B ∧ ∀ w ∈ B, e (ψ w) = w := by
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv ψ B) hc (by
    intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have h := hopen (B ∩ W) inter_subset_left (hB.inter hW)
    convert h using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x.2, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩) hB
  exact ⟨e.symm, rfl, fun w hw => e.left_inv hw⟩

/-- The map of the region of a polygon to the surface, extended to the plane. -/
noncomputable def extendRegion (P : PolygonPresentation) (f : P.Face) : ℂ → P.Surface :=
  Function.extend (Subtype.val : P.region f → ℂ) (fun z => P.toSurface ⟨f, z⟩)
    fun _ => P.toSurface (P.sidePoint ⟨f, ⟨0, by have := (P.isSimple f).three_le; omega⟩⟩ 0)

theorem extendRegion_apply {f : P.Face} {z : ℂ} (hz : z ∈ P.region f) :
    P.extendRegion f z = P.toSurface ⟨f, z, hz⟩ :=
  Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

theorem continuousOn_extendRegion (f : P.Face) : ContinuousOn (P.extendRegion f) (P.region f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (P.isQuotientMap_toSurface.continuous.comp continuous_sigmaMk).congr fun z => ?_
  exact (extendRegion_apply z.2).symm

theorem notMem_boundary_of_mem_inside {f : P.Face} {z : ℂ}
    (hz : z ∈ Jordan.inside ((P.polygon f).boundary ℝ)) (s : Σ f, Fin (P.numSides f))
    (t : unitInterval) : (⟨f, z, .inl hz⟩ : Σ f, P.region f) ≠ P.sidePoint s t := by
  rintro h
  obtain ⟨g, i⟩ := s
  obtain rfl : f = g := congrArg Sigma.fst h
  have h' : z = (P.polygon f).edgePath ℝ i t := congrArg Subtype.val
    (eq_of_heq (Sigma.mk.inj h).2)
  exact hz.1 (h' ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ t.2⟩)

/-- An inner point of a polygon is glued to no other point. -/
theorem eq_of_toSurface_eq_of_mem_inside {f : P.Face} {z : ℂ}
    (hz : z ∈ Jordan.inside ((P.polygon f).boundary ℝ)) {b : Σ f, P.region f}
    (h : P.toSurface ⟨f, z, .inl hz⟩ = P.toSurface b) : b = ⟨f, z, .inl hz⟩ := by
  rcases eq_or_of_toSurface_eq h with h | ⟨s, t, h, -⟩ | ⟨⟨s, h⟩, -⟩
  exacts [h.symm, absurd h (notMem_boundary_of_mem_inside hz s t),
    absurd h.symm (notMem_boundary_of_mem_inside hz s 0)]

/-- Every inner point of a polygon lies in a natural chart. -/
theorem exists_isNatural_of_mem_inside {f : P.Face} {z : ℂ}
    (hz : z ∈ Jordan.inside ((P.polygon f).boundary ℝ)) :
    ∃ e : OpenPartialHomeomorph P.Surface ℂ, P.toSurface ⟨f, z, .inl hz⟩ ∈ e.source ∧
      IsNatural e := by
  have hB : IsOpen (Jordan.inside ((P.polygon f).boundary ℝ)) :=
    (P.isSimple f).isJordanCurve_boundary.isOpen_inside
  have hinj : InjOn (P.extendRegion f) (Jordan.inside ((P.polygon f).boundary ℝ)) := by
    intro z hz w hw h
    rw [extendRegion_apply (.inl hz), extendRegion_apply (.inl hw)] at h
    have h' := eq_of_toSurface_eq_of_mem_inside hz h
    exact (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)).symm
  have hopen : ∀ W ⊆ Jordan.inside ((P.polygon f).boundary ℝ), IsOpen W →
      IsOpen (P.extendRegion f '' W) := by
    intro W hWB hW
    rw [← P.isQuotientMap_toSurface.isOpen_preimage]
    have h : P.toSurface ⁻¹' (P.extendRegion f '' W) = Sigma.mk f '' (Subtype.val ⁻¹' W) := by
      ext b
      constructor
      · rintro ⟨w, hw, hwb⟩
        rw [extendRegion_apply (.inl (hWB hw))] at hwb
        obtain rfl := eq_of_toSurface_eq_of_mem_inside (hWB hw) hwb
        exact ⟨_, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, extendRegion_apply w.2⟩
    rw [h]
    exact isOpenMap_sigmaMk _ (hW.preimage continuous_subtype_val)
  obtain ⟨e, he, he'⟩ := exists_openPartialHomeomorph hB
    ((continuousOn_extendRegion f).mono fun z hz => .inl hz) hinj hopen
  refine ⟨e, he ▸ ⟨z, hz, extendRegion_apply (.inl hz)⟩, fun b hb => ⟨1, 0, ?_⟩⟩
  rw [he] at hb
  obtain ⟨w, hw, hwb⟩ := hb
  rw [extendRegion_apply (.inl hw)] at hwb
  obtain rfl := eq_of_toSurface_eq_of_mem_inside hw hwb
  have hN : Sigma.mk f '' (Subtype.val ⁻¹' Jordan.inside ((P.polygon f).boundary ℝ)) ∈
      𝓝 (⟨f, w, .inl hw⟩ : Σ f, P.region f) :=
    (isOpenMap_sigmaMk (σ := fun f => P.region f) _ (hB.preimage continuous_subtype_val)).mem_nhds
      ⟨⟨w, .inl hw⟩, hw, rfl⟩
  filter_upwards [hN] with b hb
  obtain ⟨v, hv, rfl⟩ := hb
  simpa [← extendRegion_apply v.2] using he' v hv

/-- The point of the plane with the coordinate `w`, when a side is the interval from `0` to `1`. -/
noncomputable def ofSide (s : Σ f, Fin (P.numSides f)) (w : ℂ) : ℂ :=
  P.polygon s.1 s.2 + w * (P.polygon s.1 (finRotate _ s.2) - P.polygon s.1 s.2)

theorem ofSide_injective (s : Σ f, Fin (P.numSides f)) : Function.Injective (ofSide s) :=
  fun _ _ h => mul_right_cancel₀ (sub_ne_zero.2 ((P.isSimple s.1).ne_finRotate s.2).symm)
    (add_left_cancel h)

theorem continuous_ofSide (s : Σ f, Fin (P.numSides f)) : Continuous (ofSide s) := by
  unfold ofSide
  fun_prop

theorem isOpenMap_ofSide (s : Σ f, Fin (P.numSides f)) : IsOpenMap (ofSide s) :=
  ((Homeomorph.mulRight₀ _ (sub_ne_zero.2 ((P.isSimple s.1).ne_finRotate s.2).symm)).trans
    (Homeomorph.addLeft (P.polygon s.1 s.2))).isOpenMap

theorem ofSide_ofReal (s : Σ f, Fin (P.numSides f)) (t : unitInterval) :
    ofSide s (t : ℝ) = (P.sidePoint s t).2 :=
  (Polygon.IsSimple.edgePath_eq _ _ _).symm

theorem ofSide_mem_region (s : Σ f, Fin (P.numSides f)) (t : unitInterval) :
    ofSide s (t : ℝ) ∈ P.region s.1 :=
  ofSide_ofReal s t ▸ (P.sidePoint s t).2.2

theorem sidePoint_eq_mk (s : Σ f, Fin (P.numSides f)) (t : unitInterval) :
    P.sidePoint s t = ⟨s.1, ofSide s (t : ℝ), ofSide_mem_region s t⟩ :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (ofSide_ofReal s t).symm))

/-- Near an inner point of a side the polygon is the upper half-plane. -/
theorem eventually_ofSide_mem (s : Σ f, Fin (P.numSides f)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℂ in 𝓝 t, (ofSide s w ∈ P.region s.1 ↔ 0 ≤ w.im) ∧
      (ofSide s w ∈ Jordan.inside ((P.polygon s.1).boundary ℝ) ↔ 0 < w.im) := by
  filter_upwards [(P.isSimple s.1).eventually_mem_inside_iff s.2 (P.left_mem_inside _ _) ht,
    (P.isSimple s.1).eventually_mem_boundary_iff s.2 ht] with w h1 h2
  refine ⟨(or_congr h1 h2).trans ?_, h1⟩
  rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]

theorem exists_ofSide_pair (s : Σ f, Fin (P.numSides f)) : ∃ (σ : ℤˣ) (c : ℂ), ∀ w,
    ofSide (P.pair s) (1 - w) = ((σ : ℤ) : ℂ) * ofSide s w + c := by
  obtain ⟨σ, c, h⟩ := P.exists_gluing s
  refine ⟨σ, c, fun w => ?_⟩
  have h0 := h 0
  have h1 := h 1
  rw [Polygon.IsSimple.edgePath_eq, Polygon.IsSimple.edgePath_eq] at h0 h1
  push_cast at h0 h1
  unfold ofSide
  linear_combination (1 - w) * h0 + w * h1

theorem eventually_mem_of_isOpen {N : Set (Σ f, P.region f)} (hN : IsOpen N) {b : Σ f, P.region f}
    (hb : b ∈ N) : ∀ᶠ z in 𝓝 (b.2 : ℂ), ∀ h : z ∈ P.region b.1, ⟨b.1, z, h⟩ ∈ N := by
  obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 (hN.preimage (continuous_sigmaMk (i := b.1)))
  have hbO : b.2 ∈ Subtype.val ⁻¹' O := by
    rw [h]
    exact hb
  filter_upwards [hO.mem_nhds hbO] with z hz hz'
  exact h.le (show (⟨z, hz'⟩ : P.region b.1) ∈ Subtype.val ⁻¹' O from hz)

/-- Every inner point of a side that is not folded lies in a natural chart. -/
theorem exists_isNatural_sidePoint {s : Σ f, Fin (P.numSides f)} (hs : P.pair s ≠ s)
    {t : unitInterval} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph P.Surface ℂ, P.toSurface (P.sidePoint s t) ∈ e.source ∧
      IsNatural e := by
  have hne : P.sidePoint s t ≠ P.sidePoint (P.pair s) (unitInterval.symm t) := fun h => by
    rcases sidePoint_eq h with h | ⟨h | h, -⟩
    · exact hs h.1.symm
    · exact ht.1.ne' (congrArg Subtype.val h)
    · exact ht.2.ne (congrArg Subtype.val h)
  obtain ⟨N, N', hN, hN', hsN, hsN', hNN'⟩ := t2_separation hne
  -- a neighbourhood on which the two halves are half-planes and are disjoint
  have ht' : 1 - (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : Tendsto (fun w : ℂ => 1 - w) (𝓝 ((t : ℝ) : ℂ)) (𝓝 ((1 - (t : ℝ) : ℝ) : ℂ)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by push_cast; rfl)
  have h1 := eventually_ofSide_mem s ht
  have h2 := hsub.eventually (eventually_ofSide_mem (P.pair s) ht')
  have h3 := (continuous_ofSide s).continuousAt.eventually
    (ofSide_ofReal s t ▸ eventually_mem_of_isOpen hN hsN)
  have h4 := hsub.eventually ((continuous_ofSide (P.pair s)).continuousAt.eventually
    (ofSide_ofReal (P.pair s) (unitInterval.symm t) ▸ eventually_mem_of_isOpen hN' hsN'))
  have h5 : ∀ᶠ w : ℂ in 𝓝 ((t : ℝ) : ℂ), w.re ∈ Ioo (0 : ℝ) 1 :=
    Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  obtain ⟨B, hB, hBo, htB⟩ := eventually_nhds_iff.1 ((h1.and h2).and ((h3.and h4).and h5))
  have hu (w : ℂ) (hw : w ∈ B) (h : w.im = 0) : ∃ u : unitInterval, (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      w = (u : ℝ) :=
    ⟨⟨w.re, Ioo_subset_Icc_self (hB w hw).2.2⟩, (hB w hw).2.2, Complex.ext (by simp) (by simp [h])⟩
  -- the inverse of the chart
  let ψ (w : ℂ) : P.Surface := if 0 ≤ w.im then P.extendRegion s.1 (ofSide s w)
    else P.extendRegion (P.pair s).1 (ofSide (P.pair s) (1 - w))
  have hψ (w : ℂ) (hw : w ∈ B) (h : ofSide s w ∈ P.region s.1) :
      ψ w = P.toSurface ⟨s.1, ofSide s w, h⟩ := by
    rw [← extendRegion_apply h]
    exact if_pos ((hB w hw).1.1.1.1 h)
  have hψ' (w : ℂ) (hw : w ∈ B) (h : ofSide (P.pair s) (1 - w) ∈ P.region (P.pair s).1) :
      ψ w = P.toSurface ⟨(P.pair s).1, ofSide (P.pair s) (1 - w), h⟩ := by
    have h' : w.im ≤ 0 := by simpa using (hB w hw).1.2.1.1 h
    rcases h'.lt_or_eq with h' | h'
    · rw [← extendRegion_apply h]
      exact if_neg h'.not_ge
    · obtain ⟨u, -, rfl⟩ := hu w hw h'
      rw [hψ _ hw (ofSide_mem_region s u), ← sidePoint_eq_mk, ← toSurface_pair, sidePoint_eq_mk]
      congr 3
      rw [unitInterval.coe_symm_eq]
      push_cast
      rfl
  have hfib (w : ℂ) (hw : w ∈ B) (b : Σ f, P.region f) (hb : ψ w = P.toSurface b) :
      (∃ h, b = ⟨s.1, ofSide s w, h⟩) ∨
        ∃ h, b = ⟨(P.pair s).1, ofSide (P.pair s) (1 - w), h⟩ := by
    rcases lt_trichotomy w.im 0 with h | h | h
    · have h' := (hB w hw).1.2.2.2 (by simpa using h)
      rw [hψ' w hw (.inl h')] at hb
      exact .inr ⟨_, eq_of_toSurface_eq_of_mem_inside h' hb⟩
    · obtain ⟨u, hu, rfl⟩ := hu w hw h
      have h01 : ¬(u = 0 ∨ u = 1) := by
        rintro (rfl | rfl)
        exacts [hu.1.false, hu.2.false]
      rw [hψ _ hw (ofSide_mem_region s u), ← sidePoint_eq_mk] at hb
      rcases eq_or_of_toSurface_eq hb with rfl | ⟨s', u', h', rfl⟩ | h'
      · exact .inl ⟨ofSide_mem_region s u, sidePoint_eq_mk s u⟩
      · rcases sidePoint_eq h' with ⟨rfl, rfl⟩ | h'
        · have h1 : ((unitInterval.symm u : ℝ) : ℂ) = 1 - (u : ℝ) := by
            rw [unitInterval.coe_symm_eq]
            push_cast
            rfl
          exact .inr ⟨h1 ▸ ofSide_mem_region (P.pair s) (unitInterval.symm u),
            (sidePoint_eq_mk _ _).trans (by simp only [h1])⟩
        · exact absurd h'.1 h01
      · exact absurd (eq_zero_or_one_of_mem_corners h'.1) h01
    · have h' := (hB w hw).1.1.2.2 h
      rw [hψ w hw (.inl h')] at hb
      exact .inl ⟨_, eq_of_toSurface_eq_of_mem_inside h' hb⟩
  -- every point of the neighbourhood is represented in one of the two halves
  have hrep (w : ℂ) (hw : w ∈ B) : (∃ h, ψ w = P.toSurface ⟨s.1, ofSide s w, h⟩) ∨
      ∃ h, ψ w = P.toSurface ⟨(P.pair s).1, ofSide (P.pair s) (1 - w), h⟩ := by
    rcases le_total 0 w.im with h | h
    · exact .inl ⟨_, hψ w hw ((hB w hw).1.1.1.2 h)⟩
    · exact .inr ⟨_, hψ' w hw ((hB w hw).1.2.1.2 (by simpa using h))⟩
  have hinj : InjOn ψ B := by
    intro w hw w' hw' h
    rcases hrep w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hfib w' hw' _ (h.symm.trans h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ofSide_injective s (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h4).2))
      · exact (hNN'.le_bot ⟨(hB w hw).2.1.1 h1, h4 ▸ (hB w' hw').2.1.2 h3⟩).elim
    · rcases hfib w' hw' _ (h.symm.trans h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (hNN'.le_bot ⟨(hB w' hw').2.1.1 h3, h4 ▸ (hB w hw).2.1.2 h1⟩).elim
      · have h5 := ofSide_injective (P.pair s)
          (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h4).2))
        exact sub_right_injective h5
  have hopen : ∀ W ⊆ B, IsOpen W → IsOpen (ψ '' W) := by
    intro W hWB hW
    rw [← P.isQuotientMap_toSurface.isOpen_preimage]
    have h : P.toSurface ⁻¹' (ψ '' W) = Sigma.mk s.1 '' (Subtype.val ⁻¹' (ofSide s '' W)) ∪
        Sigma.mk (P.pair s).1 '' (Subtype.val ⁻¹' (ofSide (P.pair s) '' ((1 - ·) '' W))) := by
      ext b
      constructor
      · rintro ⟨w, hw, hwb⟩
        rcases hfib w (hWB hw) b hwb with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact .inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        · exact .inr ⟨_, ⟨1 - w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · rintro (⟨⟨_, h⟩, ⟨w, hw, rfl⟩, rfl⟩ | ⟨⟨_, h⟩, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩)
        · exact ⟨w, hw, hψ w (hWB hw) h⟩
        · exact ⟨w, hw, hψ' w (hWB hw) h⟩
    rw [h]
    refine (isOpenMap_sigmaMk (σ := fun f => P.region f) _ (IsOpen.preimage
      continuous_subtype_val (isOpenMap_ofSide s _ hW))).union
      (isOpenMap_sigmaMk (σ := fun f => P.region f) _ (IsOpen.preimage
        continuous_subtype_val (isOpenMap_ofSide _ _ ?_)))
    exact (Homeomorph.subLeft (1 : ℂ)).isOpenMap _ hW
  have hc : ContinuousOn ψ B := by
    refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
    · have h : w.im = 0 := by simpa using hw.2
      have h1 := (hB w hw.1).1.1.1.2 h.ge
      have h2 := (hB w hw.1).1.2.1.2 (by simp [h])
      rw [extendRegion_apply h1, extendRegion_apply h2, ← hψ w hw.1 h1, ← hψ' w hw.1 h2]
    · refine (continuousOn_extendRegion _).comp (continuous_ofSide s).continuousOn fun w hw => ?_
      rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq] at hw
      exact (hB w hw.1).1.1.1.2 hw.2
    · refine (continuousOn_extendRegion _).comp ((continuous_ofSide (P.pair s)).comp
        (continuous_const.sub continuous_id)).continuousOn fun w hw => ?_
      have h : w.im ≤ 0 := by simpa using hw.2
      exact (hB w hw.1).1.2.1.2 (by simpa using h)
  obtain ⟨e, he, he'⟩ := exists_openPartialHomeomorph hBo hc hinj hopen
  -- the chart with the values of the first polygon
  let E := e.transHomeomorph ((Homeomorph.mulRight₀ _
    (sub_ne_zero.2 ((P.isSimple s.1).ne_finRotate s.2).symm)).trans
      (Homeomorph.addLeft (P.polygon s.1 s.2)))
  have hE (w : ℂ) (hw : w ∈ B) : E (ψ w) = ofSide s w := congrArg (ofSide s) (he' w hw)
  refine ⟨E, ?_, fun b hb => ?_⟩
  · change _ ∈ e.source
    rw [he, sidePoint_eq_mk]
    exact ⟨_, htB, hψ _ htB _⟩
  · change _ ∈ e.source at hb
    rw [he] at hb
    obtain ⟨w, hw, hwb⟩ := hb
    rcases hfib w hw b hwb with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨1, 0, ?_⟩
      filter_upwards [(isOpenMap_sigmaMk (σ := fun f => P.region f) _ (IsOpen.preimage
        continuous_subtype_val (isOpenMap_ofSide s _ hBo))).mem_nhds ⟨⟨_, h⟩, ⟨w, hw, rfl⟩, rfl⟩]
        with b' hb'
      obtain ⟨⟨_, h'⟩, ⟨w', hw', rfl⟩, rfl⟩ := hb'
      rw [← hψ w' hw' h', hE w' hw']
      simp
    · obtain ⟨σ, c, hσ⟩ := exists_ofSide_pair (P.pair s)
      refine ⟨σ, c, ?_⟩
      filter_upwards [(isOpenMap_sigmaMk (σ := fun f => P.region f) _ (IsOpen.preimage
        continuous_subtype_val (isOpenMap_ofSide (P.pair s) _
          ((Homeomorph.subLeft (1 : ℂ)).isOpenMap _ hBo)))).mem_nhds
          ⟨⟨_, h⟩, ⟨1 - w, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩] with b' hb'
      obtain ⟨⟨_, h'⟩, ⟨_, ⟨w', hw', rfl⟩, rfl⟩, rfl⟩ := hb'
      have h1 := hσ (1 - w')
      rw [P.pair_pair, sub_sub_cancel] at h1
      exact (congrArg E (hψ' w' hw' h').symm).trans ((hE w' hw').trans h1)

/-- If no side is folded, every point of the surface other than the corners lies in a natural
chart. -/
theorem exists_isNatural (hP : ∀ s, P.pair s ≠ s) {x : P.Surface}
    (hx : ∀ s, x ≠ P.toSurface (P.sidePoint s 0)) :
    ∃ e : OpenPartialHomeomorph P.Surface ℂ, x ∈ e.source ∧ IsNatural e := by
  obtain ⟨⟨f, z, hz⟩, rfl⟩ := P.isQuotientMap_toSurface.surjective x
  rcases hz with hz | hz
  · exact exists_isNatural_of_mem_inside hz
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
    have h : ¬((⟨t, ht⟩ : unitInterval) = 0 ∨ (⟨t, ht⟩ : unitInterval) = 1) := fun h => by
      obtain ⟨s, hs⟩ := sidePoint_mem_corners (s := ⟨f, i⟩) h
      exact hx s (congrArg P.toSurface hs).symm
    exact exists_isNatural_sidePoint (s := ⟨f, i⟩) (t := ⟨t, ht⟩) (hP _)
      ⟨ht.1.lt_of_ne fun e => h (.inl (Subtype.ext e.symm)),
        ht.2.lt_of_ne fun e => h (.inr (Subtype.ext e))⟩

end Published2.HalfTranslation.PolygonPresentation
