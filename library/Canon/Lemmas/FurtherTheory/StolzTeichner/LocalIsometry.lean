import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.ReducedManifold
import Canon.Lemmas.FurtherTheory.StolzTeichner.Subfamily

/-!
# Isometries over the identity are local homeomorphisms

Hence the boundary of a collar is mapped into the core of a bordism, and the core of a collar is
mapped to the parameters by an open map.

## Main results

* `FurtherTheory.EuclideanFamily.Isometry.isLocalHomeomorph`
* `FurtherTheory.Collar.exists_mem_core_iff`: near its points the core of a collar is where `z` is
  real.
* `FurtherTheory.Collar.isOpenMap_core`, `FurtherTheory.Bordism.isOpenMap_core`
* `FurtherTheory.Bordism.frontier_core`: the boundary of the core of a bordism.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{u}}

theorem EuclideanFamily.Isometry.proj_apply {S' : CSManifold.{u}} {f : Hom S' S}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} (φ : EuclideanFamily.Isometry f Y' Y)
    (y : Y'.total.space) : Y.proj (φ.map y) = f (Y'.proj y) :=
  congrArg (fun h : Hom Y'.total S => h y) φ.proj_comp

/-- An isometry over the identity of the parameters is a local homeomorphism. -/
theorem EuclideanFamily.Isometry.isLocalHomeomorph {Y' Y : EuclideanFamily S}
    (φ : EuclideanFamily.Isometry (.id S) Y' Y) : IsLocalHomeomorph φ.map := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => ?_
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  obtain ⟨V, g, W, h, h', hV, hy, e⟩ := φ.isometricAt c' hc' c hc y hyc' hyc
  refine ⟨W, W.2.mem_nhds hy, ?_⟩
  have hP' := (Y'.isOpenEmbedding c' hc').isOpenEmbedding_position
  have hP := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  choose α hα using fun s : V => exists_hasValue s.2 g.shift.z
  choose β hβ hβ' using fun s : V => g.norm_spin s.1 s.2
  have hα' := continuous_value hα
  have hβc := continuous_value hβ'
  have hβ0 : ∀ s, β s ^ 2 ≠ 0 := fun s =>
    pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hβ]; exact one_ne_zero))
  let Θ : V × ℂ ≃ₜ V × ℂ :=
    { toFun := fun x => (x.1, α x.1 + β x.1 ^ 2 * x.2)
      invFun := fun x => (x.1, (β x.1 ^ 2)⁻¹ * (x.2 - α x.1))
      left_inv := fun x => Prod.ext rfl (by
        change (β x.1 ^ 2)⁻¹ * (α x.1 + β x.1 ^ 2 * x.2 - α x.1) = x.2
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ (hβ0 _)])
      right_inv := fun x => Prod.ext rfl (by
        change α x.1 + β x.1 ^ 2 * ((β x.1 ^ 2)⁻¹ * (x.2 - α x.1)) = x.2
        rw [mul_inv_cancel_left₀ (hβ0 _), add_sub_cancel])
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine continuous_fst.prodMk (Continuous.mul (Continuous.inv₀ ?_ fun x => hβ0 _) ?_) <;>
          fun_prop }
  let Q' : W → V × ℂ := fun x => (⟨Y'.proj x.1, hV x.2⟩, (c'.position Y'.proj ⟨x.1, h x.2⟩).2)
  have hQ' : Topology.IsOpenEmbedding Q' := .of_comp Q' (V.isOpenEmbedding'.prodMap .id)
    (hP'.comp (Opens.isOpenEmbedding_of_le h))
  let ψ : W → c.domain := fun x => ⟨φ.map x.1, h' x.2⟩
  have hψ : Topology.IsOpenEmbedding ψ := .of_comp ψ hP (by
    have e : c.position Y.proj ∘ ψ = Prod.map Subtype.val id ∘ Θ ∘ Q' := funext fun x => by
      obtain ⟨w, hw⟩ := exists_hasValue (ψ x).2 c.coords.z
      refine (c.position_eq (ψ x) hw).trans (Prod.ext (φ.proj_apply _) ?_)
      exact ((hw.pullback φ.map).restrict h' x.2).unique x.2 (e.hasValue x.2 (hα ⟨_, hV x.2⟩)
        (hβ' ⟨_, hV x.2⟩) ((exists_hasValue (h x.2) c'.coords.z).choose_spec.restrict h x.2))
    rw [e]
    exact (V.isOpenEmbedding'.prodMap .id).comp (Θ.isOpenEmbedding.comp hQ'))
  exact c.domain.isOpenEmbedding'.comp hψ

/-- In a chart the coordinate `z` is real on the core of a collar. -/
theorem Collar.im_position (Y : Collar S) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.core.space} (hy : Y.incl y ∈ c.domain) :
    (c.position Y.proj ⟨Y.incl y, hy⟩).2.im = 0 := by
  obtain ⟨w, hw, hw'⟩ := c.coords.conj _ hy
  have h := hw.pullback Y.incl
  rw [Y.z_eq_zbar c hc] at h
  rw [c.position_eq _ hw]
  exact Complex.conj_eq_iff_im.1 ((hw'.pullback Y.incl).unique
    (show y ∈ Opens.comap Y.incl.toContinuousMap c.domain from hy) h)

/-- In a chart the core of a collar is an open subset of the product of the parameters and the real
line. -/
theorem Collar.isOpenEmbedding_position (Y : Collar S) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) :
    Topology.IsOpenEmbedding fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
      (Y.proj (Y.incl y), (c.position Y.proj ⟨Y.incl y, y.2⟩).2.re) := by
  let := Y.core.chartedSpace
  let := S.chartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin S.evenDim) × ℝ) (S.space × ℝ) := prodChartedSpace ..
  have hP := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  have hj : Continuous fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
      (⟨Y.incl y, y.2⟩ : c.domain) :=
    (Y.incl.toContinuousMap.continuous.comp continuous_subtype_val).subtype_mk _
  have hcont := ((Y.proj.comp Y.incl).toContinuousMap.continuous.comp
    continuous_subtype_val).prodMk (Complex.continuous_re.comp (hP.continuous.comp hj).snd)
  have hinj : Function.Injective fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
      (Y.proj (Y.incl y), (c.position Y.proj ⟨Y.incl y, y.2⟩).2.re) := fun x x' h => by
    rw [Prod.mk.injEq] at h
    have h' := hP.injective (a₁ := ⟨Y.incl x, x.2⟩) (a₂ := ⟨Y.incl x', x'.2⟩)
      (Prod.ext h.1 (Complex.ext h.2 ((Y.im_position hc x.2).trans (Y.im_position hc x'.2).symm)))
    exact Subtype.ext (Y.isEmbedding_incl.1.injective (congrArg Subtype.val h'))
  exact .of_continuous_injective_isOpenMap hcont hinj (Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin Y.core.evenDim)) (F := EuclideanSpace ℝ (Fin S.evenDim) × ℝ)
    (by simp [Y.evenDim_core]) continuous_id Function.injective_id
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
    hcont hinj)

/-- Near a point of the core the core of a collar consists of the points at which `z` is real in a
chart. -/
theorem Collar.exists_mem_core_iff (Y : Collar S) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ range Y.incl) (hyc : y ∈ c.domain) : ∃ W : Opens Y.total.space,
      y ∈ W ∧ ∀ x ∈ W, x ∈ range Y.incl ↔ ∃ r : ℝ, Y.total.HasValue c.coords.z x r := by
  have hf := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  let f := c.position Y.proj
  let F := fun y : Opens.comap Y.incl.toContinuousMap c.domain =>
    (Y.proj (Y.incl y), (f ⟨Y.incl y, y.2⟩).2.re)
  have hF : IsOpen ((fun x : c.domain => ((f x).1, (f x).2.re)) ⁻¹' range F) :=
    (Y.isOpenEmbedding_position hc).isOpen_range.preimage
      (hf.continuous.fst.prodMk (Complex.continuous_re.comp hf.continuous.snd))
  obtain ⟨y, rfl⟩ := hy
  refine ⟨subImage ⟨_, hF⟩, ⟨⟨_, hyc⟩, ⟨⟨y, hyc⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, ⟨y', h⟩, rfl⟩
  obtain ⟨w, hw⟩ := exists_hasValue x.2 c.coords.z
  have hx : f x = (Y.proj x.1, w) := c.position_eq x hw
  constructor
  · rintro ⟨y, hy⟩
    have h' : (f x).2.im = 0 :=
      (congrArg (fun x => (f x).2.im) (Subtype.ext hy)).symm.trans (Y.im_position hc (hy ▸ x.2))
    refine ⟨w.re, ?_⟩
    rw [hx] at h'
    rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext rfl h'.symm]
  · rintro ⟨r, hr⟩
    obtain rfl := hw.unique x.2 hr
    have h' := (Prod.mk.injEq ..).mp (h.trans (congrArg (fun p : S.space × ℂ => (p.1, p.2.re)) hx))
    exact ⟨y', congrArg Subtype.val (hf.injective (a₁ := ⟨Y.incl y', y'.2⟩) (a₂ := x)
      ((Prod.ext h'.1 (Complex.ext h'.2 (Y.im_position hc y'.2))).trans hx.symm))⟩

/-- The core of a collar is mapped to the parameters by an open map. -/
theorem Collar.isOpenMap_core (Y : Collar S) : IsOpenMap (Y.proj.comp Y.incl) := by
  refine isOpenMap_iff_nhds_le.2 fun y => ?_
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (Y.incl y)
  let O : Opens Y.core.space := Opens.comap Y.incl.toContinuousMap c.domain
  have h := (isOpenMap_fst.comp (Y.isOpenEmbedding_position hc).isOpenMap).nhds_le ⟨y, hyc⟩
  exact h.trans (O.isOpenEmbedding'.map_nhds_eq ⟨y, hyc⟩ ▸ le_rfl)

/-- An isometry that is defined near the core of a collar maps the core by a proper map. -/
theorem Collar.isProperMap_image (Y : Collar S) {Z : EuclideanFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) :
    IsProperMap fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩ :=
  isProperMap_of_comp_of_t2
    (φ.map.comp (Y.incl.lift fun y => h ⟨y, rfl⟩)).toContinuousMap.continuous
    Z.proj.toContinuousMap.continuous ((funext fun _ => hφ.proj_apply _ :
      (Z.proj ∘ fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩) = Y.proj.comp Y.incl) ▸
        Y.isProperMap_core)

/-- An isometry that is defined near the core of a collar maps the core to a closed set. -/
theorem Collar.isClosed_image_core (Y : Collar S) {Z : EuclideanFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) : IsClosed (φ.image (range Y.incl)) := by
  have e' : φ.image (range Y.incl) =
      range fun y : Y.core.space => φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩ := by
    ext x
    constructor
    · rintro ⟨⟨_, hy⟩, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
  exact e' ▸ (Y.isProperMap_image hφ h).isClosedMap.isClosed_range

theorem Collar.image_core_subset_closure (Y : Collar S) {M : CSManifold.{u}}
    (φ : LocalHom Y.total M) :
    φ.image (range Y.incl) ⊆ closure (φ.image Y.plus) ∩ closure (φ.image Y.minus) := by
  rintro _ ⟨y, hy, rfl⟩
  have e := φ.domain.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val
  have h := Y.core_subset_closure hy
  have hφ {s} := image_closure_subset_closure_image (s := s) φ.map.toContinuousMap.continuous
  exact ⟨hφ ⟨y, (e Y.plus).subset h.1, rfl⟩, hφ ⟨y, (e Y.minus).subset h.2, rfl⟩⟩

theorem Collar.exists_compl_image_mem_nhds (Y : Collar S) {Z : EuclideanFamily S}
    {φ : LocalHom Y.total Z.total}
    (hφ : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z φ)
    (h : range Y.incl ⊆ φ.domain) {x : Z.total.space} (hx : x ∉ φ.image (range Y.incl)) :
    ∃ V : Opens Y.total.space, range Y.incl ⊆ V ∧ (φ.image V)ᶜ ∈ nhds x := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.disjoint_iff.1
    (RegularSpace.regular (Y.isClosed_image_core hφ h) hx)
  obtain ⟨U, hU, hKU, hUs⟩ := mem_nhdsSet_iff_exists.1 hs
  refine ⟨subImage (Opens.comap φ.map.toContinuousMap ⟨U, hU⟩), fun y hy =>
    ⟨⟨y, h hy⟩, hKU ⟨_, hy, rfl⟩, rfl⟩, Filter.mem_of_superset ht ?_⟩
  rintro _ hz ⟨y, ⟨y', hy', e⟩, rfl⟩
  obtain rfl : y' = y := Subtype.ext e
  exact disjoint_left.1 hst (hUs hy') hz

namespace Bordism

variable {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁)

theorem isClosed_core : IsClosed B.core :=
  ((B.isIsometry_source.isOpenMap _ (Y₀.plus.2.preimage continuous_subtype_val)).union
    B.isOpen_image_minus).isClosed_compl

variable {B} in
/-- The core of a bordism contains a neighbourhood of each of its points outside the images of the
cores of its collars. -/
theorem mem_interior_core {x : B.surface.total.space} (hx : x ∈ B.core)
    (h₀ : x ∉ B.source.image (range Y₀.incl)) (h₁ : x ∉ B.target.image (range Y₁.incl)) :
    x ∈ interior B.core := by
  obtain ⟨V₀, hV₀, h₀⟩ :=
    Y₀.exists_compl_image_mem_nhds B.isIsometry_source B.core_subset_source h₀
  obtain ⟨V₁, hV₁, h₁⟩ :=
    Y₁.exists_compl_image_mem_nhds B.isIsometry_target B.core_subset_target h₁
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h₀, h₁, mem_interior_iff_mem_nhds.1 (B.isThickening V₀ V₁ hV₀ hV₁ hx)]
    with z hz₀ hz₁ hz
  rcases hz with (hz | hz) | hz
  · exact hz
  · exact (hz₀ (B.source.image_mono inter_subset_left hz)).elim
  · exact (hz₁ (B.target.image_mono inter_subset_left hz)).elim

/-- The boundary of the core of a bordism consists of the images of the cores of its collars. -/
theorem frontier_core :
    frontier B.core = B.source.image (range Y₀.incl) ∪ B.target.image (range Y₁.incl) := by
  have h {s : Set B.surface.total.space} (hs : s ⊆ B.coreᶜ) : closure s ⊆ (interior B.core)ᶜ :=
    closure_compl (s := B.core) ▸ closure_mono hs
  have h' : B.source.image Y₀.plus ∪ B.target.image Y₁.minus ⊆ B.coreᶜ := (compl_compl _).superset
  rw [B.isClosed_core.frontier_eq]
  refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) fun x hx => ?_)
  · by_contra hn
    exact hx.2 (mem_interior_core hx.1 (fun h => hn (.inl h)) fun h => hn (.inr h))
  · exact ⟨B.image_source_core_subset hx,
      h (subset_union_left.trans h') (Y₀.image_core_subset_closure _ hx).1⟩
  · exact ⟨B.image_target_core_subset hx,
      h (subset_union_right.trans h') (Y₁.image_core_subset_closure _ hx).2⟩

/-- The core of a bordism is mapped to the parameters by an open map. -/
theorem isOpenMap_core : IsOpenMap fun x : B.core => B.surface.proj x.1 := by
  have key {X : Type u} [TopologicalSpace X] {k : X → B.core} (hk : Continuous k)
      (h : IsOpenMap fun x => B.surface.proj (k x).1) (x : X) : nhds (B.surface.proj (k x).1) ≤
        (nhds (k x)).map fun x : B.core => B.surface.proj x.1 :=
    (h.nhds_le x).trans (Filter.map_map.symm.trans_le (Filter.map_mono hk.continuousAt))
  have key' (Y : Collar S) {φ : LocalHom Y.total B.surface.total}
      (hφ : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily B.surface φ)
      (h : range Y.incl ⊆ φ.domain) (h' : φ.image (range Y.incl) ⊆ B.core) {x : B.core}
      (hx : x.1 ∈ φ.image (range Y.incl)) : nhds (B.surface.proj x.1) ≤
        (nhds x).map fun x : B.core => B.surface.proj x.1 := by
    obtain ⟨_, _⟩ := x
    obtain ⟨⟨_, _⟩, ⟨y, rfl⟩, rfl⟩ := hx
    have e : (fun y => B.surface.proj (φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩)) = Y.proj.comp Y.incl :=
      funext fun y => hφ.proj_apply _
    exact key (k := fun y => ⟨φ.map ⟨Y.incl y, h ⟨y, rfl⟩⟩, h' ⟨_, ⟨y, rfl⟩, rfl⟩⟩)
      ((φ.map.comp (Y.incl.lift fun y => h ⟨y, rfl⟩)).toContinuousMap.continuous.subtype_mk _)
        (e ▸ Y.isOpenMap_core) y
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  by_cases h₀ : x.1 ∈ B.source.image (range Y₀.incl)
  · exact key' Y₀ B.isIsometry_source B.core_subset_source B.image_source_core_subset h₀
  by_cases h₁ : x.1 ∈ B.target.image (range Y₁.incl)
  · exact key' Y₁ B.isIsometry_target B.core_subset_target B.image_target_core_subset h₁
  exact key (k := fun x : interior B.core => ⟨x.1, interior_subset x.2⟩) (by fun_prop)
    (B.surface.isOpenMap_proj.comp isOpen_interior.isOpenMap_subtype_val)
      ⟨x.1, mem_interior_core x.2 h₀ h₁⟩

end Bordism

end FurtherTheory

end
