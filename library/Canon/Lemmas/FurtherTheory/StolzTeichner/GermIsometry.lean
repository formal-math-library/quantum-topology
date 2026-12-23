import Canon.Lemmas.FurtherTheory.StolzTeichner.GermMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.Subfamily

/-!
# Isometries between open subsets of families

## Main definitions

* `FurtherTheory.EuclideanFamily.IsIsometry f Y' Y φ`: the morphism `φ` from an open subset of `Y'`
  to `Y` is an isometry over `f`.
* `FurtherTheory.EuclideanFamily.IsIsometricGerm f Y' Y φ`: the same for germs.

## Main results

* `FurtherTheory.EuclideanFamily.IsIsometry.comp`: isometries compose.
* `FurtherTheory.EuclideanFamily.IsIsometry.isOpenMap`: isometries over the identity of the
  parameters are open maps.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {S S' S'' : CSManifold.{u}}

/-- A morphism from an open subset of the family `Y'` to the family `Y` is an isometry over the
morphism `f` of parameter spaces if it is one of the open subset, which is again a family. -/
def EuclideanFamily.IsIsometry (f : Hom S' S) (Y' : EuclideanFamily S') (Y : EuclideanFamily S)
    (φ : LocalHom Y'.total Y.total) : Prop :=
  ∃ i : Isometry f (Y'.sub φ.domain) Y, i.map = φ.map

namespace EuclideanFamily

theorem Isometry.isIsometry {f : Hom S' S} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}
    (φ : Isometry f Y' Y) : IsIsometry f Y' Y (.ofHom φ.map) :=
  ⟨φ.comp (Y'.subIncl ⊤), rfl⟩

/-- The isometry of the open subset. -/
def IsIsometry.toIsometry {f : Hom S' S} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}
    {φ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y φ) :
    Isometry f (Y'.sub φ.domain) Y where
  map := φ.map
  proj_comp := let ⟨i, hi⟩ := h; hi ▸ i.proj_comp
  isometricAt := let ⟨i, hi⟩ := h; hi ▸ i.isometricAt

theorem isIsometry_id (Y : EuclideanFamily S) : IsIsometry (.id S) Y Y (.ofHom (.id Y.total)) :=
  Isometry.isIsometry (f := .id S) (Y' := Y) (Y := Y)
    ⟨.id _, rfl, fun c' hc' c hc y hy hy' => Y.isometricAt c' hc' c hc y hy hy'⟩

theorem IsIsometry.comp {f : Hom S' S} {f' : Hom S'' S'} {Y'' : EuclideanFamily S''}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} {ψ : LocalHom Y'.total Y.total}
    {φ : LocalHom Y''.total Y'.total} (hψ : IsIsometry f Y' Y ψ) (hφ : IsIsometry f' Y'' Y' φ) :
    IsIsometry (f.comp f') Y'' Y (ψ.comp φ) :=
  ⟨hψ.toIsometry.comp ((hφ.toIsometry.comp ((Y''.subIncl _).lift fun x =>
    (LocalHom.mem_domain_comp.1 x.2).1)).lift fun x => (LocalHom.mem_domain_comp.1 x.2).2), rfl⟩

theorem IsIsometry.proj_apply {f : Hom S' S} {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}
    {φ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y φ) (y : φ.domain) :
    Y.proj (φ.map y) = f (Y'.proj y.1) :=
  congrArg (fun k : Hom (Y'.total.sub φ.domain) S => k y) h.toIsometry.proj_comp

/-- An isometry over the identity of the parameters is an open map. -/
theorem IsIsometry.isOpenMap {Y' Y : EuclideanFamily S} {φ : LocalHom Y'.total Y.total}
    (h : IsIsometry (.id S) Y' Y φ) : IsOpenMap φ.map := by
  refine IsOpenMap.of_nhds_le fun y N hN => ?_
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y.1
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  obtain ⟨V, g, W, h₁, h₂, hV, hy, e⟩ := h.toIsometry.isometricAt _ ⟨c', hc', rfl⟩ c hc y
    hyc' hyc
  have hce' := Y'.isOpenEmbedding c' hc'
  obtain ⟨O', hO', hcO', hu'⟩ := hce'
  -- the inverse isometry, on the part of the domain of `c` over `V`
  let U₀ : Opens Y.total.space := c.domain ⊓ Opens.comap Y.proj.toContinuousMap V
  let m₀ : PlanePoint Y.total U₀ :=
    (g⁻¹.along Y.proj inf_le_right).act (c.coords.restrict inf_le_left)
  choose w hw using fun x : U₀ => exists_hasValue x.2 m₀.z
  let U₁ : Opens Y.total.space := subImage ⟨{x : U₀ | (Y.proj x.1, w x) ∈ O'}, hO'.preimage
    ((Y.proj.toContinuousMap.continuous.comp continuous_subtype_val).prodMk (continuous_value hw))⟩
  have hU₁ : U₁ ≤ U₀ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  let m : PlanePoint (Y.total.sub U₁) ⊤ :=
    (m₀.pullback (Y.total.incl U₁)).restrict (top_le_comap fun x => hU₁ x.2)
  have hm : ∀ x : U₁, (Y.total.sub U₁).HasValue m.z x (w ⟨x.1, hU₁ x.2⟩) := fun x =>
    ((hw ⟨x.1, hU₁ x.2⟩).pullback (Y.total.incl U₁)).restrict _ trivial
  obtain ⟨k, ⟨hk, hkp, hkm⟩, -⟩ := hu' _ (Y.proj.comp (Y.total.incl U₁)) m fun x => by
    refine ⟨_, hm x, ?_⟩
    obtain ⟨_, x, hx, rfl⟩ := x
    exact hx
  -- the values of the coordinates of `x` and its image under the inverse isometry
  have hk' : ∀ x : U₁, Y'.total.HasValue c'.coords.z (k x) (w ⟨x.1, hU₁ x.2⟩) := fun x => by
    obtain ⟨r, hr⟩ := exists_hasValue (hk x) c'.coords.z
    have hr' := hr.pullback k
    rw [show k.pullback c'.domain c'.coords.z = _ from congrArg PlanePoint.z hkm] at hr'
    have hx : x ∈ Opens.comap k.toContinuousMap c'.domain := hk x
    exact HasValue.unique hx hr' ((hm x).restrict le_top hx) ▸ hr
  have hkp' : ∀ x : U₁, Y'.proj (k x) = Y.proj x.1 := fun x =>
    congrArg (fun f : Hom (Y.total.sub U₁) S => f x) hkp
  have hg : c.coords.restrict inf_le_left = (g.along Y.proj (W := U₀) inf_le_right).act m₀ := by
    rw [← PlaneIsometry.mul_act, ← PlaneIsometry.along_mul, mul_inv_cancel, PlaneIsometry.along_one,
      PlaneIsometry.one_act]
  -- a point of `W` is sent to `x` if and only if it is the image of `x` under the inverse isometry
  have key : ∀ (x : U₀) (n : φ.domain), n ∈ W → Y'.proj n.1 = Y.proj x.1 →
      (Y'.total.HasValue c'.coords.z n.1 (w x) ↔ φ.map n = x.1) := fun x n hn hp => by
    obtain ⟨a, ha⟩ := exists_hasValue (show Y.proj x.1 ∈ V from x.2.2) g.shift.z
    obtain ⟨v, hv, hv'⟩ := g.norm_spin _ x.2.2
    have hv0 : v ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
    have hx : Y.total.HasValue c.coords.z x.1 (a + v ^ 2 * w x) := (hasValue_restrict_iff _ x.2).1
      ((PlaneIsometry.sends_iff.2 hg).hasValue x.2 ha hv' (hw x))
    have hnc : n.1 ∈ c'.domain := h₁ hn
    obtain ⟨r, hr⟩ := exists_hasValue hnc c'.coords.z
    obtain ⟨s, hs⟩ := exists_hasValue (show φ.map n ∈ c.domain from h₂ hn) c.coords.z
    have hrs := ((hs.pullback φ.map).restrict h₂ hn).unique hn (e.hasValue hn (hp ▸ ha) (hp ▸ hv')
      ((hr.pullback (Y'.total.incl φ.domain)).restrict h₁ hn))
    constructor
    · intro hw'
      obtain rfl := hr.unique hnc hw'
      exact (Y.isOpenEmbedding c hc).eq_of_hasValue (h₂ hn) x.2.1 ((h.proj_apply n).trans hp)
        (hrs ▸ hs) hx
    · intro he
      have h := (he ▸ hs : Y.total.HasValue c.coords.z x.1 s).unique x.2.1 hx
      exact mul_left_cancel₀ hv0 (add_left_cancel (hrs.symm.trans h)) ▸ hr
  have hyV : Y.proj (φ.map y) ∈ V := by
    rw [h.proj_apply]
    exact hV hy
  have hy₀ := (key ⟨φ.map y, hyc, hyV⟩ y hy (h.proj_apply y).symm).2 rfl
  have hy₁ : φ.map y ∈ U₁ := by
    obtain ⟨r, hr, hrO⟩ := hcO' y.1 hyc'
    refine ⟨⟨φ.map y, hyc, hyV⟩, ?_, rfl⟩
    change (Y.proj (φ.map y), _) ∈ O'
    rw [hy₀.unique hyc' hr, h.proj_apply]
    exact hrO
  have hky : k ⟨φ.map y, hy₁⟩ = y.1 := (Y'.isOpenEmbedding c' hc').eq_of_hasValue (hk _) hyc'
    ((hkp' _).trans (h.proj_apply y)) (hk' _) hy₀
  obtain ⟨P, hPN, hP, hyP⟩ := mem_nhds_iff.1 (Filter.inter_mem hN (W.2.mem_nhds hy))
  have hQ : IsOpen {x : U₁ | k x ∈ subImage ⟨P, hP⟩} :=
    (subImage ⟨P, hP⟩).2.preimage k.toContinuousMap.continuous
  refine Filter.mem_of_superset ((U₁.2.isOpenMap_subtype_val _ hQ).mem_nhds
    ⟨⟨φ.map y, hy₁⟩, ⟨y, hyP, hky.symm⟩, rfl⟩) ?_
  rintro _ ⟨x, ⟨n, hn, hnx⟩, rfl⟩
  have hx := (key ⟨x.1, hU₁ x.2⟩ n (hPN hn).2 (hnx ▸ hkp' x)).1 (hnx ▸ hk' x)
  exact hx ▸ (hPN hn).1

/-- A germ of morphisms between two families is isometric if it belongs to an isometry. -/
def IsIsometricGerm (f : Hom S' S) (Y' : EuclideanFamily S') (Y : EuclideanFamily S)
    {A : Set Y'.total.space} {B : Set Y.total.space} (φ : Germ A B) : Prop :=
  ∃ κ, φ = Quot.mk _ κ ∧ IsIsometry f Y' Y κ.1

theorem IsIsometricGerm.comp {f : Hom S' S} {f' : Hom S'' S'} {Y'' : EuclideanFamily S''}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} {A : Set Y''.total.space}
    {B : Set Y'.total.space} {C : Set Y.total.space} {ψ : Germ B C} {φ : Germ A B}
    (hψ : IsIsometricGerm f Y' Y ψ) (hφ : IsIsometricGerm f' Y'' Y' φ) :
    IsIsometricGerm (f.comp f') Y'' Y (ψ.comp φ) := by
  obtain ⟨χ, rfl, hχ⟩ := hψ
  obtain ⟨ω, rfl, hω⟩ := hφ
  exact ⟨_, rfl, hχ.comp hω⟩

end EuclideanFamily

end FurtherTheory
