import Canon.Lemmas.FurtherTheory.StolzTeichner.AxisCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.FamilyUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.HalfPlane

/-!
# Pullbacks of collars

## Main definitions

* `FurtherTheory.Collar.IsPullback φ`: the isometry `φ` is the projection of a pullback of collars.

## Main results

* `FurtherTheory.Collar.isAxis`: the core of a collar is an axis of its surfaces.
* `FurtherTheory.Collar.exists_pullback`: a collar over `S` has a pullback along every morphism
  to `S`.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

namespace FurtherTheory

open CSManifold

/-- If an isometry of the plane preserves the condition `z = z̄` at two points that differ by a real
translation, then it multiplies `z - z̄` by the square of its rotation. -/
theorem PlaneIsometry.act_z_sub_zbar {M : CSManifold.{0}} {U : Opens M.space}
    (G : PlaneIsometry M U) {m m₀ m₁ : PlanePoint M U} {t : ℂ} (ht : t ≠ 0) (h₀ : m₀.zbar = m₀.z)
    (h₁ : m₁.z = m₀.z + algebraMap ℂ _ t) (h₁' : m₁.zbar = m₁.z) (hθ₀ : m₀.θ = m.θ)
    (hθ₁ : m₁.θ = m.θ) (e₀ : (G.act m₀).z = (G.act m₀).zbar)
    (e₁ : (G.act m₁).z = (G.act m₁).zbar) :
    (G.act m).z - (G.act m).zbar = (G.spin : M.functions U) ^ 2 * (m.z - m.zbar) := by
  change G.shift.z + G.spin ^ 2 * m₀.z = G.shift.zbar + ↑G.spin⁻¹ ^ 2 * m₀.zbar +
    G.shift.θ * (↑G.spin⁻¹ * m₀.θ) at e₀
  change G.shift.z + G.spin ^ 2 * m₁.z = G.shift.zbar + ↑G.spin⁻¹ ^ 2 * m₁.zbar +
    G.shift.θ * (↑G.spin⁻¹ * m₁.θ) at e₁
  change G.shift.z + G.spin ^ 2 * m.z - (G.shift.zbar + ↑G.spin⁻¹ ^ 2 * m.zbar +
    G.shift.θ * (↑G.spin⁻¹ * m.θ)) = _
  rw [h₀, hθ₀] at e₀
  rw [h₁', h₁, hθ₁] at e₁
  have h := congrArg₂ (· - ·) e₁ e₀
  have hs : (G.spin : M.functions U) ^ 2 = ↑G.spin⁻¹ ^ 2 := by
    have h' : (G.spin : M.functions U) ^ 2 * algebraMap ℂ _ t =
        ↑G.spin⁻¹ ^ 2 * algebraMap ℂ _ t := by
      simp only [mul_add] at h
      refine Eq.trans ?_ (h.trans ?_) <;> abel
    have := congrArg (· * algebraMap ℂ (M.functions U) t⁻¹) h'
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, mul_one] using this
  rw [← hs] at e₀ ⊢
  have e₂ : G.shift.z = G.shift.zbar + G.shift.θ * (↑G.spin⁻¹ * m.θ) := by
    refine add_right_cancel (e₀.trans ?_)
    abel
  rw [e₂, mul_sub]
  abel

/-- The point of the line `z = z̄` below or above a point of the plane, moved by a real number. -/
def PlanePoint.flatten {M : CSManifold.{0}} {U : Opens M.space} (m : PlanePoint M U) (t : ℝ) :
    PlanePoint M U where
  z := (2⁻¹ : ℂ) • (m.z + m.zbar) + algebraMap ℂ _ t
  zbar := (2⁻¹ : ℂ) • (m.z + m.zbar) + algebraMap ℂ _ t
  θ := m.θ
  parity_z := by
    rw [map_add, (M.functions U).parity_smul, map_add, m.parity_z, m.parity_zbar,
      (M.functions U).parity_algebraMap]
  parity_zbar := by
    rw [map_add, (M.functions U).parity_smul, map_add, m.parity_z, m.parity_zbar,
      (M.functions U).parity_algebraMap]
  parity_θ := m.parity_θ
  conj x hx := by
    obtain ⟨w, hw, hw'⟩ := m.conj x hx
    have h := ((hw.add hx hw').smul hx 2⁻¹).add hx (M.hasValue_algebraMap hx (t : ℂ))
    refine ⟨_, h, ?_⟩
    rw [Complex.add_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_inv₀,
      map_ofNat]
    rwa [Complex.add_conj] at h

/-- The value of the point on the line. -/
theorem PlanePoint.hasValue_flatten {M : CSManifold.{0}} {U : Opens M.space} (m : PlanePoint M U)
    (t : ℝ) {x : M.space} (hx : x ∈ U) {w : ℂ} (hw : M.HasValue m.z x w) :
    M.HasValue (m.flatten t).z x (w.re + t : ℝ) := by
  obtain ⟨w', hw₁, hw₂⟩ := m.conj x hx
  obtain rfl := hw.unique hx hw₁
  have h := ((hw₁.add hx hw₂).smul hx 2⁻¹).add hx (M.hasValue_algebraMap hx (t : ℂ))
  rwa [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
    inv_mul_cancel_left₀ two_ne_zero, ← Complex.ofReal_add] at h

variable {S : CSManifold.{0}}

namespace Collar

/-- Near a point of the core all points of the line `z = z̄` that have the same parameter as a point
nearby and differ from it by a small real number belong to a given open set. -/
theorem exists_flat (Y : Collar S) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {y : Y.total.space}
    (hy : y ∈ range Y.incl) {U : Opens Y.total.space} (hU : U ≤ c.domain) (hyU : y ∈ U) :
    ∃ (W : Opens Y.total.space) (ε : ℝ), y ∈ W ∧ W ≤ U ∧ ε ≠ 0 ∧ ∀ x ∈ W, ∀ w,
      Y.total.HasValue c.coords.z x w → ∀ t ∈ ({0, ε} : Set ℝ), ∃ x' ∈ U, Y.proj x' = Y.proj x ∧
        Y.total.HasValue c.coords.z x' (w.re + t : ℝ) := by
  have hf := (Y.isOpenEmbedding c hc).isOpenEmbedding_position
  obtain ⟨W₁, hyW₁, hW₁⟩ := Y.exists_mem_core_iff hc hy (hU hyU)
  obtain ⟨r, hr⟩ := (hW₁ y hyW₁).1 hy
  have hN : c.position Y.proj '' (Subtype.val ⁻¹' U) ∈ 𝓝 (Y.proj y, (r : ℂ)) :=
    (hf.isOpenMap _ (U.2.preimage continuous_subtype_val)).mem_nhds
      ⟨⟨y, hU hyU⟩, hyU, c.position_eq ⟨y, hU hyU⟩ hr⟩
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.1 hD
  let O : Set c.domain := Subtype.val ⁻¹' U ∩
    c.position Y.proj ⁻¹' (interior A ×ˢ Metric.ball (r : ℂ) (δ / 2))
  have hO : IsOpen O := (U.2.preimage continuous_subtype_val).inter
    ((isOpen_interior.prod Metric.isOpen_ball).preimage hf.continuous)
  refine ⟨⟨_, c.domain.isOpenEmbedding'.isOpenMap _ hO⟩, δ / 2, ⟨⟨y, hU hyU⟩, ⟨hyU, ?_⟩, rfl⟩, ?_,
    (half_pos hδ).ne', ?_⟩
  · rw [mem_preimage, c.position_eq ⟨y, hU hyU⟩ hr]
    exact ⟨mem_interior_iff_mem_nhds.2 hA, Metric.mem_ball_self (half_pos hδ)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ w hw t ht
  rw [mem_preimage, c.position_eq x hw] at hx
  have ht' : |t| ≤ δ / 2 := by
    rcases ht with rfl | rfl
    · rw [abs_zero]
      exact (half_pos hδ).le
    · exact (abs_of_pos (half_pos hδ)).le
  have hwt : ((w.re + t : ℝ) : ℂ) ∈ Metric.ball (r : ℂ) δ := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_right_comm]
    refine (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le ?_ ht').trans_eq (add_halves δ))
    exact (Complex.abs_re_le_norm (w - r)).trans_lt (mem_ball_iff_norm.1 hx.2)
  obtain ⟨x', hx', e⟩ := hAD (mk_mem_prod (interior_subset hx.1) (hδD hwt))
  obtain ⟨w', hw'⟩ := exists_hasValue x'.2 c.coords.z
  rw [c.position_eq x' hw', Prod.mk.injEq] at e
  exact ⟨x'.1, hx', e.1, e.2 ▸ hw'⟩

/-- The core of a collar is an axis. -/
theorem isAxis (Y : Collar S) : Y.toEuclideanFamily.IsAxis (range Y.incl) where
  mem_iff c hc y hy hyc := Y.exists_mem_core_iff hc hy hyc
  exists_mul c hc c' hc' y hy hyc hyc' := by
    obtain ⟨V, g, W₀, h, h', hV, hyW₀, e⟩ := Y.isometricAt c hc c' hc' y hyc hyc'
    obtain ⟨W₁, hyW₁, hW₁⟩ := Y.exists_mem_core_iff hc hy hyc
    obtain ⟨W, ε, hyW, hW, hε, hWε⟩ :=
      Y.exists_flat hc hy (inf_le_left.trans h : W₀ ⊓ W₁ ≤ c.domain) ⟨hyW₀, hyW₁⟩
    let i := Y.total.incl W
    have hi : ∀ x, i x ∈ W₀ := fun x => (hW x.2).1
    let m := (c.coords.pullback i).restrict (top_le_comap fun x => h (hi x))
    have hp : ∀ x, i x ∈ Opens.comap Y.proj.toContinuousMap V := fun x => hV (hi x)
    let G : PlaneIsometry (Y.total.sub W) ⊤ := g.along (Y.proj.comp i) (top_le_comap hp)
    have hG : ∀ (k : Hom (Y.total.sub W) Y.total) (hk : ∀ x, k x ∈ W₀),
        Y.proj.comp k = Y.proj.comp i →
          (c'.coords.pullback k).restrict (top_le_comap fun x => h' (hk x)) =
            G.act ((c.coords.pullback k).restrict (top_le_comap fun x => h (hk x))) := by
      intro k hk hki
      have he := PlaneIsometry.sends_iff.1 (e.pullback k (top_le_comap hk))
      have hG' : ∀ q (hq : ⊤ ≤ Opens.comap q.toContinuousMap V), q = Y.proj.comp i →
          g.along q hq = G := by
        rintro _ _ rfl
        rfl
      exact (PlanePoint.restrict_pullback h' _ _).symm.trans (he.trans
        (congrArg₂ PlaneIsometry.act (hG' _ _ hki) (PlanePoint.restrict_pullback h _ _)))
    have key : ∀ t ∈ ({0, ε} : Set ℝ), (G.act (m.flatten t)).z = (G.act (m.flatten t)).zbar := by
      intro t ht
      have hm : ∀ x, ∃ w, Y.total.HasValue c.coords.z (i x) w ∧
          (Y.total.sub W).HasValue m.z x w := fun x => by
        obtain ⟨w, hw⟩ := exists_hasValue (h (hi x)) c.coords.z
        exact ⟨w, hw, (hw.pullback i).restrict _ trivial⟩
      obtain ⟨k, hk, ⟨hkc, hkp, hkm⟩, -⟩ := (Y.isOpenEmbedding c hc).existsUnique_hom
        (U := W₀ ⊓ W₁) (f := Y.proj.comp i) (m := m.flatten t) fun x => by
          obtain ⟨w, hw, hw'⟩ := hm x
          obtain ⟨x', hx', hp', hv⟩ := hWε (i x) x.2 w hw t ht
          exact ⟨x', hx', h hx'.1, hp', _, hv, m.hasValue_flatten t trivial hw'⟩
      have hkm' : (c.coords.pullback k).restrict (top_le_comap hkc) = m.flatten t := by
        rw [hkm, PlanePoint.restrict_restrict, PlanePoint.restrict_refl]
      have hkC : ∀ x, k x ∈ range Y.incl := fun x => by
        obtain ⟨w, hw, hw'⟩ := hm x
        obtain ⟨v, hv⟩ := exists_hasValue (hkc x) c.coords.z
        have hv' := (hv.pullback k).restrict (top_le_comap hkc) (x := x) trivial
        rw [show (Y.total.sub W).restrict (top_le_comap hkc) (k.pullback _ c.coords.z) = _ from
          congrArg PlanePoint.z hkm'] at hv'
        exact (hW₁ (k x) (hk x).2).2
          ⟨_, hv'.unique (U := ⊤) trivial (m.hasValue_flatten t trivial hw') ▸ hv⟩
      obtain ⟨l, rfl, -⟩ := Y.existsUnique_comp_eq hkC fun x => ⟨c, hc, hkc x,
        (k.onOpen_eq_zero_iff hkc).1 ((map_sub (k.onOpen _ hkc).toAlgHom _ _).trans
          (sub_eq_zero.2 ((congrArg PlanePoint.z hkm').trans
            (congrArg PlanePoint.zbar hkm').symm)))⟩
      rw [← hkm', ← hG _ (fun x => (hk x).1) hkp]
      exact congrArg (fun a => (Y.total.sub W).restrict _ (l.pullback _ a)) (Y.z_eq_zbar c' hc')
    have hu := G.act_z_sub_zbar (m := m) (m₀ := m.flatten 0) (m₁ := m.flatten ε) (t := ε)
      (Complex.ofReal_ne_zero.2 hε) rfl (by
        change _ + algebraMap ℂ _ _ = _ + algebraMap ℂ _ _ + algebraMap ℂ _ _
        rw [Complex.ofReal_zero, map_zero, add_zero])
      rfl rfl rfl (key 0 (.inl rfl)) (key ε (.inr rfl))
    rw [← hG i hi rfl] at hu
    have hb := (isIsoOnto_incl Y.total W).bijective_onOpen
    obtain ⟨u, hu'⟩ := hb.2 ((G.spin : (Y.total.sub W).functions ⊤) ^ 2)
    refine ⟨W, fun _ hx => h (hW hx).1, fun _ hx => h' (hW hx).1, u, hyW, hb.1 ?_⟩
    rw [map_mul, hu', Hom.onOpen_restrict', Hom.onOpen_restrict', map_sub, map_sub]
    exact hu

end Collar

variable {S' S'' : CSManifold.{0}}

/-- Near each point of the domain of a chart the coordinate `z` takes all values near its value. -/
theorem PlaneChart.IsOpenEmbedding.frequently {M : CSManifold.{0}} {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) {x : M.space} (hx : x ∈ c.domain) {w : ℂ}
    (hw : M.HasValue c.coords.z x w) {P : Set ℂ} (hP : w ∈ closure P) :
    ∃ᶠ x' in 𝓝 x, ∃ w' ∈ P, M.HasValue c.coords.z x' w' := by
  refine frequently_nhds_iff.2 fun O hxO hO => ?_
  have hf := hc.isOpenEmbedding_position
  have hN : IsOpen ((fun w' => (p x, w')) ⁻¹' (c.position p '' (Subtype.val ⁻¹' O))) :=
    (hf.isOpenMap _ (hO.preimage continuous_subtype_val)).preimage (.prodMk_right _)
  obtain ⟨w', ⟨x', hx', e⟩, hw'⟩ := mem_closure_iff.1 hP _ hN
    ⟨⟨x, hx⟩, hxO, c.position_eq ⟨x, hx⟩ hw⟩
  obtain ⟨v, hv⟩ := exists_hasValue x'.2 c.coords.z
  rw [c.position_eq x' hv, Prod.mk.injEq] at e
  exact ⟨x', hx', w', hw', e.2 ▸ hv⟩

/-- The preimage of an axis is an axis for the pullbacks of the charts. -/
theorem EuclideanFamily.IsAxis.preimage {Y : EuclideanFamily S} {C : Set Y.total.space}
    (h : Y.IsAxis C) {Y' : EuclideanFamily S'} {φ : Hom Y'.total Y.total}
    (hφ : Y'.atlas = (fun c => c.pullback φ) '' Y.atlas) : Y'.IsAxis (φ ⁻¹' C) where
  mem_iff := by
    rw [hφ]
    rintro _ ⟨c, hc, rfl⟩ y hy hyc
    obtain ⟨W, hyW, hW⟩ := h.mem_iff c hc (φ y) hy hyc
    exact ⟨Opens.comap φ.toContinuousMap (W ⊓ c.domain), ⟨hyW, hyc⟩, fun x hx =>
      (hW (φ x) hx.1).trans (exists_congr fun r => (hasValue_pullback_iff φ hx.2).symm)⟩
  exists_mul := by
    rw [hφ]
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hyc hyc'
    obtain ⟨W, h₁, h₂, u, hyW, e⟩ := h.exists_mul c hc c' hc' (φ y) hy hyc hyc'
    refine ⟨Opens.comap φ.toContinuousMap W, fun _ hx => h₁ hx, fun _ hx => h₂ hx, φ.pullback W u,
      hyW, ?_⟩
    have hr : ∀ (d : PlaneChart Y.total) (hd : W ≤ d.domain), Y'.total.restrict
        (fun _ hx => hd hx) ((d.pullback φ).coords.z - (d.pullback φ).coords.zbar) =
          φ.pullback W (Y.total.restrict hd (d.coords.z - d.coords.zbar)) := fun d hd =>
      ((φ.pullback_restrict hd _).trans
        (congrArg _ (map_sub (φ.pullback d.domain).toAlgHom _ _))).symm
    rw [hr c' h₂, hr c h₁, e, map_mul]

namespace Collar

/-- If the charts of a family are pullbacks of those of a collar, then the preimage of the core lies
in the closures of the preimages of the sides. -/
theorem preimage_core_subset (Y : Collar S) {Y' : EuclideanFamily S'} {φ : Hom Y'.total Y.total}
    (hφ : Y'.atlas = (fun c => c.pullback φ) '' Y.atlas) :
    φ ⁻¹' range Y.incl ⊆ closure (φ ⁻¹' Y.plus) ∩ closure (φ ⁻¹' Y.minus) := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := Y.exists_chart (φ x)
  obtain ⟨W, hxW, hW⟩ := Y.exists_mem_core_iff hc hx hxc
  obtain ⟨r, hr⟩ := (hW _ hxW).1 hx
  obtain ⟨σ, hσ, h⟩ := Y.exists_sign hx hc hxc
  have h' := φ.toContinuousMap.continuous.continuousAt.eventually (h.and (c.domain.2.mem_nhds hxc))
  have key : ∀ P : Set ℂ, (r : ℂ) ∈ closure P →
      ∃ᶠ x' in 𝓝 x, ∃ w ∈ P, Y.total.HasValue c.coords.z (φ x') w := fun P hP =>
    (((Y'.isOpenEmbedding _ (hφ ▸ ⟨c, hc, rfl⟩)).frequently (c := c.pullback φ) hxc (hr.pullback φ)
      hP).and_eventually h').mono fun x' ⟨⟨w, hw, hv⟩, hx'⟩ =>
        ⟨w, hw, (hasValue_pullback_iff φ hx'.2).1 hv⟩
  have hP : (r : ℂ) ∈ closure {w : ℂ | 0 < w.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    exact (Complex.ofReal_im r).ge
  have hN : (r : ℂ) ∈ closure {w : ℂ | w.im < 0} := by
    rw [Complex.closure_setOfPred_im_lt]
    exact (Complex.ofReal_im r).le
  rw [mem_inter_iff, mem_closure_iff_frequently, mem_closure_iff_frequently]
  rcases hσ with rfl | rfl
  · exact ⟨((key _ hP).and_eventually h').mono fun x' ⟨⟨w, hw, hv⟩, hx', _⟩ =>
      (hx' w hv).1.2 ((one_mul w.im).symm ▸ hw), ((key _ hN).and_eventually h').mono
        fun x' ⟨⟨w, hw, hv⟩, hx', _⟩ => (hx' w hv).2.2 ((one_mul w.im).symm ▸ hw)⟩
  · exact ⟨((key _ hN).and_eventually h').mono fun x' ⟨⟨w, hw, hv⟩, hx', _⟩ =>
      (hx' w hv).1.2 ((neg_one_mul w.im).symm ▸ neg_pos.2 hw), ((key _ hP).and_eventually h').mono
        fun x' ⟨⟨w, hw, hv⟩, hx', _⟩ =>
          (hx' w hv).2.2 ((neg_one_mul w.im).symm ▸ neg_lt_zero.2 hw)⟩

variable {f : Hom S' S} {g : Hom S'' S'} {Y'' : Collar S''} {Y' : Collar S'} {Y : Collar S}

/-- The isometry `φ` makes the collar `Y'` a pullback of `Y`: so it does with the surfaces, and the
core and the sides of `Y'` are the preimages of those of `Y`. -/
structure IsPullback (φ : EuclideanFamily.Isometry f Y'.toEuclideanFamily Y.toEuclideanFamily) :
    Prop extends φ.IsPullback where
  isMap : IsMap f Y' Y (.ofHom φ.map)
  preimage_core : φ.map ⁻¹' range Y.incl = range Y'.incl
  preimage_plus : φ.map ⁻¹' Y.plus = Y'.plus
  preimage_minus : φ.map ⁻¹' Y.minus = Y'.minus

theorem exists_isPullback (f : Hom S' S) (Y : Collar S) : ∃ (Y' : Collar S')
    (φ : EuclideanFamily.Isometry f Y'.toEuclideanFamily Y.toEuclideanFamily), IsPullback φ := by
  obtain ⟨F, φ, hφ⟩ := Y.toEuclideanFamily.exists_pullback f
  have hC : IsProperMap fun y : range Y.incl => Y.proj y := by
    let e := Y.isEmbedding_incl.1.toHomeomorph
    refine (congrArg IsProperMap (funext fun x => ?_)).mp
      (Y.isProperMap_core.comp e.symm.isProperMap)
    exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply x)
  have hax := Y.isAxis.preimage hφ.atlas_eq
  let Y' := ofAxis F hax (hφ.isProductOn.isProperMap_preimage hC)
    (Opens.comap φ.map.toContinuousMap Y.plus) (Opens.comap φ.map.toContinuousMap Y.minus)
    (Y.disjoint_sides.preimage _) (congrArg (φ.map ⁻¹' ·) Y.compl_core)
    (Y.preimage_core_subset hφ.atlas_eq)
  refine ⟨Y', φ, hφ, ⟨φ.isIsometry, ⟨fun _ => trivial, ?_⟩, ?_, ?_⟩, hax.range_incl.symm, rfl, rfl⟩
  · obtain ⟨k, hk, -⟩ := Y.existsUnique_comp_eq (f := φ.map.comp Y'.incl)
      (fun y => hax.range_incl.subset ⟨y, rfl⟩) fun y => by
        obtain ⟨c, hc, hy⟩ := Y.exists_chart (φ.map (Y'.incl y))
        exact ⟨c, hc, hy, (congrArg (hax.incl.pullback _) (map_sub
          (φ.map.pullback c.domain).toAlgHom _ _)).trans
            (hax.isAxial_incl _ (hφ.atlas_eq.superset ⟨c, hc, rfl⟩))⟩
    exact ⟨k, (congrArg φ.map.comp (incl_comp_lift Y'.incl (U := ⊤) fun _ => trivial)).trans
      hk.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

theorem Map.isIsometricGerm (φ : Map f Y' Y) : EuclideanFamily.IsIsometricGerm f
    Y'.toEuclideanFamily Y.toEuclideanFamily φ.germ :=
  φ.exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩

namespace IsPullback

variable {φ : EuclideanFamily.Isometry f Y'.toEuclideanFamily Y.toEuclideanFamily}

/-- The projection of a pullback, as a map of collars. -/
def toMap (h : IsPullback φ) : Map f Y' Y :=
  ⟨.ofHom φ.map h.preimage_core.superset, _, rfl, h.isMap⟩

/-- A map over a composite of morphisms factors uniquely through the pullback. -/
theorem existsUnique_comp_eq (h : IsPullback φ) (ψ : Map (f.comp g) Y'' Y) :
    ∃! χ : Map g Y'' Y', h.toMap.comp χ = ψ := by
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' e e' => Map.ext (h.germ_ext h.preimage_core
    χ.isIsometricGerm χ'.isIsometricGerm (congrArg Map.germ (e.trans e'.symm)))
  obtain ⟨ψ₀, e, hψ, ⟨h₀, l, hl⟩, hp, hm⟩ := ψ.exists_isMap
  obtain ⟨k, hk, hk', hke⟩ := h.exists_lift hψ
  have he (x) : φ.map (k x) = ψ₀.1.map x := congrArg (fun q : Hom _ Y.total => q x) hk'
  have hkl : φ.map.comp (k.comp (Y''.incl.lift h₀)) = Y.incl.comp l :=
    (congrArg (Hom.comp · (Y''.incl.lift h₀)) hk').trans hl
  have hχ : IsMap g Y'' Y' ⟨ψ₀.1.domain, k⟩ := by
    refine ⟨hk, ⟨h₀, ?_⟩, ?_, ?_⟩
    · refine (Y'.existsUnique_comp_eq (f := k.comp (Y''.incl.lift h₀)) (fun y => ?_)
        fun y => ?_).exists.imp fun _ => Eq.symm
      · exact h.preimage_core.subset ⟨l y, (congrArg (fun q : Hom _ Y.total => q y) hkl).symm⟩
      · obtain ⟨c, hc, hy⟩ := Y.exists_chart (φ.map (k.comp (Y''.incl.lift h₀) y))
        refine ⟨c.pullback φ.map, h.atlas_eq.superset ⟨c, hc, rfl⟩, hy, ?_⟩
        have hq : ∀ q : Hom Y''.core Y.total, q = Y.incl.comp l →
            q.pullback c.domain (c.coords.z - c.coords.zbar) = 0 := by
          rintro _ rfl
          exact (map_sub ((Y.incl.comp l).pullback c.domain).toAlgHom _ _).trans
            (sub_eq_zero.2 (congrArg (l.pullback _) (Y.z_eq_zbar c hc)))
        exact (congrArg ((k.comp (Y''.incl.lift h₀)).pullback _)
          (map_sub (φ.map.pullback c.domain).toAlgHom _ _)).symm.trans (hq _ hkl)
    · rintro _ ⟨x, hx, rfl⟩
      exact h.preimage_plus.subset (hp ⟨x, hx, (he x).symm⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact h.preimage_minus.subset (hm ⟨x, hx, (he x).symm⟩)
  refine ⟨⟨Quot.mk _ ⟨⟨ψ₀.1.domain, k⟩, ψ₀.2.1, ?_⟩, _, rfl, hχ⟩,
    Map.ext (Eq.trans (Quot.sound (hke ψ₀.2.1)) e.symm)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.preimage_core.subset (he x ▸ ψ₀.2.2 ⟨x, hx, rfl⟩ : φ.map (k x) ∈ range Y.incl)

end IsPullback

/-- **Collars have pullbacks.**  Over each morphism to its parameter space a collar has a fibrewise
invertible map through which every other one factors uniquely. -/
theorem exists_pullback (f : Hom S' S) (Y : Collar S) :
    ∃ (Y' : Collar S') (φ : Map f Y' Y), φ.IsFibrewise ∧ ∀ (S'' : CSManifold.{0}) (g : Hom S'' S')
      (Y'' : Collar S'') (ψ : Map (f.comp g) Y'' Y), ∃! χ : Map g Y'' Y', φ.comp χ = ψ :=
  let ⟨Y', _, h⟩ := Y.exists_isPullback f
  ⟨Y', h.toMap, h.isFibrewise h.preimage_core, fun _ _ _ ψ => h.existsUnique_comp_eq ψ⟩

end Collar

end FurtherTheory

end
