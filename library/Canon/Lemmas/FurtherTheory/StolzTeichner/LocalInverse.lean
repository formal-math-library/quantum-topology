import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry

/-!
# Isometries over the identity are locally invertible

## Main results

* `FurtherTheory.EuclideanFamily.Isometry.exists_isIsoOnto`
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S T M : CSManifold.{0}} {Y' Y : EuclideanFamily S}

theorem PlanePoint.pullback_eq_iff {U : Opens M.space} (c : PlanePoint M U) {k : Hom T M}
    (hk : ∀ t, k t ∈ U) {m : PlanePoint T ⊤} :
    c.pullback k = m.restrict le_top ↔ (c.pullback k).restrict (top_le_comap hk) = m :=
  (pullback_eq_restrict_iff c k hk m).trans
    (PlanePoint.ext_iff (x := (c.pullback k).restrict (top_le_comap hk))).symm

theorem PlaneIsometry.along_congr {V : Opens S.space} (g : PlaneIsometry S V) {p p' : Hom T S}
    (h : p = p') (hp : ⊤ ≤ Opens.comap p.toContinuousMap V) :
    g.along p hp = g.along p' (h ▸ hp) := by
  subst h
  rfl

/-- Near each point an isometry over the identity of the parameters is an isomorphism onto an open
subset. -/
theorem EuclideanFamily.Isometry.exists_isIsoOnto (φ : EuclideanFamily.Isometry (.id S) Y' Y)
    (y : Y'.total.space) :
    ∃ W : Opens Y'.total.space, y ∈ W ∧ ∃ U, (φ.map.comp (Y'.total.incl W)).IsIsoOnto U := by
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  obtain ⟨V, g, W, h, h', hV, hy, e⟩ := φ.isometricAt c' hc' c hc y hyc' hyc
  have key : ∀ {T : CSManifold.{0}} (k : Hom T Y'.total) (hk : ∀ t, k t ∈ W),
      (c.coords.pullback (φ.map.comp k)).restrict (top_le_comap fun t => h' (hk t)) =
        (g.along (Y'.proj.comp k) fun t _ => hV (hk t)).act
          ((c'.coords.pullback k).restrict (top_le_comap fun t => h (hk t))) := fun k hk => by
    have e' := PlaneIsometry.sends_iff.1 (e.pullback k (top_le_comap hk))
    rw [PlanePoint.restrict_pullback, PlanePoint.restrict_pullback] at e'
    exact e'
  refine ⟨W, hy, ⟨φ.map '' W, φ.isLocalHomeomorph.isOpenMap _ W.2⟩, fun x => ⟨x, x.2, rfl⟩,
    fun T f hf => ?_⟩
  have hfc : ∀ t, f t ∈ c.domain := fun t => by
    obtain ⟨x, hx, e⟩ := hf t
    exact e ▸ h' hx
  have hfV : ⊤ ≤ Opens.comap (Y.proj.comp f).toContinuousMap V := fun t _ => by
    obtain ⟨x, hx, e⟩ := hf t
    change Y.proj (f t) ∈ V
    rw [← e, φ.proj_apply]
    exact hV hx
  let m₀ : PlanePoint T ⊤ := (c.coords.pullback f).restrict (top_le_comap hfc)
  let m : PlanePoint T ⊤ := (g⁻¹.along (Y.proj.comp f) hfV).act m₀
  have hm : m₀ = (g.along (Y.proj.comp f) hfV).act m := by
    rw [← PlaneIsometry.mul_act, ← PlaneIsometry.along_mul, mul_inv_cancel, PlaneIsometry.along_one,
      PlaneIsometry.one_act]
  obtain ⟨k, hkW, ⟨hkc, hkp, hkm⟩, hk⟩ := (Y'.isOpenEmbedding c' hc').existsUnique_hom (U := W)
    (f := Y.proj.comp f) (m := m) fun t => by
      obtain ⟨x, hx, ex⟩ := hf t
      have hp : (Y.proj.comp f) t = Y'.proj x := (congrArg Y.proj ex).symm.trans (φ.proj_apply x)
      obtain ⟨w, hw⟩ := exists_hasValue (h hx) c'.coords.z
      obtain ⟨u, hu⟩ := exists_hasValue (U := ⊤) (x := t) trivial m.z
      obtain ⟨r, hr⟩ := exists_hasValue (hfc t) c.coords.z
      obtain ⟨a, ha⟩ := exists_hasValue (show Y'.proj x ∈ V from hV hx) g.shift.z
      obtain ⟨v, hv, hv'⟩ := g.norm_spin _ (hV hx)
      have h₁ := (((ex ▸ hr).pullback φ.map).restrict h' hx).unique hx
        (e.hasValue hx ha hv' (hw.restrict h hx))
      have h₂ := ((hr.pullback f).restrict (top_le_comap hfc) trivial).unique (U := ⊤) trivial
        ((PlaneIsometry.sends_iff.2 hm).hasValue (x := t) trivial (hp ▸ ha) (hp ▸ hv') hu)
      have hv0 : v ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
      obtain rfl := mul_left_cancel₀ hv0 (add_left_cancel (h₁.symm.trans h₂))
      exact ⟨x, hx, h hx, hp.symm, w, hw, hu⟩
  have hkf : φ.map.comp k = f := by
    obtain ⟨l, -, -, hl⟩ := (Y.isOpenEmbedding c hc).existsUnique_hom (U := ⊤)
      (f := Y.proj.comp f) (m := m₀) fun t => by
        obtain ⟨r, hr⟩ := exists_hasValue (hfc t) c.coords.z
        exact ⟨f t, trivial, hfc t, rfl, r, hr, (hr.pullback f).restrict (top_le_comap hfc) trivial⟩
    refine (hl (φ.map.comp k) (fun t => h' (hkW t)) ?_ ?_).trans (hl f hfc rfl ?_).symm
    · exact (congrArg (Hom.comp · k) φ.proj_comp).trans hkp
    · refine (PlanePoint.pullback_eq_iff _ (k := φ.map.comp k) fun t => h' (hkW t)).2
        ((key k hkW).trans ?_)
      rw [(PlanePoint.pullback_eq_iff _ hkc).1 hkm, hm]
      exact congrArg (PlaneIsometry.act · m) (g.along_congr hkp _)
    · exact (PlanePoint.pullback_eq_iff _ hfc).2 rfl
  refine ⟨k.lift hkW, (congrArg φ.map.comp (incl_comp_lift k hkW)).trans hkf, fun j hj =>
    incl_comp_injective ((hk _ (fun t => h (j t).2) ?_ ?_).trans (incl_comp_lift k hkW).symm)⟩
  · exact (congrArg (Hom.comp · ((Y'.total.incl W).comp j)) φ.proj_comp).symm.trans
      (congrArg Y.proj.comp hj)
  · refine (PlanePoint.pullback_eq_iff _ fun t => h (j t).2).2 ?_
    let k' := (Y'.total.incl W).comp j
    have hk' : Y'.proj.comp k' = Y.proj.comp f :=
      (congrArg (Hom.comp · k') φ.proj_comp).symm.trans (congrArg Y.proj.comp hj)
    have e₁ : m₀ = (g.along (Y.proj.comp f) hfV).act
        ((c'.coords.pullback k').restrict (top_le_comap fun t => h (j t).2)) := by
      have e₂ := key k' fun t => (j t).2
      have e₃ : ∀ (f' : Hom T Y.total) (hf' : ∀ t, f' t ∈ c.domain), f' = f →
          (c.coords.pullback f').restrict (top_le_comap hf') = m₀ := by
        rintro _ _ rfl
        rfl
      exact (e₃ (φ.map.comp k') (fun t => h' (j t).2) hj).symm.trans
        (e₂.trans (congrArg (PlaneIsometry.act · _) (g.along_congr hk' _)))
    change _ = (g⁻¹.along (Y.proj.comp f) hfV).act m₀
    rw [e₁, ← PlaneIsometry.mul_act, ← PlaneIsometry.along_mul, inv_mul_cancel,
      PlaneIsometry.along_one, PlaneIsometry.one_act]

end FurtherTheory

end
