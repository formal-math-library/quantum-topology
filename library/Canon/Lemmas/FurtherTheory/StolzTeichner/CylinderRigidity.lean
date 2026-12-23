import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermIsometry

/-!
# Isometries between parts of the cylinder

## Main results

* `FurtherTheory.EuclideanFamily.IsIsometry.exists_affine`: in charts an isometry is, near each
  point, an affine map of the plane.
* `FurtherTheory.SuperCylinder.eventually_eq_translate`: an isometry between parts of the cylinder
  that is a translation near a point is the same translation along every vertical segment.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- In charts an isometry is, near each point and over a fixed parameter, an affine map of the
plane. -/
theorem EuclideanFamily.IsIsometry.exists_affine {S' S : CSManifold.{u}} {f : Hom S' S}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} {φ : LocalHom Y'.total Y.total}
    (h : IsIsometry f Y' Y φ) {c' : PlaneChart Y'.total} (hc' : c' ∈ Y'.atlas)
    {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {y : φ.domain} (hy : y.1 ∈ c'.domain)
    (hy' : φ.map y ∈ c.domain) : ∃ a v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ n in 𝓝 y, Y'.proj n.1 = Y'.proj y.1 →
      ∀ r, Y'.total.HasValue c'.coords.z n.1 r →
        φ.map n ∈ c.domain ∧ Y.total.HasValue c.coords.z (φ.map n) (a + v ^ 2 * r) := by
  obtain ⟨V, g, W, h₁, h₂, hV, hyW, e⟩ := h.toIsometry.isometricAt _ ⟨c', hc', rfl⟩ c hc y hy hy'
  obtain ⟨a, ha⟩ := exists_hasValue (show Y'.proj y.1 ∈ V from hV hyW) g.shift.z
  obtain ⟨v, hv, hv'⟩ := g.norm_spin _ (hV hyW)
  refine ⟨a, v, hv, (W.2.eventually_mem hyW).mono fun n hn hp r hr => ⟨h₂ hn, ?_⟩⟩
  obtain ⟨s, hs⟩ := exists_hasValue (show φ.map n ∈ c.domain from h₂ hn) c.coords.z
  exact ((hs.pullback φ.map).restrict h₂ hn).unique hn (e.hasValue hn (hp.symm ▸ ha)
    (hp.symm ▸ hv') ((hr.pullback (Y'.total.incl φ.domain)).restrict h₁ hn)) ▸ hs

namespace SuperCylinder

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {φ : LocalHom (planeDomain q (cylinderOpens V)) (planeDomain q (cylinderOpens V))}

theorem eventually_cover {s : V} {w : ℂ} (hw : cover (s, w) ∈ φ.domain)
    {P : φ.domain → Prop} (h : ∀ᶠ n in 𝓝 (⟨_, hw⟩ : φ.domain), P n) :
    ∀ᶠ z in 𝓝 w, ∃ hz : cover (s, z) ∈ φ.domain, P ⟨_, hz⟩ := by
  have hc : Continuous fun z => cover (s, z) :=
    continuous_cover.comp (continuous_const.prodMk continuous_id)
  obtain ⟨N, hN, hNo, hwN⟩ := eventually_nhds_iff.1 h
  refine (hc.continuousAt.eventually ((φ.domain.2.isOpenMap_subtype_val _ hNo).mem_nhds
    ⟨_, hwN, rfl⟩)).mono fun z => ?_
  rintro ⟨n, hn, e⟩
  have hz : cover (s, z) ∈ φ.domain := e ▸ n.2
  exact ⟨hz, (Subtype.ext e : n = ⟨_, hz⟩) ▸ hN n hn⟩

/-- An isometry between parts of the cylinder is, near each point, an affine map of `z`. -/
theorem exists_affine (h : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q)
    (cylinderFamily V q) φ) {s : V} {w : ℂ} (hw : cover (s, w) ∈ φ.domain) :
    ∃ a u : ℂ, ‖u‖ = 1 ∧ ∀ᶠ z in 𝓝 w, ∃ hz : cover (s, z) ∈ φ.domain,
      φ.map ⟨_, hz⟩ = cover (s, a + u * z) := by
  obtain ⟨b, hb⟩ := exists_branchChart V q (φ.map ⟨_, hw⟩)
  have hd (z : ℂ) (hz : |z.re - w.re| < 1 / 2) : cover (s, z) ∈ (branchChart V q w.re).domain := by
    change splitPlane p (cover (s, z)).1 ∈ branchOpens V w.re
    rw [splitPlane_cover]
    exact ⟨s.2, wind_mem_slitPlane hz⟩
  obtain ⟨a, v, hv', hv⟩ := h.exists_affine ⟨w.re, rfl⟩ ⟨b, rfl⟩ (hd w (by simp)) hb
  refine ⟨a, v ^ 2, by rw [norm_pow, hv', one_pow], ?_⟩
  have hr : ∀ᶠ z : ℂ in 𝓝 w, |z.re - w.re| < 1 / 2 :=
    ((Complex.continuous_re.sub continuous_const).abs.continuousAt).eventually_lt_const (by simp)
  filter_upwards [eventually_cover hw hv, hr] with z ⟨hz, h'⟩ hr
  refine ⟨hz, ?_⟩
  have hp (z) : (cylinderFamily V q).proj (cover (s, z)) = s := param_cover _
  have hz' : (planeDomain q (cylinderOpens V)).HasValue (branchChart V q w.re).coords.z
      (cover (s, z)) z := by
    have := hasValue_planeFunction (q := q) (contDiffOn_branch w.re) _ (hd z hr)
    rwa [splitPlane_cover, branch_wind hr] at this
  obtain ⟨h₁, h₂⟩ := h' ((hp z).trans (hp w).symm) z hz'
  have e := h₂.unique h₁ (hasValue_planeFunction (q := q) (contDiffOn_branch b) _ h₁)
  refine Subtype.ext ((splitPlane p).injective (Prod.ext ?_ ?_))
  · rw [splitPlane_cover]
    exact congrArg Subtype.val ((h.proj_apply ⟨_, hz⟩).trans (hp z))
  · rw [splitPlane_cover, e]
    exact (wind_branch b (branchOpens_le b h₁).2).symm

theorem exists_im_ne_zero {a u w : ℂ} (hu : u ≠ 0) {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 w, P z) :
    ∃ z, P z ∧ (a + u * z).im ≠ 0 := by
  by_contra! h'
  let f : ℝ → ℂ := fun t => w + t * (Complex.I * starRingEnd ℂ u)
  have hf : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), P (f t) := hf.continuousAt.eventually (by simpa [f] using h)
  obtain ⟨t, ht, ht0⟩ := (infinite_of_mem_nhds 0 h₀).nontrivial.exists_ne 0
  have e (t : ℝ) : (a + u * f t).im = (a + u * w).im + t * Complex.normSq u := by
    have : a + u * f t = a + u * w + (t * Complex.normSq u : ℝ) * Complex.I := by
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h₁ := h' _ h₀.self_of_nhds
  have h₂ := h' _ ht
  rw [e] at h₁ h₂
  have : t * Complex.normSq u = 0 := by linarith
  exact (mul_ne_zero ht0 (Complex.normSq_pos.2 hu).ne') this

theorem eventually_eq_of_affine {a u c w : ℂ}
    (h : ∀ᶠ z in 𝓝 w, wind (a + u * z) = wind (c + z)) : u = 1 ∧ wind a = wind c := by
  obtain ⟨n, hn⟩ := exists_int_add (f := fun z => c + z) (g := fun z => a + u * z)
    (continuous_const.add continuous_id).continuousAt
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt h
  obtain ⟨w', hw', hne⟩ := (infinite_of_mem_nhds w hn).nontrivial.exists_ne w
  have h₁ : a + u * w = n + (c + w) := hn.self_of_nhds
  have h₂ : a + u * w' = n + (c + w') := hw'
  have hu : u = 1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hne))
    linear_combination h₂ - h₁
  refine ⟨hu, wind_eq_iff.2 ⟨n, ?_⟩⟩
  rw [hu] at h₁
  linear_combination h₁

/-- An isometry between parts of the cylinder that is a translation near a point is the same
translation near the points above it. -/
theorem eventually_eq_translate (h : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q)
    (cylinderFamily V q) φ) {s : V} {c w : ℂ} {T : ℝ}
    (hd : ∀ t ∈ Icc 0 T, cover (s, w + t * Complex.I) ∈ φ.domain)
    (h0 : ∀ᶠ z in 𝓝 w, ∃ hz : cover (s, z) ∈ φ.domain, φ.map ⟨_, hz⟩ = cover (s, c + z)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∀ᶠ z in 𝓝 (w + t * Complex.I), ∃ hz : cover (s, z) ∈ φ.domain,
      φ.map ⟨_, hz⟩ = cover (s, c + z) := by
  have hc : Continuous fun t : ℝ => w + t * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have ho (P : ℂ → Prop) : IsOpen {t : ℝ | ∀ᶠ z in 𝓝 (w + t * Complex.I), P z} :=
    isOpen_setOfPred_eventually_nhds.preimage hc
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {t : ℝ | ∀ᶠ z in
    𝓝 (w + t * Complex.I), ∃ hz : cover (s, z) ∈ φ.domain, φ.map ⟨_, hz⟩ = cover (s, c + z)})
    (isClosed_of_closure_subset fun t₀ ht₀ => ?_) (by simpa using h0)
    (fun t ht => mem_nhdsWithin_of_mem_nhds ((ho _).mem_nhds ht.1)) ht
  have ht₀' : t₀ ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc ht₀
  obtain ⟨a, u, -, hau⟩ := exists_affine h (hd t₀ ht₀')
  obtain ⟨t₁, ht₁, ht₁', -⟩ := mem_closure_iff.1 ht₀ _ (ho _) hau
  obtain ⟨rfl, hac⟩ := eventually_eq_of_affine (a := a) (u := u) (c := c) ((ht₁.and ht₁').mono
    fun z ⟨⟨hz, e⟩, ⟨_, e'⟩⟩ => (cover_eq_iff.1 (e.symm.trans e')).2)
  refine ⟨hau.mono fun z ⟨hz, e⟩ => ⟨hz, e.trans (cover_congr s ?_)⟩, ht₀'⟩
  rw [one_mul, wind_add, hac, wind_add]

end SuperCylinder

end FurtherTheory

end
