import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderMaps

/-!
# Maps of the circle

A map of collars from the circle to itself is a rotation of the circle over each parameter, and one
to the circle with its two sides exchanged is a reflection.

## Main definitions

* `FurtherNotions.exchange`: a collar with its two sides exchanged.

## Main results

* `FurtherNotions.exists_eq_affine`: isometries of the cylinder near the circle.
* `FurtherNotions.exists_rotation`, `FurtherNotions.exists_reflection`: the maps of the circle.
-/

open TopologicalSpace Set Filter FurtherTheory FurtherTheory.CSManifold FurtherTheory.SuperCylinder
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions

/-- The collar with its two sides exchanged. -/
def exchange {S : CSManifold.{u}} (Y : Collar S) : Collar S where
  toEuclideanFamily := Y.toEuclideanFamily
  core := Y.core
  incl := Y.incl
  isEmbedding_incl := Y.isEmbedding_incl
  evenDim_core := Y.evenDim_core
  oddDim_core := Y.oddDim_core
  z_eq_zbar := Y.z_eq_zbar
  isProperMap_core := Y.isProperMap_core
  plus := Y.minus
  minus := Y.plus
  disjoint_sides := Y.disjoint_sides.symm
  compl_core := Y.compl_core.trans (union_comm _ _)
  core_subset_closure := Y.core_subset_closure.trans (inter_comm _ _).subset

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {φ : LocalHom (planeDomain q (cylinderOpens V)) (planeDomain q (cylinderOpens V))}

theorem eq_of_eventually_wind_eq {a u c v w : ℂ}
    (h : ∀ᶠ z in 𝓝 w, wind (a + u * z) = wind (c + v * z)) : u = v ∧ wind a = wind c := by
  obtain ⟨n, hn⟩ := exists_int_add (f := fun z => c + v * z) (g := fun z => a + u * z)
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt h
  obtain ⟨w', hw', hne⟩ := (infinite_of_mem_nhds w hn).nontrivial.exists_ne w
  have h₁ : a + u * w = n + (c + v * w) := hn.self_of_nhds
  have h₂ : a + u * w' = n + (c + v * w') := hw'
  obtain rfl : u = v := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hne))
    linear_combination h₂ - h₁
  exact ⟨rfl, wind_eq_iff.2 ⟨n, by linear_combination h₁⟩⟩

/-- If an isometry between parts of the cylinder is an affine map near a point, then its linear part
has absolute value one. -/
theorem norm_eq_one (h : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q)
    (cylinderFamily V q) φ) {s : V} {a u w : ℂ} (hw : cover (s, w) ∈ φ.domain)
    (hau : ∀ᶠ z in 𝓝 w, ∃ hz : cover (s, z) ∈ φ.domain, φ.map ⟨_, hz⟩ = cover (s, a + u * z)) :
    ‖u‖ = 1 := by
  obtain ⟨b, hb⟩ := exists_branchChart V q (φ.map ⟨_, hw⟩)
  have hd (z : ℂ) (hz : |z.re - w.re| < 1 / 2) : cover (s, z) ∈ (branchChart V q w.re).domain := by
    change splitPlane p (cover (s, z)).1 ∈ branchOpens V w.re
    rw [splitPlane_cover]
    exact ⟨s.2, wind_mem_slitPlane hz⟩
  obtain ⟨c, v, hv, hcv⟩ := h.exists_affine ⟨w.re, rfl⟩ ⟨b, rfl⟩ (hd w (by simp)) hb
  have hr : ∀ᶠ z : ℂ in 𝓝 w, |z.re - w.re| < 1 / 2 :=
    ((Complex.continuous_re.sub continuous_const).abs.continuousAt).eventually_lt_const (by simp)
  have key : ∀ᶠ z in 𝓝 w, wind (a + u * z) = wind (c + v ^ 2 * z) := by
    filter_upwards [eventually_cover hw hcv, hau, hr] with z ⟨hz, h'⟩ ⟨_, e⟩ hr
    have hp (z) : (cylinderFamily V q).proj (cover (s, z)) = s := param_cover _
    have hz' : (planeDomain q (cylinderOpens V)).HasValue (branchChart V q w.re).coords.z
        (cover (s, z)) z := by
      have := hasValue_planeFunction (q := q) (contDiffOn_branch w.re) _ (hd z hr)
      rwa [splitPlane_cover, branch_wind hr] at this
    obtain ⟨h₁, h₂⟩ := h' ((hp z).trans (hp w).symm) z hz'
    rw [h₂.unique h₁ (hasValue_planeFunction (q := q) (contDiffOn_branch b) _ h₁),
      wind_branch b (branchOpens_le b h₁).2]
    exact (congrArg Prod.snd ((congrArg (fun y => splitPlane p y.1) e).trans
      (splitPlane_cover _))).symm
  rw [(eq_of_eventually_wind_eq key).1, norm_pow, hv, one_pow]

/-- An isometry between parts of the cylinder that maps the circle over a parameter to itself is a
real translation or a point reflection near this circle. -/
theorem exists_eq_affine (h : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q)
    (cylinderFamily V q) φ) {s : V} (hφ : ∀ x : ℝ, ∃ hx : cover (s, (x : ℂ)) ∈ φ.domain,
      cylinderHeight (φ.map ⟨_, hx⟩) = 0) :
    ∃ a ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ φ.domain,
      φ.map ⟨_, hz⟩ = cover (s, a + ε * z) := by
  have h₁ (x : ℝ) : ∃ a ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      ∃ hz : cover (s, z) ∈ φ.domain, φ.map ⟨_, hz⟩ = cover (s, a + ε * z) := by
    obtain ⟨a, u, -, hau⟩ := exists_affine h (hφ x).1
    have hu := norm_eq_one h (hφ x).1 hau
    have him : ∀ᶠ t : ℝ in 𝓝 x, a.im + u.im * t = 0 := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hau] with t ⟨ht, e⟩
      have e' := (hφ t).2
      rw [e, cylinderHeight_cover] at e'
      simpa using e'
    obtain ⟨t, ht, hne⟩ := (infinite_of_mem_nhds x him).nontrivial.exists_ne x
    have h₀ := him.self_of_nhds
    replace ht : a.im + u.im * t = 0 := ht
    have hu' : u.im = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hne)
      linear_combination ht - h₀
    have ha' : a.im = 0 := by simpa [hu'] using h₀
    obtain ⟨a, rfl⟩ : ∃ r : ℝ, (r : ℂ) = a := ⟨a.re, Complex.ext rfl ha'.symm⟩
    obtain ⟨u, rfl⟩ : ∃ r : ℝ, (r : ℂ) = u := ⟨u.re, Complex.ext rfl hu'.symm⟩
    exact ⟨a, u, eq_or_eq_neg_of_abs_eq (by simpa using hu), hau⟩
  obtain ⟨a, ε, hε, ha⟩ := h₁ 0
  have ho (a ε : ℝ) : IsOpen {x : ℝ | ∀ᶠ z in 𝓝 (x : ℂ), ∃ hz : cover (s, z) ∈ φ.domain,
      φ.map ⟨_, hz⟩ = cover (s, a + ε * z)} :=
    isOpen_setOfPred_eventually_nhds.preimage Complex.continuous_ofReal
  refine ⟨a, ε, hε, fun x => (IsClopen.eq_univ ⟨isClosed_of_closure_subset fun y hy => ?_,
    ho a ε⟩ ⟨0, ha⟩).symm.subset (mem_univ x)⟩
  obtain ⟨b, δ, -, hb⟩ := h₁ y
  obtain ⟨t, ht, ht'⟩ := mem_closure_iff.1 hy _ (ho b δ) hb
  obtain ⟨e, e'⟩ := eq_of_eventually_wind_eq (a := b) (u := δ) (c := a) (v := ε)
    ((ht.and ht').mono fun z ⟨⟨hz, e⟩, ⟨_, e'⟩⟩ => (cover_eq_iff.1 (e.symm.trans e')).2)
  exact hb.mono fun z ⟨hz, hz'⟩ =>
    ⟨hz, hz'.trans (cover_congr s (by rw [wind_add, wind_add, e, e']))⟩

/-- An isometry between parts of the cylinder that maps the circle over a parameter to itself is a
rotation or a reflection of this circle.  Some point above the circle is mapped to a point above it
in the first case and to a point below it in the second. -/
theorem exists_map_eq (h : EuclideanFamily.IsIsometry (.id _) (cylinderFamily V q)
    (cylinderFamily V q) φ) {s : V} (hd : ∀ x : ℝ, cover (s, (x : ℂ)) ∈ φ.domain)
    (hφ : ∀ x, cylinderHeight (φ.map ⟨_, hd x⟩) = 0) :
    ∃ a ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ x, φ.map ⟨_, hd x⟩ = cover (s, ((a + ε * x : ℝ) : ℂ))) ∧
      ∃ (y : φ.domain) (t : ℝ), 0 < t ∧ cylinderHeight y.1 = t ∧
        cylinderHeight (φ.map y) = ε * t := by
  obtain ⟨a, ε, hε, ha⟩ := exists_eq_affine h fun x => ⟨hd x, hφ x⟩
  refine ⟨a, ε, hε, fun x => ?_, ?_⟩
  · obtain ⟨_, e⟩ := (ha x).self_of_nhds
    rw [e]
    push_cast
    rfl
  · have hc : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      refine ((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 _ ?_).mono_left
        nhdsWithin_le_nhds
      simp
    obtain ⟨t, ⟨ht, e⟩, ht0⟩ := ((hc.eventually (ha 0)).and self_mem_nhdsWithin).exists
    refine ⟨⟨_, ht⟩, t, ht0, (cylinderHeight_cover _).trans (by simp), ?_⟩
    rw [e, cylinderHeight_cover]
    simp

/-- A map from the circle to itself is a rotation of the circle over each parameter. -/
theorem exists_rotation (φ : Collar.Map (.id _) (circle V q) (circle V q)) (s : V) : ∃ a : ℝ,
    ∀ x : ℝ, (φ.germ.toFun ⟨_, cover_mem_circle s x⟩).1 = cover (s, ((a + x : ℝ) : ℂ)) := by
  obtain ⟨_, ⟨κ, rfl, h, -, hp, -⟩⟩ := φ
  obtain ⟨a, ε, hε, ha, y, t, ht, hy, e⟩ := exists_map_eq h
    (fun x => κ.2.1 (cover_mem_circle s x)) fun x => (range_incl_circle V q).subset
      (κ.2.2 ⟨⟨_, κ.2.1 (cover_mem_circle s x)⟩, cover_mem_circle s x, rfl⟩)
  have h' : 0 < ε * t := e ▸ hp ⟨y, ht.trans_eq hy.symm, rfl⟩
  obtain rfl : ε = 1 := hε.resolve_right fun h => by
    rw [h] at h'
    linarith
  exact ⟨a, fun x => (ha x).trans (by rw [one_mul])⟩

/-- A map from the circle to the circle with its sides exchanged is a reflection of the circle over
each parameter. -/
theorem exists_reflection (φ : Collar.Map (.id _) (circle V q) (exchange (circle V q))) (s : V) :
    ∃ a : ℝ, ∀ x : ℝ,
      (φ.germ.toFun ⟨_, cover_mem_circle s x⟩).1 = cover (s, ((a - x : ℝ) : ℂ)) := by
  obtain ⟨_, ⟨κ, rfl, h, -, hp, -⟩⟩ := φ
  obtain ⟨a, ε, hε, ha, y, t, ht, hy, e⟩ := exists_map_eq h
    (fun x => κ.2.1 (cover_mem_circle s x)) fun x => (range_incl_circle V q).subset
      (κ.2.2 ⟨⟨_, κ.2.1 (cover_mem_circle s x)⟩, cover_mem_circle s x, rfl⟩)
  have h' : ε * t < 0 := e ▸ hp ⟨y, ht.trans_eq hy.symm, rfl⟩
  obtain rfl : ε = -1 := hε.resolve_left fun h => by
    rw [h] at h'
    linarith
  exact ⟨a, fun x => (ha x).trans (by rw [neg_one_mul, sub_eq_add_neg])⟩

end FurtherNotions
