import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.Plane

/-!
# Closed lines on the plane and the cylinder

A closed subset of the cylinder `ℤ\𝔼^{2|1}` that near its points is given by real values of `z`
contains with a point the whole circle through it.  On the plane such a subset is never compact,
unless it is empty.
-/

open TopologicalSpace Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold

/-- No compact subset of an open piece of the plane is, near its points, the line `z = z̄`. -/
theorem eq_empty_of_isCompact {D : Opens (EuclideanSpace ℝ (Fin 0) × ℂ)} {K : Set (joinOpens D)}
    (hK : IsCompact K) (h : ∀ y ∈ K, ∃ W : Opens (joinOpens D), y ∈ W ∧ ∀ x ∈ W, x ∈ K ↔
      ∃ r : ℝ, (planeDomain 0 D).HasValue (standardChart 0 D).coords.z x r) : K = ∅ := by
  by_contra hne
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn (nonempty_iff_ne_empty.2 hne)
    (Complex.continuous_re.comp (continuous_snd.comp
      ((splitPlane 0).continuous.comp continuous_subtype_val))).continuousOn
  obtain ⟨W, hyW, hW⟩ := h y hy
  have hv : ∀ x : joinOpens D, (planeDomain 0 D).HasValue (standardChart 0 D).coords.z x
      (splitPlane 0 x.1).2 := fun x => hasValue_planeFunction (q := 0) contDiff_snd.contDiffOn x x.2
  obtain ⟨r, hr⟩ := (hW y hyW).1 hy
  have hr' := (hv y).unique y.2 hr
  have hγ : Continuous fun t : ℝ => (splitPlane 0).symm ((splitPlane 0 y.1).1, (r + t : ℂ)) :=
    (splitPlane 0).symm.continuous.comp (continuous_const.prodMk
      (continuous_const.add Complex.continuous_ofReal))
  have h0 : (splitPlane 0).symm ((splitPlane 0 y.1).1, (r + (0 : ℝ) : ℂ)) = y.1 := by
    rw [Complex.ofReal_zero, add_zero, ← hr', Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (splitPlane 0).symm ((splitPlane 0 y.1).1, (r + t : ℂ)) ∈
      Subtype.val '' (W : Set (joinOpens D)) := (hγ.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds
    ((joinOpens D).2.isOpenMap_subtype_val.image_mem_nhds (W.2.mem_nhds hyW))
  obtain ⟨t, ⟨x, hxW, hx⟩, ht⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hx' : (splitPlane 0 x.1).2 = (r + t : ℝ) := by
    rw [hx, ContinuousLinearEquiv.apply_symm_apply, Complex.ofReal_add]
  have h₁ : (splitPlane 0 x.1).2.re ≤ (splitPlane 0 y.1).2.re :=
    hmax ((hW x hxW).2 ⟨r + t, hx' ▸ hv x⟩)
  rw [hx', hr', Complex.ofReal_re, Complex.ofReal_re] at h₁
  exact absurd (mem_Ioi.1 ht) (by linarith)

/-- A closed subset of the cylinder that, near its points, is the line `z = z̄` contains with a
point the circle through it. -/
theorem mem_of_isClosed {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {K : Set (joinOpens (cylinderOpens V))} (hK : IsClosed K)
    (h : ∀ a, ∀ y ∈ K, y ∈ (branchChart V q a).domain → ∃ W : Opens (joinOpens (cylinderOpens V)),
      y ∈ W ∧ ∀ x ∈ W, x ∈ K ↔
        ∃ r : ℝ, (planeDomain q (cylinderOpens V)).HasValue (branchChart V q a).coords.z x r)
    {x y : joinOpens (cylinderOpens V)} (hx : cylinderHeight x = 0) (hxy : param x = param y)
    (hy : y ∈ K) : x ∈ K := by
  have hW : ∀ y ∈ K, cylinderHeight y = 0 ∧ ∀ᶠ x in 𝓝 y, cylinderHeight x = 0 → x ∈ K := by
    intro y hy
    obtain ⟨a, ha⟩ := exists_branchChart V q y
    obtain ⟨W, hyW, hW⟩ := h a y hy ha
    refine ⟨(height_eq_zero_iff q a ha).2 ((hW y hyW).1 hy), ?_⟩
    filter_upwards [W.2.mem_nhds hyW, (branchChart V q a).domain.2.mem_nhds ha] with x hx hxa h0
    exact (hW x hx).2 ((height_eq_zero_iff q a hxa).1 h0)
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover x
  obtain ⟨⟨s', z'⟩, rfl⟩ := surjective_cover y
  rw [param_cover, param_cover] at hxy
  obtain rfl : s = s' := hxy
  have hc : Continuous fun t : ℝ => cover (s, (t : ℂ)) :=
    continuous_cover.comp (continuous_const.prodMk Complex.continuous_ofReal)
  have h0 := (hW _ hy).1
  rw [cylinderHeight_cover] at hx h0
  have hz : ∀ {z : ℂ}, z.im = 0 → (z.re : ℂ) = z := fun h => Complex.ext rfl h.symm
  have huniv := IsClopen.eq_univ (s := (fun t : ℝ => cover (s, (t : ℂ))) ⁻¹' K)
    ⟨hK.preimage hc, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩ ⟨z'.re, by
      rw [mem_preimage, hz h0]
      exact hy⟩
  · have := huniv.symm.subset (mem_univ z.re)
    rwa [mem_preimage, hz hx] at this
  · filter_upwards [hc.continuousAt.eventually (hW _ ht).2] with u hu
    exact hu ((cylinderHeight_cover _).trans (Complex.ofReal_im u))

end FurtherTheory.SuperCylinder

end
