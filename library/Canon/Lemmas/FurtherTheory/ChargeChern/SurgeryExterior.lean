/-
The exterior of a framed link carried to the manifold obtained by surgery.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.PushForward
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeWall
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The exterior in the manifold obtained by surgery

The map of a surgery embeds the complement of the link.  It carries the exterior of the tube to the
exterior of the new solid tori, and the collars to the collars in which the coordinate along the
new cores is the angle of the meridians.

## Main results

* `FurtherTheory.ChargeChern.isOpenEmbeddingOn_of_isSurgeryMap`
* `FurtherTheory.ChargeChern.isCollarImage_of_directed`
* `FurtherTheory.ChargeChern.image_exterior`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {oY : Manifold.Orientation (𝓡 3) Y} {o : Manifold.Orientation (𝓡 3) M} {φ : Y → M}
  {K : Knot.Link (𝓡 3) M n} {T' : Knot.Tube K} {s : Fin n → ℤ}

/-- The map of a surgery embeds the complement of the link. -/
theorem isOpenEmbeddingOn_of_isSurgeryMap {p q : Fin n → ℤ}
    (hφ : Manifold3.IsSurgeryMap oY T p q o φ) : IsOpenEmbeddingOn φ (L.complement : Set Y) where
  isOpen := L.complement.isOpen
  injOn := hφ.injOn
  contMDiffAt hx := (hφ.contMDiffAt_preservesAt hx).1
  bijective hx := Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
    (hφ.contMDiffAt_preservesAt hx).2

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M] in
/-- The collars of the exterior are carried to collars with the two angles exchanged. -/
theorem isCollarImage_of_directed
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) :
    IsCollarImage φ (L.complement : Set Y) (fun j => collar T j 1) (turnedCollar T' s) := by
  intro j p hp
  have h0 : 0 < 1 + p.2.2 / 2 := by linarith [hp.1]
  have h1 : ∀ q : ℝ × ℝ × ℝ, 0 < 1 + q.2.2 / 2 → turnedCollar T' s j q = φ (collar T j 1 q) := by
    rintro ⟨x, y, z⟩ hz
    have hz' : 0 < 1 + z / 2 := hz
    have e : ∀ b : ℝ, Complex.exp ((Real.log (1 + z / 2) : ℂ) + (b : ℂ) * Complex.I) =
        ((1 + z / 2 : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I) := fun b => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz']
    have h := hs j y (Real.log (1 + z / 2)) (-x - s j * y)
    rw [e, e] at h
    rw [turnedCollar, turnMap_apply]
    refine Eq.trans (congrArg (T' j) ?_) (h.trans (congrArg (fun q => φ (T j q)) ?_))
    · exact Prod.ext rfl (by simp [Knot.Tube.polarMap]; ring_nf)
    · exact Prod.ext (by simp) (by simp)
  refine ⟨T.mem_complement j _ (mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Complex.exp_ne_zero _)),
    ?_, ?_⟩
  · rw [one_mul]
    exact h0.ne'
  · show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T j 1) p
    rw [Knot.SphereTube.collar_eq_polar]
    exact T.mdifferentiableAt_comp_polarMap j 1 (1 / 2) p
  · have h2 : IsOpen {q : ℝ × ℝ × ℝ | 0 < 1 + q.2.2 / 2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h2.mem_nhds h0] with q hq
    exact h1 q hq

/-- **The new cores.**  The points which are not in the image of the complement of the link are
those of the new cores. -/
theorem notMem_image_iff (hφ : Manifold3.IsSurgeryMap oY T 0 1 o φ)
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) {x : M} :
    x ∉ φ '' (L.complement : Set Y) ↔ ∃ j t, T' j (t, 0) = x := by
  obtain ⟨hT2, -, h, r, s₀, -, -, -, hhs, -, hcov, hdet, hglue, -, hcore⟩ := hφ
  have hr : ∀ j, r j = -1 := fun j => by
    have := hdet j
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  have hne : ∀ b x : ℝ, Complex.exp ((b : ℂ) + (x : ℂ) * Complex.I) ≠ 0 := fun b x =>
    Complex.exp_ne_zero _
  -- the new solid tori are reached through the link
  have hφh : ∀ (j : Fin n) (t a θ : ℝ), φ (T j (θ + (s₀ j : ℝ) * t,
      Complex.exp ((a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) =
        h j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) := fun j t a θ => by
    refine hglue j ⟨_, T.mem_complement j _ (hne a (-t))⟩ t a θ (congrArg (T j) (Prod.ext ?_ ?_))
    · simp
    · simp [hr]
  have hlim : ∀ x : ℝ, Tendsto (fun a : ℝ => Complex.exp ((a : ℂ) + (x : ℂ) * Complex.I)) atBot
      (𝓝 0) := fun x => by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (Real.tendsto_exp_atBot.congr fun a => ?_)
    simp [Complex.norm_exp]
  have e : ∀ j t, T' j (t, 0) = h j (-t, 0) := fun j t => by
    have h1 := ((T'.continuous j).tendsto (t, 0)).comp
      (tendsto_const_nhds.prodMk_nhds (hlim ((s₀ j - s j) * t)))
    have h2 := ((hhs j).continuous.tendsto (-t, 0)).comp (tendsto_const_nhds.prodMk_nhds (hlim 0))
    refine tendsto_nhds_unique (h1.congr fun a => ?_) h2
    show T' j (t, _) = h j (-t, _)
    rw [hs, ← hφh]
    exact congrArg (fun q => φ (T j q)) (Prod.ext (by ring) (by rw [neg_neg]))
  constructor
  · intro hx
    rcases (hcov ▸ mem_univ x : x ∈ range (fun y : L.complement => φ y) ∪ _) with ⟨y, rfl⟩ | hx'
    · exact absurd ⟨y, y.2, rfl⟩ hx
    · obtain ⟨j, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx'
      by_cases hw : w = 0
      · exact ⟨j, -t, by rw [e, neg_neg, hw]⟩
      · obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
        exact absurd ⟨_, T.mem_complement j _ (hne a (-t)), hφh j t a θ⟩ hx
  · rintro ⟨j, t, rfl⟩ ⟨y, hy, hy'⟩
    exact hcore j (-t) ⟨⟨y, hy⟩, hy'.trans (e j t)⟩

/-- **The exterior of the new solid tori** is the image of the exterior of the tube. -/
theorem image_exterior (hφ : Manifold3.IsSurgeryMap oY T 0 1 o φ)
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) :
    φ '' T.exterior = T'.exterior := by
  have hcore := fun {x : M} => notMem_image_iff hφ hs (x := x)
  have hne : ∀ b x : ℝ, Complex.exp ((b : ℂ) + (x : ℂ) * Complex.I) ≠ 0 := fun b x =>
    Complex.exp_ne_zero _
  have hn : ∀ b x : ℝ, ‖Complex.exp ((b : ℂ) + (x : ℂ) * Complex.I)‖ = Real.exp b := fun b x => by
    simp [Complex.norm_exp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ hm
    have hyc := T.exterior_subset_coe_complement hy
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
    by_cases hw0 : w = 0
    · exact (hcore.2 ⟨j, t, hw0 ▸ e⟩) ⟨y, hyc, rfl⟩
    · obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
      rw [hs] at e
      have h1 := hφ.injOn (T.mem_complement j _ (hne a t)) hyc e
      rw [← h1, T.apply_mem_exterior_iff, hn] at hy
      rw [mem_ball_zero_iff, hn] at hw
      exact hw.not_ge hy
  · intro hx
    by_cases hx' : x ∈ φ '' (L.complement : Set Y)
    · obtain ⟨y, hy, rfl⟩ := hx'
      refine ⟨y, fun hm => ?_, rfl⟩
      obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact (L.mem_complement _).1 hy j t (T.core j t).symm
      obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
      have h1 := hs j θ a (-t - s j * θ)
      rw [show -(-t - (s j : ℝ) * θ) - s j * θ = t by ring] at h1
      rw [← h1, T'.apply_mem_exterior_iff, hn] at hx
      rw [mem_ball_zero_iff, hn] at hw
      exact hw.not_ge hx
    · obtain ⟨j, t, rfl⟩ := hcore.1 hx'
      rw [T'.apply_mem_exterior_iff, norm_zero] at hx
      exact absurd hx (by norm_num)

end FurtherTheory.ChargeChern
