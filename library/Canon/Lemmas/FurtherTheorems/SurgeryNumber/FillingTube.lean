import Canon.Lemmas.FurtherTheory.ChargeChern.SurgeryExterior
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.CollarChange

/-!
# The solid torus of a rational surgery

The map of a rational surgery on a knot carries the exterior of the tube of the knot to the exterior
of the new solid torus, and its collar to a collar.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_fillingTube`: the new solid torus as a tube.
* `FurtherTheorems.SurgeryNumber.isCollarImage_fillingTube`
* `FurtherTheorems.SurgeryNumber.image_exterior_fillingTube`
-/

open FurtherTheory.ChargeChern Manifold3.IsChargeStructure Set Knot.Tube Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube K}
  {m r : ℤ} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {C : Knot.Link (𝓡 3) M 1}
  {V : Knot.Tube C} {x y : ℤ}

/-- The new solid torus of a surgery, as a tube directed by its core. -/
theorem exists_fillingTube
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ) :
    ∃ (C : Knot.Link (𝓡 3) M 1) (V : Knot.Tube C) (x y : ℤ), r * x - m * y = 1 ∧
      ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
        ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I))) := by
  obtain ⟨hT2, -, h, r₀, s₀, he, -, -, hhs, hho, -, hdet, hglue, -⟩ := hψ
  obtain ⟨C, V, hV⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  refine ⟨C.reverse, V.rev, -r₀ 0, -s₀ 0, by linear_combination hdet 0, fun t a θ => ?_⟩
  rw [rev_apply, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg, hV,
    Manifold3.SurgeryData.apply_exp hglue]
  refine congrArg (fun q => ψ (U 0 q)) (Prod.ext ?_ (congrArg Complex.exp ?_))
  · push_cast
    ring
  · push_cast
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points of the collar of the knot in the coordinates of the new solid torus. -/
theorem apply_fillingTube (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) (s a θ : ℝ) :
    ψ (U 0 (s, Complex.exp (a + θ * Complex.I))) =
      V 0 (-m * s + r * θ, Complex.exp (a + ((-x * s + y * θ : ℝ) : ℂ) * Complex.I)) := by
  have hd' : (r : ℝ) * x - m * y = 1 := by exact_mod_cast hd
  have hd'' : (r : ℂ) * x - m * y = 1 := by exact_mod_cast hd
  rw [h]
  refine congrArg (fun q => ψ (U 0 q)) (Prod.ext ?_ ?_)
  · linear_combination -s * hd'
  · refine congrArg Complex.exp ?_
    push_cast
    linear_combination -θ * Complex.I * hd''

omit [IsManifold (𝓡 3) ∞ M] in
/-- The collar of the knot, continued to all radii, in the coordinates of the new solid torus. -/
theorem planeCollar_fillingTube (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) {q : ℝ × ℝ × ℝ}
    (hq : 0 < 1 + q.2.2 / 2) :
    planeCollar V (-m) r (-x) y 0 q = ψ (collar U 0 1 q) := by
  obtain ⟨s, θ, z⟩ := q
  have e : ∀ b : ℝ, Complex.exp ((Real.log (1 + z / 2) : ℂ) + (b : ℂ) * Complex.I) =
      ((1 + z / 2 : ℝ) : ℂ) * Complex.exp ((b : ℂ) * Complex.I) := fun b => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq]
  have h2 := apply_fillingTube hd h s (Real.log (1 + z / 2)) θ
  rw [e, e] at h2
  refine Eq.trans (congrArg (V 0) ?_) (h2.symm.trans (congrArg (fun q => ψ (U 0 q)) ?_))
  · exact Prod.ext rfl (by simp [polarMap, planeMap_apply]; ring_nf)
  · exact Prod.ext (by simp) (by simp)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The collar of the exterior is carried to a collar of the new solid torus. -/
theorem isCollarImage_fillingTube (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) :
    IsCollarImage ψ (K.complement : Set _) (fun j => collar U j 1)
      (planeCollar V (-m) r (-x) y) := by
  intro j p hp
  obtain rfl := Subsingleton.elim j 0
  have h0 : 0 < 1 + p.2.2 / 2 := by linarith [hp.1]
  refine ⟨U.mem_complement 0 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Complex.exp_ne_zero _)),
    ?_, ?_⟩
  · rw [one_mul]
    exact h0.ne'
  · show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar U 0 1) p
    rw [Knot.SphereTube.collar_eq_polar]
    exact U.mdifferentiableAt_comp_polarMap 0 1 (1 / 2) p
  · have h2 : IsOpen {q : ℝ × ℝ × ℝ | 0 < 1 + q.2.2 / 2} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [h2.mem_nhds h0] with q hq
    exact planeCollar_fillingTube hd h hq

/-- **The new core.**  The points which are not in the image of the complement of the knot are those
of the new core. -/
theorem notMem_image_iff_fillingTube
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) {z : M} :
    z ∉ ψ '' (K.complement : Set _) ↔ ∃ t, V 0 (t, 0) = z := by
  obtain ⟨hT2, -, g, r₀, s₀, -, -, -, hgs, -, hcov, hdet, hglue, -, hcore⟩ := hψ
  have hne : ∀ b x : ℂ, Complex.exp (b + x * Complex.I) ≠ 0 := fun b x => Complex.exp_ne_zero _
  -- the new solid torus is reached through the knot
  have hg : ∀ t a θ : ℝ, ψ (U 0 (r * θ + s₀ 0 * t,
      Complex.exp (a + ((m * θ + r₀ 0 * t : ℝ) : ℂ) * Complex.I))) =
        g 0 (t, Complex.exp (a + θ * Complex.I)) := fun t a θ =>
    hglue 0 ⟨_, U.mem_complement 0 _ (hne a _)⟩ t a θ rfl
  have hlim : ∀ x : ℝ, Tendsto (fun a : ℝ => Complex.exp ((a : ℂ) + (x : ℂ) * Complex.I)) atBot
      (𝓝 0) := fun x => by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (Real.tendsto_exp_atBot.congr fun a => ?_)
    simp [Complex.norm_exp]
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℤ, r * c = s₀ 0 + y ∧ m * c = r₀ 0 + x := by
    have h1 := hdet 0
    refine ⟨s₀ 0 * x - r₀ 0 * y, ?_, ?_⟩
    · linear_combination s₀ 0 * hd + y * h1
    · linear_combination r₀ 0 * hd + x * h1
  have hc1 : (r : ℝ) * c = s₀ 0 + y := by exact_mod_cast hc
  have hc2 : (m : ℂ) * c = r₀ 0 + x := by exact_mod_cast hc'
  have e : ∀ t, V 0 (t, 0) = g 0 (-t, 0) := fun t => by
    have h1 := ((V.continuous 0).tendsto (t, 0)).comp (tendsto_const_nhds.prodMk_nhds (hlim 0))
    have h2 := ((hgs 0).continuous.tendsto (-t, 0)).comp
      (tendsto_const_nhds.prodMk_nhds (hlim (c * t)))
    refine tendsto_nhds_unique (h1.congr fun a => ?_) h2
    show V 0 (t, _) = g 0 (-t, _)
    rw [h, ← hg]
    refine congrArg (fun q => ψ (U 0 q)) (Prod.ext ?_ (congrArg Complex.exp ?_))
    · linear_combination -t * hc1
    · push_cast
      linear_combination -t * Complex.I * hc2
  constructor
  · intro hx
    rcases (hcov ▸ mem_univ z : z ∈ range (fun y : K.complement => ψ y) ∪ _) with ⟨y, rfl⟩ | hx'
    · exact absurd ⟨y, y.2, rfl⟩ hx
    · obtain ⟨j, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx'
      obtain rfl := Subsingleton.elim j 0
      by_cases hw : w = 0
      · exact ⟨-t, by rw [e, neg_neg, hw]⟩
      · obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw
        exact absurd ⟨_, U.mem_complement 0 _ (hne a _), hg t a θ⟩ hx
  · rintro ⟨t, rfl⟩ ⟨y, hy, hy'⟩
    exact hcore 0 (-t) ⟨⟨y, hy⟩, hy'.trans (e t)⟩

/-- **The exterior of the new solid torus** is the image of the exterior of the tube. -/
theorem image_exterior_fillingTube
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) :
    ψ '' U.exterior = V.exterior := by
  have hcore := fun {z : M} => notMem_image_iff_fillingTube hψ hd h (z := z)
  have hne : ∀ b x : ℂ, Complex.exp (b + x * Complex.I) ≠ 0 := fun b x => Complex.exp_ne_zero _
  have hn : ∀ b x : ℝ, ‖Complex.exp ((b : ℂ) + (x : ℂ) * Complex.I)‖ = Real.exp b := fun b x => by
    simp [Complex.norm_exp]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩ hm
    have hyc := U.exterior_subset_coe_complement hy
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
    obtain rfl := Subsingleton.elim j 0
    by_cases hw0 : w = 0
    · exact (hcore.2 ⟨t, hw0 ▸ e⟩) ⟨y, hyc, rfl⟩
    · obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
      rw [h] at e
      have h1 := hψ.injOn (U.mem_complement 0 _ (hne a _)) hyc e
      have h2 := hn a (x * t - m * θ)
      push_cast at h2
      rw [← h1, U.apply_mem_exterior_iff, h2] at hy
      rw [mem_ball_zero_iff, hn] at hw
      exact hw.not_ge hy
  · intro hz
    by_cases hz' : z ∈ ψ '' (K.complement : Set _)
    · obtain ⟨y, hy, rfl⟩ := hz'
      refine ⟨y, fun hm => ?_, rfl⟩
      obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim j 0
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact (K.mem_complement _).1 hy 0 t (U.core 0 t).symm
      obtain ⟨a, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
      rw [apply_fillingTube hd h, V.apply_mem_exterior_iff, hn] at hz
      rw [mem_ball_zero_iff, hn] at hw
      exact hw.not_ge hz
    · obtain ⟨t, rfl⟩ := hcore.1 hz'
      rw [V.apply_mem_exterior_iff, norm_zero] at hz
      exact absurd hz (by norm_num)

end FurtherTheorems.SurgeryNumber
