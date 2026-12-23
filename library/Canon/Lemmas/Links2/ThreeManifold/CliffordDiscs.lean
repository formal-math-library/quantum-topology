import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.Manifold3.CliffordSplitting
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Lemmas.Topology.Separating
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Manifold.BicollarSide
import Canon.Published2.BoundingDiscs

/-!
# Discs of the two solid tori of the Clifford splitting

The meridian `(u, -1) / √2` of the Clifford torus bounds the smooth disc of the points proportional
to `(ζ, -1)` in the lower solid torus, and the longitude `(-1, v) / √2` bounds the disc of the
points proportional to `(-1, ζ)` in the upper one.  Neither disc meets the round unknot that
passes through the two basepoints of the torus.

The Clifford torus is also the level `0` of the bicollar `WRT.Clifford.bicollar`.  Its circles
`{1} × S¹` and `S¹ × {1}` bound discs in the lower and in the upper solid torus.

## Main results

* `Published2.CliffordDiscs.isSmoothDisc_meridian`,
  `Published2.CliffordDiscs.isSmoothDisc_longitude`
* `Published2.CliffordDiscs.meridian_subset`, `Published2.CliffordDiscs.longitude_subset`
* `Published2.CliffordDiscs.not_isSmoothDisc_lower`: the meridian bounds no disc off the core.
* `Published2.CliffordDiscs.notMem_carrier`: the unknot misses both discs.
* `Published2.CliffordDiscs.isBicollarBounding_lower`,
  `Published2.CliffordDiscs.isSmoothHeegaardSplitting_lower`: the torus as a level of the bicollar.
* `Published2.CliffordDiscs.boundsDiscIn_lower`, `Published2.CliffordDiscs.boundsDiscIn_upper`,
  `Published2.CliffordDiscs.not_boundsDiscIn_lower`: the discs of its circles.
-/

namespace Published2.CliffordDiscs

open Set hiding inclusion
open Metric FloerAnalysis.CliffordDiagram Manifold3
open WRT.Clifford hiding isHeegaardSplitting
open scoped Manifold ContDiff

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A nowhere zero vector of `ℝ⁴` projected to the sphere. -/
private noncomputable def project (v : ℂ → E4) (hv : ∀ ζ, v ζ ≠ 0) (ζ : ℂ) : Sphere :=
  ⟨‖v ζ‖⁻¹ • v ζ, by simp [norm_smul, hv ζ]⟩

/-- Points with the coordinates of `ζ` and a coordinate `a ≠ 0` project to a smooth disc. -/
private theorem isSmoothDisc_project {v : ℂ → E4} (hv : ∀ ζ, v ζ ≠ 0) (hs : ContDiff ℝ ∞ v)
    {i j k : Fin 4} {a : ℝ} (ha : a ≠ 0) (h : ∀ ζ, v ζ i = ζ.re ∧ v ζ j = ζ.im ∧ v ζ k = a) :
    IsSmoothDisc (project v hv '' closedBall 0 1) (project v hv '' sphere 0 1) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (project v hv) := by
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E4) ∞ fun ζ => ‖v ζ‖⁻¹ • v ζ :=
      (((hs.norm ℝ hv).inv fun ζ => norm_ne_zero_iff.2 (hv ζ)).smul hs).contMDiff
    exact h.codRestrict_sphere _
  let p : E4 → ℂ := fun x => Complex.equivRealProdCLM.symm (a * x i / x k, a * x j / x k)
  have hn : ∀ ζ, ‖v ζ‖ ≠ 0 := fun ζ => norm_ne_zero_iff.2 (hv ζ)
  have hpv : ∀ ζ, p (project v hv ζ) = ζ := fun ζ => by
    apply Complex.ext <;> simp [p, project, h ζ] <;> field_simp [hn ζ]
  have hp : ∀ ζ, DifferentiableAt ℝ p (project v hv ζ) := fun ζ => by
    have hk : (project v hv ζ : E4) k ≠ 0 := by simp [project, h ζ, hn ζ, ha]
    have hd : ∀ l : Fin 4, DifferentiableAt ℝ (fun x : E4 => x l) (project v hv ζ) := fun l =>
      (EuclideanSpace.proj l : E4 →L[ℝ] ℝ).differentiableAt
    have hc : ∀ l : Fin 4, DifferentiableAt ℝ (fun x : E4 => a * x l / x k) (project v hv ζ) :=
      fun l => ((hd l).const_mul a).mul ((hd k).inv hk)
    exact Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((hc i).prodMk (hc j))
  refine ⟨project v hv, ⟨univ, isOpen_univ, subset_univ _, hsm.contMDiffOn⟩,
    fun a _ b _ h => ?_, fun ζ _ => ?_, rfl, rfl⟩
  · rw [← hpv a, h, hpv]
  · have hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun x : Sphere => p x) (project v hv ζ) :=
      MDifferentiableAt.comp (I' := 𝓘(ℝ, E4)) (g := p) (project v hv ζ)
        (hp ζ).mdifferentiableAt ((contMDiff_coe_sphere (m := ∞) _).mdifferentiableAt (by simp))
    have h := mfderiv_comp ζ hq (hsm.mdifferentiableAt (by simp))
    have hid : (fun x : Sphere => p x) ∘ project v hv = id := funext hpv
    rw [hid, mfderiv_id] at h
    exact Function.LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x : Sphere => p x) _)
      fun a => (DFunLike.congr_fun h a).symm

/-- The points `(ζ, -1)` and `(-1, ζ)` of `ℂ²`. -/
private def vector (s : Bool) (ζ : ℂ) : E4 :=
  if s then !₂[-1, 0, ζ.re, ζ.im] else !₂[ζ.re, ζ.im, -1, 0]

private theorem norm_vector (s : Bool) (ζ : ℂ) : ‖vector s ζ‖ = √(‖ζ‖ ^ 2 + 1) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases s <;> simp [vector, Fin.sum_univ_four] <;> ring

private theorem vector_ne (s : Bool) (ζ : ℂ) : vector s ζ ≠ 0 := fun h => by
  have h1 := norm_vector s ζ
  rw [h, norm_zero] at h1
  exact (Real.sqrt_pos.2 (by positivity : 0 < ‖ζ‖ ^ 2 + 1)).ne h1

private theorem contDiff_vector (s : Bool) : ContDiff ℝ ∞ (vector s) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  cases s <;> fin_cases i <;> simp [vector] <;> first | exact hre | exact him | exact contDiff_const

/-- The disc of the lower solid torus. -/
noncomputable def meridian : ℂ → Sphere := project (vector false) (vector_ne false)

/-- The disc of the upper solid torus. -/
noncomputable def longitude : ℂ → Sphere := project (vector true) (vector_ne true)

theorem coe_meridian (ζ : ℂ) :
    (meridian ζ : E4) = (√(‖ζ‖ ^ 2 + 1))⁻¹ • !₂[ζ.re, ζ.im, -1, 0] := by
  rw [← norm_vector false]
  rfl

theorem coe_longitude (ζ : ℂ) :
    (longitude ζ : E4) = (√(‖ζ‖ ^ 2 + 1))⁻¹ • !₂[-1, 0, ζ.re, ζ.im] := by
  rw [← norm_vector true]
  rfl

theorem isSmoothDisc_meridian :
    IsSmoothDisc (meridian '' closedBall 0 1) (meridian '' sphere 0 1) :=
  isSmoothDisc_project (vector_ne false) (contDiff_vector false) (i := 0) (j := 1) (k := 2)
    (neg_ne_zero.2 one_ne_zero) fun ζ => by simp [vector]

theorem isSmoothDisc_longitude :
    IsSmoothDisc (longitude '' closedBall 0 1) (longitude '' sphere 0 1) :=
  isSmoothDisc_project (vector_ne true) (contDiff_vector true) (i := 2) (j := 3) (k := 0)
    (neg_ne_zero.2 one_ne_zero) fun ζ => by simp [vector]

/-- The lower circle of the Clifford diagram is the boundary of the meridian disc. -/
theorem range_lower (i : Fin 1) :
    range (inclusion ∘ diagram.lower i) = meridian '' sphere 0 1 := by
  have h : ∀ u : Circle, inclusion (diagram.lower i u) = meridian u := fun u => Subtype.ext <| by
    rw [coe_inclusion_lower, coe_meridian, Circle.norm_coe]
    ext l
    fin_cases l <;> simp [div_eq_inv_mul, one_add_one_eq_two]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, (h u).symm⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨ζ, hζ⟩, h _⟩

/-- The upper circle of the Clifford diagram is the boundary of the longitude disc. -/
theorem range_upper (i : Fin 1) :
    range (inclusion ∘ diagram.upper i) = longitude '' sphere 0 1 := by
  have h : ∀ u : Circle, inclusion (diagram.upper i u) = longitude u := fun u => Subtype.ext <| by
    rw [coe_inclusion_upper, coe_longitude, Circle.norm_coe]
    ext l
    fin_cases l <;> simp [div_eq_inv_mul, one_add_one_eq_two]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, (h u).symm⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨ζ, hζ⟩, h _⟩

/-- The squared lengths of the two complex coordinates of a point of the discs. -/
private theorem sq_coords (ζ : ℂ) :
    (meridian ζ : E4) 0 ^ 2 + (meridian ζ : E4) 1 ^ 2 = ‖ζ‖ ^ 2 / (‖ζ‖ ^ 2 + 1) ∧
      (meridian ζ : E4) 2 ^ 2 + (meridian ζ : E4) 3 ^ 2 = 1 / (‖ζ‖ ^ 2 + 1) ∧
      (longitude ζ : E4) 0 ^ 2 + (longitude ζ : E4) 1 ^ 2 = 1 / (‖ζ‖ ^ 2 + 1) ∧
      (longitude ζ : E4) 2 ^ 2 + (longitude ζ : E4) 3 ^ 2 = ‖ζ‖ ^ 2 / (‖ζ‖ ^ 2 + 1) := by
  have h : (√(‖ζ‖ ^ 2 + 1))⁻¹ ^ 2 = (‖ζ‖ ^ 2 + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h2 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [coe_meridian, coe_longitude]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, h]
  simp [h2]
  ring

/-- The points of the meridian disc off its boundary circle lie in the lower solid torus only. -/
theorem meridian_subset :
    meridian '' closedBall 0 1 \ meridian '' sphere 0 1 ⊆ lowerBody \ upperBody := by
  rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
  have h1 : ‖ζ‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ) fun h' =>
    h ⟨ζ, mem_sphere_zero_iff_norm.2 h', rfl⟩
  have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
  obtain ⟨e, e', -⟩ := sq_coords ζ
  have h3 : ‖ζ‖ ^ 2 / (‖ζ‖ ^ 2 + 1) < 1 / (‖ζ‖ ^ 2 + 1) := by gcongr
  simp only [mem_sdiff, mem_ofPred_eq, e, e']
  exact ⟨h3.le, h3.not_ge⟩

/-- The points of the longitude disc off its boundary circle lie in the upper solid torus only. -/
theorem longitude_subset :
    longitude '' closedBall 0 1 \ longitude '' sphere 0 1 ⊆ upperBody \ lowerBody := by
  rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
  have h1 : ‖ζ‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ) fun h' =>
    h ⟨ζ, mem_sphere_zero_iff_norm.2 h', rfl⟩
  have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
  obtain ⟨-, -, e, e'⟩ := sq_coords ζ
  have h3 : ‖ζ‖ ^ 2 / (‖ζ‖ ^ 2 + 1) < 1 / (‖ζ‖ ^ 2 + 1) := by gcongr
  simp only [mem_sdiff, mem_ofPred_eq, e, e']
  exact ⟨h3.le, h3.not_ge⟩

/-- The lower circle of the Clifford diagram bounds its disc in every set that contains the inside
of the meridian disc. -/
theorem boundDisjointDiscsIn_lower {U : Set Sphere}
    (hU : meridian '' closedBall 0 1 \ meridian '' sphere 0 1 ⊆ U) :
    BoundingDiscs.BoundDisjointDiscsIn U fun i => range (inclusion ∘ diagram.lower i) :=
  ⟨fun _ => meridian '' closedBall 0 1, fun i => by
    beta_reduce
    rw [range_lower i]
    exact ⟨isSmoothDisc_meridian, hU⟩,
    fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩

/-- The upper circle of the Clifford diagram bounds its disc in every set that contains the inside
of the longitude disc. -/
theorem boundDisjointDiscsIn_upper {U : Set Sphere}
    (hU : longitude '' closedBall 0 1 \ longitude '' sphere 0 1 ⊆ U) :
    BoundingDiscs.BoundDisjointDiscsIn U fun i => range (inclusion ∘ diagram.upper i) :=
  ⟨fun _ => longitude '' closedBall 0 1, fun i => by
    beta_reduce
    rw [range_upper i]
    exact ⟨isSmoothDisc_longitude, hU⟩,
    fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩

/-- A curve on which the first complex coordinate runs once round a circle bounds no disc on which
this coordinate does not vanish. -/
theorem not_isSmoothDisc_of_coord₁ {D : Set Sphere} {γ : Circle → Sphere} (hγ : Continuous γ)
    {r : ℝ} (hr : 0 < r) (h0 : ∀ u, coord₁ (γ u : E4) = r * u)
    (hD : ∀ x ∈ D \ range γ, coord₁ (x : E4) ≠ 0) : ¬ IsSmoothDisc D (range γ) := by
  rintro ⟨f, ⟨W, -, hBW, hf⟩, hinj, -, rfl, hC⟩
  have hg : Continuous fun x : Sphere => coord₁ (x : E4) :=
    contDiff_coord₁.continuous.comp continuous_subtype_val
  have hγ' : ∀ u, γ u ∈ f '' closedBall 0 1 := fun u =>
    image_mono sphere_subset_closedBall (hC.superset ⟨u, rfl⟩)
  have hg0 : ∀ x : f '' closedBall 0 1, coord₁ ((x : Sphere) : E4) ≠ 0 := fun x h => by
    by_cases hx : (x : Sphere) ∈ range γ
    · obtain ⟨u, hu⟩ := hx
      rw [← hu, h0] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero h
    · exact hD x ⟨x.2, hx⟩ h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => (⟨f z, z, z.2, rfl⟩ : f '' closedBall 0 1) :=
    ((hf.continuousOn.mono hBW).domRestrict).subtype_mk _
  refine WeakReducibilityTest.not_boundsDisk_of_retraction
    (C := {x : f '' closedBall 0 1 | (x : Sphere) ∈ f '' sphere 0 1})
    ⟨fun u => ⟨γ u, hγ' u⟩, hγ.subtype_mk _⟩
    (Circle.ofNonzero.comp ⟨fun x => ⟨coord₁ ((x : Sphere) : E4), hg0 x⟩,
      (hg.comp continuous_subtype_val).subtype_mk _⟩)
    (fun u => Circle.ext ?_) ?_ ⟨_, (hc.isClosedEmbedding fun a b hab =>
      Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))).isEmbedding, ?_⟩
  · show coord₁ (γ u : E4) / ‖coord₁ (γ u : E4)‖ = u
    rw [h0, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨u, rfl⟩
      exact hC.superset ⟨u, rfl⟩
    · obtain ⟨u, hu⟩ := hC.subset hx
      exact ⟨u, Subtype.ext hu⟩
  · ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, Subtype.ext hx⟩

/-- The meridian of the Clifford torus bounds no disc off the circle of the points whose first
complex coordinate vanishes. -/
theorem not_isSmoothDisc_lower {D : Set Sphere} (i : Fin 1)
    (hD : ∀ x ∈ D \ range (inclusion ∘ diagram.lower i), (x : E4) 0 = 0 → (x : E4) 1 ≠ 0) :
    ¬ IsSmoothDisc D (range (inclusion ∘ diagram.lower i)) := by
  refine not_isSmoothDisc_of_coord₁
    (isComplexHeegaardDiagram.isPointed.lower_isEmbedding i).continuous
    (r := (√2)⁻¹) (by positivity) (fun u => ?_)
    fun x hx h => hD x hx (congrArg Complex.re h) (congrArg Complex.im h)
  refine Complex.ext ((congrArg (fun y : E4 => y 0) (coe_inclusion_lower i u)).trans ?_)
    ((congrArg (fun y : E4 => y 1) (coe_inclusion_lower i u)).trans ?_)
  · rw [Complex.re_ofReal_mul]
    exact div_eq_inv_mul _ _
  · rw [Complex.im_ofReal_mul]
    exact div_eq_inv_mul _ _

/-- The round unknot through the basepoints misses both discs. -/
theorem notMem_carrier {x : Sphere} (hx : x ∈ Knot.cliffordUnknot.carrier) :
    x ∉ meridian '' closedBall 0 1 ∧ x ∉ longitude '' closedBall 0 1 := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hc := Knot.coe_cliffordUnknot t
  have h0 : (0 : ℝ) < 1 / (2 * √2) := by positivity
  refine ⟨?_, ?_⟩ <;> rintro ⟨ζ, -, h⟩ <;> have hr : (0 : ℝ) < (√(‖ζ‖ ^ 2 + 1))⁻¹ := by positivity
  · rw [← h, coe_meridian, Knot.cliffordCircle] at hc
    have h2 : (√(‖ζ‖ ^ 2 + 1))⁻¹ * -1 = 1 / (2 * √2) * (1 + Real.cos t + Real.sin t) :=
      congrArg (fun y : E4 => y 2) hc
    have h3 : (√(‖ζ‖ ^ 2 + 1))⁻¹ * 0 = 1 / (2 * √2) * (-1 + Real.cos t - Real.sin t) :=
      congrArg (fun y : E4 => y 3) hc
    have h4 : -1 + Real.cos t - Real.sin t = 0 := by
      rw [mul_zero] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left h0.ne'
    nlinarith [Real.neg_one_le_sin t]
  · rw [← h, coe_longitude, Knot.cliffordCircle] at hc
    have h2 : (√(‖ζ‖ ^ 2 + 1))⁻¹ * -1 = 1 / (2 * √2) * (1 - Real.cos t - Real.sin t) :=
      congrArg (fun y : E4 => y 0) hc
    have h3 : (√(‖ζ‖ ^ 2 + 1))⁻¹ * 0 = 1 / (2 * √2) * (1 + Real.cos t - Real.sin t) :=
      congrArg (fun y : E4 => y 1) hc
    have h4 : 1 + Real.cos t - Real.sin t = 0 := by
      rw [mul_zero] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left h0.ne'
    nlinarith [Real.sin_le_one t]

/-! ### The Clifford torus as a level of a bicollar -/

/-- A point of `ℝ⁴` is determined by its two complex coordinates. -/
theorem ext_coord {x y : E4} (h₁ : coord₁ x = coord₁ y) (h₂ : coord₂ x = coord₂ y) : x = y := by
  ext i
  fin_cases i
  exacts [congrArg Complex.re h₁, congrArg Complex.im h₁, congrArg Complex.re h₂,
    congrArg Complex.im h₂]

/-- The complex coordinates of a multiple of a point. -/
theorem coord_smul (r : ℝ) (x : E4) :
    coord₁ (r • x) = r * coord₁ x ∧ coord₂ (r • x) = r * coord₂ x :=
  ⟨Complex.ext (by simp [coord₁]) (by simp [coord₁]),
    Complex.ext (by simp [coord₂]) (by simp [coord₂])⟩

/-- The two solid tori on the sides of the Clifford torus form a smooth Heegaard splitting. -/
theorem isSmoothHeegaardSplitting_compl :
    IsSmoothHeegaardSplitting 1 (upper : Set Sphere)ᶜ (lower : Set Sphere)ᶜ := by
  convert isSmoothHeegaardSplitting_clifford using 1 <;> ext x
  exacts [not_lt (a := normSq₁ (x : E4)), not_lt (a := normSq₂ (x : E4))]

/-- The frontier of the lower solid torus is the Clifford torus. -/
theorem frontier_lower : frontier (lower : Set Sphere) = ((lower : Set Sphere) ∪ upper)ᶜ := by
  rw [← frontier_compl, ← isSmoothHeegaardSplitting_compl.inter_eq_frontier_snd, compl_union,
    inter_comm]

/-- The closure of the lower solid torus is the complement of the upper one. -/
theorem closure_lower : closure (lower : Set Sphere) = (upper : Set Sphere)ᶜ := by
  rw [closure_eq_self_union_frontier, frontier_lower, compl_union, union_inter_distrib_left,
    union_compl_self, univ_inter, union_eq_right]
  exact disjoint_lower_upper.subset_compl_right

/-- The closed lower solid torus and its complement form a smooth Heegaard splitting. -/
theorem isSmoothHeegaardSplitting_lower :
    IsSmoothHeegaardSplitting 1 (closure (lower : Set Sphere)) (lower : Set Sphere)ᶜ :=
  closure_lower ▸ isSmoothHeegaardSplitting_compl

/-- The bicollar of the Clifford torus bounds the lower solid torus. -/
theorem isBicollarBounding_lower :
    Manifold.IsBicollarBounding ((𝓡 1).prod (𝓡 1)) (𝓡 3) bicollar (lower : Set Sphere) :=
  ⟨isLocalDiffeomorph_bicollar, injective_bicollar, lower.isOpen,
    frontier_lower.trans image_bicollar_zero.symm, fun p t => bicollar_mem_lower_iff (p, t)⟩

/-- The discs of the points proportional to `(1, ζ)` and to `(ζ, 1)`. -/
noncomputable def cap (s : Bool) : ℂ → Sphere :=
  project (fun ζ => -vector s (-ζ)) fun ζ => neg_ne_zero.2 (vector_ne s (-ζ))

/-- The complex coordinates of the points of the discs. -/
theorem coord_cap (ζ : ℂ) :
    (coord₁ (cap true ζ : E4) = ((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) ∧
      coord₂ (cap true ζ : E4) = ((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) * ζ) ∧
      coord₁ (cap false ζ : E4) = ((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) * ζ ∧
      coord₂ (cap false ζ : E4) = ((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) := by
  have h : ∀ s, (cap s ζ : E4) = (√(‖ζ‖ ^ 2 + 1))⁻¹ • -vector s (-ζ) := fun s => by
    have := norm_vector s (-ζ)
    rw [norm_neg] at this
    rw [← this, ← norm_neg (vector s (-ζ))]
    rfl
  simp only [h, (coord_smul _ _).1, (coord_smul _ _).2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply Complex.ext <;> simp [vector, coord₁, coord₂]

/-- The discs are smoothly embedded. -/
theorem isSmoothDisc_cap (s : Bool) :
    IsSmoothDisc (cap s '' closedBall 0 1) (cap s '' sphere 0 1) := by
  have hs : ContDiff ℝ ∞ fun ζ => -vector s (-ζ) := ((contDiff_vector s).comp contDiff_neg).neg
  cases s
  · exact isSmoothDisc_project _ hs (i := 0) (j := 1) (k := 2) one_ne_zero fun ζ => by simp [vector]
  · exact isSmoothDisc_project _ hs (i := 2) (j := 3) (k := 0) one_ne_zero fun ζ => by simp [vector]

/-- The factor circles of the Clifford torus are the boundary circles of the discs. -/
theorem bicollar_factor (u : Circle) :
    bicollar ((1, u), 0) = cap true u ∧ bicollar ((u, 1), 0) = cap false u := by
  have h : weight 0 = 1 / 2 := by simp [weight]
  have hr : √(1 - 1 / 2) = (√(1 + 1))⁻¹ ∧ √(1 / 2) = (√(1 + 1))⁻¹ := by
    rw [← Real.sqrt_inv]
    constructor <;> norm_num
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := coord_cap u
  rw [Circle.norm_coe, one_pow] at h1 h2 h3 h4
  rw [← hr.1, ← h] at h1 h3
  rw [← hr.2, ← h] at h2 h4
  refine ⟨Subtype.ext (ext_coord ?_ ?_), Subtype.ext (ext_coord ?_ ?_)⟩
  · exact (coord₁_bicollar _).trans ((mul_one _).trans h1.symm)
  · exact (coord₂_bicollar _).trans h2.symm
  · exact (coord₁_bicollar _).trans h3.symm
  · exact (coord₂_bicollar _).trans ((mul_one _).trans h4.symm)

/-- The boundary circles of the discs, as subsets of the Clifford torus. -/
theorem image_factor :
    (fun p => bicollar (p, 0)) '' ({1} ×ˢ univ) = cap true '' sphere 0 1 ∧
      (fun p => bicollar (p, 0)) '' (univ ×ˢ {1}) = cap false '' sphere 0 1 := by
  constructor <;> ext x <;> constructor
  · rintro ⟨⟨_, u⟩, ⟨rfl, -⟩, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, (bicollar_factor u).1.symm⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨(1, ⟨ζ, hζ⟩), ⟨rfl, trivial⟩, (bicollar_factor ⟨ζ, hζ⟩).1⟩
  · rintro ⟨⟨u, _⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, (bicollar_factor u).2.symm⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨(⟨ζ, hζ⟩, 1), ⟨trivial, rfl⟩, (bicollar_factor ⟨ζ, hζ⟩).2⟩

/-- The discs without their boundary circles lie in the two solid tori. -/
theorem cap_subset :
    cap true '' closedBall 0 1 \ cap true '' sphere 0 1 ⊆ (lower : Set Sphere) ∧
      cap false '' closedBall 0 1 \ cap false '' sphere 0 1 ⊆ (upper : Set Sphere) := by
  have key : ∀ s ζ, ζ ∈ closedBall (0 : ℂ) 1 → cap s ζ ∉ cap s '' sphere 0 1 →
      ‖(((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) * ζ‖ ^ 2 < ‖(((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ)‖ ^ 2 :=
    fun s ζ hζ h => by
      have h1 : ‖ζ‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ) fun h' =>
        h ⟨ζ, mem_sphere_zero_iff_norm.2 h', rfl⟩
      rw [norm_mul]
      have h2 : 0 < ‖(((√(‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ)‖ :=
        norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (by positivity))
      gcongr
      exact mul_lt_of_lt_one_right h2 h1
  constructor
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
    show normSq₂ (cap true ζ : E4) < normSq₁ (cap true ζ : E4)
    rw [← norm_coord₁_sq, ← norm_coord₂_sq, (coord_cap ζ).1.1, (coord_cap ζ).1.2]
    exact key true ζ hζ h
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
    show normSq₁ (cap false ζ : E4) < normSq₂ (cap false ζ : E4)
    rw [← norm_coord₁_sq, ← norm_coord₂_sq, (coord_cap ζ).2.1, (coord_cap ζ).2.2]
    exact key false ζ hζ h

/-- The circle `{1} × S¹` of the Clifford torus bounds a disc in the lower solid torus. -/
theorem boundsDiscIn_lower : BoundingDiscs.BoundsDiscIn (lower : Set Sphere)
    ((fun p => bicollar (p, 0)) '' ({1} ×ˢ univ)) := by
  rw [image_factor.1]
  exact ⟨_, isSmoothDisc_cap true, cap_subset.1⟩

/-- The circle `S¹ × {1}` of the Clifford torus bounds a disc in the upper solid torus. -/
theorem boundsDiscIn_upper : BoundingDiscs.BoundsDiscIn (upper : Set Sphere)
    ((fun p => bicollar (p, 0)) '' (univ ×ˢ {1})) := by
  rw [image_factor.2]
  exact ⟨_, isSmoothDisc_cap false, cap_subset.2⟩

/-- The circle `S¹ × {1}` of the Clifford torus bounds no disc in the lower solid torus. -/
theorem not_boundsDiscIn_lower : ¬ BoundingDiscs.BoundsDiscIn (lower : Set Sphere)
    ((fun p => bicollar (p, 0)) '' (univ ×ˢ {1})) := by
  have h : (fun p => bicollar (p, 0)) '' (univ ×ˢ {1}) =
      range fun u : Circle => bicollar ((u, 1), 0) := by
    ext x
    constructor
    · rintro ⟨⟨u, _⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u, 1), ⟨trivial, rfl⟩, rfl⟩
  rintro ⟨D, hD, hU⟩
  rw [h] at hD hU
  have hc : Continuous fun u : Circle => bicollar ((u, 1), 0) :=
    contMDiff_bicollar.continuous.comp (by fun_prop)
  refine not_isSmoothDisc_of_coord₁ hc (Real.sqrt_pos.2 (sub_pos.2 (weight_lt_one 0)))
    (fun u => coord₁_bicollar ((u, 1), 0)) (fun x hx => (normSq₁_pos_iff _).1 ?_) hD
  exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt
    (show normSq₂ (x : E4) < normSq₁ (x : E4) from hU hx)

/-- The factor circles do not separate the torus. -/
theorem isConnected_compl_factor : IsConnected ({1} ×ˢ univ : Set (Circle × Circle))ᶜ ∧
    IsConnected (univ ×ˢ {1} : Set (Circle × Circle))ᶜ :=
  have := Circle.connectedSpace
  ⟨Circle.isConnected_compl_singleton_prod_univ _ 1,
    Circle.isConnected_compl_univ_prod_singleton _ 1⟩

end Published2.CliffordDiscs
