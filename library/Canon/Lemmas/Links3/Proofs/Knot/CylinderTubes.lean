import Canon.Lemmas.Knot.ConcordanceComplement.Twist
import Canon.Published3.Knot.ConcordanceTube

/-!
# Tubes around the annuli of a concordance in `ℝ⁴`

The proofs see a concordance of links in the 3-sphere in `ℝ⁴` minus the origin, under the map that
takes the point `(x, h)` of `S³ × ℝ` to `exp h • x`, and so they see the tubes around its annuli.
Official tubes give such tubes, and turned discs correspond. The tubes of the proofs are more
general: they are open discs and only continuous between the ends. Those that come from official
tubes are the ones that are smooth and embedded on the whole planes and cones near both ends.

## Main definitions

* `Published3.Links.CylinderTubes.tubes`: the tubes in `ℝ⁴` of official tubes.
* `Published3.Links.CylinderTubes.IsPolar`: the conditions under which maps to `ℝ⁴` come from
  official tubes.

## Main results

* `Published3.Links.CylinderTubes.tubes_twist`: turning the discs.
* `Published3.Links.CylinderTubes.exists_tubes_eq_iff`: which tubes in `ℝ⁴` come from official ones.
* `Published3.Links.CylinderTubes.exists_ne_tubes`: some tubes in `ℝ⁴` do not come from official
  ones.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Published3.Links.CylinderTubes

/-- Euclidean space of dimension four. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) n}
  (T : ConcordanceTube (Manifold.sphereOrientation 3) L L') (i : Fin n)

/-- The official tubes in `ℝ⁴`, under the map that takes the point `(x, h)` of `S³ × ℝ` to
`exp h • x`. -/
def polar (p : ℝ × ℝ × ℂ) : E4 := Real.exp (T i p).2 • ((T i p).1 : E4)

/-- The points of the sphere depend smoothly on the points of the tubes. -/
theorem contDiff_point : ContDiff ℝ ∞ fun p => ((T i p).1 : E4) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contMDiff_coe_sphere (n := 3)).comp (contMDiff_fst.comp (T.contMDiff' i))).contDiff

/-- The heights depend smoothly on the points of the tubes. -/
theorem contDiff_height : ContDiff ℝ ∞ fun p => (T i p).2 :=
  (contMDiff_snd.comp (T.contMDiff' i)).contDiff

/-- The tubes in `ℝ⁴` are smooth. -/
theorem contDiff_polar : ContDiff ℝ ∞ (polar T i) :=
  (contDiff_height T i).exp.smul (contDiff_point T i)

/-- The height is the logarithm of the norm. -/
theorem norm_polar (p : ℝ × ℝ × ℂ) : ‖polar T i p‖ = Real.exp (T i p).2 := by
  rw [polar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The map to `ℝ⁴` is injective. -/
theorem polar_eq_iff {T' : ConcordanceTube (Manifold.sphereOrientation 3) L L'} {j : Fin n}
    {p q : ℝ × ℝ × ℂ} : polar T i p = polar T' j q ↔ T i p = T' j q := by
  refine ⟨fun h => ?_, fun h => by rw [polar, polar, h]⟩
  have hh : (T i p).2 = (T' j q).2 := Real.exp_injective (by rw [← norm_polar, ← norm_polar, h])
  refine Prod.ext (Subtype.ext ?_) hh
  rw [polar, polar, hh] at h
  exact smul_right_injective _ (Real.exp_pos _).ne' h

/-- The tubes in `ℝ⁴` are immersed. -/
theorem injective_fderiv_polar (p : ℝ × ℝ × ℂ) : Function.Injective (fderiv ℝ (polar T i) p) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hP := ((contDiff_polar T i).differentiable (by simp) p).hasFDerivAt
  have hb := ((contDiff_height T i).differentiable (by simp) p).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- the height has derivative zero
  have hbv : fderiv ℝ (fun p => (T i p).2) p v = 0 := by
    have h1 := (hP.norm_sq).unique ((hb.exp.pow 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [norm_polar]))
    have h2 := DFunLike.congr_fun h1 v
    simpa [hv, Real.exp_ne_zero] using h2.symm
  -- so the point of the sphere has derivative zero as well
  have hav : fderiv ℝ (fun p => ((T i p).1 : E4)) p v = 0 := by
    have h1 := (hb.exp.smul ((contDiff_point T i).differentiable (by simp) p).hasFDerivAt).fderiv
    have h2 := (DFunLike.congr_fun h1 v).symm.trans hv
    simpa [hbv, Real.exp_ne_zero] using h2
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) (fun z => (T i z).1) p :=
    (contMDiff_fst.comp (T.contMDiff' i)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ) (fun z => (T i z).2) p :=
    (contMDiff_snd.comp (T.contMDiff' i)).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : sphere (0 : E4) 1 → E4) (T i p).1 :=
    ((contMDiff_coe_sphere (m := 1)) _).mdifferentiableAt one_ne_zero
  refine T.mfderiv_injective' i p (Eq.trans ?_ (map_zero _).symm)
  refine (DFunLike.congr_fun (mfderiv_prodMk h1 h2) v).trans (Prod.ext ?_ ?_)
  · refine injective_mvfderiv_subtypeVal_sphere (n := 3) (T i p).1 (Eq.trans ?_ (map_zero _).symm)
    refine (mfderiv_comp_apply p hι h1 v).symm.trans (Eq.trans ?_ hav)
    rw [mfderiv_eq_fderiv]
    rfl
  · rw [mfderiv_eq_fderiv]
    exact hbv

/-- Two points of the tubes in `ℝ⁴` are equal only if they are the same points modulo the period. -/
theorem polar_injective {i j : Fin n} {s t u v : ℝ} {w z : ℂ}
    (h : polar T i (s, u, w) = polar T j (t, v, z)) :
    i = j ∧ u = v ∧ w = z ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  T.injective' i j s t u v w z ((polar_eq_iff T i).1 h)

/-- The tubes in `ℝ⁴` have period `2π` in the first variable. -/
theorem polar_periodic (u : ℝ) (w : ℂ) :
    Function.Periodic (fun t => polar T i (t, u, w)) (2 * Real.pi) := fun t => by
  rw [polar_eq_iff]
  exact T.periodic' i t u w

/-- Near the two ends the tubes are products, with one length for all components. -/
theorem exists_collar : ∃ ε > 0, ∀ i t u w, (u < ε → T i (t, u, w) = (T.bottom i (t, w), u)) ∧
    (1 - ε < u → T i (t, u, w) = (T.top i (t, w), u)) := by
  choose ε₀ hε₀ h0 using T.apply_bottom
  choose ε₁ hε₁ h1 using T.apply_top
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ε ≤ ε₀ i ∧ ε ≤ ε₁ i :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (Filter.eventually_all.2 fun i =>
      ((eventually_le_nhds (hε₀ i)).filter_mono nhdsWithin_le_nhds).and
        ((eventually_le_nhds (hε₁ i)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨ε, hε, fun i t u w => ⟨fun hu => h0 i t u w (hu.trans_le (hεle i).1),
    fun hu => h1 i t u w (lt_of_le_of_lt (by linarith [(hεle i).2]) hu)⟩⟩

/-- The annuli of the concordance as cylinders in `ℝ⁴`. -/
def cylinders : Knot.ConcordanceCylinders (fun i t => (L i t : E4)) fun i t => (L' i t : E4) where
  toFun i x := polar T i (x.1, x.2, 0)
  contDiff i := (contDiff_polar T i).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  periodic i t u := polar_periodic T i u 0 t
  injective_fderiv i x := by
    let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have h := (((contDiff_polar T i).differentiable (by simp) (ι x)).hasFDerivAt.comp x
      ι.hasFDerivAt).fderiv
    intro v w hvw
    have h1 := (DFunLike.congr_fun h v).symm.trans (hvw.trans (DFunLike.congr_fun h w))
    have h2 : ι v = ι w := injective_fderiv_polar T i (ι x) h1
    exact Prod.ext (show (ι v).1 = (ι w).1 by rw [h2]) (show (ι v).2.1 = (ι w).2.1 by rw [h2])
  injective i j s t u v h := by
    obtain ⟨h1, h2, -, h3⟩ := polar_injective T h
    exact ⟨h1, h2, h3⟩
  ε := (exists_collar T).choose
  ε_pos := (exists_collar T).choose_spec.1
  apply_of_lt i t u hu := by
    rw [polar, ((exists_collar T).choose_spec.2 i t u 0).1 hu, T.bottom.core]
  apply_of_gt i t u hu := by
    rw [polar, ((exists_collar T).choose_spec.2 i t u 0).2 hu, T.top.core]
  norm_bottom i t := norm_eq_of_mem_sphere _
  norm_top i t := norm_eq_of_mem_sphere _
  norm_mem i t u h0 h1 := by
    rw [norm_polar, Real.one_lt_exp_iff, Real.exp_lt_exp]
    exact T.height_mem i t u 0 h0 h1

/-- The tubes in `ℝ⁴` over the unit circle. -/
def circlePolar (x : Circle × ℝ × ℂ) : E4 := polar T i (Complex.arg (x.1 : ℂ), x.2)

/-- The tubes over the unit circle in terms of angles. -/
theorem circlePolar_exp (t : ℝ) (x : ℝ × ℂ) :
    circlePolar T i (Circle.exp t, x) = polar T i (t, x) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [circlePolar, hk]
  exact (polar_periodic T i x.1 x.2).int_mul k t

/-- The tubes over the unit circle are continuous. -/
theorem continuous_circlePolar : Continuous (circlePolar T i) := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : ℝ × ℂ → ℝ × ℂ)) :=
    (⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩ :
        IsOpenQuotientMap Circle.exp).prodMap .id
  refine hq.isQuotientMap.continuous_iff.2 ?_
  rw [show circlePolar T i ∘ Prod.map Circle.exp (id : ℝ × ℂ → ℝ × ℂ) = polar T i from
    funext fun x => circlePolar_exp T i x.1 x.2]
  exact (contDiff_polar T i).continuous

/-- The tubes over the unit circle are disjoint and embedded. -/
theorem circlePolar_injective {i j : Fin n} {x y : Circle × ℝ × ℂ}
    (h : circlePolar T i x = circlePolar T j y) : i = j ∧ x = y := by
  obtain ⟨h1, h2, h3, k, hk⟩ := polar_injective T h
  refine ⟨h1, Prod.ext ?_ (Prod.ext h2 h3)⟩
  rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1, Circle.exp_eq_exp]
  exact ⟨k, by linarith⟩

/-- The lower ends of the tubes in `ℝ⁴` are cones. -/
theorem polar_of_nonpos (t : ℝ) {u : ℝ} (w : ℂ) (hu : u ≤ 0) :
    polar T i (t, u, w) = Real.exp u • (T.bottom i (t, w) : E4) := by
  obtain ⟨ε, hε, h⟩ := T.apply_bottom i
  rw [polar, h t u w (hu.trans_lt hε)]

/-- The upper ends of the tubes in `ℝ⁴` are cones. -/
theorem polar_of_one_le (t : ℝ) {u : ℝ} (w : ℂ) (hu : 1 ≤ u) :
    polar T i (t, u, w) = Real.exp u • (T.top i (t, w) : E4) := by
  obtain ⟨ε, hε, h⟩ := T.apply_top i
  rw [polar, h t u w (by linarith)]

/-- The frame determinant of a multiple of a map. -/
theorem frameDet_smul (c : ℝ) {f : ℝ × ℂ → E4} {x : ℝ × ℂ} (hf : DifferentiableAt ℝ f x) :
    Knot.Tube.frameDet (fun x => c • f x) x = c ^ 4 * Knot.Tube.frameDet f x := by
  refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_smul _ c)
  ext a b
  fin_cases a <;> simp [fderiv_fun_const_smul hf]

/-- **Tubes in `ℝ⁴`**: official tubes around the annuli of a concordance in the 3-sphere give tubes
around its cylinders in `ℝ⁴`. -/
def tubes : Knot.CylinderTubes (cylinders T) where
  toFun := circlePolar T
  continuous := continuous_circlePolar T
  isOpen_image i U hU hU1 := Knot.isOpen_image_of_injective (continuous_circlePolar T i)
    (fun x y _ _ h => (circlePolar_injective T h).2) hU hU1
  injective i j x y _ _ h := circlePolar_injective T h
  ne_zero i x _ := smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere _)
  core i t u := circlePolar_exp T i t (u, 0)
  apply_of_nonpos i z u w _ hu := by
    rw [circlePolar, circlePolar, polar_of_nonpos T i _ w hu, polar_of_nonpos T i _ w le_rfl,
      Real.exp_zero, one_smul]
  apply_of_one_le i z u w _ hu := by
    rw [circlePolar, circlePolar, polar_of_one_le T i _ w hu, polar_of_one_le T i _ w le_rfl,
      smul_smul, ← Real.exp_add, sub_add_cancel]
  contDiff_end i u _ := by
    simp only [circlePolar_exp]
    exact (contDiff_polar T i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  frameDet_pos i u hu x _ := by
    simp only [circlePolar_exp]
    rcases hu with rfl | rfl
    · simp only [polar_of_nonpos T i _ _ le_rfl]
      rw [frameDet_smul _ ((T.bottom.contDiff_coe i).differentiable (by simp) x)]
      exact mul_pos (by positivity)
        ((Knot.Tube.preservesOrientation_sphere_iff _).1 T.bottom_preserves i x)
    · simp only [polar_of_one_le T i _ _ le_rfl]
      rw [frameDet_smul _ ((T.top.contDiff_coe i).differentiable (by simp) x)]
      exact mul_pos (by positivity)
        ((Knot.Tube.preservesOrientation_sphere_iff _).1 T.top_preserves i x)

/-- **Turned discs**: turning the discs of the official tubes turns those of the tubes in `ℝ⁴`. -/
theorem tubes_twist (k : Fin n → ℤ) : (tubes (T.twist k)).toFun = ((tubes T).twist k).toFun := by
  funext i ⟨z, u, w⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  have h : ((Circle.exp t ^ k i : Circle) : ℂ) = Complex.exp (k i * (t : ℂ) * Complex.I) := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp]
    push_cast
    rfl
  refine (circlePolar_exp (T.twist k) i t (u, w)).trans
    (Eq.trans ?_ (circlePolar_exp T i t (u, _)).symm)
  rw [h]
  rfl

/-! ### Which tubes come from official ones -/

/-- The conditions on maps to `ℝ⁴` under which they come from official tubes: they are smooth,
immersed and embedded on the whole planes, they are cones near both ends, and their ends lie on the
two spheres and their middles between them. -/
structure IsPolar (f : Fin n → Circle × ℝ × ℂ → E4) : Prop where
  /-- The maps are smooth. -/
  contDiff (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f i (Circle.exp p.1, p.2)
  /-- The maps are immersions. -/
  injective_fderiv (i : Fin n) (p : ℝ × ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ × ℂ => f i (Circle.exp p.1, p.2)) p)
  /-- The maps are injective and have disjoint images. -/
  injective (i j : Fin n) (x y : Circle × ℝ × ℂ) : f i x = f j y → i = j ∧ x = y
  /-- Near the lower end and below it they are cones. -/
  exists_bottom : ∃ ε > 0, ∀ i z u w, u < ε → f i (z, u, w) = Real.exp u • f i (z, 0, w)
  /-- Near the upper end and above it they are cones. -/
  exists_top : ∃ ε > 0, ∀ i z u w, 1 - ε < u → f i (z, u, w) = Real.exp (u - 1) • f i (z, 1, w)
  /-- The lower ends lie on the unit sphere. -/
  norm_zero (i : Fin n) (z : Circle) (w : ℂ) : ‖f i (z, 0, w)‖ = 1
  /-- The upper ends lie on the sphere of radius `exp 1`. -/
  norm_one (i : Fin n) (z : Circle) (w : ℂ) : ‖f i (z, 1, w)‖ = Real.exp 1
  /-- The middles lie between the two spheres. -/
  norm_mem (i : Fin n) (z : Circle) (u : ℝ) (w : ℂ) :
    0 < u → u < 1 → ‖f i (z, u, w)‖ ∈ Ioo 1 (Real.exp 1)

/-- The tubes in `ℝ⁴` of official tubes fulfil the conditions. -/
theorem isPolar_tubes : IsPolar (tubes T).toFun where
  contDiff i := by
    simp only [tubes, circlePolar_exp]
    exact contDiff_polar T i
  injective_fderiv i := by
    simp only [tubes, circlePolar_exp]
    exact injective_fderiv_polar T i
  injective i j x y h := circlePolar_injective T h
  exists_bottom := by
    obtain ⟨ε, hε, h⟩ := exists_collar T
    refine ⟨ε, hε, fun i z u w hu => ?_⟩
    simp [tubes, circlePolar, polar, (h i _ _ _).1 hu, (h i _ _ _).1 hε]
  exists_top := by
    obtain ⟨ε, hε, h⟩ := exists_collar T
    refine ⟨ε, hε, fun i z u w hu => ?_⟩
    simp [tubes, circlePolar, polar, (h i _ _ _).2 hu, (h i _ 1 _).2 (by linarith), smul_smul,
      ← Real.exp_add]
  norm_zero i z w := by
    obtain ⟨ε, hε, h⟩ := exists_collar T
    simp [tubes, circlePolar, norm_polar, (h i _ _ _).1 hε]
  norm_one i z w := by
    obtain ⟨ε, hε, h⟩ := exists_collar T
    simp [tubes, circlePolar, norm_polar, (h i _ 1 _).2 (by linarith)]
  norm_mem i z u w h0 h1 := by
    simpa [tubes, circlePolar, norm_polar] using T.height_mem i _ u w h0 h1

/-- A map to the sphere is an immersion if it is one to the space around it. -/
theorem injective_mfderiv_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → sphere (0 : E4) 1} {x : E} (hg : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) g x)
    (h : Function.Injective (fderiv ℝ (fun y => (g y : E4)) x)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) g x) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : sphere (0 : E4) 1 → E4) (g x) :=
    ((contMDiff_coe_sphere (m := 1)) _).mdifferentiableAt one_ne_zero
  have hc (v : E) : fderiv ℝ (fun y => (g y : E4)) x v =
      mfderiv (𝓡 3) 𝓘(ℝ, E4) Subtype.val (g x) (mfderiv 𝓘(ℝ, E) (𝓡 3) g x v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x hι hg v
  exact fun v w hvw => h ((hc v).trans ((congrArg _ hvw).trans (hc w).symm))

/-- A tube of a link in the sphere from maps to `ℝ⁴`. -/
def tubeOfNorm (f : Fin n → ℝ × ℂ → E4) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (h1 : ∀ i x, ‖f i x‖ = 1)
    (hper : ∀ i t w, f i (t + 2 * Real.pi, w) = f i (t, w))
    (hd : ∀ i x, Function.Injective (fderiv ℝ (f i) x))
    (hinj : ∀ i j s t w w', f i (s, w) = f j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hcore : ∀ i t, f i (t, 0) = L i t) : Knot.Tube L :=
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      fun x => (⟨f i x, mem_sphere_zero_iff_norm.2 (h1 i x)⟩ : sphere (0 : E4) 1) :=
    (hf i).contMDiff.codRestrict_sphere _
  { toFun := fun i x => ⟨f i x, mem_sphere_zero_iff_norm.2 (h1 i x)⟩
    contMDiff' := fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hs i
    periodic' := fun i t w => Subtype.ext (hper i t w)
    mfderiv_injective' := fun i p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact injective_mfderiv_sphere ((hs i).mdifferentiableAt (by simp)) (hd i p)
    injective' := fun i j s t w w' h => hinj i j s t w w' (congrArg Subtype.val h)
    core' := fun i t => Subtype.ext (hcore i t) }

namespace IsPolar

variable {f : Fin n → Circle × ℝ × ℂ → E4} (hf : IsPolar f)

include hf

/-- The maps at the lower height `u = 0` and at the upper height `u = 1` have injective
derivatives. -/
theorem injective_fderiv_level (i : Fin n) (u : ℝ) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℂ => f i (Circle.exp x.1, u, x.2)) x) := by
  have hι : HasFDerivAt (fun x : ℝ × ℂ => (x.1, u, x.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((0 : ℝ × ℂ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const u x).prodMk hasFDerivAt_snd)
  have h := (((hf.contDiff i).differentiable (by simp) (x.1, u, x.2)).hasFDerivAt.comp x hι).fderiv
  intro v w hvw
  have h1 := hf.injective_fderiv i _
    ((DFunLike.congr_fun h v).symm.trans (hvw.trans (DFunLike.congr_fun h w)))
  exact Prod.ext (congrArg (fun y : ℝ × ℝ × ℂ => y.1) h1)
    (congrArg (fun y : ℝ × ℝ × ℂ => y.2.2) h1)

/-- The maps at one height are injective modulo the period. -/
theorem injective_level (i j : Fin n) (s t u v : ℝ) (w z : ℂ)
    (h : f i (Circle.exp s, u, w) = f j (Circle.exp t, v, z)) :
    i = j ∧ u = v ∧ w = z ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := hf.injective i j _ _ h
  simp only [Prod.mk.injEq, Circle.exp_eq_exp] at h2
  exact ⟨h1, h2.2.1, h2.2.2, h2.1.imp fun k hk => by linarith⟩

/-- The norms at the lower end and below it. -/
theorem norm_of_nonpos (i : Fin n) (z : Circle) {u : ℝ} (w : ℂ) (hu : u ≤ 0) :
    ‖f i (z, u, w)‖ = Real.exp u := by
  obtain ⟨ε, hε, h⟩ := hf.exists_bottom
  rw [h i z u w (hu.trans_lt hε), norm_smul, hf.norm_zero, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The norms at the upper end and above it. -/
theorem norm_of_one_le (i : Fin n) (z : Circle) {u : ℝ} (w : ℂ) (hu : 1 ≤ u) :
    ‖f i (z, u, w)‖ = Real.exp u := by
  obtain ⟨ε, hε, h⟩ := hf.exists_top
  rw [h i z u w (by linarith), norm_smul, hf.norm_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add, sub_add_cancel]

/-- The maps miss the origin. -/
theorem ne_zero (i : Fin n) (x : Circle × ℝ × ℂ) : f i x ≠ 0 := by
  obtain ⟨z, u, w⟩ := x
  refine norm_pos_iff.1 ?_
  rcases le_or_gt u 0 with h0 | h0
  · rw [hf.norm_of_nonpos i z w h0]
    exact Real.exp_pos _
  rcases le_or_gt 1 u with h1 | h1
  · rw [hf.norm_of_one_le i z w h1]
    exact Real.exp_pos _
  · exact one_pos.trans (hf.norm_mem i z u w h0 h1).1

/-- The points of the sphere under the points of the maps. -/
def point (i : Fin n) (p : ℝ × ℝ × ℂ) : sphere (0 : E4) 1 :=
  ⟨‖f i (Circle.exp p.1, p.2)‖⁻¹ • f i (Circle.exp p.1, p.2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf.ne_zero i _))]⟩

/-- The logarithms of the norms are smooth. -/
theorem contDiff_log (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => Real.log ‖f i (Circle.exp p.1, p.2)‖ :=
  ((hf.contDiff i).norm ℝ fun _ => hf.ne_zero i _).log fun _ =>
    norm_ne_zero_iff.2 (hf.ne_zero i _)

/-- The points of the sphere depend smoothly on the points of the tubes. -/
theorem contMDiff_point (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) ∞ (hf.point i) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((((hf.contDiff i).norm ℝ fun _ => hf.ne_zero i _).inv fun _ =>
    norm_ne_zero_iff.2 (hf.ne_zero i _)).smul (hf.contDiff i)).contMDiff.codRestrict_sphere _

/-- The maps in terms of the points of the sphere and the heights. -/
theorem exp_smul_point (i : Fin n) (p : ℝ × ℝ × ℂ) :
    Real.exp (Real.log ‖f i (Circle.exp p.1, p.2)‖) • (hf.point i p : E4) =
      f i (Circle.exp p.1, p.2) := by
  have h := norm_ne_zero_iff.2 (hf.ne_zero i (Circle.exp p.1, p.2))
  rw [Real.exp_log (norm_pos_iff.2 (hf.ne_zero i _)), point, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The point of the sphere and the height of a multiple of a unit vector. -/
theorem point_of_eq {i : Fin n} {p : ℝ × ℝ × ℂ} {h : ℝ} {v : E4} (hv : ‖v‖ = 1)
    (e : f i (Circle.exp p.1, p.2) = Real.exp h • v) :
    (hf.point i p : E4) = v ∧ Real.log ‖f i (Circle.exp p.1, p.2)‖ = h := by
  have hn : ‖f i (Circle.exp p.1, p.2)‖ = Real.exp h := by
    rw [e, norm_smul, hv, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨?_, by rw [hn, Real.log_exp]⟩
  simp only [point]
  rw [hn, e, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

/-- The points of the sphere and the heights together are immersed. -/
theorem injective_mfderiv (i : Fin n) (p : ℝ × ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (fun p => (hf.point i p, Real.log ‖f i (Circle.exp p.1, p.2)‖)) p) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := (hf.contMDiff_point i).mdifferentiableAt (x := p) (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℂ) 𝓘(ℝ, ℝ)
      (fun p => Real.log ‖f i (Circle.exp p.1, p.2)‖) p :=
    ((hf.contDiff_log i).differentiable (by simp) p).mdifferentiableAt
  have hs : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) ∞
      fun x : sphere (0 : E4) 1 × ℝ => Real.exp x.2 • (x.1 : E4) :=
    (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      ((contMDiff_coe_sphere (n := 3)).comp contMDiff_fst)
  have hc (v : ℝ × ℝ × ℂ) : fderiv ℝ (fun p : ℝ × ℝ × ℂ => f i (Circle.exp p.1, p.2)) p v =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E4) (fun x => Real.exp x.2 • (x.1 : E4))
        (hf.point i p, Real.log ‖f i (Circle.exp p.1, p.2)‖)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) ((𝓡 3).prod 𝓘(ℝ, ℝ))
          (fun p => (hf.point i p, Real.log ‖f i (Circle.exp p.1, p.2)‖)) p v) := by
    rw [← mfderiv_eq_fderiv, ← funext (hf.exp_smul_point i)]
    exact mfderiv_comp_apply p (hs.mdifferentiableAt (by simp)) (h1.prodMk h2) v
  exact fun v w hvw => hf.injective_fderiv i p
    ((hc v).trans ((congrArg _ hvw).trans (hc w).symm))

/-- The official tubes of maps that fulfil the conditions. -/
def concordanceTube (hbottom : ∀ i t, f i (Circle.exp t, 0, 0) = L i t)
    (htop : ∀ i t, f i (Circle.exp t, 1, 0) = Real.exp 1 • (L' i t : E4))
    (h0 : ∀ i, 0 < Knot.Tube.frameDet (fun x => f i (Circle.exp x.1, 0, x.2)) 0)
    (h1 : ∀ i, 0 < Knot.Tube.frameDet (fun x => f i (Circle.exp x.1, 1, x.2)) 0) :
    ConcordanceTube (Manifold.sphereOrientation 3) L L' :=
  have hd (i : Fin n) (u : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℂ => f i (Circle.exp x.1, u, x.2) :=
    (hf.contDiff i).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hn (i : Fin n) (x : ℝ × ℂ) : ‖(Real.exp 1)⁻¹ • f i (Circle.exp x.1, 1, x.2)‖ = 1 := by
    rw [norm_smul, hf.norm_one, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
      inv_mul_cancel₀ (Real.exp_pos _).ne']
  { toFun := fun i p => (hf.point i p, Real.log ‖f i (Circle.exp p.1, p.2)‖)
    contMDiff' := fun i => (hf.contMDiff_point i).prodMk (hf.contDiff_log i).contMDiff
    periodic' := fun i t u w => by simp [point, Circle.exp_add]
    mfderiv_injective' := hf.injective_mfderiv
    injective' := fun i j s t u v w z h => hf.injective_level i j s t u v w z <| by
      have := hf.exp_smul_point i (s, u, w)
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      rw [e1, e2] at this
      exact this.symm.trans (hf.exp_smul_point j (t, v, z))
    bottom := tubeOfNorm (fun i x => f i (Circle.exp x.1, 0, x.2)) (fun i => hd i 0)
      (fun i x => hf.norm_zero i _ _) (fun i t w => by simp [Circle.exp_add])
      (fun i x => hf.injective_fderiv_level i 0 x)
      (fun i j s t w w' h => by
        obtain ⟨h1, -, h2⟩ := hf.injective_level i j s t 0 0 w w' h
        exact ⟨h1, h2⟩) hbottom
    top := tubeOfNorm (fun i x => (Real.exp 1)⁻¹ • f i (Circle.exp x.1, 1, x.2))
      (fun i => (hd i 1).const_smul _)
      hn
      (fun i t w => by simp [Circle.exp_add])
      (fun i x v w h => hf.injective_fderiv_level i 1 x <| by
        rw [fderiv_fun_const_smul ((hd i 1).differentiable (by simp) x)] at h
        exact smul_right_injective _ (inv_ne_zero (Real.exp_pos 1).ne') h)
      (fun i j s t w w' h => by
        obtain ⟨h1, -, h2⟩ := hf.injective_level i j s t 1 1 w w'
          (smul_right_injective _ (inv_ne_zero (Real.exp_pos 1).ne') h)
        exact ⟨h1, h2⟩)
      (fun i t => by rw [htop, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul])
    apply_bottom := fun i => by
      obtain ⟨ε, hε, h⟩ := hf.exists_bottom
      refine ⟨ε, hε, fun t u w hu => ?_⟩
      obtain ⟨e1, e2⟩ := hf.point_of_eq (p := (t, u, w)) (hf.norm_zero i _ w) (h i _ u w hu)
      exact Prod.ext (Subtype.ext e1) e2
    apply_top := fun i => by
      obtain ⟨ε, hε, h⟩ := hf.exists_top
      refine ⟨ε, hε, fun t u w hu => ?_⟩
      obtain ⟨e1, e2⟩ := hf.point_of_eq (p := (t, u, w)) (h := u) (hn i (t, w)) <| by
        rw [smul_smul, ← Real.exp_neg, ← Real.exp_add]
        exact h i _ u w hu
      exact Prod.ext (Subtype.ext e1) e2
    height_mem := fun i t u w h0 h1 => by
      obtain ⟨h2, h3⟩ := hf.norm_mem i (Circle.exp t) u w h0 h1
      exact ⟨Real.log_pos h2, (Real.log_lt_iff_lt_exp (one_pos.trans h2)).2 h3⟩
    bottom_preserves := (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2
      fun i => ⟨0, h0 i⟩
    top_preserves := (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨0,
      (mul_pos (by positivity) (h1 i)).trans_eq
        (frameDet_smul (Real.exp 1)⁻¹ ((hd i 1).differentiable (by simp) 0)).symm⟩ }

end IsPolar

/-- **Which tubes are official**: tubes in `ℝ⁴` around the cylinders of a concordance come from
official tubes exactly when they are smooth, immersed and embedded on the whole planes, are cones
near both ends and have their ends on the two spheres and their middles between them. -/
theorem exists_tubes_eq_iff {C : Knot.ConcordanceCylinders (fun i t => (L i t : E4))
    fun i t => (L' i t : E4)} (T' : Knot.CylinderTubes C) :
    (∃ T : ConcordanceTube (Manifold.sphereOrientation 3) L L', (tubes T).toFun = T'.toFun) ↔
      IsPolar T'.toFun := by
  refine ⟨fun ⟨T, h⟩ => h ▸ isPolar_tubes T, fun hf => ?_⟩
  refine ⟨hf.concordanceTube (fun i t => ?_) (fun i t => ?_)
    (fun i => T'.frameDet_pos i 0 (.inl rfl) 0 (by simp))
    (fun i => T'.frameDet_pos i 1 (.inr rfl) 0 (by simp)), ?_⟩
  · rw [T'.core, C.apply_of_lt i t 0 C.ε_pos, Real.exp_zero, one_smul]
  · rw [T'.core, C.apply_of_gt i t 1 (by linarith [C.ε_pos])]
  · funext i ⟨z, u, w⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact (circlePolar_exp _ i t (u, w)).trans (hf.exp_smul_point i (t, u, w))

/-! ### Tubes that are not smooth -/

/-- The tubes in `ℝ⁴` may be made thinner between the ends. -/
def thin {p q : Fin n → ℝ → E4} {C : Knot.ConcordanceCylinders p q} (T : Knot.CylinderTubes C)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (h0 : ∀ u, 0 < ρ u) (h1 : ∀ u, ρ u ≤ 1)
    (hlow : ∀ u ≤ 0, ρ u = 1) (hhigh : ∀ u, 1 ≤ u → ρ u = 1) : Knot.CylinderTubes C :=
  have hc (i : Fin n) : Continuous fun x : Circle × ℝ × ℂ =>
      T.toFun i (x.1, x.2.1, ρ x.2.1 • x.2.2) :=
    (T.continuous i).comp (by fun_prop)
  have hlt {u : ℝ} {w : ℂ} (hw : ‖w‖ < 1) : ‖ρ u • w‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (h0 u).le]
    exact (mul_le_of_le_one_left (norm_nonneg w) (h1 u)).trans_lt hw
  have hinj (i j : Fin n) (x y : Circle × ℝ × ℂ) (hx : ‖x.2.2‖ < 1) (hy : ‖y.2.2‖ < 1)
      (h : T.toFun i (x.1, x.2.1, ρ x.2.1 • x.2.2) = T.toFun j (y.1, y.2.1, ρ y.2.1 • y.2.2)) :
      i = j ∧ x = y := by
    obtain ⟨h1, h2⟩ := T.injective i j _ _ (hlt hx) (hlt hy) h
    obtain ⟨e1, e2, e3⟩ := Prod.ext_iff.1 h2 |>.imp id Prod.ext_iff.1
    simp only at e1 e2 e3
    rw [e2] at e3
    exact ⟨h1, Prod.ext e1 (Prod.ext e2 (smul_right_injective _ (h0 _).ne' e3))⟩
  { toFun := fun i x => T.toFun i (x.1, x.2.1, ρ x.2.1 • x.2.2)
    continuous := hc
    isOpen_image := fun i U hU hU1 => Knot.isOpen_image_of_injective (hc i)
      (fun x y hx hy h => (hinj i i x y hx hy h).2) hU hU1
    injective := hinj
    ne_zero := fun i x hx => T.ne_zero i _ (hlt hx)
    core := fun i t u => by rw [smul_zero, T.core]
    apply_of_nonpos := fun i z u w hw hu => by
      simp only [hlow u hu, hlow 0 le_rfl, one_smul]
      exact T.apply_of_nonpos i z u w hw hu
    apply_of_one_le := fun i z u w hw hu => by
      simp only [hhigh u hu, hhigh 1 le_rfl, one_smul]
      exact T.apply_of_one_le i z u w hw hu
    contDiff_end := fun i u hu => by
      have : ρ u = 1 := hu.elim (fun h => hlow u h.le) fun h => hhigh u h.ge
      simp only [this, one_smul]
      exact T.contDiff_end i u hu
    frameDet_pos := fun i u hu x hx => by
      have : ρ u = 1 := hu.elim (fun h => hlow u h.le) fun h => hhigh u h.ge
      simp only [this, one_smul]
      exact T.frameDet_pos i u hu x hx }

/-- **Tubes that are not smooth**: around the cylinders of official tubes with at least one
component there are tubes in `ℝ⁴` that do not come from official tubes. -/
theorem exists_ne_tubes (i : Fin n) : ∃ T' : Knot.CylinderTubes (cylinders T),
    ∀ T₂ : ConcordanceTube (Manifold.sphereOrientation 3) L L', (tubes T₂).toFun ≠ T'.toFun := by
  let ρ : ℝ → ℝ := fun u => 1 - max 0 (1 / 2 - |u - 1 / 2|)
  have hρ : Continuous ρ := by fun_prop
  have h0 (u : ℝ) : 0 < ρ u := by
    have := max_le (a := 0) (b := 1 / 2 - |u - 1 / 2|) (c := 1 / 2) (by norm_num)
      (by linarith [abs_nonneg (u - 1 / 2)])
    simp only [ρ]
    linarith
  have h1 (u : ℝ) : ρ u ≤ 1 := sub_le_self _ (le_max_left _ _)
  have hlow (u : ℝ) (hu : u ≤ 0) : ρ u = 1 := by
    simp only [ρ, abs_of_nonpos (show u - 1 / 2 ≤ 0 by linarith)]
    rw [max_eq_left (by linarith), sub_zero]
  have hhigh (u : ℝ) (hu : 1 ≤ u) : ρ u = 1 := by
    simp only [ρ, abs_of_nonneg (show 0 ≤ u - 1 / 2 by linarith)]
    rw [max_eq_left (by linarith), sub_zero]
  refine ⟨thin (tubes T) hρ h0 h1 hlow hhigh, fun T₂ h => ?_⟩
  have he (u : ℝ) : polar T₂ i (0, u, 1) = polar T i (0, u, (ρ u : ℂ)) := by
    have := congrFun (congrFun h i) (Circle.exp 0, u, 1)
    refine (circlePolar_exp T₂ i 0 (u, 1)).symm.trans (this.trans ?_)
    refine (circlePolar_exp T i 0 (u, _)).trans ?_
    simp
  -- the derivatives from the right and from the left
  have hd := (((contDiff_polar T₂ i).comp (contDiff_const.prodMk (contDiff_id.prodMk
    contDiff_const)) : ContDiff ℝ ∞ fun u : ℝ => polar T₂ i (0, u, 1)).differentiable (by simp)
      (1 / 2)).hasDerivAt
  have key (σ : ℝ) {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s (1 / 2)) (hmem : 1 / 2 ∈ s)
      (hσ : ∀ u ∈ s, ρ u = 1 / 2 + σ * (u - 1 / 2)) :
      deriv (fun u => polar T₂ i (0, u, 1)) (1 / 2) =
        fderiv ℝ (polar T i) (0, 1 / 2, ((1 / 2 : ℝ) : ℂ)) (0, 1, (σ : ℂ)) := by
    have h2 : HasDerivAt (fun u : ℝ => 1 / 2 + σ * (u - 1 / 2)) σ (1 / 2) := by
      simpa only [mul_one] using
        (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul σ).const_add (1 / 2)
    have h3 : HasDerivAt (fun u : ℝ => ((0 : ℝ), u, ((1 / 2 + σ * (u - 1 / 2) : ℝ) : ℂ)))
        (0, 1, (σ : ℂ)) (1 / 2) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk h2.ofReal_comp)
    have h4 : HasFDerivAt (polar T i) (fderiv ℝ (polar T i) (0, 1 / 2, ((1 / 2 : ℝ) : ℂ)))
        (0, 1 / 2, ((1 / 2 + σ * (1 / 2 - 1 / 2) : ℝ) : ℂ)) := by
      rw [sub_self, mul_zero, add_zero]
      exact ((contDiff_polar T i).differentiable (by simp) _).hasFDerivAt
    have h5 := (h4.comp_hasDerivAt (1 / 2 : ℝ) h3).hasDerivWithinAt (s := s)
    have h6 (u : ℝ) (hu : u ∈ s) :
        polar T₂ i (0, u, 1) = polar T i (0, u, ((1 / 2 + σ * (u - 1 / 2) : ℝ) : ℂ)) := by
      rw [he, hσ u hu]
    exact hs.eq_deriv _ hd.hasDerivWithinAt (h5.congr h6 (h6 _ hmem))
  have hr := key 1 (s := Icc (1 / 2) 1) (uniqueDiffOn_Icc (by norm_num) _ (by norm_num))
    (by norm_num) fun u hu => by
      simp only [ρ, abs_of_nonneg (sub_nonneg.2 hu.1)]
      rw [max_eq_right (by linarith [hu.2])]
      ring
  have hl := key (-1) (s := Icc 0 (1 / 2)) (uniqueDiffOn_Icc (by norm_num) _ (by norm_num))
    (by norm_num) fun u hu => by
      simp only [ρ, abs_of_nonpos (sub_nonpos.2 hu.2)]
      rw [max_eq_right (by linarith [hu.1])]
      ring
  have h2 : ((0, 1, ((1 : ℝ) : ℂ)) : ℝ × ℝ × ℂ) = (0, 1, ((-1 : ℝ) : ℂ)) :=
    injective_fderiv_polar T i _ (hr.symm.trans hl)
  have h3 := Complex.ofReal_injective (congrArg (fun x : ℝ × ℝ × ℂ => x.2.2) h2)
  norm_num at h3

end Published3.Links.CylinderTubes
