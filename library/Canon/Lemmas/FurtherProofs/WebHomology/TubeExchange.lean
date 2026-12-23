/-
A tube about a circle of the Hopf link is turned inside out.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Multiples
import Canon.Lemmas.FurtherProofs.WebHomology.TubeMap

/-!
# The turned tube

At the time zero there is one of the two circles of the Hopf link in the cylinder over the
three-sphere.  A tube about this circle is turned inside out.  This keeps the orbifold and the
bundle of the link.

In the coordinates `hopfTube` of the solid torus about the circle, the vectors in the product of the
line and the plane are divided by their sizes, and the time changes its sign.

## Main result

* `FurtherProofs.TightWeb.IsHopfSphere.exists_exchange`
-/

open scoped Manifold ContDiff Quaternion
open Set Real Topology

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (ThreeSphere)
open Orbifold TightWeb

section Coordinates

/-- The inversion of the vectors, which also changes the sign of the first coordinate. -/
private def invert (p : ℝ × ℂ) : ℝ × ℂ := (vectorSize p)⁻¹ • (-p.1, p.2)

private theorem vectorSize_invert {p : ℝ × ℂ} (hp : p ≠ 0) :
    vectorSize (invert p) = (vectorSize p)⁻¹ := by
  have h := (vectorSize_pos hp).ne'
  have h1 : vectorSize (-p.1, p.2) = vectorSize p := by simp [vectorSize]
  rw [invert, vectorSize_smul (inv_ne_zero h), h1]
  field_simp

private theorem invert_ne_zero {p : ℝ × ℂ} (hp : p ≠ 0) : invert p ≠ 0 := by
  refine smul_ne_zero (inv_ne_zero (vectorSize_pos hp).ne') fun h => hp ?_
  simpa [Prod.ext_iff] using h

private theorem invert_invert {p : ℝ × ℂ} (hp : p ≠ 0) : invert (invert p) = p := by
  have h := (vectorSize_pos hp).ne'
  rw [invert, vectorSize_invert hp, inv_inv]
  refine Prod.ext ?_ ?_
  · simp [invert, h]
  · simp [invert, h]

private theorem contDiffAt_invert {p : ℝ × ℂ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ invert p :=
  ((contDiffAt_vectorSize hp).inv (vectorSize_pos hp).ne').smul
    (contDiffAt_fst.neg.prodMk contDiffAt_snd)

/-- The exchange in the coordinates of the tube. -/
private def exchangeMap (q : ℝ × Circle × ℂ) : ℝ × Circle × ℂ :=
  ((invert (q.1, q.2.2)).1, q.2.1, (invert (q.1, q.2.2)).2)

private theorem exchangeMap_exchangeMap {q : ℝ × Circle × ℂ} (hq : (q.1, q.2.2) ≠ 0) :
    exchangeMap (exchangeMap q) = q := by
  have h := Prod.ext_iff.1 (invert_invert hq)
  exact Prod.ext h.1 (Prod.ext rfl h.2)

private theorem contMDiff_vector : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℂ) ∞
    fun q : ℝ × Circle × ℂ => (q.1, q.2.2) :=
  contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)

private theorem contMDiffAt_exchangeMap {q : ℝ × Circle × ℂ} (hq : (q.1, q.2.2) ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
      exchangeMap q := by
  have h1 := (contDiffAt_invert hq).contMDiffAt.comp q (contMDiff_vector q)
  exact (contDiff_fst.contMDiff.contMDiffAt.comp q h1).prodMk
    ((contMDiffAt_fst.comp q contMDiffAt_snd).prodMk (contDiff_snd.contMDiff.contMDiffAt.comp q h1))

/-- The factors by which the two coordinates of the sphere change. -/
private def factor (b : Bool) (p : ℝ × ℂ) : ℝ × ℝ :=
  let c := √(1 + ‖p.2‖ ^ 2) / √(1 + ‖(invert p).2‖ ^ 2)
  bif b then ((vectorSize p)⁻¹ * c, c) else (c, (vectorSize p)⁻¹ * c)

private theorem factor_pos (b : Bool) {p : ℝ × ℂ} (hp : p ≠ 0) :
    0 < (factor b p).1 ∧ 0 < (factor b p).2 := by
  have h1 := vectorSize_pos hp
  cases b <;> constructor <;> simp only [factor, cond] <;> positivity

private theorem contDiffAt_factor (b : Bool) {p : ℝ × ℂ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (factor b) p := by
  have h1 {f : ℝ × ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f p) :
      ContDiffAt ℝ ∞ (fun p => √(1 + ‖f p‖ ^ 2)) p :=
    (contDiffAt_const.add (hf.norm_sq ℝ)).sqrt (by positivity)
  have h2 := (h1 contDiffAt_snd).div (h1 (contDiffAt_snd.comp p (contDiffAt_invert hp)))
    (by positivity)
  have h3 := ((contDiffAt_vectorSize hp).inv (vectorSize_pos hp).ne').mul h2
  cases b
  exacts [h2.prodMk h3, h3.prodMk h2]

end Coordinates

/-- The tube is turned inside out. -/
private def exchangeFun (b : Bool) (p : ℝ × ThreeSphere) : ℝ × ThreeSphere :=
  tubeMap b (exchangeMap ((tubeMap b).symm p))

private theorem exchangeFun_tubeMap (b : Bool) (q : ℝ × Circle × ℂ) :
    exchangeFun b (tubeMap b q) = tubeMap b (exchangeMap q) := by
  rw [exchangeFun, tubeMap_symm_tubeMap]

private theorem exchangeFun_exchangeFun {b : Bool} {p : ℝ × ThreeSphere}
    (hp : |tubeHeight b p| < 1) : exchangeFun b (exchangeFun b p) = p := by
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
  rw [exchangeFun_tubeMap, exchangeFun_tubeMap, exchangeMap_exchangeMap hq]

private theorem tubeHeight_exchangeFun {b : Bool} {p : ℝ × ThreeSphere}
    (hp : |tubeHeight b p| < 1) : tubeHeight b (exchangeFun b p) = -tubeHeight b p := by
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
  have h1 := vectorSize_pos hq
  rw [exchangeFun_tubeMap, tubeHeight_tubeMap, tubeHeight_tubeMap]
  show (1 - vectorSize (invert (q.1, q.2.2))) / (1 + vectorSize (invert (q.1, q.2.2))) = _
  rw [vectorSize_invert hq]
  field_simp
  ring

private theorem contMDiffAt_exchangeFun {b : Bool} {p : ℝ × ThreeSphere}
    (hp : |tubeHeight b p| < 1) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (exchangeFun b) p := by
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
  exact contMDiffAt_comp_tubeMap_symm b
    (((isLocalDiffeomorph_tubeMap b).contMDiff _).comp q (contMDiffAt_exchangeMap hq))

/-- The collar of the middle torus in the coordinates of the tube. -/
private theorem hopfCollar_eq_hopfTube (b : Bool) (z : Circle × Circle) (u : ℝ) :
    hopfCollar (z, u) = hopfTube b ((bif b then z.swap else z).1,
      exp (bif b then u else -u) • ((bif b then z.swap else z).2 : ℂ)) := by
  rw [Complex.real_smul, hopfTube_mul _ _ _ (exp_pos _), log_exp]
  cases b <;> simp

private theorem exchangeFun_hopfCollar (b : Bool) {t u : ℝ} (z : Circle × Circle)
    (h : |t| ≤ exp (bif b then u else -u)) : exchangeFun b (t, hopfCollar (z, u)) =
      (-(exp (bif b then -2 * u else 2 * u) * t), hopfCollar (z, -u)) := by
  set s := bif b then u else -u
  have h1 : vectorSize (t, exp s • ((bif b then z.swap else z).2 : ℂ)) = exp s ^ 2 := by
    rw [vectorSize, norm_smul, Circle.norm_coe, mul_one, norm_of_nonneg (exp_pos _).le]
    exact tubeSize_of_le (sq_nonneg _) (sq_nonneg _) (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2)
  have h2 : (t, hopfCollar (z, u)) = tubeMap b (t, (bif b then z.swap else z).1,
    exp s • ((bif b then z.swap else z).2 : ℂ)) := Prod.ext rfl (hopfCollar_eq_hopfTube b z u)
  have h3 : (exp s ^ 2)⁻¹ = exp (-2 * s) := by
    rw [← exp_nat_mul, ← exp_neg]
    congr 1
    push_cast
    ring
  rw [h2, exchangeFun_tubeMap, exchangeMap, invert, h1, h3, hopfCollar_eq_hopfTube b z (-u)]
  refine Prod.ext ?_ (congrArg (hopfTube b) (Prod.ext rfl ?_))
  · show exp (-2 * s) * -t = _
    rw [mul_neg]
    cases b <;> simp [s]
  · show exp (-2 * s) • exp s • _ = _
    rw [smul_smul, ← exp_add]
    congr 2
    cases b <;> simp [s] <;> ring

private theorem sphereMap_exchangeFun (b : Bool) (q : ℝ × Circle × ℂ) :
    sphereMap (exchangeFun b (tubeMap b q)).2 =
      ((factor b (q.1, q.2.2)).1 • (sphereMap (tubeMap b q).2).1,
        (factor b (q.1, q.2.2)).2 • (sphereMap (tubeMap b q).2).2) := by
  set p : ℝ × ℂ := (q.1, q.2.2)
  set c := √(1 + ‖p.2‖ ^ 2) / √(1 + ‖(invert p).2‖ ^ 2) with hc
  have h1 (z : ℂ) : (√(1 + ‖(invert p).2‖ ^ 2))⁻¹ • z = c • (√(1 + ‖p.2‖ ^ 2))⁻¹ • z := by
    rw [smul_smul, hc]
    congr 1
    field_simp
  have h2 := orderedMap_hopfTube b q.2
  have h3 := orderedMap_hopfTube b (exchangeMap q).2
  have h4 : orderedMap b (exchangeFun b (tubeMap b q)).2 =
      (c • (orderedMap b (tubeMap b q).2).1,
        ((vectorSize p)⁻¹ * c) • (orderedMap b (tubeMap b q).2).2) := by
    rw [exchangeFun_tubeMap]
    refine h3.trans (Prod.ext ((h1 _).trans (congrArg (fun z => c • z.1) h2.symm)) ?_)
    exact (smul_comm _ (vectorSize p)⁻¹ p.2).trans ((congrArg _ (h1 _)).trans
      ((smul_smul _ _ _).trans (congrArg (fun z => ((vectorSize p)⁻¹ * c) • z.2) h2.symm)))
  cases b
  exacts [h4, Prod.swap_injective h4]

/-- The tube is turned inside out. -/
private def exchange (b : Bool) : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere) where
  toFun := exchangeFun b
  invFun := exchangeFun b
  source := {p | |tubeHeight b p| < 1}
  target := {p | |tubeHeight b p| < 1}
  map_source' p hp := by
    show |tubeHeight b (exchangeFun b p)| < 1
    rwa [tubeHeight_exchangeFun hp, abs_neg]
  map_target' p hp := by
    show |tubeHeight b (exchangeFun b p)| < 1
    rwa [tubeHeight_exchangeFun hp, abs_neg]
  left_inv' _ := exchangeFun_exchangeFun
  right_inv' _ := exchangeFun_exchangeFun
  open_source := isOpen_lt (continuous_tubeHeight b).abs continuous_const
  open_target := isOpen_lt (continuous_tubeHeight b).abs continuous_const
  continuousOn_toFun _ hp := (contMDiffAt_exchangeFun hp).continuousAt.continuousWithinAt
  continuousOn_invFun _ hp := (contMDiffAt_exchangeFun hp).continuousAt.continuousWithinAt

private theorem contMDiffOn_exchange (b : Bool) : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (exchange b) (exchange b).source :=
  fun _ hp => (contMDiffAt_exchangeFun hp).contMDiffWithinAt

section Orientation

private theorem contMDiff_shear : ContMDiff
    (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))))
    (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) ∞
      fun p : ℝ × ℝ × (Circle × Circle) × ℝ => (exp (p.1 * p.2.2.2) * p.2.1, p.2.2) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => exp (x.1 * x.2.1) * x.2.2 := by fun_prop
  exact (h.contMDiff.comp (contMDiff_fst.prodMk_space ((contMDiff_snd.comp (contMDiff_snd.comp
    contMDiff_snd)).prodMk_space (contMDiff_fst.comp contMDiff_snd)))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- The shears of the cylinder over the collar. -/
private def shear (s : ℝ) : (ℝ × (Circle × Circle) × ℝ)
    ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)),
      𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))⟯ (ℝ × (Circle × Circle) × ℝ) where
  toFun p := (exp (s * p.2.2) * p.1, p.2)
  invFun p := (exp (-s * p.2.2) * p.1, p.2)
  left_inv p := Prod.ext (by simp [← mul_assoc, ← exp_add]) rfl
  right_inv p := Prod.ext (by simp [← mul_assoc, ← exp_add]) rfl
  contMDiff_toFun := contMDiff_shear.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_shear.comp (contMDiff_const.prodMk contMDiff_id)

private theorem preserves_shear (s : ℝ) :
    (Manifold3.realLine.prod (Surface.torusOrientation.prod Manifold3.realLine)).Preserves
      (Manifold3.realLine.prod (Surface.torusOrientation.prod Manifold3.realLine)) (shear s) :=
  Manifold.Orientation.preserves_of_diffeomorph_family _ shear contMDiff_shear
    (Diffeomorph.ext fun p => Prod.ext
      (by rw [zero_mul, exp_zero, one_mul] : exp (0 * p.2.2) * p.1 = p.1) rfl) s

private theorem abs_tubeHeight_hopfCollar_lt_one (b : Bool) (t : ℝ) (p : (Circle × Circle) × ℝ) :
    |tubeHeight b (t, hopfCollar p)| < 1 := by
  refine abs_tubeHeight_lt_one_iff.2 ⟨_, fun h => ?_,
    (Prod.ext rfl (hopfCollar_eq_hopfTube b p.1 p.2) : (t, hopfCollar p) = tubeMap b (t, _)).symm⟩
  exact smul_ne_zero (exp_pos _).ne' (Circle.coe_ne_zero _) (congrArg Prod.snd h)

private theorem mdifferentiable_neg : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) :=
  (contDiff_neg (n := 1)).contMDiff.mdifferentiable one_ne_zero

/-- Both lines are reflected. -/
private theorem preserves_reflection :
    (Manifold3.realLine.prod (Surface.torusOrientation.prod Manifold3.realLine)).Preserves
      (Manifold3.realLine.prod (Surface.torusOrientation.prod Manifold3.realLine))
        (Prod.map Neg.neg (Prod.map id Neg.neg)) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) Neg.neg := fun x =>
    Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by simp)
  have h2 := Manifold.Orientation.Preserves.prodMap
    (fun z => Surface.torusOrientation.preservesAt_id z) h1 mdifferentiable_id mdifferentiable_neg
  rw [Manifold.Orientation.prod_neg] at h2
  have h3 := h1.prodMap h2 mdifferentiable_neg (mdifferentiable_id.prodMap mdifferentiable_neg)
  rwa [Manifold.Orientation.neg_prod_neg] at h3

/-- The exchange preserves the orientation over the collar of the torus. -/
private theorem preservesAt_exchange (b : Bool) (t : ℝ) (p : (Circle × Circle) × ℝ) :
    (Manifold3.realLine.prod (Manifold.sphereOrientation 3)).PreservesAt
      (Manifold3.realLine.prod (Manifold.sphereOrientation 3)) (exchange b) (t, hopfCollar p) := by
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Prod.map id hopfCollar) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      isLocalDiffeomorph_hopfCollar
  have h2 : ∀ q ∈ range (Prod.map (id : ℝ → ℝ) hopfCollar), IsLocalDiffeomorphAt
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (exchange b) q := by
    rintro _ ⟨q, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _ (contMDiffOn_exchange b)
      (contMDiffOn_exchange b) (abs_tubeHeight_hopfCollar_lt_one b q.1 q.2)
  -- it is enough to see this at one point, where the exchange is a reflection after a shear
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isPreconnected_range h1.contMDiff.continuous) h2 (mem_range_self (0, (1, 1), 0))
      ?_ (mem_range_self (t, p))
  have h3 : Prod.map id hopfCollar ∘ Prod.map Neg.neg (Prod.map id Neg.neg) ∘
      shear (bif b then -2 else 2) =ᶠ[𝓝 (0, (1, 1), 0)] exchange b ∘ Prod.map id hopfCollar := by
    have h4 : ∀ᶠ q : ℝ × (Circle × Circle) × ℝ in 𝓝 (0, (1, 1), 0),
        |q.1| < exp (bif b then q.2.2 else -q.2.2) := by
      refine ContinuousAt.eventually_lt (by fun_prop) ?_ ?_
      · cases b <;> dsimp only [cond] <;> fun_prop
      · rw [abs_zero]
        exact exp_pos _
    filter_upwards [h4] with q hq
    refine Eq.trans ?_ (exchangeFun_hopfCollar b q.2.1 hq.le).symm
    cases b <;> rfl
  have h4 := Manifold.Orientation.Preserves.prodMap (fun t => Manifold3.realLine.preservesAt_id t)
    preserves_hopfCollar mdifferentiable_id
      (isLocalDiffeomorph_hopfCollar.contMDiff.mdifferentiable (by simp))
  have h5 := (shear (bif b then -2 else 2)).mdifferentiable (by simp) (0, (1, 1), 0)
  have h6 := mdifferentiable_neg.prodMap ((mdifferentiable_id (I := (𝓡 1).prod (𝓡 1))).prodMap
    mdifferentiable_neg) (shear (bif b then -2 else 2) (0, (1, 1), 0))
  exact (h4 _).of_comp_right (((h4 _).comp ((preserves_reflection _).comp (preserves_shear _ _)
    h6 h5) ((h1 _).mdifferentiableAt (by simp)) (h6.comp _ h5)).congr_of_eventuallyEq h3)
      ((h2 _ (mem_range_self _)).mdifferentiableAt (by simp)) ((h1 _).mdifferentiableAt (by simp))

end Orientation

section Bundle

variable [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
  {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The exchange keeps the bundle of the link. -/
private theorem agreesAlong_exchange (h₀ : IsHopfSphere F₀ U₀) (b : Bool) :
    F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle (exchange b) := by
  have h1 : F₀.cylinder.IsHopfOver (Manifold3.realLine.prod (Manifold.sphereOrientation 3))
      (fun p => sphereMap p.2) fun p => U₀ p.2 :=
    ⟨h₀.isHopfOver.toIsHopfBy.cylinder, h₀.isHopfOver.isHopfMap.cylinder,
      h₀.isHopfOver.isHopfSpace.cylinder, h₀.isHopfOver.isOver.cylinder⟩
  have h2 (p) (hp : p ∈ (exchange b).source) : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ × ℝ) ∞ (fun p => factor b (((tubeMap b).symm p).1, ((tubeMap b).symm p).2.2))
        (exchange b).source p := by
    obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
    exact (contMDiffAt_comp_tubeMap_symm b
      ((contDiffAt_factor b hq).contMDiffAt.comp q (contMDiff_vector q))).contMDiffWithinAt
  obtain ⟨h3, h4⟩ := h1.isCovered_of_smul h1 (contMDiffOn_exchange b) (contMDiffOn_exchange b) h2
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
      rw [tubeMap_symm_tubeMap]
      exact factor_pos b hq)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
      rw [tubeMap_symm_tubeMap]
      exact sphereMap_exchangeFun b q)
    (fun p _ h3 h4 => by
      obtain ⟨q, hq⟩ : p.2 ∈ range hopfCollar := by
        rw [range_hopfCollar, mem_compl_iff, mem_hopfLink_iff, not_or]
        exact ⟨h3, h4⟩
      have h5 := preservesAt_exchange b p.1 q
      rwa [hq] at h5)
  refine ⟨h3, .of_forall fun p hp => ⟨_, ?_, _, hp, .rfl, h4⟩⟩
  filter_upwards [(exchange b).open_source.mem_nhds hp] with p hp
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
  have h5 : U₀ (exchange b (tubeMap b q)).2 = U₀ (tubeMap b q).2 :=
    (congrArg (fun p => U₀ p.2) (exchangeFun_tubeMap b q)).trans
      (h₀.apply_hopfTube_smul b _ _ (inv_pos.2 (vectorSize_pos hq)))
  rw [h5, LinearIsometryEquiv.symm_trans_self]

/-- **The turned tube.**  The cylinder over the orbifold of the Hopf link, without one of the two
circles at the time zero and without the lines over the other circle, is turned inside out about the
boundary of a tube.  This exchanges the two sides of the middle torus and the past with the
future. -/
theorem _root_.FurtherProofs.TightWeb.IsHopfSphere.exists_exchange (h₀ : IsHopfSphere F₀ U₀)
    (b : Bool) : ∃ e : OpenPartialHomeomorph (ℝ × ThreeSphere) (ℝ × ThreeSphere),
      e.source = {p | |tubeHeight b p| < 1} ∧ e.target = e.source ∧
      F₀.cylinder.AgreesAlong F₀.cylinder.toMetricBundle e ∧
      (∀ p ∈ e.source, tubeHeight b (e p) = -tubeHeight b p ∧ e (e p) = p ∧
        (0 < (e p).1 ↔ p.1 < 0)) ∧
      ∀ t z u, |t| ≤ exp (bif b then u else -u) → e (t, hopfCollar (z, u)) =
        (-(exp (bif b then -2 * u else 2 * u) * t), hopfCollar (z, -u)) := by
  refine ⟨exchange b, rfl, rfl, agreesAlong_exchange h₀ b, fun p hp =>
    ⟨tubeHeight_exchangeFun hp, exchangeFun_exchangeFun hp, ?_⟩,
      fun t z u => exchangeFun_hopfCollar b z⟩
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 hp
  have h1 : (exchange b (tubeMap b q)).1 = (vectorSize (q.1, q.2.2))⁻¹ * -q.1 :=
    congrArg Prod.fst (exchangeFun_tubeMap b q)
  rw [h1, mul_pos_iff_of_pos_left (inv_pos.2 (vectorSize_pos hq)), neg_pos]
  rfl

end Bundle

end FurtherProofs.WebHomology
