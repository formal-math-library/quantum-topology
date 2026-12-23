/-
Tubes about circles in the level of a birth of indices two and three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree.Orbit
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem

/-!
# Tubes in the level below a birth

The level `flat = -100000` of the chart of a birth is the graph over the coordinates other than
the first.  Scaled by `20` it is parametrised over a cylinder containing `unknotDomain`, and a pair
of functions `(a, b)` with `a` positive gives the map `(s, w) ↦ (a exp(i s), b)`, a tube as soon
as `w ↦ (a, b)` is an injective immersion for every `s`.

## Main definitions

* `HandleCalculus.BirthModel.levelPoint`: the parametrisation of the level.
* `HandleCalculus.Cerf.levelTube ψ a b`: the tube of `(a, b)`.

## Main results

* `HandleCalculus.Cerf.isTubeSystem_levelTube`: it is a tube in the level.
-/

noncomputable section

open Set Filter Metric Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The point of the level `flat = -100000` over twenty times a point of the cylinder. -/
def levelPoint (η : ℂ × ℝ) : Space 3 :=
  (flatCoord (morseSign 2)).symm !₂[-100000, 20 * η.1.re, 20 * η.1.im, 20 * η.2]

/-- The point of the cylinder under a point of the level. -/
def levelCoord (p : Space 3) : ℂ × ℝ := (⟨p 1 / 20, p 2 / 20⟩, p 3 / 20)

@[simp]
theorem levelPoint_one (η : ℂ × ℝ) : levelPoint η 1 = 20 * η.1.re := by
  rw [levelPoint, show (1 : Fin 4) = (0 : Fin 3).succ from rfl, flatCoord_symm_apply_succ]
  simp

@[simp]
theorem levelPoint_two (η : ℂ × ℝ) : levelPoint η 2 = 20 * η.1.im := by
  rw [levelPoint, show (2 : Fin 4) = (1 : Fin 3).succ from rfl, flatCoord_symm_apply_succ]
  simp

@[simp]
theorem levelPoint_three (η : ℂ × ℝ) : levelPoint η 3 = 20 * η.2 := by
  rw [levelPoint, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, flatCoord_symm_apply_succ]
  simp

theorem levelCoord_levelPoint (η : ℂ × ℝ) : levelCoord (levelPoint η) = η := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [levelCoord]

theorem flat_levelPoint (η : ℂ × ℝ) : flat (morseSign 2) (levelPoint η) = -100000 := by
  rw [← flatCoord_apply_zero, levelPoint, Homeomorph.apply_symm_apply]
  simp

theorem norm_levelPoint_le {η : ℂ × ℝ} (h1 : ‖η.1‖ ≤ 4) (h2 : |η.2| ≤ 1) :
    ‖levelPoint η‖ ≤ 110 := by
  have hz : η.1.re ^ 2 + η.1.im ^ 2 ≤ 16 := by
    have := Complex.sq_norm η.1
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg η.1]
  have hb : η.2 ^ 2 ≤ 1 := by nlinarith [abs_le.1 h2]
  have hr : radSq (levelPoint η) ≤ 6400 := by
    rw [radSq, levelPoint_one, levelPoint_two]
    nlinarith
  have hr0 : 0 ≤ radSq (levelPoint η) := by simp only [radSq]; positivity
  have hv : levelPoint η 3 ^ 2 ≤ 400 := by rw [levelPoint_three]; nlinarith
  have hf := flat_levelPoint η
  rw [flat_two] at hf
  have hu : levelPoint η 0 ^ 2 ≤ 4761 := by
    have hlo : -69 ≤ levelPoint η 0 := by
      by_contra! h
      have := BirthModel.strictMono_cubic h
      norm_num at this
      nlinarith [sq_nonneg (levelPoint η 3)]
    have hhi : levelPoint η 0 ≤ 0 := by
      by_contra! h
      nlinarith [pow_pos h 3, sq_nonneg (levelPoint η 3)]
    nlinarith
  nlinarith [norm_sq_three (levelPoint η), norm_nonneg (levelPoint η)]

theorem contDiff_levelPoint : ContDiff ℝ ∞ levelPoint := by
  refine (contDiff_flatCoord_symm _).comp (contDiff_piLp' 2 fun i => ?_)
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (hre.comp contDiff_fst)
  · exact contDiff_const.mul (him.comp contDiff_fst)
  · exact contDiff_const.mul contDiff_snd

theorem fderiv_levelPoint_injective (η : ℂ × ℝ) : Injective (fderiv ℝ levelPoint η) := by
  have h : ∀ i, DifferentiableAt ℝ (fun p : Space 3 => p i / 20) (levelPoint η) := fun i =>
    ((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).differentiableAt).mul_const _
  have hc : DifferentiableAt ℝ levelCoord (levelPoint η) :=
    (Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((h 1).prodMk (h 2))).prodMk (h 3)
  have e : fderiv ℝ (levelCoord ∘ levelPoint) η = ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    rw [show levelCoord ∘ levelPoint = id from funext levelCoord_levelPoint, fderiv_id]
  rw [fderiv_comp η hc (contDiff_levelPoint.differentiable (by simp) η)] at e
  exact fun u v huv => (DFunLike.congr_fun e u).symm.trans
    ((congrArg (fderiv ℝ levelCoord (levelPoint η)) huv).trans (DFunLike.congr_fun e v))

theorem levelPoint_levelCoord {p : Space 3} (hp : flat (morseSign 2) p = -100000) :
    levelPoint (levelCoord p) = p := by
  refine (flatCoord (morseSign 2)).symm_apply_eq.2 ?_
  ext i
  fin_cases i
  · simpa using hp.symm
  · exact (show (20 * (p 1 / 20) : ℝ) = p 1 by ring).trans
      (flatCoord_apply_succ (s := morseSign 2) p 0).symm
  · exact (show (20 * (p 2 / 20) : ℝ) = p 2 by ring).trans
      (flatCoord_apply_succ (s := morseSign 2) p 1).symm
  · exact (show (20 * (p 3 / 20) : ℝ) = p 3 by ring).trans
      (flatCoord_apply_succ (s := morseSign 2) p 2).symm

end BirthModel

namespace Cerf

open BirthModel

/-- The point `(a exp(i s), b)` of the cylinder. -/
def polarPair (a b : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℂ × ℝ := ((a p : ℂ) * (Circle.exp p.1 : ℂ), b p)

theorem contDiff_polarPair {a b : ℝ × ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (polarPair a b) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact ((Complex.ofRealCLM.contDiff.comp ha).mul h1).prodMk hb

theorem norm_polarPair_fst (a b : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :
    ‖(polarPair a b p).1‖ = |a p| := by
  simp [polarPair]

/-- The derivative of the pair. -/
theorem fderiv_polarPair_apply {a b : ℝ × ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (p v : ℝ × ℂ) : fderiv ℝ (polarPair a b) p v =
      (((fderiv ℝ a p v : ℂ) + (a p : ℂ) * ((v.1 : ℂ) * Complex.I)) *
        Complex.exp ((p.1 : ℂ) * Complex.I), fderiv ℝ b p v) := by
  have he : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I)) _ p :=
    (((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))).mul_const
      Complex.I).cexp
  have hA := Complex.ofRealCLM.hasFDerivAt.comp p (ha.differentiable (by simp) p).hasFDerivAt
  have hG := (hA.mul he).prodMk (hb.differentiable (by simp) p).hasFDerivAt
  have hG' : HasFDerivAt (polarPair a b) _ p := hG.congr_of_eventuallyEq
    (Eventually.of_forall fun q => by simp [polarPair, Circle.coe_exp])
  rw [hG'.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, comp_apply]
  refine Prod.ext ?_ rfl
  ring

/-- Where the two functions immerse the plane and the first is not zero, the pair is immersed. -/
theorem fderiv_polarPair_injective {a b : ℝ × ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {p : ℝ × ℂ} (hp : a p ≠ 0)
    (hd : ∀ w, fderiv ℝ a p (0, w) = 0 → fderiv ℝ b p (0, w) = 0 → w = 0) :
    Injective (fderiv ℝ (polarPair a b) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_polarPair_apply ha hb, Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have h4 := (mul_eq_zero.1 h1).resolve_right (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re h4
  have him := congrArg Complex.im h4
  simp at hre him
  have hs : v.1 = 0 := him.resolve_left hp
  have hv' : v = (0, v.2) := Prod.ext hs rfl
  rw [hv'] at hre h2 ⊢
  rw [hd v.2 hre h2, Prod.mk_zero_zero]

theorem polarPair_mem_unknotDomain {a b : ℝ × ℂ → ℝ}
    (hab : ∀ p, 0 < a p ∧ a p < 4 ∧ |b p| < 1) (p : ℝ × ℂ) :
    polarPair a b p ∈ unknotDomain :=
  ⟨by rw [norm_polarPair_fst, abs_of_pos (hab p).1]; exact (hab p).2.1, (hab p).2.2⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}

/-- The tube of a pair of functions in the level of a chart. -/
def levelTube (ψ : OpenPartialHomeomorph M (BirthModel.Space 3)) (a b : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :
    M :=
  ψ.symm (levelPoint (polarPair a b p))

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of the tube of a pair. -/
theorem mfderiv_levelTube (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) {a b : ℝ × ℂ → ℝ}
    {p : ℝ × ℂ} (hm : levelPoint (polarPair a b p) ∈ ψ.target) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    ⇑(mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (levelTube ψ a b) p) =
      ⇑(mfderiv (𝓡 4) (𝓡 4) ψ.symm (levelPoint (polarPair a b p))) ∘
        (⇑(fderiv ℝ levelPoint (polarPair a b p)) ∘ ⇑(fderiv ℝ (polarPair a b) p)) := by
  have hG : ContDiff ℝ ∞ (levelPoint ∘ polarPair a b) :=
    contDiff_levelPoint.comp (contDiff_polarPair ha hb)
  rw [show levelTube ψ a b = ψ.symm ∘ (levelPoint ∘ polarPair a b) from rfl,
    mfderiv_comp p ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ hm).mdifferentiableAt
      (by simp)) ((contMDiff_cylinder hG).mdifferentiable (by simp) p)]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv,
    fderiv_comp p (contDiff_levelPoint.differentiable (by simp) _)
      ((contDiff_polarPair ha hb).differentiable (by simp) p)]
  rfl

variable (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ht : closedBall 0 128 ⊆ ψ.target)
include ht

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
theorem levelPoint_mem_target {η : ℂ × ℝ} (hη : η ∈ unknotDomain) : levelPoint η ∈ ψ.target :=
  ht (mem_closedBall_zero_iff.2 ((norm_levelPoint_le hη.1.le hη.2.le).trans (by norm_num)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
theorem levelTube_mem_source {a b : ℝ × ℂ → ℝ} (hab : ∀ p, 0 < a p ∧ a p < 4 ∧ |b p| < 1)
    (p : ℝ × ℂ) : levelTube ψ a b p ∈ ψ.source :=
  ψ.map_target (levelPoint_mem_target ht (polarPair_mem_unknotDomain hab p))

include hψ

omit [IsManifold (𝓡 4) ∞ M] in
/-- If the tube of a pair is immersed, so is the pair. -/
theorem fderiv_polarPair_injective_of_mfderiv {a b : ℝ × ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hab : ∀ p, 0 < a p ∧ a p < 4 ∧ |b p| < 1) {p : ℝ × ℂ}
    (hinj : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (levelTube ψ a b) p)) :
    Injective (fderiv ℝ (polarPair a b) p) := by
  rw [mfderiv_levelTube hψ (levelPoint_mem_target ht (polarPair_mem_unknotDomain hab p)) ha hb]
    at hinj
  exact Injective.of_comp (Injective.of_comp hinj)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A pair of functions with positive first member which immerses and separates each plane gives
a tube in the level. -/
theorem isTubeSystem_levelTube {h : M → ℝ} {α : ℝ}
    (hcut : ∀ x ∈ ψ.source, h x = α * (flat (morseSign 2) (ψ x) + 100000))
    {a b : ℝ × ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ p, 0 < a p ∧ a p < 4 ∧ |b p| < 1)
    (hper : ∀ s w, a (s + 2 * π, w) = a (s, w) ∧ b (s + 2 * π, w) = b (s, w))
    (hinj : ∀ s w w', a (s, w) = a (s, w') → b (s, w) = b (s, w') → w = w')
    (hd : ∀ p w, fderiv ℝ a p (0, w) = 0 → fderiv ℝ b p (0, w) = 0 → w = 0) :
    IsTubeSystem {x | h x = 0} (fun _ : Fin 1 => levelTube ψ a b) := by
  have hm : ∀ p, levelPoint (polarPair a b p) ∈ ψ.target := fun p =>
    levelPoint_mem_target ht (polarPair_mem_unknotDomain hab p)
  have hG : ContDiff ℝ ∞ (levelPoint ∘ polarPair a b) :=
    contDiff_levelPoint.comp (contDiff_polarPair ha hb)
  refine ⟨fun _ => ?_, fun _ s w => ?_, fun _ p => ?_, fun i j s t w w' e => ?_, fun _ p => ?_⟩
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff (contMDiff_cylinder hG) hm
  · simp only [levelTube, polarPair, Circle.exp_add, Circle.exp_two_pi, mul_one, (hper s w).1,
      (hper s w).2]
  · rw [mfderiv_levelTube hψ (hm p) (ha) (hb)]
    exact (((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (hm p)).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp ((fderiv_levelPoint_injective _).comp
      (fderiv_polarPair_injective ha hb (hab p).1.ne' (hd p))) : _)
  · have e1 := congrArg levelCoord (ψ.symm.injOn (hm (s, w)) (hm (t, w')) e)
    rw [levelCoord_levelPoint, levelCoord_levelPoint] at e1
    have hz : (a (s, w) : ℂ) * (Circle.exp s : ℂ) = (a (t, w') : ℂ) * (Circle.exp t : ℂ) :=
      congrArg Prod.fst e1
    have hb' : b (s, w) = b (t, w') := congrArg Prod.snd e1
    have ha' : a (s, w) = a (t, w') := by
      have := congrArg norm hz
      simpa [abs_of_pos (hab _).1] using this
    rw [ha'] at hz
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (Circle.coe_inj.1 (mul_left_cancel₀ (by exact_mod_cast (hab _).1.ne') hz))
    refine ⟨Subsingleton.elim i j, ?_, k, by linarith⟩
    have ea := apply_add_int (T := a) (fun u v => (hper u v).1) k t w
    have eb := apply_add_int (T := b) (fun u v => (hper u v).2) k t w
    rw [← hk] at ea eb
    exact hinj t w w' (ea ▸ ha') (eb ▸ hb')
  · show h _ = 0
    rw [levelTube, hcut _ (ψ.map_target (hm p)), ψ.right_inv (hm p), flat_levelPoint]
    ring

end Cerf

end HandleCalculus

end
