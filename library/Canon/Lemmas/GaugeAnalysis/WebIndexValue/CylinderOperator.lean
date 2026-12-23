/-
The first order operator of a cylinder over the three-torus, on twisted quadruples.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderLaplace

/-!
# The first order operator of the cylinder over the three-torus

On quadruples `(γ, b)` of functions of `(t, x)` the operator
`(γ, b) ↦ (∂γ + div b, ∂b - grad γ + curl b)`, with `∂` the time derivative, has a transpose whose
composite with it, in both orders, is the Laplacian of the cylinder.  Hence it is bijective on
smooth exponentially decaying quadruples which a sign character of the lattice, other than the
trivial one, twists: these have no zero mode.

## Main definitions

* `GaugeAnalysis.WebIndexValue.cylinderOp`, `GaugeAnalysis.WebIndexValue.cylinderAdj`.
* `GaugeAnalysis.WebIndexValue.SignTwist`, `GaugeAnalysis.WebIndexValue.IsTwisted`.

## Main results

* `GaugeAnalysis.WebIndexValue.exists_cylinderOp_eq_twisted`: the operator is onto.
* `GaugeAnalysis.WebIndexValue.eq_zero_of_cylinderOp_eq_zero_twisted`: it is injective.
-/

open MeasureTheory Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.WebIndexValue

/-- The cylinder over the three-dimensional space. -/
abbrev SpaceTime : Type := ℝ × (Fin 3 → ℝ)

variable {δ : ℝ}

/-- The derivative along the time. -/
def timeDiff (f : SpaceTime → ℝ) : SpaceTime → ℝ := dirDeriv (axis none) f

/-- The derivative along a coordinate of space. -/
def spaceDiff (i : Fin 3) (f : SpaceTime → ℝ) : SpaceTime → ℝ := dirDeriv (axis (some i)) f

/-- The operator `(γ, b) ↦ (∂γ + div b, ∂b - grad γ + curl b)`. -/
def cylinderOp (F : Fin 4 → SpaceTime → ℝ) : Fin 4 → SpaceTime → ℝ :=
  Fin.cons (fun p => timeDiff (F 0) p + ∑ μ : Fin 3, spaceDiff μ (F μ.succ) p)
    fun μ p => timeDiff (F μ.succ) p - spaceDiff μ (F 0) p +
      (spaceDiff (μ + 1) (F (μ + 2).succ) p - spaceDiff (μ + 2) (F (μ + 1).succ) p)

/-- Its transpose, up to a sign. -/
def cylinderAdj (w : Fin 4 → SpaceTime → ℝ) : Fin 4 → SpaceTime → ℝ :=
  Fin.cons (fun p => timeDiff (w 0) p - ∑ μ : Fin 3, spaceDiff μ (w μ.succ) p)
    fun μ p => timeDiff (w μ.succ) p + spaceDiff μ (w 0) p +
      (spaceDiff (μ + 2) (w (μ + 1).succ) p - spaceDiff (μ + 1) (w (μ + 2).succ) p)

section Calculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : ℝ × P → ℝ}

/-- Derivatives of sums. -/
theorem dirDeriv_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v p : ℝ × P) :
    dirDeriv v (fun q => f q + g q) p = dirDeriv v f p + dirDeriv v g p := by
  simp [dirDeriv, fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]

/-- Derivatives of differences. -/
theorem dirDeriv_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v p : ℝ × P) :
    dirDeriv v (fun q => f q - g q) p = dirDeriv v f p - dirDeriv v g p := by
  simp [dirDeriv, fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]

/-- Derivatives of multiples. -/
theorem dirDeriv_const_mul (hf : ContDiff ℝ ∞ f) (r : ℝ) (v p : ℝ × P) :
    dirDeriv v (fun q => r * f q) p = r * dirDeriv v f p := by
  simp [dirDeriv, fderiv_const_mul (hf.differentiable (by simp) p)]

/-- Second derivatives commute. -/
theorem dirDeriv_comm (hf : ContDiff ℝ ∞ f) (v u p : ℝ × P) :
    dirDeriv v (dirDeriv u f) p = dirDeriv u (dirDeriv v f) p := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have e : ∀ a b, dirDeriv a (dirDeriv b f) p = fderiv ℝ (fderiv ℝ f) p a b := fun a b => by
    show fderiv ℝ (fun q => fderiv ℝ f q b) p a = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- Derivatives of smooth functions are smooth. -/
theorem contDiff_dirDeriv (hf : ContDiff ℝ ∞ f) (v : ℝ × P) : ContDiff ℝ ∞ (dirDeriv v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

end Calculus

/-- The operator on the transpose is the Laplacian. -/
theorem cylinderOp_cylinderAdj {w : Fin 4 → SpaceTime → ℝ} (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (k : Fin 4) (p : SpaceTime) : cylinderOp (cylinderAdj w) k p = cylinderLaplace (w k) p := by
  have h := fun v j => contDiff_dirDeriv (hw j) v
  have c0 := fun i j => dirDeriv_comm (hw j) (axis (some i)) (axis none) p
  have c10 := fun j => dirDeriv_comm (hw j) (axis (some 1)) (axis (some 0)) p
  have c20 := fun j => dirDeriv_comm (hw j) (axis (some 2)) (axis (some 0)) p
  have c21 := fun j => dirDeriv_comm (hw j) (axis (some 2)) (axis (some 1)) p
  refine Fin.cases ?_ (fun μ => ?_) k
  all_goals simp only [cylinderOp, cylinderAdj, Fin.cons_succ, Fin.cons_zero, timeDiff, spaceDiff]
  swap
  fin_cases μ
  all_goals
    simp (disch := fun_prop) [Fin.sum_univ_three,
      cylinderLaplace, Fintype.sum_option, dirDeriv_add, dirDeriv_sub, c0, c10, c20, c21]
    ring

/-- So is the transpose on the operator. -/
theorem cylinderAdj_cylinderOp {F : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (k : Fin 4) (p : SpaceTime) : cylinderAdj (cylinderOp F) k p = cylinderLaplace (F k) p := by
  have h := fun v j => contDiff_dirDeriv (hF j) v
  have c0 := fun i j => dirDeriv_comm (hF j) (axis (some i)) (axis none) p
  have c10 := fun j => dirDeriv_comm (hF j) (axis (some 1)) (axis (some 0)) p
  have c20 := fun j => dirDeriv_comm (hF j) (axis (some 2)) (axis (some 0)) p
  have c21 := fun j => dirDeriv_comm (hF j) (axis (some 2)) (axis (some 1)) p
  refine Fin.cases ?_ (fun μ => ?_) k
  all_goals simp only [cylinderOp, cylinderAdj, Fin.cons_succ, Fin.cons_zero, timeDiff, spaceDiff]
  swap
  fin_cases μ
  all_goals
    simp (disch := fun_prop) [Fin.sum_univ_three,
      cylinderLaplace, Fintype.sum_option, dirDeriv_add, dirDeriv_sub, c0, c10, c20, c21]
    ring

/-- Decaying periodic quadruples of mean zero. -/
def IsMeanFree (δ : ℝ) (F : Fin 4 → SpaceTime → ℝ) : Prop :=
  ∀ k, IsDecaying δ (F k) ∧ IsSlicePeriodic (F k) ∧ HasMeanZero (F k)

/-- The transpose keeps decay and periodicity, and gives mean zero. -/
theorem IsMeanFree.cylinderAdj {w : Fin 4 → SpaceTime → ℝ} (hδ : 0 ≤ δ) (hw : IsMeanFree δ w) :
    IsMeanFree δ (cylinderAdj w) := by
  have hd : ∀ v j, IsDecaying δ (dirDeriv v (w j)) := fun v j => (hw j).1.dirDeriv v
  have hp : ∀ v j t x (n : Fin 3 → ℤ),
      dirDeriv v (w j) (t, x + fun i => (n i : ℝ)) = dirDeriv v (w j) (t, x) :=
    fun v j t x n => (hw j).2.1.dirDeriv v t x n
  have hm : ∀ v j t, ∫ x in unitCube (Fin 3), dirDeriv v (w j) (t, x) = 0 := by
    intro v j t
    have hz : ∀ s, ∫ x in unitCube (Fin 3), w j (s, x) = 0 := (hw j).2.2
    let f : SpaceTime → ℂ := fun p => Complex.ofRealCLM (w j p)
    have hf : IsDecaying δ f := (hw j).1.clm_comp _
    have e : ∀ u, dirDeriv u f = fun p => ((dirDeriv u (w j) p : ℝ) : ℂ) := fun u => funext fun p => by
      have h := (Complex.ofRealCLM.hasFDerivAt (x := w j p)).comp p
        (((hw j).1.1.differentiable (by simp)) p).hasFDerivAt
      simp only [WebIndexValue.dirDeriv, f]
      rw [show (fun q => Complex.ofRealCLM (w j q)) = ⇑Complex.ofRealCLM ∘ w j from rfl, h.fderiv]
      rfl
    have h0 : ∀ s, sliceCoeff f 0 s = 0 := fun s =>
      (sliceCoeff_ofReal_zero (w j) s).trans (by simp [hz s])
    have ht : sliceCoeff (dirDeriv (1, 0) f) 0 t = 0 :=
      (hasDerivAt_sliceCoeff hδ hf 0 t).unique (by
        rw [show sliceCoeff f 0 = fun _ => 0 from funext h0]
        exact hasDerivAt_const t 0)
    have hs : sliceCoeff (dirDeriv (0, v.2) f) 0 t = 0 := by
      rw [sliceCoeff_dirDeriv_snd hf ((hw j).2.1.comp _)]
      simp
    rw [e, sliceCoeff_ofReal_zero, Complex.ofReal_eq_zero] at ht hs
    have hint : ∀ u, IntegrableOn (fun x => dirDeriv u (w j) (t, x)) (unitCube (Fin 3)) := fun u =>
      integrableOn_unitCube ((hd u j).1.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hv : ∀ x, dirDeriv v (w j) (t, x) =
        v.1 * dirDeriv (1, 0) (w j) (t, x) + dirDeriv (0, v.2) (w j) (t, x) := fun x => by
      have : v = v.1 • ((1 : ℝ), (0 : Fin 3 → ℝ)) + (0, v.2) := by simp
      conv_lhs => rw [this]
      simp only [WebIndexValue.dirDeriv, map_add, map_smul, smul_eq_mul]
    simp only [hv]
    rw [integral_add ((hint _).const_mul _) (hint _), integral_const_mul, ht, hs]
    simp
  have hi : ∀ v j t, IntegrableOn (fun x => dirDeriv v (w j) (t, x)) (unitCube (Fin 3)) :=
    fun v j t => integrableOn_unitCube ((hd v j).1.comp (contDiff_const.prodMk contDiff_id)).continuous
  intro k
  refine Fin.cases ⟨?_, ?_, ?_⟩ (fun μ => ⟨?_, ?_, ?_⟩) k
  · simp only [WebIndexValue.cylinderAdj, Fin.cons_zero, Fin.sum_univ_three]
    exact (hd _ _).sub (((hd _ _).add (hd _ _)).add (hd _ _))
  · intro t x n
    simp [WebIndexValue.cylinderAdj, timeDiff, spaceDiff, hp]
  · intro t
    simp only [WebIndexValue.cylinderAdj, Fin.cons_zero, timeDiff, spaceDiff]
    rw [integral_sub (hi _ _ t) (integrable_finsetSum _ fun μ _ => hi _ _ t),
      integral_finsetSum _ fun μ _ => hi _ _ t]
    simp [hm]
  · simp only [WebIndexValue.cylinderAdj, Fin.cons_succ]
    exact ((hd _ _).add (hd _ _)).add ((hd _ _).sub (hd _ _))
  · intro t x n
    simp [WebIndexValue.cylinderAdj, timeDiff, spaceDiff, hp]
  · intro t
    simp only [WebIndexValue.cylinderAdj, Fin.cons_succ, timeDiff, spaceDiff]
    rw [integral_add ((hi _ _ t).fun_add (hi _ _ t)) ((hi _ _ t).fun_sub (hi _ _ t)),
      integral_add (hi _ _ t) (hi _ _ t), integral_sub (hi _ _ t) (hi _ _ t)]
    simp [hm]

/-- The operator is onto the decaying periodic quadruples of mean zero. -/
theorem exists_cylinderOp_eq (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {g : Fin 4 → SpaceTime → ℝ}
    (hg : IsMeanFree δ g) : ∃ F, IsMeanFree δ F ∧ ∀ k p, cylinderOp F k p = g k p := by
  choose w hw hwp hw0 he using fun k =>
    exists_cylinderLaplace_eq hδ hδ' (hg k).1 (hg k).2.1 (hg k).2.2
  exact ⟨cylinderAdj w, IsMeanFree.cylinderAdj hδ fun k => ⟨hw k, hwp k, hw0 k⟩,
    fun k p => (cylinderOp_cylinderAdj (fun j => (hw j).1) k p).trans (he k p)⟩

/-- Only zero among them is sent to zero. -/
theorem eq_zero_of_cylinderOp_eq_zero (hδ : 0 ≤ δ) {F : Fin 4 → SpaceTime → ℝ}
    (hF : IsMeanFree δ F) (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  funext k
  refine eq_zero_of_cylinderLaplace_eq_zero hδ (hF k).1 (hF k).2.1 (hF k).2.2 fun p => ?_
  rw [← cylinderAdj_cylinderOp (fun j => (hF j).1.1) k p, funext fun j => funext fun q => h j q]
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [WebIndexValue.cylinderAdj, timeDiff, spaceDiff, dirDeriv]

/-! ### Twisted quadruples -/

/-- A sign character of the lattice other than the trivial one. -/
structure SignTwist where
  /-- The signs. -/
  sign : (Fin 3 → ℤ) → ℝ
  /-- Even vectors have sign one. -/
  sign_double : ∀ n, sign (n + n) = 1
  /-- Some vector has sign minus one. -/
  exists_neg : ∃ n, sign n = -1

/-- The signs twist the quadruple. -/
def IsTwisted (s : SignTwist) (F : Fin 4 → SpaceTime → ℝ) : Prop :=
  ∀ k t x (n : Fin 3 → ℤ), F k (t, x + fun i => (n i : ℝ)) = s.sign n * F k (t, x)

/-- Scaling of the cylinder. -/
def dilation (c : ℝ) : SpaceTime →L[ℝ] SpaceTime := c • ContinuousLinearMap.id ℝ SpaceTime

/-- The operator of a rescaled quadruple. -/
theorem cylinderOp_dilation {F : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k)) (c : ℝ)
    (k : Fin 4) (p : SpaceTime) :
    cylinderOp (fun j q => F j (dilation c q)) k p = c * cylinderOp F k (dilation c p) := by
  have e : ∀ j v q, dirDeriv v (fun q => F j (dilation c q)) q =
      c * dirDeriv v (F j) (dilation c q) := fun j v q => by
    have h := (((hF j).differentiable (by simp)) (dilation c q)).hasFDerivAt.comp q
      (dilation c).hasFDerivAt
    rw [dirDeriv, show (fun q => F j (dilation c q)) = F j ∘ dilation c from rfl, h.fderiv]
    simp [dilation, dirDeriv]
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderOp, timeDiff, spaceDiff, e, Fin.sum_univ_three] <;> ring

/-- The operator of a translate. -/
theorem cylinderOp_translate {F : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, ContDiff ℝ ∞ (F k))
    (a : SpaceTime) (r : ℝ) (k : Fin 4) (p : SpaceTime) :
    cylinderOp (fun j q => F j (q + a) - r * F j q) k p =
      cylinderOp F k (p + a) - r * cylinderOp F k p := by
  have e : ∀ j v q, dirDeriv v (fun q => F j (q + a) - r * F j q) q =
      dirDeriv v (F j) (q + a) - r * dirDeriv v (F j) q := fun j v q => by
    have h1 : ContDiff ℝ ∞ fun q => F j (q + a) := (hF j).comp (contDiff_id.add contDiff_const)
    rw [dirDeriv_sub h1 (contDiff_const.mul (hF j)), dirDeriv_const_mul (hF j)]
    simp [dirDeriv, fderiv_comp_add_right]
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderOp, timeDiff, spaceDiff, e, Fin.sum_univ_three] <;> ring

/-- A rescaled twisted quadruple is periodic of mean zero. -/
theorem isMeanFree_dilation (s : SignTwist) {F : Fin 4 → SpaceTime → ℝ}
    (hF : ∀ k, IsDecaying δ (F k)) (ht : IsTwisted s F) :
    IsMeanFree (δ * 2) fun k p => F k (dilation 2 p) := by
  have hp : ∀ k, IsSlicePeriodic fun p => F k (dilation 2 p) := fun k t x n => by
    have h := ht k (2 * t) ((2 : ℝ) • x) (n + n)
    rw [s.sign_double, one_mul] at h
    show F k (dilation 2 (t, x + fun i => (n i : ℝ))) = F k (dilation 2 (t, x))
    simp only [dilation, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_mk,
      smul_eq_mul] at h ⊢
    rw [← h]
    congr 2
    funext i
    simp
    ring
  refine fun k => ⟨?_, hp k, fun t => ?_⟩
  · simpa using (hF k).comp_linear (dilation 2) (r := 2) fun p => by simp [dilation]
  obtain ⟨n, hn⟩ := s.exists_neg
  have e : ∀ x, F k (dilation 2 (t, x + fun i => (n i : ℝ) / 2)) = -F k (dilation 2 (t, x)) :=
    fun x => by
    have h := ht k (2 * t) ((2 : ℝ) • x) n
    simp only [dilation, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_mk,
      smul_eq_mul, hn, neg_one_mul] at h ⊢
    rw [← h]
    congr 2
    funext i
    simp
    ring
  have hi := integral_translate (hp k t) (fun i => (n i : ℝ) / 2)
  simp only [e, integral_neg] at hi
  linarith

/-- **The operator is onto the twisted decaying quadruples.** -/
theorem exists_cylinderOp_eq_twisted (s : SignTwist) (hδ : 0 < δ) {g : Fin 4 → SpaceTime → ℝ}
    (hg : ∀ k, IsDecaying δ (g k)) (ht : IsTwisted s g) :
    ∃ δ' > 0, ∃ F, (∀ k, IsDecaying δ' (F k)) ∧ IsTwisted s F ∧
      ∀ k p, cylinderOp F k p = g k p := by
  let δ₁ : ℝ := min δ (1 / 4)
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  have hG := isMeanFree_dilation s (fun k => (hg k).mono (min_le_left δ (1 / 4))) ht
  let G : Fin 4 → SpaceTime → ℝ := fun k p => 2 * g k (dilation 2 p)
  have hG2 : IsMeanFree (δ₁ * 2) G := fun k =>
    ⟨(hG k).1.clm_comp ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ),
      (hG k).2.1.comp _, fun t => by simp [G, integral_const_mul, (hG k).2.2 t]⟩
  obtain ⟨H, hH, he⟩ := exists_cylinderOp_eq (by positivity)
    (by linarith [min_le_right δ (1 / 4)]) hG2
  have hHs : ∀ k, ContDiff ℝ ∞ (H k) := fun k => (hH k).1.1
  refine ⟨δ₁ * 2 * |(1 / 2 : ℝ)|, by positivity, fun k p => H k (dilation (1 / 2) p), fun k => ?_,
    fun k t x n => ?_, fun k p => ?_⟩
  · exact (hH k).1.comp_linear (dilation (1 / 2)) fun p => by simp [dilation]
  · let a : SpaceTime := (0, fun i => (n i : ℝ) / 2)
    have hD : IsMeanFree (δ₁ * 2) fun k q => H k (q + a) - s.sign n * H k q := fun j => by
      have htr : IsDecaying (δ₁ * 2) fun q => H j (q + a) := by
        refine ⟨(hHs j).comp (contDiff_id.add contDiff_const), fun m => ?_⟩
        obtain ⟨C, hC⟩ := (hH j).1.2 m
        exact ⟨C, fun q => by rw [iteratedFDeriv_comp_add_right]; simpa [a] using hC (q + a)⟩
      refine ⟨htr.sub (by simpa using (hH j).1.clm_comp (s.sign n • ContinuousLinearMap.id ℝ ℝ)),
        fun t x m => ?_, fun t => ?_⟩
      · have h1 := (hH j).2.1 t (x + fun i => (n i : ℝ) / 2) m
        have h2 := (hH j).2.1 t x m
        simp only [a, Prod.mk_add_mk, add_zero] at h1 h2 ⊢
        rw [add_right_comm] at h1
        rw [h1, h2]
      · have hc : Continuous fun x => H j (t, x) :=
          ((hHs j).comp (contDiff_const.prodMk contDiff_id)).continuous
        have h1 := integral_translate ((hH j).2.1 t) (fun i => (n i : ℝ) / 2)
        simp only [a, Prod.mk_add_mk, add_zero]
        have hc' : Continuous fun x => H j (t, x + fun i => (n i : ℝ) / 2) :=
          hc.comp' (continuous_id.add continuous_const)
        rw [integral_sub (integrableOn_unitCube hc')
          ((integrableOn_unitCube hc).const_mul _), integral_const_mul, h1, (hH j).2.2 t]
        simp
    have hz : (fun k q => H k (q + a) - s.sign n * H k q) = 0 :=
      eq_zero_of_cylinderOp_eq_zero (by positivity) hD fun j q => by
        rw [cylinderOp_translate hHs, he, he]
        show 2 * g j (dilation 2 (q + a)) - s.sign n * (2 * g j (dilation 2 q)) = 0
        have h := ht j (2 * q.1) ((2 : ℝ) • q.2) n
        have e : dilation 2 (q + a) = (2 * q.1, ((2 : ℝ) • q.2 + fun i => (n i : ℝ))) := by
          refine Prod.ext (by simp [dilation, a]) (funext fun i => ?_)
          simp [dilation, a]
          ring
        rw [e, h, show dilation 2 q = (2 * q.1, (2 : ℝ) • q.2) by simp [dilation, Prod.ext_iff]]
        ring
    have h := congrFun (congrFun hz k) (dilation (1 / 2) (t, x))
    simp only [Pi.zero_apply, sub_eq_zero] at h
    refine (congrArg (H k) ?_).trans h
    refine Prod.ext (by simp [dilation, a]) (funext fun i => ?_)
    simp [dilation, a]
    ring
  · rw [cylinderOp_dilation hHs, he]
    simp only [G, dilation, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    norm_num
    ring

/-- **Only zero among them is sent to zero.** -/
theorem eq_zero_of_cylinderOp_eq_zero_twisted (s : SignTwist) (hδ : 0 ≤ δ)
    {F : Fin 4 → SpaceTime → ℝ} (hF : ∀ k, IsDecaying δ (F k)) (ht : IsTwisted s F)
    (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  have e := eq_zero_of_cylinderOp_eq_zero (by positivity) (isMeanFree_dilation s hF ht)
    fun k p => by rw [cylinderOp_dilation fun k => (hF k).1, h, mul_zero]
  funext k p
  have := congrFun (congrFun e k) (dilation (1 / 2) p)
  simpa [dilation, smul_smul] using this

end GaugeAnalysis.WebIndexValue

end
