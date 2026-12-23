/-
Generic polynomial perturbations of the height of a one-parameter family of immersed surfaces in
three-space: at every time no critical point of the height has vanishing Hessian and no three of
them share a value.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generic heights on one-parameter families of surfaces

Products of five affine functions form a finite-dimensional family of perturbations of a function
on three-space. For almost every member, every critical point on every surface of a one-parameter
family has a nonzero Hessian, and no level of any surface of the family holds three critical
points. The proof is a count of equations: five equations in three unknowns, eight in seven.

## Main results

* `HandleCalculus.Gamma4.ae_forall_critical_hessian_ne_zero`
* `HandleCalculus.Gamma4.ae_forall_not_three_critical`
-/

noncomputable section

open Set Module MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

/-- Three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a point with a leading one. -/
def homCoord (x : Space) : Fin 4 → ℝ := Fin.cons 1 fun i => x i

/-- Coefficients of the perturbations: one for each product of five homogeneous coordinates. -/
abbrev Coeff := (Fin 5 → Fin 4) → ℝ

/-- The perturbing function with the coefficients `a`. -/
def perturbation (a : Coeff) (x : Space) : ℝ := ∑ j, a j * ∏ k, homCoord x (j k)

/-- The perturbing function is smooth in coefficients and point together. -/
theorem contDiff_perturbation :
    ContDiff ℝ ∞ fun q : Coeff × Space => perturbation q.1 q.2 := by
  refine ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp contDiff_fst).mul
    (contDiff_prod fun k _ => ?_)
  generalize j k = i
  cases i using Fin.cases with
  | zero => simpa [homCoord] using contDiff_const
  | succ i =>
    simp only [homCoord, Fin.cons_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

/-- The perturbing function is linear in its coefficients. -/
theorem perturbation_add (a b : Coeff) (x : Space) :
    perturbation (a + b) x = perturbation a x + perturbation b x := by
  simp [perturbation, add_mul, Finset.sum_add_distrib]

/-- The perturbing function is homogeneous in its coefficients. -/
theorem perturbation_smul (c : ℝ) (a : Coeff) (x : Space) :
    perturbation (c • a) x = c * perturbation a x := by
  simp [perturbation, Finset.mul_sum, mul_assoc]

/-- Every product of five affine functions is a perturbing function. -/
theorem exists_perturbation_eq_prod (c : Fin 5 → ℝ) (L : Fin 5 → Space →L[ℝ] ℝ) :
    ∃ a : Coeff, ∀ x, perturbation a x = ∏ k, (c k + L k x) := by
  let d : Fin 5 → Fin 4 → ℝ := fun k =>
    Fin.cons (c k) fun i => L k (EuclideanSpace.single i 1)
  refine ⟨fun j => ∏ k, d k (j k), fun x => ?_⟩
  have hk : ∀ k, c k + L k x = ∑ i, d k i * homCoord x i := fun k => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x, map_sum]
    rw [Fin.sum_univ_succ (n := 3)]
    simp [d, homCoord, mul_comm]
  simp only [hk, Fintype.prod_sum, perturbation, Finset.prod_mul_distrib]

/-- Every product of two affine functions is a perturbing function. -/
theorem exists_perturbation_eq_mul (c d : ℝ) (L M : Space →L[ℝ] ℝ) :
    ∃ a : Coeff, ∀ x, perturbation a x = (c + L x) * (d + M x) := by
  obtain ⟨a, ha⟩ := exists_perturbation_eq_prod ![c, d, 1, 1, 1] ![L, M, 0, 0, 0]
  exact ⟨a, fun x => by simp [ha, Fin.prod_univ_five]⟩

/-- Every affine function is a perturbing function. -/
theorem exists_perturbation_eq_affine (c : ℝ) (L : Space →L[ℝ] ℝ) :
    ∃ a : Coeff, ∀ x, perturbation a x = c + L x := by
  obtain ⟨a, ha⟩ := exists_perturbation_eq_mul c 1 L 0
  exact ⟨a, fun x => by simp [ha]⟩

/-! ### Partial derivatives along the slices -/

/-- A time together with a point of a chart of the surface. -/
abbrev Param := ℝ × EuclideanSpace ℝ (Fin 2)

/-- The `i`-th coordinate direction of the chart at fixed time. -/
def sliceDir (i : Fin 2) : Param := (0, EuclideanSpace.single i 1)

/-- The derivative of a function in a fixed direction, as a function of the point. -/
def dirDeriv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → G) (v : E) (q : E) : G :=
  fderiv ℝ f q v

section Dir

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f g : E → G} {O : Set E}

/-- A directional derivative is one class less smooth. -/
theorem contDiffOn_dirDeriv {n m : ℕ∞} (hO : IsOpen O) (hf : ContDiffOn ℝ n f O) (hmn : m + 1 ≤ n)
    (v : E) : ContDiffOn ℝ m (dirDeriv f v) O :=
  (hf.fderiv_of_isOpen hO (by exact_mod_cast hmn)).clm_apply contDiffOn_const

/-- Directional derivatives are linear on an open set. -/
theorem dirDeriv_add_smul (hO : IsOpen O) (hf : DifferentiableOn ℝ f O)
    (hg : DifferentiableOn ℝ g O) (s : ℝ) (v : E) {q : E} (hq : q ∈ O) :
    dirDeriv (fun y => f y + s • g y) v q = dirDeriv f v q + s • dirDeriv g v q := by
  have h : HasFDerivAt (fun y => f y + s • g y) (fderiv ℝ f q + s • fderiv ℝ g q) q :=
    (hf.differentiableAt (hO.mem_nhds hq)).hasFDerivAt.fun_add
      ((hg.differentiableAt (hO.mem_nhds hq)).hasFDerivAt.const_smul s)
  simp [dirDeriv, h.fderiv]

/-- Twice iterated directional derivatives are linear on an open set. -/
theorem dirDeriv_dirDeriv_add_smul (hO : IsOpen O) (hf : ContDiffOn ℝ 2 f O)
    (hg : ContDiffOn ℝ 2 g O) (s : ℝ) (v w : E) {q : E} (hq : q ∈ O) :
    dirDeriv (dirDeriv (fun y => f y + s • g y) v) w q =
      dirDeriv (dirDeriv f v) w q + s • dirDeriv (dirDeriv g v) w q := by
  have h : dirDeriv (fun y => f y + s • g y) v =ᶠ[𝓝 q]
      fun y => dirDeriv f v y + s • dirDeriv g v y :=
    eventually_of_mem (hO.mem_nhds hq) fun y hy => dirDeriv_add_smul hO
      (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero) s v hy
  rw [← dirDeriv_add_smul hO
    ((contDiffOn_dirDeriv (m := 1) hO hf (by norm_num) v).differentiableOn one_ne_zero)
    ((contDiffOn_dirDeriv (m := 1) hO hg (by norm_num) v).differentiableOn one_ne_zero) s w hq]
  exact congrArg (fun T : E →L[ℝ] G => T w) h.fderiv_eq

end Dir

/-- If a function is affine along the parameter through a point, this is its derivative. -/
theorem fderiv_apply_inl {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : P × X → Y} {z : P × X} (hg : DifferentiableAt ℝ g z) {δ : P} {c : Y}
    (h : ∀ s : ℝ, g (z.1 + s • δ, z.2) = g z + s • c) :
    fderiv ℝ g z (δ, 0) = c := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • (δ, (0 : X))) (δ, (0 : X)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ, (0 : X))).const_add z
  have h2 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h3 : HasDerivAt (fun s : ℝ => g z + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (g z)
  refine h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp only [Function.comp_apply, ← h s]
  congr 1
  ext <;> simp

/-! ### The two systems of equations -/

variable {h : Space → ℝ} {W : Param → Space} {O : Set Param}

/-- The perturbed height on a piece of the family of surfaces. -/
def height (h : Space → ℝ) (W : Param → Space) (a : Coeff) (q : Param) : ℝ :=
  h (W q) + perturbation a (W q)

/-- The perturbed height is smooth in coefficients and point together. -/
theorem contDiffOn_height (hh : ContDiff ℝ ∞ h) (hW : ContDiffOn ℝ ∞ W O) :
    ContDiffOn ℝ ∞ (fun z : Coeff × Param => height h W z.1 z.2) (univ ×ˢ O) := by
  have hW' : ContDiffOn ℝ ∞ (fun z : Coeff × Param => W z.2) (univ ×ˢ O) :=
    hW.comp contDiff_snd.contDiffOn fun z hz => hz.2
  exact (hh.comp_contDiffOn hW').add
    (contDiff_perturbation.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hW'))

/-- The perturbed height is smooth in the point. -/
theorem contDiffOn_height_slice (hh : ContDiff ℝ ∞ h) (hW : ContDiffOn ℝ ∞ W O) (a : Coeff) :
    ContDiffOn ℝ ∞ (height h W a) O :=
  (contDiffOn_height hh hW).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hq => ⟨mem_univ _, hq⟩

/-- A perturbing function on a piece is smooth. -/
theorem contDiffOn_perturbation_comp (hW : ContDiffOn ℝ ∞ W O) (a : Coeff) :
    ContDiffOn ℝ ∞ (fun q => perturbation a (W q)) O :=
  (contDiff_perturbation.comp (contDiff_const.prodMk contDiff_id)).comp_contDiffOn hW

/-- The height is affine in the coefficients. -/
theorem height_add_smul (a δ : Coeff) (s : ℝ) :
    height h W (a + s • δ) = fun q => height h W a q + s • perturbation δ (W q) := by
  funext q
  simp [height, perturbation_add, perturbation_smul, add_assoc]

/-- A directional derivative of the height, as a function of coefficients and point. -/
theorem contDiffOn_dirDeriv_height (hh : ContDiff ℝ ∞ h) (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O) (v : Param) :
    ContDiffOn ℝ ∞ (fun z : Coeff × Param => dirDeriv (height h W z.1) v z.2) (univ ×ˢ O) := by
  refine (contDiffOn_dirDeriv (n := ⊤) (m := ⊤) (isOpen_univ.prod hO) (contDiffOn_height hh hW)
    (by simp) ((0 : Coeff), v)).congr fun z hz => ?_
  have hd := ((contDiffOn_height hh hW).differentiableOn (by simp)).differentiableAt
    ((isOpen_univ.prod hO).mem_nhds hz)
  have := hd.hasFDerivAt.comp (f := fun q => (z.1, q)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  change fderiv ℝ (height h W z.1) z.2 v = _
  rw [show height h W z.1 = (fun z : Coeff × Param => height h W z.1 z.2) ∘ fun q => (z.1, q)
    from rfl, this.fderiv]
  rfl

/-- The index pairs of the second derivatives. -/
def hessianIndex : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 1)]

/-- The first and second slice derivatives of a function. -/
def sliceJet (f : Param → ℝ) (q : Param) : (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (fun i => dirDeriv f (sliceDir i) q,
    fun m => dirDeriv (dirDeriv f (sliceDir (hessianIndex m).1)) (sliceDir (hessianIndex m).2) q)

/-- The equations of a critical point with zero Hessian are smooth. -/
theorem contDiffOn_sliceJet_height (hh : ContDiff ℝ ∞ h) (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O) :
    ContDiffOn ℝ 1 (fun z : Coeff × Param => sliceJet (height h W z.1) z.2) (univ ×ˢ O) := by
  refine (contDiffOn_pi.2 fun i =>
    (contDiffOn_dirDeriv_height hh hO hW _).of_le (by simp)).prodMk (contDiffOn_pi.2 fun m => ?_)
  refine (contDiffOn_dirDeriv (n := ⊤) (m := 1) (isOpen_univ.prod hO)
    (contDiffOn_dirDeriv_height hh hO hW (sliceDir (hessianIndex m).1)) (by simp)
    ((0 : Coeff), sliceDir (hessianIndex m).2)).congr fun z hz => ?_
  have hd := ((contDiffOn_dirDeriv_height hh hO hW (sliceDir (hessianIndex m).1)).differentiableOn
    (by simp)).differentiableAt ((isOpen_univ.prod hO).mem_nhds hz)
  have := hd.hasFDerivAt.comp (f := fun q => (z.1, q)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  change fderiv ℝ (dirDeriv (height h W z.1) _) z.2 _ = _
  rw [show dirDeriv (height h W z.1) (sliceDir (hessianIndex m).1) =
    (fun z : Coeff × Param => dirDeriv (height h W z.1) (sliceDir (hessianIndex m).1) z.2) ∘
      fun q => (z.1, q) from rfl, this.fderiv]
  rfl

/-- The jets of a product of two affine functions vanishing at the point. -/
theorem sliceJet_mul_comp (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) {q : Param} (hq : q ∈ O)
    (L M : Space →L[ℝ] ℝ) :
    sliceJet (fun y => (-L (W q) + L (W y)) * (-M (W q) + M (W y))) q =
      (0, fun m => L (dirDeriv W (sliceDir (hessianIndex m).2) q) *
          M (dirDeriv W (sliceDir (hessianIndex m).1) q) +
        L (dirDeriv W (sliceDir (hessianIndex m).1) q) *
          M (dirDeriv W (sliceDir (hessianIndex m).2) q)) := by
  have hd : ∀ y ∈ O, DifferentiableAt ℝ W y := fun y hy =>
    (hW.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
  have hℓ : ∀ (L : Space →L[ℝ] ℝ), ∀ y ∈ O,
      HasFDerivAt (fun y => -L (W q) + L (W y)) (L.comp (fderiv ℝ W y)) y := fun L y hy =>
    (L.hasFDerivAt.comp y (hd y hy).hasFDerivAt).const_add _
  have h1 : ∀ y ∈ O, ∀ v, dirDeriv (fun y => (-L (W q) + L (W y)) * (-M (W q) + M (W y))) v y =
      (-L (W q) + L (W y)) * M (dirDeriv W v y) + (-M (W q) + M (W y)) * L (dirDeriv W v y) := by
    intro y hy v
    simp [dirDeriv, ((hℓ L y hy).fun_mul (hℓ M y hy)).fderiv]
  refine Prod.ext (funext fun i => ?_) (funext fun m => ?_)
  · simp [sliceJet, h1 q hq]
  · set v := sliceDir (hessianIndex m).1
    have hdv : HasFDerivAt (dirDeriv W v) (fderiv ℝ (dirDeriv W v) q) q :=
      (((contDiffOn_dirDeriv (n := ⊤) (m := 1) hO hW (by simp) v).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt
    have h2 := ((hℓ L q hq).fun_mul (M.hasFDerivAt.comp q hdv)).fun_add
      ((hℓ M q hq).fun_mul (L.hasFDerivAt.comp q hdv))
    have he : dirDeriv (fun y => (-L (W q) + L (W y)) * (-M (W q) + M (W y))) v =ᶠ[𝓝 q]
        fun y => (-L (W q) + L (W y)) * M (dirDeriv W v y) +
          (-M (W q) + M (W y)) * L (dirDeriv W v y) :=
      eventually_of_mem (hO.mem_nhds hq) fun y hy => h1 y hy v
    change fderiv ℝ (dirDeriv _ v) q _ = _
    rw [he.fderiv_eq]
    simp only [Function.comp_def] at h2
    rw [h2.fderiv]
    simp [dirDeriv]
    ring

/-- The jets of an affine function vanishing at the point, in the first component. -/
theorem sliceJet_affine_fst (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) {q : Param} (hq : q ∈ O)
    (L : Space →L[ℝ] ℝ) (c : ℝ) (i : Fin 2) :
    (sliceJet (fun y => c + L (W y)) q).1 i = L (dirDeriv W (sliceDir i) q) := by
  have h : HasFDerivAt (fun y => c + L (W y)) (L.comp (fderiv ℝ W q)) q :=
    (L.hasFDerivAt.comp q
      ((hW.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt).const_add _
  simp [sliceJet, dirDeriv, h.fderiv]

/-- At an immersed point the jets of the perturbing functions fill everything. -/
theorem exists_sliceJet_perturbation (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) {q : Param}
    (hq : q ∈ O) (himm : LinearIndependent ℝ fun i => dirDeriv W (sliceDir i) q)
    (c : (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    ∃ a : Coeff, sliceJet (fun y => perturbation a (W y)) q = c := by
  let B : (Fin 2 → ℝ) →ₗ[ℝ] Space := Fintype.linearCombination ℝ fun i => dirDeriv W (sliceDir i) q
  obtain ⟨A, hA⟩ := B.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Fintype.linearIndependent_iff'ₛ.1 himm))
  let L : Fin 2 → Space →L[ℝ] ℝ := fun i =>
    ((LinearMap.proj i).comp A).toContinuousLinearMap
  have hL : ∀ i k, L i (dirDeriv W (sliceDir k) q) = if i = k then 1 else 0 := fun i k => by
    have := DFunLike.congr_fun hA (Pi.single k 1)
    simp only [B, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at this
    simp [L, this, Pi.single_apply]
  obtain ⟨a₁, ha₁⟩ := exists_perturbation_eq_affine 0 (c.1 0 • L 0 + c.1 1 • L 1)
  choose b hb using fun m : Fin 3 => exists_perturbation_eq_mul (-L (hessianIndex m).1 (W q))
    (-L (hessianIndex m).2 (W q)) (L (hessianIndex m).1) (L (hessianIndex m).2)
  set J : Coeff → (Fin 2 → ℝ) × (Fin 3 → ℝ) := fun a =>
    sliceJet (fun y => perturbation a (W y)) q
  have hadd : ∀ a a' : Coeff, ∀ s : ℝ, J (a + s • a') = J a + s • J a' := by
    intro a a' s
    have e : (fun y => perturbation (a + s • a') (W y)) =
        fun y => perturbation a (W y) + s • perturbation a' (W y) := funext fun y => by
      simp [perturbation_add, perturbation_smul]
    refine Prod.ext (funext fun i => ?_) (funext fun m => ?_)
    · simp only [J, sliceJet, e, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      exact dirDeriv_add_smul hO ((contDiffOn_perturbation_comp hW a).differentiableOn (by simp))
        ((contDiffOn_perturbation_comp hW a').differentiableOn (by simp)) s _ hq
    · simp only [J, sliceJet, e, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
      exact dirDeriv_dirDeriv_add_smul hO ((contDiffOn_perturbation_comp hW a).of_le
          (WithTop.coe_le_coe.2 le_top))
        ((contDiffOn_perturbation_comp hW a').of_le (WithTop.coe_le_coe.2 le_top)) s _ _ hq
  have hb' : ∀ m, J (b m) = (0, fun n => L (hessianIndex m).1
        (dirDeriv W (sliceDir (hessianIndex n).2) q) *
          L (hessianIndex m).2 (dirDeriv W (sliceDir (hessianIndex n).1) q) +
        L (hessianIndex m).1 (dirDeriv W (sliceDir (hessianIndex n).1) q) *
          L (hessianIndex m).2 (dirDeriv W (sliceDir (hessianIndex n).2) q)) := fun m => by
    simp only [J, hb m]
    exact sliceJet_mul_comp hO hW hq _ _
  have hfst : (J a₁).1 = c.1 := funext fun i => by
    simp only [J, ha₁]
    rw [sliceJet_affine_fst hO hW hq]
    fin_cases i <;> simp [hL]
  set R := c.2 - (J a₁).2
  refine ⟨a₁ + (R 0 / 2) • b 0 + R 1 • b 1 + (R 2 / 2) • b 2, ?_⟩
  change J _ = c
  rw [hadd, hadd, hadd, hb', hb', hb']
  refine Prod.ext (funext fun i => ?_) (funext fun m => ?_)
  · simp [hfst]
  · fin_cases m <;> simp [hessianIndex, hL, R] <;> ring

/-- **Five equations in three unknowns**: for almost every perturbation, at no critical point of
the height on any slice does the Hessian vanish. -/
theorem ae_forall_critical_hessian_ne_zero [MeasurableSpace Coeff] [BorelSpace Coeff]
    (μ : Measure Coeff) [μ.IsAddHaarMeasure] (hh : ContDiff ℝ ∞ h) (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O)
    (himm : ∀ q ∈ O, LinearIndependent ℝ fun i => dirDeriv W (sliceDir i) q) :
    ∀ᵐ a ∂μ, ∀ q ∈ O, (∀ i, dirDeriv (height h W a) (sliceDir i) q = 0) →
      ∃ i j, dirDeriv (dirDeriv (height h W a) (sliceDir i)) (sliceDir j) q ≠ 0 := by
  have hΩ : IsOpen ((univ : Set Coeff) ×ˢ O) := isOpen_univ.prod hO
  have hg := contDiffOn_sliceJet_height hh hO hW
  have key := ParamTransversality.ae_ne_zero μ (X := Param) hΩ hg
    (by simp [finrank_prod]) fun z hz _ c => by
      obtain ⟨δ, hδ⟩ := exists_sliceJet_perturbation hO hW hz.2 (himm _ hz.2) c
      refine ⟨δ, fderiv_apply_inl ((hg.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds hz)) fun s => ?_⟩
      simp only [height_add_smul, ← hδ]
      exact Prod.ext
        (funext fun i => dirDeriv_add_smul hO
          ((contDiffOn_height_slice hh hW _).differentiableOn (by simp))
          ((contDiffOn_perturbation_comp hW δ).differentiableOn (by simp)) s _ hz.2)
        (funext fun m => dirDeriv_dirDeriv_add_smul hO
          ((contDiffOn_height_slice hh hW _).of_le (WithTop.coe_le_coe.2 le_top))
          ((contDiffOn_perturbation_comp hW δ).of_le (WithTop.coe_le_coe.2 le_top)) s _ _ hz.2)
  filter_upwards [key] with a ha q hq hcrit
  by_contra! hzero
  exact ha q ⟨mem_univ _, hq⟩ (Prod.ext (funext hcrit) (funext fun m => hzero _ _))

/-! ### Three points on one level -/

/-- A time together with three chart points. -/
abbrev TripleParam := ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))

/-- The `k`-th point of a triple, with the time. -/
def triplePoint (k : Fin 3) : TripleParam →L[ℝ] Param :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- The differences of the values and the slice differentials of three functions. -/
def tripleJet (f : Fin 3 → Param → ℝ) (q : TripleParam) :
    (Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ) :=
  (fun i => f 0 (triplePoint 0 q) - f i.succ (triplePoint i.succ q),
    fun k i => dirDeriv (f k) (sliceDir i) (triplePoint k q))

/-- At three different immersed points values and differentials of perturbing functions are
arbitrary. -/
theorem exists_tripleJet_perturbation {W : Fin 3 → Param → Space} {O : Fin 3 → Set Param}
    (hO : ∀ k, IsOpen (O k)) (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k)) {q : TripleParam}
    (hq : ∀ k, triplePoint k q ∈ O k)
    (himm : ∀ k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) (triplePoint k q))
    (hne : Function.Injective fun k => W k (triplePoint k q))
    (c : (Fin 2 → ℝ) × (Fin 3 → Fin 2 → ℝ)) :
    ∃ a : Coeff, tripleJet (fun k y => perturbation a (W k y)) q = c := by
  set p : Fin 3 → Space := fun k => W k (triplePoint k q) with hp
  let v : Fin 3 → ℝ := Fin.cons 0 fun i => -c.1 i
  let ℓ : Fin 3 → Fin 3 → Space → ℝ := fun k m x =>
    -⟪p k - p m, p m⟫ + innerSL ℝ (p k - p m) x
  have hℓne : ∀ k m, m ≠ k → ℓ k m (p k) ≠ 0 := fun k m h => by
    simp only [ℓ, innerSL_apply_apply, neg_add_eq_sub, ← inner_sub_right]
    exact inner_self_ne_zero.2 (sub_ne_zero.2 fun e => h (hne e.symm))
  have hℓ0 : ∀ k m, ℓ k m (p m) = 0 := fun k m => by
    simp only [ℓ, innerSL_apply_apply, neg_add_cancel]
  let Q : Fin 3 → Space → ℝ := fun k x => ℓ k (k + 1) x * ℓ k (k + 2) x
  have hQne : ∀ k, Q k (p k) ≠ 0 := fun k => by
    refine mul_ne_zero (hℓne _ _ ?_) (hℓne _ _ ?_) <;> fin_cases k <;> decide
  have hQ0 : ∀ k m, k ≠ m → Q k (p m) = 0 := fun k m h => by
    obtain rfl | rfl : m = k + 1 ∨ m = k + 2 := by revert h; fin_cases k <;> fin_cases m <;> decide
    all_goals simp [Q, hℓ0]
  have hQd : ∀ k, Differentiable ℝ (Q k) := fun k => by
    simp only [Q, ℓ]
    exact ((innerSL ℝ _).differentiable.const_add _).mul
      ((innerSL ℝ _).differentiable.const_add _)
  have key : ∀ k, ∃ a : Coeff, perturbation a (p k) = v k ∧
      (∀ i, dirDeriv (fun y => perturbation a (W k y)) (sliceDir i) (triplePoint k q) = c.2 k i) ∧
      ∀ m, m ≠ k → perturbation a (p m) = 0 ∧
        ∀ i, dirDeriv (fun y => perturbation a (W m y)) (sliceDir i) (triplePoint m q) = 0 := by
    intro k
    let e : Fin 2 → Space := fun i => dirDeriv (W k) (sliceDir i) (triplePoint k q)
    let B : (Fin 2 → ℝ) →ₗ[ℝ] Space := Fintype.linearCombination ℝ e
    obtain ⟨A, hA⟩ := B.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (Fintype.linearIndependent_iff'ₛ.1 (himm k)))
    set α₀ := v k / Q k (p k) ^ 2
    let want : Fin 2 → ℝ := fun i =>
      (c.2 k i - 2 * Q k (p k) * fderiv ℝ (Q k) (p k) (e i) * α₀) / Q k (p k) ^ 2
    let L : Space →L[ℝ] ℝ :=
      ((Fintype.linearCombination ℝ want).comp A).toContinuousLinearMap
    have hL : ∀ i, L (e i) = want i := fun i => by
      have := DFunLike.congr_fun hA (Pi.single i 1)
      simp only [B, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at this
      simp [L, this, Fintype.linearCombination_apply_single]
    obtain ⟨a, ha⟩ := exists_perturbation_eq_prod
      ![-⟪p k - p (k + 1), p (k + 1)⟫, -⟪p k - p (k + 1), p (k + 1)⟫,
        -⟪p k - p (k + 2), p (k + 2)⟫, -⟪p k - p (k + 2), p (k + 2)⟫, α₀ - L (p k)]
      ![innerSL ℝ (p k - p (k + 1)), innerSL ℝ (p k - p (k + 1)),
        innerSL ℝ (p k - p (k + 2)), innerSL ℝ (p k - p (k + 2)), L]
    have ha' : perturbation a = fun x => Q k x ^ 2 * (α₀ - L (p k) + L x) := funext fun x => by
      rw [ha]
      simp only [Fin.prod_univ_five, Q, ℓ, innerSL_apply_apply, Matrix.cons_val]
      ring
    have hd : ∀ m i, dirDeriv (fun y => perturbation a (W m y)) (sliceDir i) (triplePoint m q) =
        2 * Q k (p m) * fderiv ℝ (Q k) (p m) (dirDeriv (W m) (sliceDir i) (triplePoint m q)) *
            (α₀ - L (p k) + L (p m)) +
          Q k (p m) ^ 2 * L (dirDeriv (W m) (sliceDir i) (triplePoint m q)) := fun m i => by
      have hwm := (((hW m).differentiableOn (by simp)).differentiableAt
        ((hO m).mem_nhds (hq m))).hasFDerivAt
      have h1 : HasFDerivAt (fun y => perturbation a (W m y))
          (((2 * Q k (p m)) * (α₀ - L (p k) + L (p m))) • fderiv ℝ (Q k) (p m) +
            Q k (p m) ^ 2 • L |>.comp (fderiv ℝ (W m) (triplePoint m q))) (triplePoint m q) := by
        refine HasFDerivAt.comp (g := perturbation a) _ ?_ hwm
        rw [ha']
        simp only [sq]
        refine (((hQd k (p m)).hasFDerivAt.fun_mul (hQd k (p m)).hasFDerivAt).fun_mul
          (L.hasFDerivAt.const_add (α₀ - L (p k)))).congr_fderiv ?_
        ext x
        simp
        ring
      simp only [dirDeriv, h1.fderiv, ContinuousLinearMap.comp_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul]
      ring
    refine ⟨a, ?_, fun i => ?_, fun m hm => ⟨?_, fun i => ?_⟩⟩
    · simp [ha', α₀, mul_div_cancel₀ _ (pow_ne_zero 2 (hQne k))]
    · have hk := hQne k
      rw [hd, hL]
      simp only [want, e]
      field_simp
      ring
    · simp [ha', hQ0 k m hm.symm]
    · simp [hd, hQ0 k m hm.symm]
  choose a hav had haz using key
  refine ⟨a 0 + a 1 + a 2, ?_⟩
  have hval : ∀ k, perturbation (a 0 + a 1 + a 2) (p k) = v k := fun k => by
    rw [perturbation_add, perturbation_add]
    fin_cases k <;> simp [hav, (haz 0 1 (by decide)).1, (haz 0 2 (by decide)).1,
      (haz 1 0 (by decide)).1, (haz 1 2 (by decide)).1, (haz 2 0 (by decide)).1,
      (haz 2 1 (by decide)).1]
  refine Prod.ext (funext fun i => ?_) (funext fun k => funext fun i => ?_)
  · change perturbation _ (p 0) - perturbation _ (p i.succ) = _
    simp [hval, v]
  · have hdiff : ∀ b, DifferentiableAt ℝ (fun y => perturbation b (W k y)) (triplePoint k q) :=
      fun b => ((contDiffOn_perturbation_comp (hW k) b).differentiableOn (by simp)).differentiableAt
        ((hO k).mem_nhds (hq k))
    have hsum : dirDeriv (fun y => perturbation (a 0 + a 1 + a 2) (W k y)) (sliceDir i)
        (triplePoint k q) = ∑ m : Fin 3,
          dirDeriv (fun y => perturbation (a m) (W k y)) (sliceDir i) (triplePoint k q) := by
      have h := ((hdiff (a 0)).hasFDerivAt.fun_add (hdiff (a 1)).hasFDerivAt).fun_add
        (hdiff (a 2)).hasFDerivAt
      simp only [dirDeriv, perturbation_add, h.fderiv]
      simp [Fin.sum_univ_three]
    simp only [tripleJet]
    rw [hsum, Fintype.sum_eq_single k fun m hm => (haz m k hm.symm).2 i, had]

/-- The equations of three critical points on one level are smooth. -/
theorem contDiffOn_tripleJet_height {W : Fin 3 → Param → Space} {O : Fin 3 → Set Param}
    (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k)) (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k)) :
    ContDiffOn ℝ 1 (fun z : Coeff × TripleParam => tripleJet (fun k => height h (W k) z.1) z.2)
      {z | ∀ k, triplePoint k z.2 ∈ O k} := by
  have hmap : ∀ k, ContDiff ℝ 1 fun z : Coeff × TripleParam => (z.1, triplePoint k z.2) :=
    fun k => contDiff_fst.prodMk ((triplePoint k).contDiff.comp contDiff_snd)
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun i => ContDiffOn.sub ?_ ?_)
    (contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun i => ?_)
  · exact ((contDiffOn_height hh (hW 0)).of_le (by simp)).comp (hmap 0).contDiffOn
      fun z hz => ⟨mem_univ _, hz 0⟩
  · exact ((contDiffOn_height hh (hW i.succ)).of_le (by simp)).comp (hmap i.succ).contDiffOn
      fun z hz => ⟨mem_univ _, hz i.succ⟩
  · exact ((contDiffOn_dirDeriv_height hh (hO k) (hW k) _).of_le (by simp)).comp
      (hmap k).contDiffOn fun z hz => ⟨mem_univ _, hz k⟩

/-- **Eight equations in seven unknowns**: for almost every perturbation, no level of a slice
holds three different critical points. -/
theorem ae_forall_not_three_critical [MeasurableSpace Coeff] [BorelSpace Coeff]
    (μ : Measure Coeff) [μ.IsAddHaarMeasure] {W : Fin 3 → Param → Space}
    {O : Fin 3 → Set Param} (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k))
    (himm : ∀ k, ∀ q ∈ O k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) q) :
    ∀ᵐ a ∂μ, ∀ q : TripleParam, (∀ k, triplePoint k q ∈ O k) →
      Function.Injective (fun k => W k (triplePoint k q)) →
      (∀ k i, dirDeriv (height h (W k) a) (sliceDir i) (triplePoint k q) = 0) →
      ∃ k, height h (W k) a (triplePoint k q) ≠ height h (W 0) a (triplePoint 0 q) := by
  let Ω : Set (Coeff × TripleParam) :=
    {z | (∀ k, triplePoint k z.2 ∈ O k) ∧
      Function.Injective fun k => W k (triplePoint k z.2)}
  have hbase : IsOpen {z : Coeff × TripleParam | ∀ k, triplePoint k z.2 ∈ O k} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      (hO k).preimage ((triplePoint k).continuous.comp continuous_snd)
  have hΩ : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hd : ∀ k m : Fin 3, ∀ᶠ z' in 𝓝 z, k ≠ m →
        W k (triplePoint k z'.2) ≠ W m (triplePoint m z'.2) := fun k m => by
      by_cases hkm : k = m
      · exact .of_forall fun _ h => absurd hkm h
      · refine Filter.Eventually.mono ?_ fun _ h _ => h
        exact ((((hW k).continuousOn.continuousAt ((hO k).mem_nhds (hz.1 k))).comp
          (f := fun z : Coeff × TripleParam => triplePoint k z.2) (by fun_prop)).prodMk
          (((hW m).continuousOn.continuousAt ((hO m).mem_nhds (hz.1 m))).comp
          (f := fun z : Coeff × TripleParam => triplePoint m z.2) (by fun_prop))).preimage_mem_nhds
          (isClosed_diagonal.isOpen_compl.mem_nhds fun e => hkm (hz.2 e))
    filter_upwards [hbase.mem_nhds hz.1,
      eventually_all.2 fun k => eventually_all.2 fun m => hd k m] with z' h1 h2
    exact ⟨h1, fun k m e => by_contra fun hne => h2 k m hne e⟩
  have hg : ContDiffOn ℝ 1
      (fun z : Coeff × TripleParam => tripleJet (fun k => height h (W k) z.1) z.2) Ω :=
    (contDiffOn_tripleJet_height hh hO hW).mono fun z hz => hz.1
  have key := ParamTransversality.ae_ne_zero μ (X := TripleParam) hΩ hg
    (by simp [finrank_prod, finrank_pi_fintype]) fun z hz _ c => by
      obtain ⟨δ, hδ⟩ := exists_tripleJet_perturbation hO hW hz.1
        (fun k => himm k _ (hz.1 k)) hz.2 c
      refine ⟨δ, fderiv_apply_inl ((hg.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds hz)) fun s => ?_⟩
      simp only [height_add_smul, ← hδ]
      refine Prod.ext (funext fun i => ?_) (funext fun k => funext fun i => ?_)
      · simp [tripleJet]
        ring
      · exact dirDeriv_add_smul (hO k)
          ((contDiffOn_height_slice hh (hW k) _).differentiableOn (by simp))
          ((contDiffOn_perturbation_comp (hW k) δ).differentiableOn (by simp)) s _ (hz.1 k)
  filter_upwards [key] with a ha q hq hne hcrit
  by_contra! heq
  exact ha q ⟨hq, hne⟩
    (Prod.ext (funext fun i => sub_eq_zero.2 (heq i.succ).symm) (funext fun k => funext (hcrit k)))

end HandleCalculus.Gamma4
