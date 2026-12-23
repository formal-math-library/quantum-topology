/-
For a generic perturbation of the height, at every critical point of every slice the third
derivative along a kernel direction of the Hessian is nonzero.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.GenericHeight
import Mathlib.Tactic.LinearCombination

/-!
# No kernel direction with vanishing third derivative

A critical point of a slice, a direction in the kernel of its Hessian and the vanishing of the
third derivative in this direction are five equations in four unknowns. So a generic perturbation
leaves only non-degenerate critical points and cubic degenerations.

## Main result

* `HandleCalculus.Gamma4.ae_forall_cubic_ne_zero`
-/

noncomputable section

open Set Module MeasureTheory Filter
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

variable {h : Space → ℝ} {W : Param → Space} {O : Set Param}

/-- The coefficient of a coordinate direction in the direction `e i + m • e (i + 1)`. -/
def kernelCoeff (i : Fin 2) (m : ℝ) (k : Fin 2) : ℝ := if k = i then 1 else m

/-- The derivatives of a function in question: differential, Hessian applied to the direction, and
third derivative in the direction. -/
def cubicJet (i : Fin 2) (f : Param → ℝ) (q : Param × ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ :=
  (fun k => dirDeriv f (sliceDir k) q.1,
    fun k => ∑ a, kernelCoeff i q.2 a * dirDeriv (dirDeriv f (sliceDir a)) (sliceDir k) q.1,
    ∑ a, ∑ b, ∑ c, kernelCoeff i q.2 a * kernelCoeff i q.2 b * kernelCoeff i q.2 c *
      dirDeriv (dirDeriv (dirDeriv f (sliceDir a)) (sliceDir b)) (sliceDir c) q.1)

/-- Leibniz' rule for a directional derivative. -/
theorem dirDeriv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {O : Set E} (hO : IsOpen O) (hf : DifferentiableOn ℝ f O) (hg : DifferentiableOn ℝ g O)
    (v : E) {q : E} (hq : q ∈ O) :
    dirDeriv (fun y => f y * g y) v q = f q * dirDeriv g v q + g q * dirDeriv f v q := by
  simp [dirDeriv, ((hf.differentiableAt (hO.mem_nhds hq)).hasFDerivAt.fun_mul
    (hg.differentiableAt (hO.mem_nhds hq)).hasFDerivAt).fderiv]

/-- Three times iterated derivatives of a product whose first factor vanishes at the point and
whose second factor vanishes there to second order. -/
theorem dirDeriv_thrice_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) {q : E}
    (hq : q ∈ O) (hf0 : f q = 0) (hg0 : g q = 0) (hg1 : ∀ v, dirDeriv g v q = 0) (u v w : E) :
    dirDeriv (dirDeriv (dirDeriv (fun y => f y * g y) u) v) w q =
      dirDeriv f u q * dirDeriv (dirDeriv g v) w q + dirDeriv f v q * dirDeriv (dirDeriv g u) w q +
        dirDeriv f w q * dirDeriv (dirDeriv g u) v q := by
  have sm : ∀ {k : E → ℝ}, ContDiffOn ℝ ∞ k O → ∀ x, ContDiffOn ℝ ∞ (dirDeriv k x) O :=
    fun hk x => contDiffOn_dirDeriv (n := ⊤) (m := ⊤) hO hk (by simp) x
  have dm : ∀ {k : E → ℝ}, ContDiffOn ℝ ∞ k O → DifferentiableOn ℝ k O :=
    fun hk => hk.differentiableOn (by simp)
  have e1 : ∀ y ∈ O, dirDeriv (fun y => f y * g y) u y =
      f y * dirDeriv g u y + g y * dirDeriv f u y := fun y hy =>
    dirDeriv_mul hO (dm hf) (dm hg) u hy
  have ev : ∀ {k l : E → ℝ}, (∀ y ∈ O, k y = l y) → ∀ x, ∀ y ∈ O,
      dirDeriv k x y = dirDeriv l x y := fun hkl x y hy =>
    congrArg (fun T : E →L[ℝ] ℝ => T x)
      (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hO.mem_nhds hy) hkl))
  have add : ∀ {k l : E → ℝ}, ContDiffOn ℝ ∞ k O → ContDiffOn ℝ ∞ l O → ∀ x, ∀ y ∈ O,
      dirDeriv (fun y => k y + l y) x y = dirDeriv k x y + dirDeriv l x y := fun hk hl x y hy => by
    simpa using dirDeriv_add_smul hO (dm hk) (dm hl) 1 x hy
  have e2 : ∀ y ∈ O, dirDeriv (dirDeriv (fun y => f y * g y) u) v y =
      (f y * dirDeriv (dirDeriv g u) v y + dirDeriv g u y * dirDeriv f v y) +
        (g y * dirDeriv (dirDeriv f u) v y + dirDeriv f u y * dirDeriv g v y) := fun y hy => by
    rw [ev e1 v y hy, add (hf.mul (sm hg u)) (hg.mul (sm hf u)) v y hy,
      dirDeriv_mul hO (dm hf) (dm (sm hg u)) v hy, dirDeriv_mul hO (dm hg) (dm (sm hf u)) v hy]
  rw [ev e2 w q hq,
    add ((hf.mul (sm (sm hg u) v)).add ((sm hg u).mul (sm hf v)))
      ((hg.mul (sm (sm hf u) v)).add ((sm hf u).mul (sm hg v))) w q hq,
    add (hf.mul (sm (sm hg u) v)) ((sm hg u).mul (sm hf v)) w q hq,
    add (hg.mul (sm (sm hf u) v)) ((sm hf u).mul (sm hg v)) w q hq,
    dirDeriv_mul hO (dm hf) (dm (sm (sm hg u) v)) w hq,
    dirDeriv_mul hO (dm (sm hg u)) (dm (sm hf v)) w hq,
    dirDeriv_mul hO (dm hg) (dm (sm (sm hf u) v)) w hq,
    dirDeriv_mul hO (dm (sm hf u)) (dm (sm hg v)) w hq]
  simp only [hf0, hg0, hg1, zero_mul, zero_add, add_zero, mul_zero]
  ring

/-- A directional derivative of a smooth function is smooth. -/
theorem contDiffOn_dirDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (v : E) :
    ContDiffOn ℝ ∞ (dirDeriv f v) O :=
  contDiffOn_dirDeriv (n := ⊤) (m := ⊤) hO hf (by simp) v

/-- The jets in question depend affinely on the added function. -/
theorem cubicJet_add_smul (hO : IsOpen O) {f g : Param → ℝ} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) (s : ℝ) (i : Fin 2) {q : Param × ℝ} (hq : q.1 ∈ O) :
    cubicJet i (fun y => f y + s • g y) q = cubicJet i f q + s • cubicJet i g q := by
  have sm := fun {k : Param → ℝ} (hk : ContDiffOn ℝ ∞ k O) v => contDiffOn_dirDeriv_infty hO hk v
  have dm : ∀ {k : Param → ℝ}, ContDiffOn ℝ ∞ k O → DifferentiableOn ℝ k O :=
    fun hk => hk.differentiableOn (by simp)
  have e2 : ∀ a b, ∀ y ∈ O, dirDeriv (dirDeriv (fun y => f y + s • g y) a) b y =
      dirDeriv (dirDeriv f a) b y + s • dirDeriv (dirDeriv g a) b y := fun a b y hy =>
    dirDeriv_dirDeriv_add_smul hO (hf.of_le (WithTop.coe_le_coe.2 le_top))
      (hg.of_le (WithTop.coe_le_coe.2 le_top)) s a b hy
  have e3 : ∀ a b c, dirDeriv (dirDeriv (dirDeriv (fun y => f y + s • g y) a) b) c q.1 =
      dirDeriv (dirDeriv (dirDeriv f a) b) c q.1 +
        s • dirDeriv (dirDeriv (dirDeriv g a) b) c q.1 := fun a b c => by
    rw [← dirDeriv_add_smul hO (dm (sm (sm hf a) b)) (dm (sm (sm hg a) b)) s c hq]
    exact congrArg (fun T : Param →L[ℝ] ℝ => T c)
      (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hO.mem_nhds hq) (e2 a b)))
  refine Prod.ext (funext fun k => dirDeriv_add_smul hO (dm hf) (dm hg) s _ hq)
    (Prod.ext (funext fun k => ?_) ?_)
  · simp only [cubicJet]
    simp only [fun a b => e2 a b _ hq, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
    simp only [Fin.sum_univ_two, smul_eq_mul]
    ring
  · simp only [cubicJet]
    simp only [e3, Prod.snd_add, Prod.smul_snd]
    simp only [Fin.sum_univ_two, smul_eq_mul]
    ring

/-- At an immersed point the jets in question of perturbing functions fill everything. -/
theorem exists_cubicJet_perturbation (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O) (i : Fin 2)
    {q : Param × ℝ} (hq : q.1 ∈ O)
    (himm : LinearIndependent ℝ fun k => dirDeriv W (sliceDir k) q.1)
    (c : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :
    ∃ a : Coeff, cubicJet i (fun y => perturbation a (W y)) q = c := by
  let B : (Fin 2 → ℝ) →ₗ[ℝ] Space :=
    Fintype.linearCombination ℝ fun k => dirDeriv W (sliceDir k) q.1
  obtain ⟨A, hA⟩ := B.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Fintype.linearIndependent_iff'ₛ.1 himm))
  let L : Fin 2 → Space →L[ℝ] ℝ := fun k => ((LinearMap.proj k).comp A).toContinuousLinearMap
  have hL : ∀ k l, L k (dirDeriv W (sliceDir l) q.1) = if k = l then 1 else 0 := fun k l => by
    have := DFunLike.congr_fun hA (Pi.single l 1)
    simp only [B, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at this
    simp [L, this, Pi.single_apply]
  set β : Space →L[ℝ] ℝ := L (i + 1) - q.2 • L i
  set J : Coeff → (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ := fun a =>
    cubicJet i (fun y => perturbation a (W y)) q
  have hadd : ∀ a a' : Coeff, ∀ s : ℝ, J (a + s • a') = J a + s • J a' := fun a a' s => by
    have e : (fun y => perturbation (a + s • a') (W y)) =
        fun y => perturbation a (W y) + s • perturbation a' (W y) := funext fun y => by
      simp [perturbation_add, perturbation_smul]
    simp only [J, e]
    exact cubicJet_add_smul hO (contDiffOn_perturbation_comp hW a)
      (contDiffOn_perturbation_comp hW a') s i hq
  obtain ⟨a₁, ha₁⟩ := exists_perturbation_eq_affine 0 (c.1 0 • L 0 + c.1 1 • L 1)
  obtain ⟨b, hb⟩ := exists_perturbation_eq_mul (-L i (W q.1)) (-L i (W q.1)) (L i) (L i)
  obtain ⟨b', hb'⟩ := exists_perturbation_eq_mul (-L i (W q.1)) (-β (W q.1)) (L i) β
  obtain ⟨d, hd⟩ := exists_perturbation_eq_prod
    ![-L i (W q.1), -L i (W q.1), -L i (W q.1), 1, 1] ![L i, L i, L i, 0, 0]
  have hℓ : ∀ M : Space →L[ℝ] ℝ, ContDiffOn ℝ ∞ (fun y => -M (W q.1) + M (W y)) O := fun M =>
    contDiffOn_const.add (M.contDiff.comp_contDiffOn hW)
  have hℓd : ∀ M : Space →L[ℝ] ℝ, ∀ v,
      dirDeriv (fun y => -M (W q.1) + M (W y)) v q.1 = M (dirDeriv W v q.1) := fun M v => by
    have h : HasFDerivAt (fun y => -M (W q.1) + M (W y)) (M.comp (fderiv ℝ W q.1)) q.1 :=
      (M.hasFDerivAt.comp q.1 ((hW.differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds hq)).hasFDerivAt).const_add _
    simp [dirDeriv, h.fderiv]
  -- second order products
  have hmul2 : ∀ M N : Space →L[ℝ] ℝ, ∀ u v,
      dirDeriv (dirDeriv (fun y => (-M (W q.1) + M (W y)) * (-N (W q.1) + N (W y))) u) v q.1 =
        M (dirDeriv W v q.1) * N (dirDeriv W u q.1) +
          M (dirDeriv W u q.1) * N (dirDeriv W v q.1) := fun M N u v => by
    have hev : ∀ y ∈ O, dirDeriv (fun y => (-M (W q.1) + M (W y)) * (-N (W q.1) + N (W y))) u y =
        (-M (W q.1) + M (W y)) * dirDeriv (fun y => -N (W q.1) + N (W y)) u y +
          (-N (W q.1) + N (W y)) * dirDeriv (fun y => -M (W q.1) + M (W y)) u y := fun y hy =>
      dirDeriv_mul hO ((hℓ M).differentiableOn (by simp)) ((hℓ N).differentiableOn (by simp)) u hy
    have e := congrArg (fun T : Param →L[ℝ] ℝ => T v)
      (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hO.mem_nhds hq) hev))
    rw [dirDeriv, e]
    have hN := contDiffOn_dirDeriv_infty hO (hℓ N) u
    have hM := contDiffOn_dirDeriv_infty hO (hℓ M) u
    have h := dirDeriv_add_smul (g := fun y => (-N (W q.1) + N (W y)) *
        dirDeriv (fun y => -M (W q.1) + M (W y)) u y) hO (((hℓ M).mul hN).differentiableOn (by
            simp))
      (((hℓ N).mul hM).differentiableOn (by simp)) 1 v hq
    simp only [one_smul, dirDeriv_mul hO ((hℓ M).differentiableOn (by simp))
      (hN.differentiableOn (by simp)) v hq, dirDeriv_mul hO ((hℓ N).differentiableOn (by simp))
      (hM.differentiableOn (by simp)) v hq] at h
    rw [show (fderiv ℝ _ q.1) v = _ from h]
    simp [hℓd]
    ring
  have hJb : ∀ (M : Space →L[ℝ] ℝ) (a : Coeff),
      (∀ x, perturbation a x = (-L i (W q.1) + L i x) * (-M (W q.1) + M x)) →
      (J a).1 = 0 ∧ ∀ k, (J a).2.1 k = ∑ j, kernelCoeff i q.2 j *
        (L i (dirDeriv W (sliceDir k) q.1) * M (dirDeriv W (sliceDir j) q.1) +
          L i (dirDeriv W (sliceDir j) q.1) * M (dirDeriv W (sliceDir k) q.1)) := fun M a ha => by
    constructor
    · funext k
      simp only [J, cubicJet, ha]
      rw [dirDeriv_mul hO ((hℓ _).differentiableOn (by simp)) ((hℓ _).differentiableOn (by simp))
        _ hq]
      simp
    · intro k
      simp only [J, cubicJet, ha, hmul2]
  have hJd : (J d).1 = 0 ∧ (J d).2.1 = 0 ∧ (J d).2.2 = 6 := by
    have e : (fun y => perturbation d (W y)) = fun y => (-L i (W q.1) + L i (W y)) *
        ((-L i (W q.1) + L i (W y)) * (-L i (W q.1) + L i (W y))) := funext fun y => by
      simp [hd, Fin.prod_univ_five]
      ring
    have hsq := (hℓ (L i)).mul (hℓ (L i))
    have hsq1 : ∀ v, dirDeriv
        (fun y => (-L i (W q.1) + L i (W y)) * (-L i (W q.1) + L i (W y))) v q.1 = 0 := fun v => by
      rw [dirDeriv_mul hO ((hℓ _).differentiableOn (by simp)) ((hℓ _).differentiableOn (by simp))
        _ hq]
      simp
    refine ⟨funext fun k => ?_, funext fun k => ?_, ?_⟩
    · simp only [J, cubicJet, e]
      rw [dirDeriv_mul hO ((hℓ _).differentiableOn (by simp)) (hsq.differentiableOn (by simp))
        _ hq, hsq1]
      simp
    · simp only [J, cubicJet, e]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : ∀ y ∈ O, dirDeriv (fun y => (-L i (W q.1) + L i (W y)) *
          ((-L i (W q.1) + L i (W y)) * (-L i (W q.1) + L i (W y)))) (sliceDir j) y =
          (-L i (W q.1) + L i (W y)) * ((-L i (W q.1) + L i (W y)) *
            (3 * dirDeriv (fun y => -L i (W q.1) + L i (W y)) (sliceDir j) y)) := fun y hy => by
        rw [dirDeriv_mul hO ((hℓ _).differentiableOn (by simp)) (hsq.differentiableOn (by simp))
            _ hy, dirDeriv_mul hO ((hℓ _).differentiableOn (by simp))
            ((hℓ _).differentiableOn (by simp)) _ hy]
        ring
      have e2 := congrArg (fun T : Param →L[ℝ] ℝ => T (sliceDir k))
        (Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hO.mem_nhds hq) hev))
      have h3 : ContDiffOn ℝ ∞ (fun y => (-L i (W q.1) + L i (W y)) *
          (3 * dirDeriv (fun y => -L i (W q.1) + L i (W y)) (sliceDir j) y)) O :=
        (hℓ _).mul (contDiffOn_const.mul (contDiffOn_dirDeriv_infty hO (hℓ _) _))
      rw [dirDeriv, e2]
      rw [show (fderiv ℝ _ q.1) (sliceDir k) = _ from dirDeriv_mul hO
        ((hℓ (L i)).differentiableOn (by simp)) (h3.differentiableOn (by simp)) (sliceDir k) hq]
      simp
    · simp only [J, cubicJet, e,
        dirDeriv_thrice_mul hO (hℓ (L i)) hsq hq (by simp) (by simp) hsq1, hℓd, hmul2, hL]
      fin_cases i <;> simp [Fin.sum_univ_two, kernelCoeff] <;> norm_num
  -- assemble
  set a₂ : Coeff := a₁ + ((c.2.1 i - (J a₁).2.1 i +
    q.2 * (c.2.1 (i + 1) - (J a₁).2.1 (i + 1))) / 2) • b +
    (c.2.1 (i + 1) - (J a₁).2.1 (i + 1)) • b'
  refine ⟨a₂ + ((c.2.2 - (J a₂).2.2) / 6) • d, ?_⟩
  change J _ = c
  rw [hadd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k
    have h1 : (J a₁).1 k = c.1 k := by
      have h : HasFDerivAt (fun y => perturbation a₁ (W y))
          ((c.1 0 • L 0 + c.1 1 • L 1).comp (fderiv ℝ W q.1)) q.1 := by
        simpa [ha₁, Function.comp_def] using (c.1 0 • L 0 + c.1 1 • L 1).hasFDerivAt.comp q.1
          ((hW.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hq)).hasFDerivAt
      have hL' : ∀ k l, L k (fderiv ℝ W q.1 (sliceDir l)) = if k = l then 1 else 0 := hL
      simp only [J, cubicJet, dirDeriv, h.fderiv]
      fin_cases k <;> simp [hL']
    simp only [a₂, hadd, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, hJd.1,
      (hJb _ _ hb).1, (hJb _ _ hb').1]
    simpa using h1
  · funext k
    simp only [a₂, hadd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, hJd.2.1, (hJb _ _ hb).2, (hJb _ _ hb').2, Fin.sum_univ_two, β,
      _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hL]
    fin_cases i <;> fin_cases k <;> simp [kernelCoeff] <;> ring
  · simp only [Prod.snd_add, Prod.smul_snd, hJd.2.2, smul_eq_mul]
    ring

/-- The equations are smooth in coefficients, point and direction. -/
theorem contDiffOn_cubicJet_height (hh : ContDiff ℝ ∞ h) (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun z : Coeff × (Param × ℝ) => cubicJet i (height h W z.1) z.2)
      {z | z.2.1 ∈ O} := by
  have hΩ : IsOpen ((univ : Set Coeff) ×ˢ O) := isOpen_univ.prod hO
  have step : ∀ (f : Coeff → Param → ℝ) (v : Param),
      ContDiffOn ℝ ∞ (fun z : Coeff × Param => f z.1 z.2) (univ ×ˢ O) →
      ContDiffOn ℝ ∞ (fun z : Coeff × Param => dirDeriv (f z.1) v z.2) (univ ×ˢ O) := by
    intro f v hf
    refine (contDiffOn_dirDeriv_infty hΩ hf ((0 : Coeff), v)).congr fun z hz => ?_
    have := ((hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.comp
      (f := fun q => (z.1, q)) z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    change fderiv ℝ (f z.1) z.2 v = _
    rw [show f z.1 = (fun z : Coeff × Param => f z.1 z.2) ∘ fun q => (z.1, q) from rfl,
      this.fderiv]
    rfl
  have hm : ContDiff ℝ 1 fun z : Coeff × (Param × ℝ) => (z.1, z.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have pull : ∀ {k : Coeff × Param → ℝ}, ContDiffOn ℝ ∞ k (univ ×ˢ O) →
      ContDiffOn ℝ 1 (fun z : Coeff × (Param × ℝ) => k (z.1, z.2.1)) {z | z.2.1 ∈ O} :=
    fun hk => (hk.of_le (by simp)).comp hm.contDiffOn fun z hz => ⟨mem_univ _, hz⟩
  have hk : ∀ a, ContDiff ℝ 1 fun z : Coeff × (Param × ℝ) => kernelCoeff i z.2.2 a := fun a => by
    simp only [kernelCoeff]
    split_ifs
    · exact contDiff_const
    · exact contDiff_snd.comp contDiff_snd
  have h1 := fun v => contDiffOn_dirDeriv_height hh hO hW v
  have h2 := fun a v => step (fun x => dirDeriv (height h W x) (sliceDir a)) v (h1 _)
  have h3 := fun a b v =>
    step (fun x => dirDeriv (dirDeriv (height h W x) (sliceDir a)) (sliceDir b)) v (h2 a _)
  exact (contDiffOn_pi.2 fun k => pull (h1 _)).prodMk
    ((contDiffOn_pi.2 fun k => ContDiffOn.sum fun a _ => (hk a).contDiffOn.mul (pull (h2 a
        _))).prodMk
      (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ContDiffOn.sum fun c _ =>
        (((hk a).mul (hk b)).mul (hk c)).contDiffOn.mul (pull (h3 a b _))))

/-- **Five equations in four unknowns**: for almost every perturbation, at every critical point of
a slice every direction in the kernel of the Hessian has nonzero third derivative. -/
theorem ae_forall_cubic_ne_zero [MeasurableSpace Coeff] [BorelSpace Coeff] (μ : Measure Coeff)
    [μ.IsAddHaarMeasure] (hh : ContDiff ℝ ∞ h) (hO : IsOpen O) (hW : ContDiffOn ℝ ∞ W O)
    (himm : ∀ q ∈ O, LinearIndependent ℝ fun k => dirDeriv W (sliceDir k) q) (i : Fin 2) :
    ∀ᵐ a ∂μ, ∀ q ∈ O, ∀ m : ℝ, cubicJet i (height h W a) (q, m) ≠ 0 := by
  have hΩ : IsOpen {z : Coeff × (Param × ℝ) | z.2.1 ∈ O} :=
    hO.preimage (continuous_fst.comp continuous_snd)
  have hg := contDiffOn_cubicJet_height hh hO hW i
  have key := ParamTransversality.ae_ne_zero μ (X := Param × ℝ) hΩ hg
    (by simp [finrank_prod]) fun z hz _ c => by
      obtain ⟨δ, hδ⟩ := exists_cubicJet_perturbation hO hW i hz (himm _ hz) c
      refine ⟨δ, fderiv_apply_inl ((hg.differentiableOn one_ne_zero).differentiableAt
        (hΩ.mem_nhds hz)) fun s => ?_⟩
      simp only [height_add_smul, ← hδ]
      exact cubicJet_add_smul hO (contDiffOn_height_slice hh hW _)
        (contDiffOn_perturbation_comp hW δ) s i hz
  filter_upwards [key] with a ha q hq m
  exact ha (q, m) hq

end HandleCalculus.Gamma4
