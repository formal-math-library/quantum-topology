/-
For a generic perturbation two critical points of one slice share a value only at isolated
instants, and both are then non-degenerate.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.GenericCubic

/-!
# Equal-valued pairs of critical points

Two critical points of one slice with one value are five equations in five unknowns, so for a
generic perturbation they form a discrete set; adding a kernel direction at the first gives seven
equations in six unknowns, so there is none with a degenerate first point.

## Main results

* `HandleCalculus.Gamma4.ae_forall_pair_isolated`
* `HandleCalculus.Gamma4.ae_forall_pair_nondegenerate`
* `HandleCalculus.Gamma4.exists_generic_perturbation_pairs`
-/

noncomputable section

open Set Module MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

/-- A time together with two chart points. -/
abbrev PairParam := ℝ × (Fin 2 → EuclideanSpace ℝ (Fin 2))

/-- The `k`-th point of a pair, with the time. -/
def pairPoint (k : Fin 2) : PairParam →L[ℝ] Param :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- The difference of the values and the slice differentials of two functions. -/
def pairJet (f : Fin 2 → Param → ℝ) (q : PairParam) : ℝ × (Fin 2 → Fin 2 → ℝ) :=
  (f 0 (pairPoint 0 q) - f 1 (pairPoint 1 q),
    fun k i => dirDeriv (f k) (sliceDir i) (pairPoint k q))

/-- The pair equations together with the Hessian of the first function on a direction. -/
def pairKernelJet (j : Fin 2) (f : Fin 2 → Param → ℝ) (z : PairParam × ℝ) :
    (ℝ × (Fin 2 → Fin 2 → ℝ)) × (Fin 2 → ℝ) :=
  (pairJet f z.1, (cubicJet j (f 0) (pairPoint 0 z.1, z.2)).2.1)

variable {h : Space → ℝ} {W : Fin 2 → Param → Space} {O : Fin 2 → Set Param}

/-- The pair equations depend affinely on added functions. -/
theorem pairJet_add_smul (hO : ∀ k, IsOpen (O k)) {f g : Fin 2 → Param → ℝ}
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (O k)) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (O k)) (s : ℝ)
    {q : PairParam} (hq : ∀ k, pairPoint k q ∈ O k) :
    pairJet (fun k y => f k y + s • g k y) q = pairJet f q + s • pairJet g q := by
  refine Prod.ext ?_ (funext fun k => funext fun i => ?_)
  · simp [pairJet]
    ring
  · exact dirDeriv_add_smul (hO k) ((hf k).differentiableOn (by simp))
      ((hg k).differentiableOn (by simp)) s _ (hq k)

/-- The equations with a kernel direction depend affinely on added functions. -/
theorem pairKernelJet_add_smul (hO : ∀ k, IsOpen (O k)) {f g : Fin 2 → Param → ℝ}
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (O k)) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (O k)) (s : ℝ)
    (j : Fin 2) {z : PairParam × ℝ} (hz : ∀ k, pairPoint k z.1 ∈ O k) :
    pairKernelJet j (fun k y => f k y + s • g k y) z =
      pairKernelJet j f z + s • pairKernelJet j g z := by
  refine Prod.ext (pairJet_add_smul hO hf hg s hz) ?_
  have e := cubicJet_add_smul (hO 0) (hf 0) (hg 0) s j (q := (pairPoint 0 z.1, z.2)) (hz 0)
  exact congrArg (fun c => c.2.1) e

/-- At two different immersed points the equations with a kernel direction of perturbing
functions fill everything. -/
theorem exists_pairKernelJet_perturbation (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k)) (j : Fin 2) {z : PairParam × ℝ}
    (hz : ∀ k, pairPoint k z.1 ∈ O k)
    (himm : ∀ k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) (pairPoint k z.1))
    (hne : W 0 (pairPoint 0 z.1) ≠ W 1 (pairPoint 1 z.1))
    (c : (ℝ × (Fin 2 → Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
    ∃ a : Coeff, pairKernelJet j (fun k y => perturbation a (W k y)) z = c := by
  set q := z.1
  obtain ⟨a₀, ha₀⟩ := exists_cubicJet_perturbation (hO 0) (hW 0) j (q := (pairPoint 0 q, z.2))
    (hz 0) (himm 0) (c.1.2 0, c.2, 0)
  set p : Fin 2 → Space := fun k => W k (pairPoint k q)
  let ℓ : Space →L[ℝ] ℝ := innerSL ℝ (p 1 - p 0)
  set l₁ : ℝ := -ℓ (p 0) + ℓ (p 1)
  have hl₁ : l₁ ≠ 0 := by
    simp only [l₁, ℓ, innerSL_apply_apply, neg_add_eq_sub, ← inner_sub_right]
    exact inner_self_ne_zero.2 (sub_ne_zero.2 (Ne.symm hne))
  set J₀ := pairJet (fun k y => perturbation a₀ (W k y)) q
  set α := (J₀.1 - c.1.1) / l₁ ^ 3
  let e : Fin 2 → Space := fun i => dirDeriv (W 1) (sliceDir i) (pairPoint 1 q)
  let B : (Fin 2 → ℝ) →ₗ[ℝ] Space := Fintype.linearCombination ℝ e
  obtain ⟨A, hA⟩ := B.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Fintype.linearIndependent_iff'ₛ.1 (himm 1)))
  let want : Fin 2 → ℝ := fun i => (c.1.2 1 i - J₀.2 1 i - 3 * l₁ ^ 2 * ℓ (e i) * α) / l₁ ^ 3
  let L : Space →L[ℝ] ℝ := ((Fintype.linearCombination ℝ want).comp A).toContinuousLinearMap
  have hL : ∀ i, L (e i) = want i := fun i => by
    have := DFunLike.congr_fun hA (Pi.single i 1)
    simp only [B, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at this
    simp [L, this, Fintype.linearCombination_apply_single]
  obtain ⟨a₁, ha₁⟩ := exists_perturbation_eq_prod
    ![-ℓ (p 0), -ℓ (p 0), -ℓ (p 0), α - L (p 1), 1] ![ℓ, ℓ, ℓ, L, 0]
  have ha₁' : ∀ x, perturbation a₁ x = (-ℓ (p 0) + ℓ x) * ((-ℓ (p 0) + ℓ x) *
      ((-ℓ (p 0) + ℓ x) * (α - L (p 1) + L x))) := fun x => by
    simp [ha₁, Fin.prod_univ_five]
    ring
  -- derivatives of the correcting function on either piece
  have hd : ∀ k, ∀ y ∈ O k, ∀ v, dirDeriv (fun y => perturbation a₁ (W k y)) v y =
      (-ℓ (p 0) + ℓ (W k y)) * ((-ℓ (p 0) + ℓ (W k y)) * (3 * ℓ (dirDeriv (W k) v y) *
        (α - L (p 1) + L (W k y)) + (-ℓ (p 0) + ℓ (W k y)) * L (dirDeriv (W k) v y))) := by
    intro k y hy v
    have hw := (((hW k).differentiableOn (by simp)).differentiableAt
      ((hO k).mem_nhds hy)).hasFDerivAt
    have h1 := (ℓ.hasFDerivAt.comp y hw).const_add (-ℓ (p 0))
    have h4 := (L.hasFDerivAt.comp y hw).const_add (α - L (p 1))
    have h := h1.fun_mul (h1.fun_mul (h1.fun_mul h4))
    simp only [Function.comp_apply] at h
    simp only [ha₁', dirDeriv, h.fderiv]
    simp
    ring
  refine ⟨a₀ + (1 : ℝ) • a₁, ?_⟩
  have hfun : (fun k y => perturbation (a₀ + (1 : ℝ) • a₁) (W k y)) =
      fun k y => perturbation a₀ (W k y) + (1 : ℝ) • perturbation a₁ (W k y) := by
    funext k y
    simp [perturbation_add]
  rw [hfun, pairKernelJet_add_smul hO (fun k => contDiffOn_perturbation_comp (hW k) a₀)
    (fun k => contDiffOn_perturbation_comp (hW k) a₁) 1 j hz, one_smul]
  refine Prod.ext (Prod.ext ?_ (funext fun k => funext fun i => ?_)) (funext fun k => ?_)
  · change J₀.1 + (perturbation a₁ (p 0) - perturbation a₁ (p 1)) = c.1.1
    rw [ha₁', ha₁', show -ℓ (p 0) + ℓ (p 1) = l₁ from rfl]
    simp only [neg_add_cancel, zero_mul, zero_sub, sub_add_cancel, α]
    field_simp
    ring
  · change J₀.2 k i + dirDeriv (fun y => perturbation a₁ (W k y)) (sliceDir i) (pairPoint k q) = _
    rw [hd k _ (hz k)]
    fin_cases k
    · have := congrFun (congrArg Prod.fst ha₀) i
      change J₀.2 0 i = c.1.2 0 i at this
      simpa [p] using this
    · change J₀.2 1 i + (-ℓ (p 0) + ℓ (p 1)) * ((-ℓ (p 0) + ℓ (p 1)) * (3 * ℓ (e i) *
        (α - L (p 1) + L (p 1)) + (-ℓ (p 0) + ℓ (p 1)) * L (e i))) = c.1.2 1 i
      rw [show -ℓ (p 0) + ℓ (p 1) = l₁ from rfl, hL]
      simp only [want]
      field_simp
      ring
  · have hz2 : ∀ a, dirDeriv (dirDeriv (fun y => perturbation a₁ (W 0 y)) (sliceDir a))
        (sliceDir k) (pairPoint 0 q) = 0 := fun a => by
      have hℓ : ContDiffOn ℝ ∞ (fun y => -ℓ (p 0) + ℓ (W 0 y)) (O 0) :=
        contDiffOn_const.add (ℓ.contDiff.comp_contDiffOn (hW 0))
      have hrest : ContDiffOn ℝ ∞ (fun y => (-ℓ (p 0) + ℓ (W 0 y)) *
          (3 * ℓ (dirDeriv (W 0) (sliceDir a) y) * (α - L (p 1) + L (W 0 y)) +
            (-ℓ (p 0) + ℓ (W 0 y)) * L (dirDeriv (W 0) (sliceDir a) y))) (O 0) :=
        hℓ.mul (((contDiffOn_const.mul (ℓ.contDiff.comp_contDiffOn (contDiffOn_dirDeriv (n := ⊤)
          (m := ⊤) (hO 0) (hW 0) (by simp) _))).mul (contDiffOn_const.add
            (L.contDiff.comp_contDiffOn (hW 0)))).add (hℓ.mul (L.contDiff.comp_contDiffOn
              (contDiffOn_dirDeriv (n := ⊤) (m := ⊤) (hO 0) (hW 0) (by simp) _))))
      have he := congrArg (fun T : Param →L[ℝ] ℝ => T (sliceDir k)) (Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem ((hO 0).mem_nhds (hz 0)) fun y hy => hd 0 y hy (sliceDir a)))
      rw [dirDeriv, he]
      rw [show (fderiv ℝ _ (pairPoint 0 q)) (sliceDir k) = _ from dirDeriv_mul (hO 0)
        (hℓ.differentiableOn (by simp)) (hrest.differentiableOn (by simp)) (sliceDir k) (hz 0)]
      simp [p]
    have h := congrFun (congrArg (fun c => c.2.1) ha₀) k
    simp only [pairKernelJet, cubicJet, Prod.snd_add, Pi.add_apply] at h ⊢
    rw [h]
    simp only [q] at hz2
    simp [hz2]

/-- The equations with a kernel direction are smooth. -/
theorem contDiffOn_pairKernelJet_height (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k)) (j : Fin 2) :
    ContDiffOn ℝ 1 (fun z : Coeff × (PairParam × ℝ) =>
      pairKernelJet j (fun k => height h (W k) z.1) z.2) {z | ∀ k, pairPoint k z.2.1 ∈ O k} := by
  have hmap : ∀ k, ContDiff ℝ 1 fun z : Coeff × (PairParam × ℝ) => (z.1, pairPoint k z.2.1) :=
    fun k => contDiff_fst.prodMk ((pairPoint k).contDiff.comp (contDiff_fst.comp contDiff_snd))
  refine (ContDiffOn.prodMk (ContDiffOn.sub ?_ ?_)
    (contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun i => ?_)).prodMk ?_
  · exact ((contDiffOn_height hh (hW 0)).of_le (by simp)).comp (hmap 0).contDiffOn
      fun z hz => ⟨mem_univ _, hz 0⟩
  · exact ((contDiffOn_height hh (hW 1)).of_le (by simp)).comp (hmap 1).contDiffOn
      fun z hz => ⟨mem_univ _, hz 1⟩
  · exact ((contDiffOn_dirDeriv_height hh (hO k) (hW k) _).of_le (by simp)).comp
      (hmap k).contDiffOn fun z hz => ⟨mem_univ _, hz k⟩
  · have h0 : ContDiffOn ℝ 1 (fun z : Coeff × (PairParam × ℝ) =>
        cubicJet j (height h (W 0) z.1) (pairPoint 0 z.2.1, z.2.2))
        {z | ∀ k, pairPoint k z.2.1 ∈ O k} := (contDiffOn_cubicJet_height hh (hO 0) (hW 0) j).comp
      (f := fun z : Coeff × (PairParam × ℝ) => (z.1, (pairPoint 0 z.2.1, z.2.2)))
      (contDiff_fst.prodMk (((pairPoint 0).contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffOn fun z hz => hz 0
    exact contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn h0)

/-- Pairs at different points form an open set. -/
theorem isOpen_pairs (hO : ∀ k, IsOpen (O k)) (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k)) :
    IsOpen {q : PairParam | (∀ k, pairPoint k q ∈ O k) ∧
      W 0 (pairPoint 0 q) ≠ W 1 (pairPoint 1 q)} := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨hq, hne⟩ => ?_
  have hc := fun k => ((hW k).continuousOn.continuousAt ((hO k).mem_nhds (hq k))).comp (x := q)
    (pairPoint k).continuous.continuousAt
  filter_upwards [eventually_all.2 fun k =>
    (pairPoint k).continuous.continuousAt.preimage_mem_nhds ((hO k).mem_nhds (hq k)),
    ((hc 0).prodMk (hc 1)).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
      with q' h1 h2 using ⟨h1, h2⟩

/-- The equations of a pair and their derivative in the coefficients. -/
theorem exists_fderiv_pairKernelJet (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k))
    (himm : ∀ k, ∀ q ∈ O k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) q)
    (j : Fin 2) {z : Coeff × (PairParam × ℝ)} (hz : ∀ k, pairPoint k z.2.1 ∈ O k)
    (hne : W 0 (pairPoint 0 z.2.1) ≠ W 1 (pairPoint 1 z.2.1))
    (c : (ℝ × (Fin 2 → Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
    ∃ δ, fderiv ℝ (fun z : Coeff × (PairParam × ℝ) =>
      pairKernelJet j (fun k => height h (W k) z.1) z.2) z (δ, 0) = c := by
  obtain ⟨δ, hδ⟩ := exists_pairKernelJet_perturbation hO hW j hz (fun k => himm k _ (hz k)) hne c
  have hΩ : IsOpen {z : Coeff × (PairParam × ℝ) | ∀ k, pairPoint k z.2.1 ∈ O k} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      (hO k).preimage ((pairPoint k).continuous.comp (continuous_fst.comp continuous_snd))
  refine ⟨δ, fderiv_apply_inl (((contDiffOn_pairKernelJet_height hh hO hW j).differentiableOn
    one_ne_zero).differentiableAt (hΩ.mem_nhds hz)) fun s => ?_⟩
  simp only [height_add_smul, ← hδ]
  exact pairKernelJet_add_smul hO (fun k => contDiffOn_height_slice hh (hW k) _)
    (fun k => contDiffOn_perturbation_comp (hW k) δ) s j hz

/-- **Seven equations in six unknowns**: for almost every perturbation the first point of an
equal-valued pair of critical points has a Hessian without kernel. -/
theorem ae_forall_pair_nondegenerate [MeasurableSpace Coeff] [BorelSpace Coeff]
    (μ : Measure Coeff) [μ.IsAddHaarMeasure] (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k))
    (himm : ∀ k, ∀ q ∈ O k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) q)
    (j : Fin 2) :
    ∀ᵐ a ∂μ, ∀ q : PairParam, (∀ k, pairPoint k q ∈ O k) →
      W 0 (pairPoint 0 q) ≠ W 1 (pairPoint 1 q) → pairJet (fun k => height h (W k) a) q = 0 →
      ∀ m : ℝ, (cubicJet j (height h (W 0) a) (pairPoint 0 q, m)).2.1 ≠ 0 := by
  have hΩ : IsOpen {z : Coeff × (PairParam × ℝ) | (∀ k, pairPoint k z.2.1 ∈ O k) ∧
      W 0 (pairPoint 0 z.2.1) ≠ W 1 (pairPoint 1 z.2.1)} :=
    (isOpen_pairs hO hW).preimage (continuous_fst.comp continuous_snd)
  have key := ParamTransversality.ae_ne_zero μ (X := PairParam × ℝ) hΩ
    ((contDiffOn_pairKernelJet_height hh hO hW j).mono fun z hz => hz.1)
    (by simp [finrank_prod, finrank_pi_fintype]) fun z hz _ c => by
      obtain ⟨δ, hδ⟩ := exists_fderiv_pairKernelJet hh hO hW himm j hz.1 hz.2 c
      exact ⟨δ, hδ⟩
  filter_upwards [key] with a ha q hq hne h0 m hm
  exact ha (q, m) ⟨hq, hne⟩ (Prod.ext h0 hm)

/-- **Five equations in five unknowns**: for almost every perturbation equal-valued pairs of
critical points are isolated. -/
theorem ae_forall_pair_isolated [MeasurableSpace Coeff] [BorelSpace Coeff]
    (μ : Measure Coeff) [μ.IsAddHaarMeasure] (hh : ContDiff ℝ ∞ h) (hO : ∀ k, IsOpen (O k))
    (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (O k))
    (himm : ∀ k, ∀ q ∈ O k, LinearIndependent ℝ fun i => dirDeriv (W k) (sliceDir i) q) :
    ∀ᵐ a ∂μ, ∀ q : PairParam, (∀ k, pairPoint k q ∈ O k) →
      W 0 (pairPoint 0 q) ≠ W 1 (pairPoint 1 q) → pairJet (fun k => height h (W k) a) q = 0 →
      ∀ᶠ q' in 𝓝[≠] q, pairJet (fun k => height h (W k) a) q' ≠ 0 := by
  have hΩ : IsOpen {z : Coeff × PairParam | (∀ k, pairPoint k z.2 ∈ O k) ∧
      W 0 (pairPoint 0 z.2) ≠ W 1 (pairPoint 1 z.2)} :=
    (isOpen_pairs hO hW).preimage continuous_snd
  let g : Coeff × PairParam → ℝ × (Fin 2 → Fin 2 → ℝ) := fun z =>
    pairJet (fun k => height h (W k) z.1) z.2
  let ι : Coeff × PairParam → Coeff × (PairParam × ℝ) := fun z => (z.1, (z.2, (0 : ℝ)))
  have hι : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hg : ContDiffOn ℝ 1 g {z : Coeff × PairParam | (∀ k, pairPoint k z.2 ∈ O k) ∧
      W 0 (pairPoint 0 z.2) ≠ W 1 (pairPoint 1 z.2)} :=
    contDiff_fst.comp_contDiffOn ((contDiffOn_pairKernelJet_height hh hO hW 0).comp
      (hι.of_le (by simp)).contDiffOn fun z hz => hz.1)
  have key := ParamTransversality.ae_injective_fderiv_inr μ (X := PairParam) hΩ hg
    (by simp [finrank_prod, finrank_pi_fintype]) fun z hz _ c => by
      obtain ⟨δ, hδ⟩ := exists_fderiv_pairKernelJet hh hO hW himm 0 (z := ι z) hz.1 hz.2 (c, 0)
      refine ⟨δ, ?_⟩
      have h1 := ((contDiffOn_pairKernelJet_height hh hO hW 0).differentiableOn one_ne_zero)
        |>.differentiableAt (x := ι z) (IsOpen.mem_nhds (by
          simp only [ofPred_forall]
          exact isOpen_iInter_of_finite fun k => (hO k).preimage
            ((pairPoint k).continuous.comp (continuous_fst.comp continuous_snd))) hz.1)
      have h2 := ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp (ι z) h1.hasFDerivAt).comp z
        (hι.differentiable (by simp) z).hasFDerivAt
      rw [ContinuousLinearMap.comp_apply, show fderiv ℝ g z = _ from h2.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [show fderiv ℝ ι z = (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ _ _).prod 0) from
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : ℝ) z))).fderiv]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.zero_apply]
      exact congrArg Prod.fst hδ
  filter_upwards [key] with a ha q hq hne h0
  have hmem : (a, q) ∈ {z : Coeff × PairParam | (∀ k, pairPoint k z.2 ∈ O k) ∧
      W 0 (pairPoint 0 z.2) ≠ W 1 (pairPoint 1 z.2)} := ⟨hq, hne⟩
  have hd := ((hg.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hmem)).hasFDerivAt
    |>.comp q ((hasFDerivAt_const a q).prodMk (hasFDerivAt_id q))
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
    ((fderiv ℝ g (a, q)).comp (ContinuousLinearMap.inr ℝ Coeff PairParam)).toLinearMap
    (LinearMap.ker_eq_bot.2 (ha q hmem h0))
  refine hd.eventually_ne ⟨K, ?_⟩
  convert hK using 1
  ext v <;> rfl

/-- An arbitrarily small perturbation is generic in all these senses at once. -/
theorem exists_generic_perturbation_pairs {ι : Type*} [Countable ι] (hh : ContDiff ℝ ∞ h)
    {W : ι → Param → Space} {O : ι → Set Param} (hO : ∀ i, IsOpen (O i))
    (hW : ∀ i, ContDiffOn ℝ ∞ (W i) (O i))
    (himm : ∀ i, ∀ q ∈ O i, LinearIndependent ℝ fun j => dirDeriv (W i) (sliceDir j) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Coeff, ‖a‖ < ε ∧
      (∀ i, ∀ q ∈ O i, (∀ j, dirDeriv (height h (W i) a) (sliceDir j) q = 0) →
        ∃ j l, dirDeriv (dirDeriv (height h (W i) a) (sliceDir j)) (sliceDir l) q ≠ 0) ∧
      (∀ i, ∀ j, ∀ q ∈ O i, ∀ m : ℝ, cubicJet j (height h (W i) a) (q, m) ≠ 0) ∧
      (∀ (i : Fin 3 → ι) (q : TripleParam), (∀ k, triplePoint k q ∈ O (i k)) →
        Function.Injective (fun k => W (i k) (triplePoint k q)) →
        (∀ k j, dirDeriv (height h (W (i k)) a) (sliceDir j) (triplePoint k q) = 0) →
        ∃ k, height h (W (i k)) a (triplePoint k q) ≠
          height h (W (i 0)) a (triplePoint 0 q)) ∧
      ∀ (i : Fin 2 → ι) (q : PairParam), (∀ k, pairPoint k q ∈ O (i k)) →
        W (i 0) (pairPoint 0 q) ≠ W (i 1) (pairPoint 1 q) →
        pairJet (fun k => height h (W (i k)) a) q = 0 →
        (∀ᶠ q' in 𝓝[≠] q, pairJet (fun k => height h (W (i k)) a) q' ≠ 0) ∧
          ∀ j, ∀ m : ℝ, (cubicJet j (height h (W (i 0)) a) (pairPoint 0 q, m)).2.1 ≠ 0 := by
  have h1 := ae_all_iff.2 fun i => ae_forall_critical_hessian_ne_zero (volume : Measure Coeff)
    hh (hO i) (hW i) (himm i)
  have h2 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_forall_cubic_ne_zero
    (volume : Measure Coeff) hh (hO i) (hW i) (himm i) j
  have h3 := ae_all_iff.2 fun i : Fin 3 → ι => ae_forall_not_three_critical
    (volume : Measure Coeff) hh (fun k => hO (i k)) (fun k => hW (i k)) fun k => himm (i k)
  have h4 := ae_all_iff.2 fun i : Fin 2 → ι => ae_forall_pair_isolated
    (volume : Measure Coeff) hh (fun k => hO (i k)) (fun k => hW (i k)) fun k => himm (i k)
  have h5 := ae_all_iff.2 fun i : Fin 2 → ι => ae_all_iff.2 fun j => ae_forall_pair_nondegenerate
    (volume : Measure Coeff) hh (fun k => hO (i k)) (fun k => hW (i k)) (fun k => himm (i k)) j
  have hd := Measure.dense_of_ae (h1.and (h2.and (h3.and (h4.and h5))))
  obtain ⟨a, ⟨g1, g2, g3, g4, g5⟩, hball⟩ := hd.exists_mem_open Metric.isOpen_ball
    ⟨(0 : Coeff), Metric.mem_ball_self hε⟩
  exact ⟨a, mem_ball_zero_iff.1 hball, g1, g2, g3,
    fun i q hq hne h0 => ⟨g4 i q hq hne h0, fun j => g5 i j q hq hne h0⟩⟩

end HandleCalculus.Gamma4

end
