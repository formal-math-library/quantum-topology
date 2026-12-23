/-
The product of a torus with handles and the circle.
-/
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MarkedTorus
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tori with handles times the circle

A torus with handles times the circle is cut along a torus and put into the closure of a knot.  The
closed curve of the product crosses this torus an even number of times.

## Main results

* `InstantonKnot.IsHandledTorus.exists_marked`: the product as a marked manifold.
-/

open Set Topology Function Filter GaugeAnalysis
open scoped Manifold ContDiff Real
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The collapse is a smooth map of the circle. -/
theorem exists_circleCollapse {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ c : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ c ∧ ∀ z, (c z : ℂ) = collapse δ z := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => collapse δ (z : ℂ) := fun z =>
    (contDiffAt_collapse h0 h1 (Circle.norm_coe z)).contMDiffAt.comp z (contMDiff_coe_sphere z)
  exact ⟨fun z => ⟨collapse δ z, mem_sphere_zero_iff_norm.2 (norm_collapse h0 h1 z.norm_coe)⟩,
    h.codRestrict_sphere _, fun _ => rfl⟩

/-- The height is the real part after a quarter turn. -/
theorem re_exp_mul_inv (z : Circle) :
    ((Circle.exp (π / 2) * z⁻¹ : Circle) : ℂ).re = (z : ℂ).im := by
  have h : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  simp [h]

/-- Where a curve of the circle passes `1`, it has the speed of its angle. -/
theorem hasDerivAt_circleExp_comp {u : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt u v t)
    (h1 : Circle.exp (u t) = 1) :
    HasDerivAt (fun s => (Circle.exp (u s) : ℂ)) (v * Complex.I) t := by
  simp only [Circle.coe_exp]
  have h2 : Complex.exp (u t * Complex.I) = 1 := by rw [← Circle.coe_exp, h1, Circle.coe_one]
  simpa only [h2, one_mul] using (h.ofReal_comp.mul_const Complex.I).cexp

/-- Where a curve of the plane passes `1`, the imaginary part of its collapse has its speed. -/
theorem hasDerivAt_im_collapse {δ t : ℝ} (h0 : 0 < δ) {γ : ℝ → ℂ} {v : ℂ} (h1 : γ t = 1)
    (h : HasDerivAt γ v t) : HasDerivAt (fun s => (collapse δ (γ s)).im) v.im t := by
  have h2 := hasFDerivAt_im_collapse h0
  rw [← h1] at h2
  exact h2.comp_hasDerivAt t h

/-- There is a smooth map of the circle that is `-1` up to the height `1 / 2` and passes `1` with
speed at `i` only. -/
theorem exists_labelMap : ∃ g : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ g ∧
    (∀ z, (g z : ℂ) = collapse (1 / 2) (Circle.exp (π / 2) * z⁻¹ : Circle)) ∧
    (∀ z : Circle, (z : ℂ).im ≤ 1 / 2 → g z = Circle.exp π) ∧
    (∀ z, g z = 1 ↔ z = Circle.exp (π / 2)) ∧ ∀ t, g (Circle.exp t) = 1 →
      ∃ v : ℂ, v.im ≠ 0 ∧ HasDerivAt (fun s => (g (Circle.exp s) : ℂ)) v t := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨c, hc, hcz⟩ := exists_circleCollapse h0 h1
  have hg1 : ∀ z : Circle, c (Circle.exp (π / 2) * z⁻¹) = 1 ↔ z = Circle.exp (π / 2) := fun z => by
    rw [← Circle.coe_eq_one, hcz, collapse_eq_one_iff h0 h1 (Circle.norm_coe _), Circle.coe_eq_one,
      mul_inv_eq_one, eq_comm]
  refine ⟨fun z => c (Circle.exp (π / 2) * z⁻¹), hc.comp (contMDiff_const.mul contMDiff_id.inv),
    fun _ => hcz _, fun z hz => Circle.ext ?_, hg1, fun t ht => ?_⟩
  · rw [hcz, collapse_of_re_le h0 (by rw [re_exp_mul_inv]; linarith), Circle.coe_exp,
      Complex.exp_pi_mul_I]
  have h2 : Circle.exp (π / 2 - t) = 1 := by rw [Circle.exp_sub, (hg1 _).1 ht, div_self']
  have h3 := hasDerivAt_circleExp_comp ((hasDerivAt_id t).const_sub (π / 2)) h2
  have h4 := ((contDiffAt_collapse h0 h1 (Circle.norm_coe _)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h3
  refine ⟨_, ?_, h4.congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
  · exact ((hasDerivAt_im_collapse h0 (by simp [h2]) h3).unique
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4)).symm.trans_ne (by simp)
  · exact (hcz _).trans (by rw [comp_apply, id_eq, Circle.exp_sub, div_eq_mul_inv (Circle.exp _)])

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {h : ℕ}
  {N : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- The graph of a map of the circle is a label beside a torus with handles. -/
theorem IsHandledTorus.isLabel (hJ : IsHandledTorus h N J) {g : Circle → Circle}
    (hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g) (hN : ∀ z, (g z, z) ∉ N) {P : Set F} {e : F → ℂ}
    (hP : ∀ z, J (g z, z) ∉ P) (he : ∀ t, e (J (g (Circle.exp t), Circle.exp t)) = 1 →
      deriv (fun s => (e (J (g (Circle.exp s), Circle.exp s))).im) t ≠ 0) :
    IsLabel P e fun z => (J (g z, z), 1 / 2) := by
  have h1 : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ fun z => (g z, z) := hg.prodMk contMDiff_id
  have h2 : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => J (g z, z) := fun z =>
    ContMDiffAt.comp (g := J) (f := fun z => (g z, z)) z
      (hJ.isLocalDiffeomorphAt _ (hN z)).contMDiffAt (h1 z)
  refine ⟨h2.prodMk contMDiff_const, fun z w hzw => ?_, fun t ht => ?_, hP,
    fun _ => by norm_num, he⟩
  · exact congrArg Prod.snd (hJ.injOn (hN z) (hN w) (congrArg Prod.fst hzw))
  · have h3 := Manifold.isLocalDiffeomorph_circleExp (n := ∞)
    have h4 : ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : Circle → M},
        ContMDiff (𝓡 1) I ∞ f → MDifferentiableAt 𝓘(ℝ, ℝ) I (f ∘ Circle.exp) t := fun hf =>
      (hf.comp h3.contMDiff).mdifferentiableAt (by simp)
    have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (J ∘ (fun z => (g z, z)) ∘ Circle.exp) t (1 : ℝ) = 0 :=
      congrArg Prod.fst ((DFunLike.congr_fun (mfderiv_prodMk (h4 h2)
        (mdifferentiableAt_const (c := (1 / 2 : ℝ)))) (1 : ℝ)).symm.trans ht)
    have h6 := hJ.isLocalDiffeomorphAt _ (hN (Circle.exp t))
    have h7 := (h6.bijective_mfderiv (by simp)).injective ((mfderiv_comp_apply t
      (h6.contMDiffAt.mdifferentiableAt (by simp)) (h4 h1) (1 : ℝ)).symm.trans
        (h5.trans (map_zero _).symm))
    have h8 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = 0 := congrArg Prod.snd
      ((DFunLike.congr_fun (mfderiv_prodMk (h4 hg) (h4 contMDiff_id)) (1 : ℝ)).symm.trans h7)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (((h3 t).bijective_mfderiv (by simp)).injective
      (h8.trans (map_zero _).symm))

/-- The collapse of a coordinate `f` of the torus has a regular circle as fibre over `1`. -/
theorem IsHandledTorus.isConnected_fibre (hJ : IsHandledTorus h N J) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) {f : Circle × Circle → Circle} (hN : ∀ x ∈ N, (f x : ℂ).re < 0)
    {σ : Circle × Circle → Circle × Circle}
    (hσ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ) (hfσ : ∀ z w, f (σ (z, w)) = w)
    (hσf : ∀ x, ∃ z, σ (z, f x) = x) {e : F → ℂ} (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (heJ : ∀ x ∉ N, e (J x) = collapse δ (f x)) (he1 : ∀ y ∉ J '' Nᶜ, e y = -1) :
    IsConnected {p | e p = 1} ∧ ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0 := by
  have hσN : ∀ z w : Circle, 0 < (w : ℂ).re → σ (z, w) ∉ N := fun z w hw hx =>
    (hN _ hx).not_gt ((hfσ z w).symm ▸ hw)
  have hσJ : ∀ z w : Circle, 0 < (w : ℂ).re →
      ContMDiffAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (J ∘ σ) (z, w) := fun z w hw =>
    (hJ.isLocalDiffeomorphAt _ (hσN z w hw)).contMDiffAt.comp _ (hσ _)
  have h2 : {p | e p = 1} = range fun z => J (σ (z, 1)) := by
    refine Subset.antisymm (fun p hp => ?_) (range_subset_iff.2 fun z => ?_)
    · obtain ⟨x, hx, rfl⟩ : p ∈ J '' Nᶜ := by
        by_contra h3
        have h4 : (1 : ℂ) = -1 := hp.symm.trans (he1 p h3)
        norm_num at h4
      obtain ⟨z, hz⟩ := hσf x
      have h4 : f x = 1 := Circle.coe_eq_one.1
        ((collapse_eq_one_iff h0 h1 (Circle.norm_coe _)).1 ((heJ x hx).symm.trans hp))
      exact ⟨z, by rw [← hz, h4]⟩
    · show e (J (σ (z, 1))) = 1
      rw [heJ _ (hσN z 1 (by simp)), hfσ, Circle.coe_one, collapse_one h0]
  refine ⟨h2 ▸ isConnected_range (continuous_iff_continuousAt.2 fun z =>
    (hσJ z 1 (by simp)).continuousAt.comp (f := fun z => (z, (1 : Circle))) (by fun_prop)),
    fun p hp => ?_⟩
  -- along the circles of the coordinate the angle grows
  obtain ⟨z, hz⟩ := h2.subset hp
  let γ : ℝ → F := fun s => J (σ (z, Circle.exp s))
  replace hz : γ 0 = p := by simpa [γ] using hz
  have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), collapse δ (Circle.exp s) = e (γ s) := by
    have h5 : ContinuousAt (fun s : ℝ => (Circle.exp s : ℂ).re) 0 := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt h5 (by simp : (0 : ℝ) < _)] with s hs
    rw [heJ _ (hσN z _ hs), hfσ]
  have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ 0 :=
    ((hσJ z (Circle.exp 0) (by simp)).comp (f := fun s => (z, Circle.exp s)) (0 : ℝ)
      (contMDiffAt_const.prodMk
        (Manifold.isLocalDiffeomorph_circleExp.contMDiff 0))).mdifferentiableAt (by simp)
  have h6 := (hasDerivAt_im_collapse h0 (by simp)
    (hasDerivAt_circleExp_comp (hasDerivAt_id 0) Circle.exp_zero)).congr_of_eventuallyEq
      (h4.mono fun s hs => (congrArg Complex.im hs).symm)
  intro h3
  rw [← hz] at h3
  have h7 := (he.mdifferentiableAt (x := γ 0) (by simp)).hasMFDerivAt.comp 0 h5.hasMFDerivAt
  rw [h3, ContinuousLinearMap.zero_comp] at h7
  have h8 : HasFDerivAt (e ∘ γ) (0 : ℝ →L[ℝ] ℂ) 0 := h7.hasFDerivAt
  have h9 := h6.unique (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h8.hasDerivAt)
  simp at h9

variable [IsManifold (𝓡 2) ∞ F]

/-- The collapse of a coordinate of the torus extends over the handles. -/
theorem IsHandledTorus.exists_extend_collapse (hJ : IsHandledTorus h N J) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) {f : Circle × Circle → Circle} (hf : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ f)
    (hN : ∀ x ∈ N, (f x : ℂ).re < 0) :
    ∃ e : F → Circle, ContMDiff (𝓡 2) (𝓡 1) ∞ e ∧ (∀ x ∉ N, (e (J x) : ℂ) = collapse δ (f x)) ∧
      ∀ y ∉ J '' Nᶜ, (e y : ℂ) = -1 := by
  obtain ⟨c, hc, hcz⟩ := exists_circleCollapse h0 h1
  obtain ⟨e, he, hn, heJ, he1⟩ := hJ.exists_extend (f := fun x => (c (f x) : ℂ))
    (contMDiff_coe_sphere.comp (hc.comp hf)) (fun x => Circle.norm_coe _) (by
      have h2 : {x | (f x : ℂ).re < 0} ∈ 𝓝ˢ N :=
        (isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp hf.continuous))
          continuous_const).mem_nhdsSet.2 hN
      filter_upwards [h2] with x hx
      rw [hcz, collapse_of_re_le h0 (hx.le.trans (by linarith))])
  exact ⟨fun y => ⟨e y, mem_sphere_zero_iff_norm.2 (hn y)⟩, he.codRestrict_sphere _,
    fun x hx => (heJ x hx).trans (hcz _), he1⟩

/-- **The product of a torus with handles and the circle** as it is put into a closure of a knot. -/
theorem IsHandledTorus.exists_marked (hJ : IsHandledTorus h N J) (o : Manifold.Orientation (𝓡 2) F)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (P : Marked) (Q : F × Circle → P.Y) (θ τ : P.Y → ℂ),
      (Bijective Q ∧ IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) ∧
      (IsOddSurface P.curve P.surface (h + 1) ∧ IsProduct F P.surface) ∧
      (IsNull P.curve τ ∧ SameClassOn univ (fun y => P.surface y * τ y) θ) ∧
      ((∀ y b, θ (Q (y, b)) = -b) ∧ IsTransverseCurve (𝓡 3) θ P.curve ∧
        (P.curve ∩ {y | θ y = 1}).ncard = 2) ∧
      (IsNull P.curve P.grading ∧ (∀ x ∉ N, ∀ b, P.grading (Q (J x, b)) = collapse δ x.1) ∧
        ∀ y ∉ J '' Nᶜ, ∀ b, P.grading (Q (y, b)) = -1) ∧
      ∀ x : Circle × Circle, 7 / 8 < (x.2 : ℂ).re → ∀ b,
        (Q (J x, b) ∈ P.curve ↔ x.1 = Circle.exp π ∧ b = 1) := by
  have := hJ.isOfType.compactSpace
  have := hJ.isOfType.t2Space
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let i : Circle := Circle.exp (π / 2)
  have hi : (i : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hπ : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  -- the maps to the circle
  obtain ⟨g, hg, hgz, hgm, hg1, hgd⟩ := exists_labelMap
  have hf : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => i * z⁻¹ :=
    contMDiff_const.mul contMDiff_id.inv
  obtain ⟨e, he, heJ, he1⟩ := hJ.exists_extend_collapse h0 h1 contMDiff_fst fun x hx =>
    (hJ.neg x hx).1.1
  obtain ⟨κ, hκ, hκJ, hκ1⟩ := hJ.exists_extend_collapse h2 h3 (hf.comp contMDiff_snd) fun x hx =>
    (re_exp_mul_inv x.2).trans_lt (hJ.neg x hx).2.2
  have hκg : ∀ x ∉ N, κ (J x) = g x.2 := fun x hx => Circle.ext ((hκJ x hx).trans (hgz _).symm)
  have hgN : ∀ z, (g z, z) ∉ N := fun z hz => by
    have h4 := hJ.neg _ hz
    have h5 := h4.1.2
    rw [hgm z (by linarith [h4.2.2]), hπ] at h5
    simp at h5
  -- the line and the label
  have hp : (i, i⁻¹) ∉ N := fun hx => by
    have h4 := (hJ.neg _ hx).1.1
    simp [hi] at h4
  have hgi : g i⁻¹ = Circle.exp π := hgm _ (by
    rw [Circle.coe_inv, hi, Complex.inv_I]
    norm_num)
  have hP : ∀ z, J (g z, z) ∉ ({J (i, i⁻¹)} : Set F) := fun z hz => by
    have h4 := hJ.injOn (hgN z) hp hz
    have h5 : g i⁻¹ = i := (congrArg g (congrArg Prod.snd h4)).symm.trans (congrArg Prod.fst h4)
    have h6 : Complex.I = -1 := by rw [← hi, ← h5, hgi, hπ]
    simpa using congrArg Complex.im h6
  have hκ' : IsLabel {J (i, i⁻¹)} (fun y => (κ y : ℂ)) fun z => (J (g z, z), 1 / 2) := by
    refine hJ.isLabel hg hgN hP fun t ht => ?_
    simp only [hκg _ (hgN _)] at ht ⊢
    obtain ⟨v, hv, h4⟩ := hgd t (Circle.coe_eq_one.1 ht)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4).deriv.trans_ne hv
  have he' : IsLabel {J (i, i⁻¹)} (fun y => (e y : ℂ)) fun z => (J (g z, z), 1 / 2) := by
    refine hJ.isLabel hg hgN hP fun t ht => ?_
    simp only [heJ _ (hgN _)] at ht ⊢
    have h4 := (collapse_eq_one_iff h0 h1 (Circle.norm_coe _)).1 ht
    obtain ⟨v, hv, h5⟩ := hgd t (Circle.coe_eq_one.1 h4)
    exact (hasDerivAt_im_collapse h0 h4 h5).deriv.trans_ne hv
  have hes : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun y => (e y : ℂ) := contMDiff_coe_sphere.comp he
  have hκs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun y => (κ y : ℂ) := contMDiff_coe_sphere.comp hκ
  obtain ⟨A, q, hq, hqs, hqe, hAc, -, hodd⟩ := exists_marked_of_diffeomorph (oS := o)
    (f := Diffeomorph.refl (𝓡 2) F ∞) hJ.isOfType (fun y => Manifold.Orientation.preservesAt_id o y)
    (finite_singleton (J (i, i⁻¹))) (by simp) (fun _ _ => rfl) hes
    (fun _ => Circle.norm_coe _) (fun _ => rfl) (Or.inr ⟨_, he', rfl⟩)
  obtain ⟨D, hD, -⟩ := (Manifold3.isMappingTorusMap_prod_circle o
    Surface.preserves_circleExp).exists_diffeomorph hq
  have hDq : ∀ y t, D.symm (q (y, t)) = (y, Circle.exp (2 * π * t)) := fun y t => by
    rw [← hD, comp_apply, D.symm_apply_apply]
  let T : (F × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯ (F × Circle) :=
    { toFun := fun x => (x.1, x.2 * (κ x.1)⁻¹)
      invFun := fun x => (x.1, x.2 * κ x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.mul (hκ.comp contMDiff_fst).inv)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.mul (hκ.comp contMDiff_fst)) }
  let θ : A.Y → ℂ := fun y => -((T.symm (D.symm y)).2 : ℂ)
  let τ : A.Y → ℂ := fun y => κ (D.symm y).1
  have hτ : ∀ y t, τ (q (y, t)) = κ y := fun y t => by simp only [τ, hDq]
  have hθ : ∀ y t, θ (q (y, t)) = -(Circle.exp (2 * π * t) * κ y : Circle) := fun y t => by
    simp only [θ, hDq]
    rfl
  have hQ : ∀ y b, ∃ t, T.trans D (y, b) = q (y, t) ∧ Circle.exp (2 * π * t) = b * (κ y)⁻¹ := by
    intro y b
    refine ⟨MappingTorusB.circleTurn 0 (b * (κ y)⁻¹), ?_, MappingTorusB.exp_circleTurn 0 _⟩
    rw [← hD, comp_apply, MappingTorusB.exp_circleTurn]
    rfl
  have hqD : ∀ a, q a = D (a.1, Circle.exp (2 * π * a.2)) := fun a => (congrFun hD a).symm
  have hqq : ∀ {a b : F × ℝ}, q a = q b ↔
      a.1 = b.1 ∧ Circle.exp (2 * π * a.2) = Circle.exp (2 * π * b.2) := fun {a b} => by
    rw [hqD, hqD]
    exact D.injective.eq_iff.trans Prod.mk_inj
  have hθs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ := contDiff_neg.contMDiff.comp
    (contMDiff_coe_sphere.comp (contMDiff_snd.comp (T.symm.contMDiff.comp D.symm.contMDiff)))
  have hθp : ∀ t, θ (q (J (i, i⁻¹), t)) = Circle.exp (2 * π * t) := fun t => by
    rw [hθ, hκg _ hp, Circle.coe_mul, hgi, hπ]
    ring
  have hθη : ∀ z, θ (q (J (g z, z), 1 / 2)) = g z := fun z => by
    rw [hθ, hκg _ (hgN z), Circle.coe_mul, show 2 * π * (1 / 2) = π by ring, hπ]
    ring
  refine ⟨A, T.trans D, θ, τ, ⟨(T.trans D).bijective, (T.trans D).isLocalDiffeomorph⟩, ⟨hodd, ?_⟩,
    ⟨?_, ?_⟩, ⟨fun y b => ?_, ?_, ?_⟩, ⟨?_, fun x hx b => ?_, fun y hy b => ?_⟩, fun x hx b => ?_⟩
  · refine ⟨q, hq.isLocalDiffeomorph, hq.apply_apply_add_one, ?_, hqs⟩
    have h4 := hq.isPresentation.bijOn_Ico 0
    rwa [zero_add, show {a : F × ℝ | a.2 ∈ Ico (0 : ℝ) 1} = univ ×ˢ Ico 0 1 by ext; simp] at h4
  · have h4 := hJ.isConnected_fibre h2 h3 (f := fun x => i * x.2⁻¹)
      (fun x hx => (re_exp_mul_inv x.2).trans_lt (hJ.neg x hx).2.2)
      (σ := fun x => (x.1, i * x.2⁻¹)) (contMDiff_fst.prodMk (hf.comp contMDiff_snd))
      (fun z w => by simp) (fun x => ⟨x.1, by simp⟩) hκs hκJ hκ1
    refine isNull_of_isLabel (A := { A with
      grading := τ
      contMDiff_grading := hκs.comp (contMDiff_fst.comp D.symm.contMDiff)
      norm_grading := fun _ => Circle.norm_coe _ }) hq (finite_singleton _) (fun _ _ => rfl) hτ hκ'
        hAc (Or.inr ⟨h4.1, fun p h5 => ⟨?_, rfl, h4.2 p h5⟩, ?_⟩)
    · rintro rfl
      rw [hκg _ hp, hgi, hπ] at h5
      norm_num at h5
    · simp only [hκg _ (hgN _), Circle.coe_eq_one, hg1]
      simp
  · refine ⟨fun _ => π, continuousOn_const, hq.surjective.forall.2 fun ⟨y, t⟩ _ => ?_⟩
    show _ = A.surface (q (y, t)) * τ (q (y, t)) * Complex.exp (π * Complex.I)
    rw [hθ, hqs, hτ, Complex.exp_pi_mul_I, Circle.coe_mul, Circle.coe_exp]
    push_cast
    ring
  · simp [θ]
  · rw [hAc]
    refine isTransverseCurve_lines hq hθs (finite_singleton _) (fun _ _ => rfl)
      (fun p h4 t ht => ?_) (Or.inr ⟨_, he', rfl, fun t ht => ?_⟩)
    · obtain rfl := h4
      simp only [hθp] at ht ⊢
      have h5 := hasDerivAt_circleExp_comp ((hasDerivAt_id t).const_mul (2 * π))
        (Circle.coe_eq_one.1 ht)
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h5).deriv.trans_ne (by simp)
    · simp only [hθη] at ht ⊢
      obtain ⟨v, hv, h4⟩ := hgd t (Circle.coe_eq_one.1 ht)
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h4).deriv.trans_ne hv
  · have h4 : A.curve ∩ {y | θ y = 1} = {q (J (i, i⁻¹), 0), q (J (g i, i), 1 / 2)} := by
      rw [hAc]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨y, t⟩, ⟨h5, -⟩ | ⟨z, hz⟩, rfl⟩, h6⟩
        · obtain rfl : y = J (i, i⁻¹) := h5
          exact Or.inl (hqq.2 ⟨rfl, (Circle.coe_eq_one.1 ((hθp t).symm.trans h6)).trans (by simp)⟩)
        · have h7 : z = i := (hg1 z).1 (Circle.coe_eq_one.1
            ((hθη z).symm.trans ((congrArg (θ ∘ q) hz).trans h6)))
          exact Or.inr (congrArg q (h7 ▸ hz.symm))
      · rintro _ (rfl | rfl)
        · exact ⟨⟨(J (i, i⁻¹), 0), Or.inl ⟨rfl, trivial⟩, rfl⟩, (hθp 0).trans (by simp)⟩
        · exact ⟨⟨_, Or.inr ⟨i, rfl⟩, rfl⟩, (hθη i).trans (by simp [(hg1 i).2 rfl])⟩
    have h5 : q (J (i, i⁻¹), 0) ≠ q (J (g i, i), 1 / 2) := fun h5 => hP i (hqq.1 h5).1.symm
    rw [h4, ncard_pair h5]
  · have h4 := hJ.isConnected_fibre h0 h1 (fun x hx => (hJ.neg x hx).1.1) (σ := fun x => (x.2, x.1))
      (contMDiff_snd.prodMk contMDiff_fst) (fun z w => rfl) (fun x => ⟨x.2, rfl⟩)
      hes heJ he1
    refine isNull_of_isLabel hq (finite_singleton _) (fun _ _ => rfl) hqe he' hAc
      (Or.inr ⟨h4.1, fun p h5 => ⟨?_, rfl, h4.2 p h5⟩, ?_⟩)
    · rintro rfl
      rw [heJ _ hp, collapse_eq_one_iff h0 h1 (Circle.norm_coe _), hi] at h5
      simpa using congrArg Complex.im h5
    · simp only [heJ _ (hgN _), collapse_eq_one_iff h0 h1 (Circle.norm_coe _),
        Circle.coe_eq_one, hg1]
      simp
  · obtain ⟨t, ht, -⟩ := hQ (J x) b
    rw [ht, hqe]
    exact heJ x hx
  · obtain ⟨t, ht, -⟩ := hQ y b
    rw [ht, hqe]
    exact he1 y hy
  · have hxN : x ∉ N := fun h => by linarith [(hJ.neg x h).2.1]
    have h4 : (x.2 : ℂ).im ≤ 1 / 2 := by
      have h4 := Circle.normSq_coe x.2
      rw [Complex.normSq_apply] at h4
      nlinarith
    have h5 : g x.2 = Circle.exp π := hgm _ h4
    have h6 : Circle.exp π * Circle.exp π = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    obtain ⟨t, ht, ht'⟩ := hQ (J x) b
    rw [hκg x hxN, h5, inv_eq_of_mul_eq_one_left h6] at ht'
    rw [ht, hAc]
    constructor
    · rintro ⟨a, h7, h8⟩
      obtain ⟨h9, h10⟩ := hqq.1 h8
      rcases h7 with ⟨h7, -⟩ | ⟨z, rfl⟩
      · have h11 := hJ.injOn hxN hp (h9.symm.trans h7)
        rw [h11] at hx
        simp [hi] at hx
        linarith
      · obtain rfl := hJ.injOn (hgN z) hxN h9
        rw [ht', show 2 * π * (1 / 2) = π by ring] at h10
        exact ⟨h5, right_eq_mul.1 h10⟩
    · rintro ⟨h7, rfl⟩
      refine ⟨(J (g x.2, x.2), 1 / 2), Or.inr ⟨x.2, rfl⟩, hqq.2 ⟨?_, ?_⟩⟩
      · rw [h5, ← h7]
      · rw [ht', show 2 * π * (1 / 2) = π by ring, one_mul]

end FurtherProofs.InstantonKnot
