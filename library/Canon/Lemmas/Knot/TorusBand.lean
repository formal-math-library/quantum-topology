/-
A banded knot in the 3-torus: the graph of the meridian of the torus, with a band.
-/
import Canon.Knot.Tube
import Canon.Manifold.ModelChange
import Canon.Lemmas.Knot.LoopGraph
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The graph of the meridian of the torus, with a band

The 3-torus `(S¹ × S¹) × S¹`, the product of the torus and the circle, is charted over `ℝ³`
through a linear isomorphism of its model `(ℝ¹ × ℝ¹) × ℝ¹` onto `ℝ³` (`Knot.Torus3`).  It
contains the graph `t ↦ ((e^{it}, 1), e^{it})` of the meridian `z ↦ (z, 1)` of the torus
(`Knot.meridianKnot`), and the map

`(t, a + b i) ↦ ((e^{i (t + arctan a)}, e^{i arctan b}), e^{it})`

of `ℝ × ℂ` is a band around it (`Knot.meridianBand`): it is smooth, of period `2π` in `t`, and
injective modulo the period, since the arc tangent is injective with values in an interval of
length `π`; its differential is injective, since the three circle coordinates are the images of
the functions `t + arctan a`, `arctan b` and `t`, whose differentials are independent.

## Main definitions

* `Knot.meridian`: the meridian of the torus, a smooth closed curve.
* `Knot.Torus3`, `Knot.Torus3.ofProd`: the 3-torus charted over `ℝ³`, and the identity as a
  diffeomorphism of the product `(S¹ × S¹) × S¹` onto it.
* `Knot.meridianKnot`: the graph of the meridian, a knot of the 3-torus.
* `Knot.meridianBand`: the band around it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The meridian `z ↦ (z, 1)` of the torus `S¹ × S¹`. -/
def meridian : C(Circle, Circle × Circle) := ⟨fun z => (z, 1), by fun_prop⟩

/-- The meridian of the torus is a smooth closed curve. -/
theorem contMDiff_meridian : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞ meridian :=
  contMDiff_id.prodMk contMDiff_const

/-- A linear isomorphism of the model `(ℝ¹ × ℝ¹) × ℝ¹` of the product of the torus and the circle
onto `ℝ³`. -/
abbrev torus3Lin : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
    EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The linear isomorphism `torus3Lin`, as a change of charts. -/
abbrev torus3Model : OpenPartialHomeomorph
    (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 1))) (EuclideanSpace ℝ (Fin 3)) :=
  torus3Lin.toHomeomorph.toOpenPartialHomeomorph

/-- The change of charts `torus3Model` is defined everywhere. -/
theorem chartAt_mem_source_torus3Model (x : (Circle × Circle) × Circle) :
    chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanSpace ℝ (Fin 1))) x x ∈ torus3Model.source :=
  Set.mem_univ _

/-- The 3-torus: the product `(S¹ × S¹) × S¹` of the torus and the circle as a 3-manifold, the
same points charted over `ℝ³` through a linear isomorphism of `(ℝ¹ × ℝ¹) × ℝ¹` onto `ℝ³`. -/
abbrev Torus3 : Type :=
  Manifold.ModelChange torus3Model ((Circle × Circle) × Circle) chartAt_mem_source_torus3Model

/-- The change of charts `torus3Model` is smooth. -/
theorem contMDiffOn_torus3Model :
    ContMDiffOn (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) ∞ torus3Model torus3Model.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := torus3Lin) (U := Set.univ)
    torus3Lin.continuous.continuousOn torus3Lin.contDiff.contDiffOn (Set.subset_univ _)
    fun _ _ => rfl

/-- The inverse of the change of charts `torus3Model` is smooth. -/
theorem contMDiffOn_torus3Model_symm :
    ContMDiffOn (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ torus3Model.symm torus3Model.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := torus3Lin.symm) (U := Set.univ)
    torus3Lin.symm.continuous.continuousOn torus3Lin.symm.contDiff.contDiffOn (Set.subset_univ _)
    fun _ _ => rfl

/-- The 3-torus charted over `ℝ³` is a smooth manifold. -/
instance Torus3.isManifold : IsManifold (𝓡 3) ∞ Torus3 :=
  Manifold.ModelChange.isManifold (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) contMDiffOn_torus3Model
    contMDiffOn_torus3Model_symm ((Circle × Circle) × Circle) chartAt_mem_source_torus3Model

/-- The identity, as a diffeomorphism of the product `(S¹ × S¹) × S¹` onto the 3-torus charted
over `ℝ³`. -/
def Torus3.ofProd :
    ((Circle × Circle) × Circle) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod (𝓡 1), 𝓡 3⟯ Torus3 :=
  Manifold.ModelChange.diffeomorph (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3)
    contMDiffOn_torus3Model contMDiffOn_torus3Model_symm
    ((Circle × Circle) × Circle) chartAt_mem_source_torus3Model

/-- The graph `t ↦ ((e^{it}, 1), e^{it})` of the meridian of the torus, a knot of the 3-torus. -/
def meridianKnot : Link (𝓡 3) Torus3 1 :=
  (graphKnot meridian contMDiff_meridian).mapDiffeo Torus3.ofProd

/-- The band around the graph of the meridian, in the product `(S¹ × S¹) × S¹`: the point with
the circle coordinate `t` and the disc coordinate `a + b i` goes to
`((e^{i (t + arctan a)}, e^{i arctan b}), e^{it})`. -/
def meridianBandMap (p : ℝ × ℂ) : (Circle × Circle) × Circle :=
  ((Circle.exp (p.1 + Real.arctan p.2.re), Circle.exp (Real.arctan p.2.im)), Circle.exp p.1)

/-- The first angle of the band map, `t + arctan a`, is a smooth function. -/
theorem contDiff_fst_add_arctan_re :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1 + Real.arctan p.2.re) :=
  contDiff_fst.add (Real.contDiff_arctan.comp (Complex.reCLM.contDiff.comp contDiff_snd))

/-- The second angle of the band map, `arctan b`, is a smooth function. -/
theorem contDiff_arctan_im : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.arctan p.2.im) :=
  Real.contDiff_arctan.comp (Complex.imCLM.contDiff.comp contDiff_snd)

/-- A smooth real function on `ℝ × ℂ` is smooth for the product model. -/
theorem contMDiff_prod_of_contDiff {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ g := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff.2 hg

/-- The band map is smooth. -/
theorem contMDiff_meridianBandMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ∞ meridianBandMap :=
  ((contMDiff_circleExp.comp (contMDiff_prod_of_contDiff contDiff_fst_add_arctan_re)).prodMk
    (contMDiff_circleExp.comp (contMDiff_prod_of_contDiff contDiff_arctan_im))).prodMk
    (contMDiff_circleExp.comp (contMDiff_prod_of_contDiff contDiff_fst))

/-- A tangent vector killed by the differential of `q ↦ e^{i g q}` is killed by the differential
of `g`. -/
theorem fderiv_eq_zero_of_mfderiv_circleExp_comp {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (p v : ℝ × ℂ)
    (h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 1) (Circle.exp ∘ g) p v = 0) :
    fderiv ℝ g p v = 0 := by
  have hg' : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) g p :=
    (contMDiff_prod_of_contDiff hg).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g p) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hc : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 1) (Circle.exp ∘ g) p =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) g p) := mfderiv_comp p he hg'
  have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) g p = fderiv ℝ g p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g p)) :=
    Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (W := EuclideanSpace ℝ (Fin 1))
      (A := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (g p)) (by simp)
      (Manifold.mfderiv_circleExp_ne_zero _)
  rw [hc, hm] at h
  exact hinj (h.trans (map_zero _).symm)

/-- A tangent vector killed by the differential of the band map is killed by the differential
of each of its coordinates. -/
theorem mfderiv_comp_meridianBandMap_eq_zero {p : ℝ × ℂ} {π : (Circle × Circle) × Circle → Circle}
    (hπ : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 1) π (meridianBandMap p))
    {v : ℝ × ℂ}
    (hv : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) meridianBandMap p v = 0) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 1) (π ∘ meridianBandMap) p v = 0 := by
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      meridianBandMap p := contMDiff_meridianBandMap.mdifferentiableAt (by simp)
  have hc : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 1) (π ∘ meridianBandMap) p =
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 1) π (meridianBandMap p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) meridianBandMap p) :=
    mfderiv_comp p hπ hF
  rw [hc]
  show mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 1) π (meridianBandMap p)
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) meridianBandMap p v) = 0
  rw [hv, map_zero]

/-- The differential of the band map is injective: its three circle coordinates are the images
of `t + arctan a`, `arctan b` and `t`, whose differentials are independent. -/
theorem mfderiv_meridianBandMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      meridianBandMap p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h3 : fderiv ℝ (fun q : ℝ × ℂ => q.1) p v = 0 :=
    fderiv_eq_zero_of_mfderiv_circleExp_comp contDiff_fst p v
      (mfderiv_comp_meridianBandMap_eq_zero (π := Prod.snd) mdifferentiableAt_snd hv)
  have h2 : fderiv ℝ (fun q : ℝ × ℂ => Real.arctan q.2.im) p v = 0 :=
    fderiv_eq_zero_of_mfderiv_circleExp_comp contDiff_arctan_im p v
      (mfderiv_comp_meridianBandMap_eq_zero (π := Prod.snd ∘ Prod.fst)
        (mdifferentiableAt_snd.comp _ mdifferentiableAt_fst) hv)
  have h1 : fderiv ℝ (fun q : ℝ × ℂ => q.1 + Real.arctan q.2.re) p v = 0 :=
    fderiv_eq_zero_of_mfderiv_circleExp_comp contDiff_fst_add_arctan_re p v
      (mfderiv_comp_meridianBandMap_eq_zero (π := Prod.fst ∘ Prod.fst)
        (mdifferentiableAt_fst.comp _ mdifferentiableAt_fst) hv)
  have d3 : HasFDerivAt (fun q : ℝ × ℂ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have di : HasFDerivAt (fun q : ℝ × ℂ => q.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have dr : HasFDerivAt (fun q : ℝ × ℂ => q.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have d2' := (Real.hasDerivAt_arctan p.2.im).comp_hasFDerivAt p di
  have d1' := (Real.hasDerivAt_arctan p.2.re).comp_hasFDerivAt p dr
  have d2 : HasFDerivAt (fun q : ℝ × ℂ => Real.arctan q.2.im)
      ((1 / (1 + p.2.im ^ 2)) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := d2'
  have d1 : HasFDerivAt (fun q : ℝ × ℂ => q.1 + Real.arctan q.2.re)
      (ContinuousLinearMap.fst ℝ ℝ ℂ +
        (1 / (1 + p.2.re ^ 2)) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    d3.add d1'
  rw [d3.fderiv] at h3
  rw [d2.fderiv] at h2
  rw [d1.fderiv] at h1
  have e3 : v.1 = 0 := h3
  have hb : (0 : ℝ) < 1 + p.2.im ^ 2 := by positivity
  have ha : (0 : ℝ) < 1 + p.2.re ^ 2 := by positivity
  have e2 : v.2.im = 0 := by
    have : 1 / (1 + p.2.im ^ 2) * v.2.im = 0 := h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have e1 : v.2.re = 0 := by
    have : v.1 + 1 / (1 + p.2.re ^ 2) * v.2.re = 0 := h1
    rw [e3, zero_add] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  exact Prod.ext e3 (Complex.ext e1 e2)

/-- The differential of the band map, followed by the identification with the 3-torus charted
over `ℝ³`, is injective. -/
theorem mfderiv_ofProd_comp_meridianBandMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun q => Torus3.ofProd (meridianBandMap q)) p) := by
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      meridianBandMap p := contMDiff_meridianBandMap.mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) Torus3.ofProd
      (meridianBandMap p) := Torus3.ofProd.contMDiff.mdifferentiableAt (by simp)
  have hc : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Torus3.ofProd ∘ meridianBandMap) p =
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) Torus3.ofProd (meridianBandMap p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) meridianBandMap p) :=
    mfderiv_comp p hΦ hF
  intro v w hvw
  have h4 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Torus3.ofProd ∘ meridianBandMap) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Torus3.ofProd ∘ meridianBandMap) p w := hvw
  rw [hc] at h4
  exact mfderiv_meridianBandMap_injective p
    ((Torus3.ofProd.mfderivToContinuousLinearEquiv (by simp) (meridianBandMap p)).injective h4)

/-- The band map has the period `2π` in the circle coordinate. -/
theorem meridianBandMap_add_two_pi (t : ℝ) (w : ℂ) :
    meridianBandMap (t + 2 * Real.pi, w) = meridianBandMap (t, w) := by
  unfold meridianBandMap
  simp only
  rw [add_right_comm, Circle.exp_add_two_pi, Circle.exp_add_two_pi]

/-- The map `x ↦ e^{i arctan x}` is injective. -/
theorem circleExp_arctan_injective {x y : ℝ}
    (h : Circle.exp (Real.arctan x) = Circle.exp (Real.arctan y)) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hx1 := Real.arctan_lt_pi_div_two x
  have hx2 := Real.neg_pi_div_two_lt_arctan x
  have hy1 := Real.arctan_lt_pi_div_two y
  have hy2 := Real.neg_pi_div_two_lt_arctan y
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith
  rw [hm0] at hm
  exact Real.arctan_injective (by simpa using hm)

/-- The band map is injective modulo the period `2π` of the circle coordinate. -/
theorem meridianBandMap_injective {s t : ℝ} {w w' : ℂ}
    (h : meridianBandMap (s, w) = meridianBandMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h3 : Circle.exp s = Circle.exp t := congrArg Prod.snd h
  have h2 : Circle.exp (Real.arctan w.im) = Circle.exp (Real.arctan w'.im) :=
    congrArg (fun q : (Circle × Circle) × Circle => q.1.2) h
  have h1 : Circle.exp (s + Real.arctan w.re) = Circle.exp (t + Real.arctan w'.re) :=
    congrArg (fun q : (Circle × Circle) × Circle => q.1.1) h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
  refine ⟨Complex.ext (circleExp_arctan_injective ?_) (circleExp_arctan_injective h2),
    k, by rw [hk]; ring⟩
  rw [Circle.exp_add, Circle.exp_add, h3] at h1
  exact mul_left_cancel h1

/-- The band around the graph of the meridian of the torus, in the 3-torus: the point with the
circle coordinate `t` and the disc coordinate `a + b i` is
`((e^{i (t + arctan a)}, e^{i arctan b}), e^{it})`. -/
def meridianBand : Tube meridianKnot where
  toFun _ p := Torus3.ofProd (meridianBandMap p)
  contMDiff' _ := Torus3.ofProd.contMDiff.comp contMDiff_meridianBandMap
  periodic' _ t w := congrArg Torus3.ofProd (meridianBandMap_add_two_pi t w)
  mfderiv_injective' _ := mfderiv_ofProd_comp_meridianBandMap_injective
  injective' i j _ _ _ _ h :=
    ⟨Subsingleton.elim i j, meridianBandMap_injective (Torus3.ofProd.injective h)⟩
  core' _ t := by
    show Torus3.ofProd (meridianBandMap (t, 0)) = Torus3.ofProd ((Circle.exp t, 1), Circle.exp t)
    simp [meridianBandMap]

/-- The points of the band around the graph of the meridian. -/
theorem meridianBand_apply (t : ℝ) (w : ℂ) :
    Torus3.ofProd.symm (meridianBand 0 (t, w)) =
      ((Circle.exp (t + Real.arctan w.re), Circle.exp (Real.arctan w.im)), Circle.exp t) :=
  Torus3.ofProd.symm_apply_apply _

end Knot
