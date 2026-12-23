/-
Knots of every winding number in the surgery framed by zero.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Frame
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# Knots of every winding number

In the solid torus glued in by the surgery framed by `0` the curve `t ↦ (n t, 2 e^{it})` is a
knot with a tube, for every integer `n`.  Its class is `n` times the class of the meridian.

## Main results

* `FurtherTheory.ChargeChern.exists_windingKnot`: the knot.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology CategoryTheory

noncomputable section

namespace FurtherTheory.ChargeChern

open Manifold3.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1}

/-- The coordinates `(n t + Re ζ, (2 + Im ζ) e^{it})` about the curve of winding number `n`. -/
private def windingChart (n : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (n * p.1 + p.2.re, ((2 + p.2.im : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I))

omit [T2Space M] in
private theorem contDiff_windingChart (n : ℤ) : ContDiff ℝ ∞ (windingChart n) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((2 + p.2.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add him)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp ((p.1 : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact ((contDiff_const.mul contDiff_fst).add hre).prodMk (h1.mul h2)

omit [T2Space M] in
private theorem fderiv_windingChart_injective (n : ℤ) {p : ℝ × ℂ} (hp : 2 + p.2.im ≠ 0) :
    Function.Injective (fderiv ℝ (windingChart n) p) := by
  have hd := (((contDiff_windingChart n).differentiable (by simp)) p).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hline : HasDerivAt (fun s : ℝ => p + s • a) a 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
    simp only [one_smul, id_eq] at this
    exact this
  have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [ha] at h
  set e := Complex.exp ((p.1 : ℂ) * Complex.I)
  have hlin : ∀ c b : ℝ, HasDerivAt (fun s : ℝ => c + s * b) b 0 := fun c b => by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add c
    simp only [one_mul, id_eq] at this
    exact this
  have hval : ∀ s : ℝ, windingChart n (p + s • a) =
      ((n * p.1 + p.2.re) + s * (n * a.1 + a.2.re),
        (((2 + p.2.im) + s * a.2.im : ℝ) : ℂ) *
          Complex.exp (((p.1 + s * a.1 : ℝ) : ℂ) * Complex.I)) := fun s => by
    simp [windingChart]
    constructor <;> ring
  have h' := ((hlin (n * p.1 + p.2.re) (n * a.1 + a.2.re))).prodMk
    (((hlin (2 + p.2.im) a.2.im).ofReal_comp).mul
      (((hlin p.1 a.1).ofReal_comp.mul_const Complex.I).cexp))
  have h0 := h.unique (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall hval))
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h1 h2
  have h3 : ((a.2.im : ℂ) + (((2 + p.2.im) * a.1 : ℝ) : ℂ) * Complex.I) * e = 0 := by
    rw [h2]
    push_cast
    ring
  have h4 := (mul_eq_zero.1 h3).resolve_right (Complex.exp_ne_zero _)
  have h5 := congrArg Complex.re h4
  have h6 := congrArg Complex.im h4
  simp at h5 h6
  have ha1 : a.1 = 0 := h6.resolve_left hp
  rw [ha1, mul_zero, zero_add] at h1
  exact Prod.ext ha1 (Complex.ext h1.symm h5)

/-- **A knot of winding number `n`.**  It has a tube, and its class is `n` times the class of the
meridian of the great circle. -/
theorem exists_windingKnot {T' : Knot.Tube K} (hT' : IsNewTube φ T')
    {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ s, μ s = φ (Knot.SphereTube.tube 0 0
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) (n : ℤ) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (_ : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M)),
      (∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) =
        n • cycleClass ℤ (singularChainComplexB ℤ M) 1
          (singularChainComplexB.ofSimplex ℤ 1 μ) := by
  set g : ℝ × ℂ → ℝ × ℂ := fun p => windingChart n (p.1, Knot.radialShrink 1 p.2) with hg
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, Knot.radialShrink 1 p.2) :=
    contDiff_fst.prodMk
      (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => zero_le_one)
  have hgs : ContDiff ℝ ∞ g := (contDiff_windingChart n).comp hs
  have hball : ∀ w, ‖Knot.radialShrink 1 w‖ < 1 := fun w => by
    have := Knot.mul_normSq_radialShrink_lt zero_le_one w
    rw [one_mul, Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (Knot.radialShrink 1 w)]
  have him : ∀ w, 0 < 2 + (Knot.radialShrink 1 w).im := fun w => by
    linarith [(abs_le.1 ((Complex.abs_im_le_norm _).trans (hball w).le)).1]
  have hgd : ∀ p, Function.Injective (fderiv ℝ g p) := fun p => by
    rw [show g = windingChart n ∘ fun p : ℝ × ℂ => (p.1, Knot.radialShrink 1 p.2) from rfl,
      fderiv_comp p ((contDiff_windingChart n).differentiable (by simp) _)
        (hs.differentiable (by simp) _)]
    exact (fderiv_windingChart_injective n (him p.2).ne').comp
      (Knot.fderiv_prod_radialShrink_injective zero_le_one p)
  have hgm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T' 0 ∘ g) :=
    (T'.contMDiff_self 0).comp (contMDiff_iff_contDiff.2 hgs)
  have hgmd : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' 0 ∘ g) p) := fun p => by
    rw [mfderiv_comp p ((T'.contMDiff_self 0).mdifferentiableAt (by simp))
      ((hgs.differentiable (by simp)) p).mdifferentiableAt, mfderiv_eq_fderiv]
    exact (T'.mfderiv_self_injective 0 _).comp (hgd p)
  obtain ⟨l, V, hV⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => T' 0 ∘ g)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hgm)
    (fun _ t w => by
      have e : (n : ℝ) * (t + 2 * Real.pi) + (Knot.radialShrink 1 w).re =
          (n * t + (Knot.radialShrink 1 w).re) + n * (2 * Real.pi) := by ring
      have e2 : Complex.exp ((↑(t + 2 * Real.pi) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [Function.comp_apply, g, windingChart, e, e2, T'.apply_add_int_mul])
    (fun _ p => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hgmd p)
    fun i j s t w w' h => by
      obtain ⟨-, hw, k, hk⟩ := T'.injective h
      have hn := congrArg norm hw
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (him _).le, add_right_inj] at hn
      rw [← hn] at hw
      have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (him w).ne') hw
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      have hst : s - t = m * (2 * Real.pi) := by
        have := congrArg Complex.im hm
        simp at this
        linarith
      have hd : (Knot.radialShrink 1 w).re - (Knot.radialShrink 1 w').re =
          ((k - n * m : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        linear_combination hk - (n : ℝ) * hst
      have hb := abs_sub_le (Knot.radialShrink 1 w).re 0 (Knot.radialShrink 1 w').re
      rw [sub_zero, zero_sub, abs_neg, hd, abs_mul, abs_of_pos Real.two_pi_pos] at hb
      have hkm : k - n * m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((k - n * m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        nlinarith [(Complex.abs_re_le_norm (Knot.radialShrink 1 w)).trans (hball w).le,
          (Complex.abs_re_le_norm (Knot.radialShrink 1 w')).trans (hball w').le,
          Real.two_le_pi]
      rw [hkm, Int.cast_zero, zero_mul, sub_eq_zero] at hd
      exact ⟨Subsingleton.elim i j, Knot.radialShrink_injective zero_le_one (Complex.ext hd hn),
        m, hst⟩
  have hl : ∀ t, l 0 t = T' 0 (n * t, 2 * Complex.exp (t * Complex.I)) := fun t => by
    rw [← V.core, hV]
    simp [g, windingChart]
  -- the coordinates of the solid torus on a circle times a disc
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨fun z => ⟨Complex.arg z, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩
  have hq : Topology.IsQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    (hexp.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hfac : Function.FactorsThrough (fun p : ℝ × ℂ => T' 0 p)
      (Prod.map Circle.exp (id : ℂ → ℂ)) := by
    rintro ⟨s, w⟩ ⟨t, w'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h1
    exact T'.apply_add_int_mul 0 t m w
  let P : C(ℝ × ℂ, M) := ⟨T' 0, T'.continuous 0⟩
  let Q : C(Circle × ℂ, M) := hq.lift (f := ⟨_, hexp.continuous.prodMap continuous_id⟩) P hfac
  have hQ : ∀ t w, Q (Circle.exp t, w) = T' 0 (t, w) := fun t w =>
    congrArg (fun f : C(ℝ × ℂ, M) => f (t, w))
      (hq.lift_comp (f := ⟨_, hexp.continuous.prodMap continuous_id⟩) P hfac)
  let c₀ : C(Circle, M) := Q.comp ⟨fun z => (z ^ n, 2 * (z : ℂ)), by fun_prop⟩
  let c₁ : C(Circle, M) := Q.comp ⟨fun z => (z, 1), by fun_prop⟩
  let pw : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩
  have hhom : c₀.Homotopic (c₁.comp pw) := ⟨
    { toContinuousMap := Q.comp ⟨fun p : unitInterval × Circle =>
        (p.2 ^ n, (1 - (p.1 : ℂ)) * (2 * (p.2 : ℂ)) + (p.1 : ℂ)), by fun_prop⟩
      map_zero_left := fun z => by simp [c₀]
      map_one_left := fun z => by simp [c₁, pw] }⟩
  have hμ' : c₁.comp Circle.loopSimplex = μ := by
    ext s
    simp only [c₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.loopSimplex_apply, hQ,
      hμ]
    have h := hT' (2 * Real.pi * (stdSimplexHomeomorphUnitInterval s : ℝ)) 0 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero, neg_zero, zero_add] at h
    rw [h]
    push_cast
    rfl
  refine ⟨l, V, c₀.comp Circle.loopSimplex, fun s => ?_, ?_⟩
  · simp only [c₀, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.loopSimplex_apply,
      ← Circle.exp_intCast_mul, hQ, hl, Circle.coe_exp]
    rfl
  · have hcyc := Circle.isCycle_comp_loopSimplex ℤ (ContinuousMap.id Circle)
    rw [ContinuousMap.id_comp] at hcyc
    rw [Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ hhom, ← hμ',
      ContinuousMap.comp_assoc, ← singularChainComplexB.map_ofSimplex,
      ← homologyMap_cycleClass ℤ _ 1 _
        (Circle.isCycle_comp_loopSimplex ℤ pw), ← singularChainComplexB.map_ofSimplex,
      ← homologyMap_cycleClass ℤ _ 1 _ hcyc, ← singularChainComplexB.map_ofSimplex,
      ← homologyMap_cycleClass ℤ _ 1 _ hcyc, ← map_zsmul]
    refine congrArg _ ?_
    exact Hurewicz.circle_zpow_map (coeffEquiv.{0} ℤ) n _

end FurtherTheory.ChargeChern
