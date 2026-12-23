import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerDensity

/-!
# The curvature dominates a density

The Levi forms of the logarithms of a smooth measure on the base of a positive line bundle transform
in changes of charts like the curvature. So on a compact manifold a large multiple of the curvature
dominates them, and the condition of the inequality of Bochner, Kodaira and Nakano holds for all
large powers.

## Main results

* `FurtherTheory.Faithful.PositiveLine.Density.levi_log_eq`: changes of charts.
* `FurtherTheory.Faithful.PositiveLine.Density.exists_forall_posSemidef`: the constant.
-/

open MeasureTheory Matrix
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

/-- The Levi form of a real function is Hermitian. -/
theorem isHermitian_levi {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z) :
    (levi φ z).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a c => ?_
  have hφ' := contDiffAt_ofReal_comp hφ
  have h1 : dBar (Pi.single c 1) (fun y => (φ y : ℂ)) =
      fun y => conj (dHol (Pi.single c 1) (fun y => (φ y : ℂ)) y) := funext fun y => by
    have := wirtinger_conj Complex.I (Pi.single c 1) (fun y => (φ y : ℂ)) y
    simpa using this
  have h2 := wirtinger_conj (-Complex.I) (Pi.single a 1)
    (dHol (Pi.single c 1) fun y => (φ y : ℂ)) z
  rw [map_neg, Complex.conj_I, neg_neg] at h2
  refine h2.symm.trans ?_
  rw [← h1]
  exact wirtinger_comm hφ' _ _ _ _

/-- The values of a continuous family of Hermitian forms are continuous. -/
theorem continuousOn_re_dotProduct_mulVec {X : Type*} [TopologicalSpace X] {K : Set X}
    {S : Set (Fin m → ℂ)} {A : X → Matrix (Fin m) (Fin m) ℂ} (hA : ContinuousOn A K) :
    ContinuousOn (fun p : X × (Fin m → ℂ) => (star p.2 ⬝ᵥ A p.1 *ᵥ p.2).re) (K ×ˢ S) := by
  have h1 : Continuous fun q : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      (star q.2 ⬝ᵥ q.1 *ᵥ q.2).re := Complex.continuous_re.comp
    (Continuous.dotProduct continuous_snd.star (continuous_fst.matrix_mulVec continuous_snd))
  have h2 : ContinuousOn (fun p : X × (Fin m → ℂ) => A p.1) (K ×ˢ S) :=
    ContinuousOn.comp (g := A) (f := Prod.fst) hA continuousOn_fst fun _ hp => hp.1
  exact h1.comp_continuousOn (f := fun p : X × (Fin m → ℂ) => (A p.1, p.2))
    (h2.prodMk continuousOn_snd)

/-- On a compact set a positive definite family of Hermitian matrices dominates every other one up
to a constant. -/
theorem exists_forall_posSemidef {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {A B : X → Matrix (Fin m) (Fin m) ℂ} (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hA' : ∀ x ∈ K, (A x).PosDef) (hB' : ∀ x ∈ K, (B x).IsHermitian) :
    ∃ C : ℝ, ∀ r ≥ C, ∀ x ∈ K, ((r : ℂ) • A x - B x).PosSemidef := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : Fin m → ℂ) 1) := hK.prod (isCompact_sphere 0 1)
  obtain ⟨l, hl, hlA⟩ := hS.exists_forall_le' (continuousOn_re_dotProduct_mulVec hA) (a := 0)
    fun p hp => (Complex.pos_iff.1 ((hA' p.1 hp.1).dotProduct_mulVec_pos
      (ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩))).1
  obtain ⟨b, hb⟩ := hS.exists_bound_of_continuousOn (continuousOn_re_dotProduct_mulVec hB)
  refine ⟨|b| / l, fun r hr x hx => ?_⟩
  have hH : ((r : ℂ) • A x - B x).IsHermitian := by
    refine IsHermitian.sub ?_ (hB' x hx)
    rw [IsHermitian, conjTranspose_smul, (hA' x hx).1.eq, Complex.star_def, Complex.conj_ofReal]
  refine .of_dotProduct_mulVec_nonneg hH fun u => Complex.nonneg_iff.2
    ⟨?_, (hH.im_star_dotProduct_mulVec_self u).symm⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  set w : Fin m → ℂ := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hw : w ∈ Metric.sphere (0 : Fin m → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have huw : u = (‖u‖ : ℂ) • w := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu),
      Complex.ofReal_one, one_smul]
  have h1 := hlA (x, w) ⟨hx, hw⟩
  have h2 := (le_abs_self _).trans (hb (x, w) ⟨hx, hw⟩)
  have h3 : 0 ≤ (star w ⬝ᵥ ((r : ℂ) • A x - B x) *ᵥ w).re := by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
      Complex.re_ofReal_mul]
    have h4 : |b| ≤ r * l := (div_le_iff₀ hl).1 hr
    have h5 := mul_le_mul_of_nonneg_left h1 ((div_nonneg (abs_nonneg b) hl.le).trans hr)
    linarith [le_abs_self b]
  rw [huw, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (mul_self_nonneg _) h3

/-- The Levi form of a smooth function is continuous. -/
theorem continuousOn_levi {φ : (Fin m → ℂ) → ℝ} {V : Set (Fin m → ℂ)} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ ∞ φ V) : ContinuousOn (levi φ) V :=
  continuousOn_pi.2 fun _ => continuousOn_pi.2 fun _ => fun _ hz =>
    (contDiffAt_wirtinger (contDiffAt_wirtinger (contDiffAt_ofReal_comp
      (hφ.contDiffAt (hV.mem_nhds hz))) _ _) _ _).continuousAt.continuousWithinAt

/-- The determinant of the Jacobian matrix of a holomorphic map is holomorphic. -/
theorem differentiableOn_det_jacobian {τ : (Fin m → ℂ) → Fin m → ℂ} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hτ : DifferentiableOn ℂ τ U) :
    DifferentiableOn ℂ (fun z => (jacobian τ z).det) U := by
  have hJ : ∀ b a : Fin m, ContDiffOn ℂ ∞ (fun z => jacobian τ z b a) U := fun b a => by
    have h := (StableMappingClass.Moduli.differentiableOn_fderiv hU hτ).clm_apply
      (differentiableOn_const (Pi.single a (1 : ℂ) : Fin m → ℂ))
    exact StableMappingClass.Moduli.contDiffOn_of_differentiableOn hU (differentiableOn_pi.1 h b)
  simp only [Matrix.det_apply']
  exact (ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hJ _ _)).differentiableOn (by simp)

namespace PositiveLine

variable {n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The Levi form of the logarithm of a density in two charts. -/
theorem Density.levi_log_eq (ν : L.Density) {x y : M} {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) : levi (ν.log x) z =
      (jacobian (L.chart y ∘ (L.chart x).symm) z).transpose *
        levi (ν.log y) (L.chart y ((L.chart x).symm z)) *
          (jacobian (L.chart y ∘ (L.chart x).symm) z).map conj := by
  have hU := ((L.chart x).symm.trans (L.chart y)).open_source
  refine levi_comp_add hU hz (L.differentiableOn_change x y) (L.chart y).open_target
    (ν.contDiffOn_log y) (fun w hw => (L.chart y).map_source hw.2)
    (differentiableOn_det_jacobian hU (L.differentiableOn_change x y))
    (fun w hw => (isUnit_det_jacobian_change hw).ne_zero) fun w hw => ?_
  have h := congrArg Real.log (ν.exp_log_eq hw)
  rwa [Real.log_exp, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2
    (isUnit_det_jacobian_change hw).ne_zero)) (Real.exp_ne_zero _), Real.log_exp, add_comm] at h

/-- On a compact manifold a large multiple of the curvature dominates the Levi form of the logarithm
of every density. -/
theorem Density.exists_forall_posSemidef [CompactSpace M] (ν : L.Density) :
    ∃ C : ℝ, ∀ r ≥ C, ∀ x, ∀ z ∈ (L.chart x).target,
      ((r : ℂ) • levi (L.weight x) z - levi (ν.log x) z).PosSemidef := by
  have key : ∃ C : ℝ, ∀ r ≥ C, ∀ p ∈ (Set.univ : Set M), ∀ x, p ∈ (L.chart x).source →
      ((r : ℂ) • levi (L.weight x) (L.chart x p) - levi (ν.log x) (L.chart x p)).PosSemidef := by
    refine isCompact_univ.induction_on ⟨0, fun r _ p hp => hp.elim⟩
      (fun s t hst ⟨C, hC⟩ => ⟨C, fun r hr p hp => hC r hr p (hst hp)⟩)
      (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun r hr p hp => hp.elim
        (hC r ((le_max_left C D).trans hr) p) (hD r ((le_max_right C D).trans hr) p)⟩) fun y _ => ?_
    have hy := L.mem_source y
    have hn := (L.chart y).open_target.mem_nhds ((L.chart y).map_source hy)
    obtain ⟨B, hB, hBt, hBc⟩ := LocallyCompactSpace.local_compact_nhds (L.chart y y) _ hn
    obtain ⟨C, hC⟩ := FurtherTheory.Faithful.exists_forall_posSemidef hBc
      ((continuousOn_levi (L.chart y).open_target (L.contDiffOn_weight y)).mono hBt)
      ((continuousOn_levi (L.chart y).open_target (ν.contDiffOn_log y)).mono hBt)
      (fun z hz => L.posDef_levi y z (hBt hz)) fun z hz => isHermitian_levi
        ((ν.contDiffOn_log y).contDiffAt ((L.chart y).open_target.mem_nhds (hBt hz)))
    refine ⟨(L.chart y).source ∩ L.chart y ⁻¹' B, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
      ((L.chart y).open_source.mem_nhds hy) ((L.chart y).continuousAt hy hB)), C,
        fun r hr p hp x hpx => ?_⟩
    obtain ⟨G, hGd, hG⟩ := L.exists_frame_change x y
    have hz := L.mem_source_change hpx hp.1
    have h1 := levi_weight_eq hGd hG hz
    have h2 := ν.levi_log_eq hz
    rw [(L.chart x).left_inv hpx] at h1 h2
    have h3 := (hC r hr _ hp.2).conjTranspose_mul_mul_same
      ((jacobian (L.chart y ∘ (L.chart x).symm) (L.chart x p)).map conj)
    have h4 : ((jacobian (L.chart y ∘ (L.chart x).symm) (L.chart x p)).map conj).conjTranspose =
        (jacobian (L.chart y ∘ (L.chart x).symm) (L.chart x p)).transpose := by
      ext a b
      simp
    rwa [h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← h1, ← h2] at h3
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun r hr x z hz => ?_⟩
  have h := hC r hr ((L.chart x).symm z) (Set.mem_univ _) x ((L.chart x).map_target hz)
  rwa [(L.chart x).right_inv hz] at h

end PositiveLine

end FurtherTheory.Faithful
