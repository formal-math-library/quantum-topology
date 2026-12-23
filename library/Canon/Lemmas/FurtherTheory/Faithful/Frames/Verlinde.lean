/-
Smooth frames of the Verlinde bundle where all flat connections are irreducible.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.Frames.SectionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Frames.Semicontinuity
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerVolume
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumDensity
import Canon.Lemmas.Manifold.KahlerKoszul

/-!
# Smooth frames of the Verlinde bundle

Where all flat connections are irreducible, as for coprime rank and degree, the Verlinde bundle has
frames that depend smoothly on the point of Teichmüller space and the point of the line bundle
together.

## Main results

* `FurtherTheory.Faithful.exists_verlindeFrame`
-/

open Manifold Module Set Filter FlatConnection QuantumRep.SUn Disproofs
open scoped ComplexOrder Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A function on a circle bundle whose covariant derivative vanishes on vertical vectors has the
weight of a section. -/
theorem IsCircleConnection.apply_rotation_mul {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
    [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M] {r : ℝ → P → P} {π : P → M}
    {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} (h : IsCircleConnection (E := E) r π θ) {k : ℕ}
    {s : P → ℂ} (hs : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s)
    (hv : ∀ p v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = 0 → covDeriv 𝓘(ℝ, F) θ k s p v = 0) (τ : ℝ)
    (p : P) : s (r τ p) * Complex.exp (τ * Complex.I) ^ k = s p := by
  have hr0 : r 0 p = p := by
    obtain ⟨t, ht⟩ := (h.proj_eq_iff p p).1 rfl
    have h1 := h.rotation_add 0 t p
    rwa [zero_add, ht, eq_comm] at h1
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ fun s => r s p :=
    h.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => s (r t p) * Complex.exp (k * t * Complex.I)) 0 t :=
    fun t => by
    have h1 := (hr.mdifferentiableAt (by simp) (x := t)).hasMFDerivAt
    set R : F := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => r s p) t (1 : ℝ) with hR
    have h2 : HasFDerivAt (fun t => s (r t p)) ((rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s (r t p)).comp
        (rawDeriv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => r s p) t)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hs (r t p)).hasMFDerivAt.comp t h1)
    have h3 : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (r t p) R = 0 := by
      have h4 := ((h.contMDiff_proj.mdifferentiableAt (by simp) (x := r t p)).hasMFDerivAt.comp t
        h1).mfderiv
      rw [show π ∘ (fun s => r s p) = fun _ => π p from
        funext fun s => ((h.proj_eq_iff _ _).2 ⟨s, rfl⟩).symm, mfderiv_const] at h4
      exact congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) h4.symm
    have h4 : covDeriv 𝓘(ℝ, F) θ k s (r t p) R = rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s (r t p) R +
      ((k * θ (r t p) R : ℝ) : ℂ) * Complex.I * s (r t p) := rfl
    rw [hv _ _ h3, show θ (r t p) R = 1 from h.form_rotation t p, mul_one,
      Complex.ofReal_natCast] at h4
    have h5 : HasDerivAt (fun t : ℝ => Complex.exp (k * t * Complex.I))
        (Complex.exp (k * t * Complex.I) * (k * 1 * Complex.I)) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I).cexp
    have h6 : HasDerivAt (fun t => s (r t p)) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s (r t p) R) t :=
      h2.hasDerivAt
    refine (h6.mul h5).congr_deriv ?_
    linear_combination -Complex.exp (k * t * Complex.I) * h4
  have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) τ 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, hr0] at h1
  rw [← Complex.exp_nat_mul, ← h1, mul_assoc]

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  (hirr : irreducibleModuli g n d = univ) (C : TeichmullerCoordinates g N) (k : ℕ+)

include hirr

/-- **Smooth frames of the Verlinde bundle** over the coordinate space of Teichmüller space, where
all flat connections are irreducible. -/
theorem exists_verlindeFrame (t₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ O, IsOpen O ∧ t₀ ∈ O ∧
      ∃ (K : ℕ) (e : Fin K → EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ),
      (∀ i, ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => e i q.1 q.2) (O ×ˢ univ)) ∧
      ∀ t ∈ O, LinearIndependent ℂ (fun i => e i t) ∧
        Submodule.span ℂ (range fun i => e i t) =
          Q.verlindeFibre k (C.lift t) (C.isTeichmullerPoint_lift t) := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  have hall : {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d} = Set.univ :=
    Set.eq_univ_of_forall fun p => hirr ▸ trivial
  have : CompactSpace (IrrTotal Q) :=
    isCompact_iff_compactSpace.1 (hall ▸ isCompact_univ : IsCompact {p : Q.Total | _})
  let _ : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have H := hasHolomorphicFamilies_charted Q.toPrequantumModuli
  obtain ⟨Φ, hΦ⟩ := exists_isDensityFamily (Q := Q) hirr C rfl
  let c := C.lift
  have hc := C.isTeichmullerPoint_lift
  have hcc := isCircleConnection Q.toPrequantumModuli
  obtain ⟨K, f, hf, -, hfi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 (moduliDim g n))
    (M := irreducibleModuli g n d)
  let Hf : Fin K → irreducibleModuli g n d → ℝ := fun i m => f m i
  have hHf : ∀ i, Q.IsSmoothFunction (Hf i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hf
  have hinj : ∀ m v, (∀ i, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (Hf i) m v = 0) → v = 0 :=
    fun m v hv => by
    refine hfi m ((PiLp.ext fun i => ?_).trans (map_zero (mfderiv _ _ f m)).symm)
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => T v)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasMFDerivAt.comp m
        (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).symm.trans (hv i)
  let B : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := Q.symplecticForm
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  have hB : ∀ Z Z' : Π x : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) x,
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun x => B x (Z x) (Z' x) := fun Z Z' hZ hZ' m =>
    (σ.contMDiffAt_apply (hZ m) (hZ' m)).congr_of_eventuallyEq
      (.of_forall fun x => (hσ x _ _).symm)
  have hnd : ∀ x v, (∀ w, B x v w = 0) → v = 0 := fun x v hv =>
    σ.nondegenerate x v fun w => (hσ x v w).trans (hv w)
  obtain ⟨X, Y, W, hF⟩ := hcc.exists_isHamiltonianFrame rfl hB hnd hHf hinj
  let J : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    fun t => Q.complexStructure (c t) (hc t)
  have hJl : ∀ t x, IsLinearMap ℝ (J t x) := fun t x => isLinearMap_complexStructure (hc t) x
  have hJ : ∀ i j, ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d =>
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (Hf j) q.2 (J q.1 q.2 (Y i q.2)) := fun i j =>
    contMDiff_dFunction_complexStructure H hc C.contDiff_lift (hHf j) (hF.contMDiff_dual i)
  choose L hL using fun t => exists_isPrequantumLine (Q := Q) (h := c t) (hh := hc t)
    fun m => H.hasHolomorphicCoordinates.hasHolomorphicFunctionsAt (hc t) m
  have hΦt : ∀ t, Q.IsSmoothFunction (Φ t) := fun t =>
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  choose ν hν using fun t => (L t).exists_kahler_density (hΦt t)
  have hlog : ∀ t x, ∀ z ∈ ((L t).chart x).target,
      levi ((ν t).log x) z = (-2 * Nat.gcd n d.val : ℂ) • levi ((L t).weight x) z :=
      fun t x z hz => by
    rw [(hL t).levi_weight hz, ← hΦ.levi_logDensity t _ _
      ((PositiveLine.IsLineOf.chart (hL t) x).isHolomorphicParam hz)]
    refine levi_congr ?_
    filter_upwards [((L t).chart x).open_target.mem_nhds hz] with w hw
    rw [hν t x w hw, (hL t).levi_weight hw]
    rfl
  have hgap : ∀ t x, ∀ z ∈ ((L t).chart x).target, ((((k : ℕ) - 1 : ℝ) : ℂ) •
      levi ((L t).weight x) z - levi ((ν t).log x) z).PosSemidef := fun t x z hz => by
    have hk : (1 : ℝ) ≤ (k : ℕ) := Nat.one_le_cast.2 k.pos
    have h1 : (0 : ℂ) ≤ (((k : ℕ) - 1 + 2 * Nat.gcd n d.val : ℝ) : ℂ) :=
      Complex.zero_le_real.2 (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.gcd n d.val)])
    rw [hlog t x z hz, ← sub_smul]
    convert ((L t).posDef_levi x z hz).posSemidef.smul h1 using 2
    push_cast
    ring
  have hdim := hF.eventually_finrank_le hcc rfl hnd (fun i j => hB _ _ (hF.contMDiff_dual i)
    (hF.contMDiff_dual j)) hJl hJ (fun t => form_complexStructure Q (c t) (hc t))
    (fun m X hX => form_complexStructure_pos Q (c t₀) (hc t₀) m hX) hL
    (fun t x => (hL t).levi_weight (((L t).chart x).map_source ((L t).mem_source x))) ν
    zero_lt_one hgap (IsPrequantumLine.eventually_measure_le hL hΦt hΦ.contMDiff.continuous hν t₀)
  have hVL : ∀ t, Q.verlindeFibre k (c t) (hc t) = (L t).holomorphicSections k := fun t =>
    Submodule.ext fun s => (hL t).mem_verlindeFibre_iff hirr
  refine hF.exists_sectionFrame hcc rfl hnd (fun i j => hB _ _ (hF.contMDiff_dual i)
    (hF.contMDiff_dual j)) hJl hJ (k := k) (V := fun t => Q.verlindeFibre k (c t) (hc t))
    (fun t s => ?_) (hdim.mono fun t ht => by rw [hVL, hVL]; exact ht)
  refine ⟨fun hs => ⟨hs.1.1, hs.2.1⟩, fun hs => ?_⟩
  have hlin : ∀ p, IsComplexLinearOver (rawDeriv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
      Q.projIrr p) (J t (Q.projIrr p)) (covDeriv (𝓡 (moduliDim g n + 1)) Q.θ k s p) := hs.2
  rw [hVL, PositiveLine.IsLineOf.mem_holomorphicSections_iff (hL t) hcc,
    PositiveLine.IsLineOf.mem_smoothSections_iff (hL t) hcc]
  refine ⟨⟨hs.1, hcc.apply_rotation_mul (hs.1.mdifferentiable (by simp)) fun p v hv => ?_⟩, hlin⟩
  have h1 := hlin p v 0 (by
    rw [map_zero]
    exact ((hJl t _).map_zero.symm.trans (congrArg _ hv.symm)))
  rw [← covDerivL_apply, ← covDerivL_apply, map_zero] at h1
  rw [← covDerivL_apply]
  simpa using h1.symm

include C in
/-- **The Verlinde bundle has smooth frames** where all flat connections are irreducible. -/
theorem hasSmoothFrames : HasSmoothFrames Q k := by
  intro Γ hΓ z₀
  let y : ℝ × ℝ → EuclideanSpace ℝ (Fin N) := fun z => C.coord (Γ z.1 z.2)
  have hy : ContDiff ℝ ∞ y := C.contDiff_coord (fun z => (hΓ.1 z.1).1 z.2) hΓ.2.2
  obtain ⟨O, hO, hy₀, K, e, he, hfr⟩ := exists_verlindeFrame hirr C k (y z₀)
  have hV : ∀ z, Q.verlindeFibre k (C.lift (y z)) (C.isTeichmullerPoint_lift _) =
      Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) := fun z =>
    verlindeFibre_lift (fun h h' e m => complexStructure_congr Q e m) _ k
  have hyO := hO.preimage hy.continuous
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hyO.mem_nhds hy₀)
  let χ : ContDiffBump z₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hχ : tsupport χ ⊆ y ⁻¹' O := χ.tsupport_eq.trans_subset hεO
  let f : Fin K → ℝ × ℝ → IrrTotal Q → ℂ := fun i z => χ z • e i (y z)
  have hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => f i q.1 q.2 := fun i q => by
    by_cases hq : q.1 ∈ tsupport χ
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : (ℝ × ℝ) × IrrTotal Q => e i (y q.1) q.2) q :=
        ((he i).contMDiffAt (x := (y q.1, q.2))
          ((hO.prod isOpen_univ).mem_nhds ⟨hχ hq, mem_univ _⟩)).comp
            (f := fun q : (ℝ × ℝ) × IrrTotal Q => (y q.1, q.2)) q
            ((hy.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
      exact (χ.contDiff.contMDiff.comp contMDiff_fst).contMDiffAt.smul h1
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hq)] with x hx
      show χ x.1 • e i (y x.1) x.2 = 0
      rw [hx, Pi.zero_apply, zero_smul]
  refine ⟨K, f, hf, fun i z => ?_, fun i z v => ?_, ?_⟩
  · by_cases hz : z ∈ tsupport χ
    · rw [← hV, ← (hfr _ (hχ hz)).2]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [show f i z = 0 from (congrArg (· • e i (y z))
        (image_eq_zero_of_notMem_tsupport hz)).trans (zero_smul _ _)]
      exact zero_mem _
  · have h1 := (contMDiff_fderiv_param (hf i) v).continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun p : IrrTotal Q => (z, p))
    exact ⟨fun x => fderiv ℝ (fun z' => f i z' ⟨x, hirr ▸ trivial⟩) z v,
      h1.comp (continuous_id.subtype_mk _), fun p => rfl⟩
  · filter_upwards [χ.eventuallyEq_one, hyO.mem_nhds hy₀] with z hz hzO
    rw [show (fun i => f i z) = fun i => e i (y z) from
      funext fun i => (congrArg (· • e i (y z)) hz).trans (one_smul _ _), ← hV]
    exact ⟨(hfr _ hzO).1, (hfr _ hzO).2.ge⟩

end FurtherTheory.Faithful

end
