/-
Bounds of the forms which see a slice far out on an end, at the solutions of small dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TrajectoryLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransfer

/-!
# Forms on slices far out

A form on the irreducible connections over a slice of an end gives forms on the connections over the
four-manifold, one for each time.  At the solutions of a small dimension these have one bound for
all large times.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.cylinder`: the equations on the
  cylinders over the slices are regular.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isFormBound_slice`: the
  bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace SliceDatum

variable {N : SliceDatum J}

/-- The linearised equation at translates, for forms which are cut off. -/
private theorem deformation_add_deriv_translate [J.Boundaryless] {D c : ℝ × N.Slice → FormSpace}
    (hc : N.bundle.cylinder.IsConnection c) {φ : ℝ → ℝ} (s : ℝ) {p : ℝ × N.Slice}
    (hφ : φ =ᶠ[𝓝 p.1] 1) :
    N.bundle.cylinder.deformation (D ∘ translate N.Slice s)
        (fun q => φ q.1 • c (translate N.Slice s q)) p +
      N.perturbation.deriv (D ∘ translate N.Slice s)
        (fun q => φ q.1 • c (translate N.Slice s q)) p =
        N.bundle.cylinder.deformation D c (translate N.Slice s p) +
          N.perturbation.deriv D c (translate N.Slice s p) := by
  have h1 : (fun q => φ q.1 • c (translate N.Slice s q)) =ᶠ[𝓝 p] c ∘ translate N.Slice s := by
    filter_upwards [continuous_fst.continuousAt.eventually hφ] with q hq
    rw [hq, Pi.one_apply, one_smul]
    rfl
  refine congrArg₂ (· + ·) ((QuaternionBundle.deformation_congr rfl h1).trans ?_) ?_
  · have h2 (i : Fin 4) : N.bundle.cylinder.forms.deriv i (c ∘ translate N.Slice s) p =
        N.bundle.cylinder.forms.deriv i c (translate N.Slice s p) :=
      (N.bundle.toMetricBundle.isIdentification_translate s).forms.deriv_comp (mem_univ p)
        (hc.1.isDiffAt _) i
    simp only [QuaternionBundle.deformation_eq, h2]
    rfl
  · have h2 : timeSlice (fun q => φ q.1 • c (translate N.Slice s q)) p.1 =
        timeSlice c (translate N.Slice s p).1 := funext fun y => by
      rw [timeSlice, hφ.self_of_nhds, Pi.one_apply, one_smul]
      rfl
    exact congrArg (fun b => (1 : ℝ) • headForm 3 ℍ[ℝ] (N.term.deriv
      (timeSlice D (translate N.Slice s p).1) b p.2)) h2

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {d : ℤ} {R : ℝ}

namespace QuaternionBundle.Ends

variable [J.Boundaryless]

/-- **The equations on the cylinders over the slices** of a regular equation are regular. -/
theorem IsRegularUpTo.cylinder (hW : W.IsRegularUpTo P d) (k : κ) :
    (N k).cylinder.IsRegularUpTo (N k).perturbation d where
  isMorse i := by rcases i with i | i <;> exact hW.isMorse k
  isCylindrical := (N k).isCylindricalAfter_family.isCylindrical
  isRegularTo x := by
    have h : SliceDatum.limits (x (.inl 0)) (x (.inr 0)) = x := funext fun i => by
      rcases i with i | i <;> rw [Subsingleton.elim i 0] <;> rfl
    exact h ▸ hW.isRegularTo_perturbation k (x (.inl 0)) (x (.inr 0))
  isRegularTo_perturbation i s t := by
    rcases i with i | i <;> exact hW.isRegularTo_perturbation k s t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
/-- Times of an end, counted from the time `t`. -/
private theorem abs_sign_mul_sub (W : F.Ends N ε) (k : κ) (s t : ℝ) :
    |ε k * (s + ε k * t) - t| = |s| := by
  rw [show ε k * (s + ε k * t) - t = ε k * s by linear_combination t * W.sign_mul_self k]
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]

variable [BoundarylessManifold I M] {A : M → FormSpace}

/-- Solutions of the linearised equation on an end, as forms on the cylinder. -/
private theorem exists_tangent_cylinder {k : κ} (hP : (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hR : 0 ≤ R) (hA : F.IsConnection A) {D : ℝ × (N k).Slice → FormSpace}
    (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p : ℝ × (N k).Slice, R + 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map)
    {b : M → FormSpace} (hb : F.IsConnection b) (hb2 : eLpNorm b 2 T.volume ≠ ⊤)
    (hbA : ∀ x, F.deformation A b x + P.deriv A b x = 0) :
    ∃ c, (N k).bundle.cylinder.IsConnection c ∧
      (∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → c =ᶠ[𝓝 p] b ∘ (W.endAt k).map) ∧
        ∀ p : ℝ × (N k).Slice, R + 1 < ε k * p.1 →
          (N k).bundle.cylinder.deformation D c p + (N k).perturbation.deriv D c p = 0 := by
  obtain ⟨c, hc, hcb, -⟩ := W.exists_isConnection (k := k) hb
  refine ⟨c, hc, hcb, fun p hp => ?_⟩
  have hO : IsOpen {p : ℝ × (N k).Slice | R + 1 < ε k * p.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have h0 : (N k).bundle.cylinder.values.IsSmooth 0 := MetricBundle.isSmooth_zero
  refine MetricBundle.eqOn_of_ae_eq hO
    (fun x _ => ((N k).perturbation.isSmooth_deformation_add_deriv hD hc).isSmoothAt x)
    (fun x _ => h0.isSmoothAt x) ?_ hp
  filter_upwards [(W.endAt k).isIdentification.toIsIdentification.ae_comp
    (Perturbation.ae_majorant_ne_top (P := P) hb.1 hb2)] with q hq hqR
  have h1 (y : (N k).Slice) : R + 1 < ε k * (q.1, y).1 := hqR
  have h2 : (1 : ℝ) ≤ R + 1 := le_add_of_nonneg_left hR
  have h3 : q ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (zero_lt_one.trans_le (h2.trans (h1 q.2).le))
  rw [← deformation_add_deriv_map hP hR hA hb ((lt_add_one R).trans (h1 q.2)) (hq h3)
    (fun y => (hDA _ (h1 y).le).eq_of_nhds) (fun y => (hcb _ (h2.trans (h1 y).le)).eq_of_nhds)
    (hcb _ (h2.trans (h1 q.2).le)), hbA]
  rfl

/-- Solutions and their variations near the time `t` of an end, as forms on the cylinder. -/
private theorem exists_forms_cylinder {k : κ} (hP : (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hR : 0 ≤ R) (hA : F.IsSolution P.toFun A) {m : ℕ} {b : Fin m → M → FormSpace}
    (hb : ∀ i, F.IsConnection (b i)) (hb2 : ∀ i, eLpNorm (b i) 2 T.volume ≠ ⊤)
    (hbA : ∀ i x, F.deformation A (b i) x + P.deriv A (b i) x = 0) (t : ℝ) :
    ∃ D, (N k).bundle.cylinder.IsConnection D ∧ ∃ c : Fin m → ℝ × (N k).Slice → FormSpace,
      (∀ i, (N k).bundle.cylinder.IsConnection (c i) ∧ HasCompactSupport (c i)) ∧
        ∀ p : ℝ × (N k).Slice, |p.1| + R + 2 ≤ t →
          (D p = A ((W.endAt k).map (p.1 + ε k * t, p.2)) ∧
            (N k).perturbation.equation D p = 0) ∧
              ∀ i, c i p = b i ((W.endAt k).map (p.1 + ε k * t, p.2)) ∧
                (N k).bundle.cylinder.deformation D (c i) p +
                  (N k).perturbation.deriv D (c i) p = 0 := by
  obtain ⟨D, hD, hDA⟩ := (hP.isSolutionAfter hA).exists_isSolutionOn hA.isConnection
    (lt_add_one R) (by positivity)
  choose c hc hcb hcD using fun i => exists_tangent_cylinder hP hR hA.isConnection
    hD.isConnection hDA (hb i) (hb2 i) (hbA i)
  set r := max (t - R - 2) 0
  let f : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by positivity, by linarith⟩
  have h1 {p : ℝ × (N k).Slice} (hp : |p.1| + R + 2 ≤ t) :
      R + 1 < ε k * (translate _ (ε k * t) p).1 := by
    have h2 := neg_le_of_abs_le (W.abs_sign_mul_sub k p.1 t).le
    have h3 : R + 1 < ε k * (p.1 + ε k * t) := by linarith
    exact h3
  have h2 {p : ℝ × (N k).Slice} (hp : |p.1| + R + 2 ≤ t) : p.1 ∈ Metric.ball 0 (r + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [le_max_left (t - R - 2) 0]
  have hD' := hD.comp_translate (ε k * t)
  refine ⟨D ∘ translate _ (ε k * t), hD'.isConnection,
    fun i q => f q.1 • c i (translate _ (ε k * t) q), fun i => ⟨?_, ?_⟩, fun p hp => ⟨⟨?_, ?_⟩,
      fun i => ⟨?_, ?_⟩⟩⟩
  · exact ((hc i).comp_translate _).smul (f.contDiff.contMDiff.comp contMDiff_fst)
  · refine .intro ((isCompact_closedBall (0 : ℝ) (r + 2)).prod isCompact_univ) fun q hq => ?_
    beta_reduce
    rw [f.zero_of_le_dist (not_lt.1 fun h => hq ⟨Metric.mem_closedBall.2 h.le, mem_univ _⟩),
      zero_smul]
  · exact (hDA _ (h1 hp).le).eq_of_nhds
  · refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · exact (zero_add _).trans ((N k).perturbation.apply_zero p hD'.isConnection)
    · refine Eq.trans ?_ (hD'.selfDualCurvature_add p.1 ?_ p.2 i)
      · exact congrArg (_ + ·) (congrArg (fun a : FormSpace => a i.succ) (one_smul ℝ _))
      · exact (h1 hp).le
  · beta_reduce
    rw [f.one_of_mem_closedBall (Metric.ball_subset_closedBall (h2 hp)), one_smul]
    exact (hcb i _ ((le_add_of_nonneg_left hR).trans (h1 hp).le)).eq_of_nhds
  · exact (SliceDatum.deformation_add_deriv_translate (hc i) _
      (f.eventuallyEq_one_of_mem_ball (h2 hp))).trans (hcD i _ (h1 hp))

omit [BoundarylessManifold I M] in
/-- The norm in `L²` of a form near the time `t` of an end, on the cylinder. -/
private theorem eLpNorm_cylinder_le {k : κ} {t m : ℝ} (hm : m < t)
    {c : ℝ × (N k).Slice → FormSpace} {b : M → FormSpace} (hb : MemLp b 2 T.volume)
    (hcb : ∀ p : ℝ × (N k).Slice, |p.1| ≤ m → c p = b ((W.endAt k).map (p.1 + ε k * t, p.2))) :
    eLpNorm c 2 ((N k).frame.cylinder.volume.restrict {p | |p.1| ≤ m}) ≤
      eLpNorm b 2 (T.volume.restrict (W.piece k (Icc (t - m) (t + m)))) := by
  have hid := (W.endAt k).isIdentification.toIsIdentification
  have hS : MeasurableSet (W.piece k (Icc (t - m) (t + m))) :=
    (W.endAt k).map.open_target.measurableSet.inter
      (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Icc)
  set Z : Set (ℝ × (N k).Slice) := {p | |p.1| ≤ m}
  have hZ : MeasurableSet Z := measurableSet_le (by fun_prop) measurable_const
  let e : ℝ × (N k).Slice ≃ₜ ℝ × (N k).Slice :=
    (Homeomorph.addRight (ε k * t)).prodCongr (.refl _)
  have he : MeasurePreserving e (N k).frame.cylinder.volume (N k).frame.cylinder.volume := by
    rw [MetricFrame.volume_cylinder]
    exact (measurePreserving_add_right volume (ε k * t)).prod (.id _)
  have hg := hb.indicator hS
  have h1 : Z.indicator c = (W.endAt k).map.source.indicator
      ((W.piece k (Icc (t - m) (t + m))).indicator b ∘ (W.endAt k).map) ∘ e := funext fun p => by
    have h2 : ε k * (e p).1 ∈ Icc (t - m) (t + m) ↔ |p.1| ≤ m := by
      rw [← W.abs_sign_mul_sub k p.1 t, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add',
        mem_Icc, sub_le_iff_le_add]
      rfl
    have h3 (h : e p ∈ (W.endAt k).map.source) :
        (W.endAt k).map (e p) ∈ W.piece k (Icc (t - m) (t + m)) ↔ |p.1| ≤ m := by
      have h4 : W.time ((W.endAt k).map (e p)) = ε k * (e p).1 := W.isEndSystem.apply_map k _ h
      rw [← h2, ← h4]
      exact and_iff_right ((W.endAt k).map.map_source h)
    rw [Function.comp_apply]
    by_cases hp : |p.1| ≤ m
    · have h4 : e p ∈ (W.endAt k).map.source :=
        ((W.endAt k).mem_source_map _).2 ((sub_pos.2 hm).trans_le (h2.2 hp).1)
      rw [indicator_of_mem (s := Z) hp, indicator_of_mem h4, Function.comp_apply,
        indicator_of_mem ((h3 h4).2 hp), hcb p hp]
      rfl
    · rw [indicator_of_notMem (s := Z) hp, eq_comm]
      refine indicator_apply_eq_zero.2 fun h4 => ?_
      exact indicator_of_notMem (mt (h3 h4).1 hp) b
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hZ, h1, eLpNorm_comp_measurePreserving
    (hid.memLp_indicator_comp hg).1 he, hid.eLpNorm_indicator_comp hg.1,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hS]
  exact eLpNorm_indicator_le _

end QuaternionBundle.Ends

/-- **Forms on slices far out** have one bound at the solutions of small dimension. -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_isFormBound_slice [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [Finite κ]
    {N : κ → SliceDatum J} {W : F.Ends N ε} (hW : W.IsRegularUpTo P d) (hd : d ≤ 7)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (k : κ) {l : ℕ}
    {Ψ : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) l}
    {Ψ' : SectionForm (N k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (l + 1)}
    (hΨ : (N k).bundle.forms.IsExtDeriv (N k).bundle.irreducibles Ψ Ψ')
    (hΨb : (N k).bundle.IsBasic (N k).bundle.irreducibles Ψ) :
    ∃ (B : ℝ≥0) (t₀ : ℝ), ∀ t ≥ t₀,
      P.IsFormBound {A | ∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)}
        (fun n => W.piece k (Icc (t - n) (t + n))) B
          (Ψ.comap (sliceForm (W.endAt k).map (ε k * t))) := by
  by_contra! hB
  have h0 (n : ℕ) : ∃ t : ℝ, n ≤ t ∧ ∃ A, ∃ b : Fin l → Unit × F.imaginaryForms.smoothSections,
      (∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)) ∧
        (∀ i, b i ∈ P.problem.tangentSpace ((), A)) ∧
          (∀ i, T.fadingNorm (fun n : ℕ => W.piece k (Icc (t - n) (t + n)))
            (fun x => toForm ((b i).2.1 x)) ≤ 1) ∧
              n < ‖Ψ.comap (sliceForm (W.endAt k).map (ε k * t)) A
                fun i x => toForm ((b i).2.1 x)‖ₑ := by
    obtain ⟨t, ht, h⟩ := hB n n
    by_contra! h'
    exact h (Perturbation.isFormBound_of_le_one fun A hA b hb hb1 => h' t ht A b hA hb hb1)
  choose t ht A b hA hb hb1 hbn using h0
  have htt : Tendsto t (hyperfilter ℕ) atTop := tendsto_atTop_mono ht
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  obtain ⟨s, s', d', hd', B, hB, hAB⟩ :=
    (hW.hasSmallLimits hE hE' hM hd hA).hasEndLimit (k := k) htt fun h => h.elim
  have := (hW.isMorse k).connectedSpace
  have hE4 : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  have hN := (hW.cylinder k).mono hd'
  obtain ⟨C, hC⟩ := hN.exists_isSliceBound (hd'.trans hd) hE4 hE' (N k).exists_time_pos
  obtain ⟨g, hg, hgB, hgy⟩ := hC _ B hB
  -- the solutions and their variations on the cylinder
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  have hP : (W.toEnd k).IsSliceTermAfter P.toFun (max R 0) :=
    fun A hA t y ht => hR k A hA t y ((le_max_left _ _).trans_lt ht)
  have hA' (n : ℕ) : F.IsSolution P.toFun (A n) :=
    isSolution_of_mem_solutions ((hA n).imp fun x hx => ⟨hx.1, hx.2.1⟩)
  have hbc (n : ℕ) (i : Fin l) : F.IsConnection fun x => toForm ((b n i).2.1 x) :=
    isConnection_toForm (MetricBundle.isJet_smoothJet (b n i).2).isSmooth
  have hb2 (n : ℕ) (i : Fin l) : eLpNorm (fun x => toForm ((b n i).2.1 x)) 2 T.volume ≠ ⊤ :=
    (eLpNorm_toForm_smoothSection _).trans_ne enorm_ne_top
  have hbA (n : ℕ) (i : Fin l) (x : M) : F.deformation (A n) (fun x => toForm ((b n i).2.1 x)) x +
      P.deriv (A n) (fun x => toForm ((b n i).2.1 x)) x = 0 := by
    obtain ⟨z, hz⟩ := hA n
    obtain ⟨L, hL, -⟩ := hz.2.2
    exact Perturbation.deformation_add_deriv_eq_zero hL hz.1.isField.1 hz.1.isField.2
      (F.imaginaryForms.isEmbedded hS) (hb n i) x
  choose D hD c hc hDA using fun n =>
    exists_forms_cylinder hP (le_max_right R 0) (hA' n) (hbc n) (hb2 n) (hbA n) (t n)
  have hU {L : Set (ℝ × (N k).Slice)} (hL : IsCompact L) : ∃ m : ℕ, ∀ p ∈ L, |p.1| ≤ m := by
    obtain ⟨m, hm⟩ := hL.bddAbove_image (f := fun p => |p.1|) (by fun_prop)
    exact ⟨⌈m⌉₊, fun x hx => (hm (mem_image_of_mem _ hx)).trans (Nat.le_ceil m)⟩
  have hev (m : ℕ) : ∀ᶠ n in hyperfilter ℕ, ∀ p : ℝ × (N k).Slice, |p.1| ≤ m →
      |p.1| + max R 0 + 2 ≤ t n :=
    (htt.eventually_ge_atTop (m + max R 0 + 2)).mono fun n hn p hp => by linarith
  have h1 (L : Set (ℝ × (N k).Slice)) (hL : IsCompact L) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in hyperfilter ℕ, ∃ u ∈ (N k).bundle.cylinder.gaugeGroup, ∀ p ∈ L,
        ‖(N k).bundle.cylinder.gaugeTransform u (D n) p -
          (N k).bundle.cylinder.gaugeTransform g B p‖ ≤ δ := by
    obtain ⟨m, hm⟩ := hU hL
    filter_upwards [hAB m δ hδ, hev m] with n ⟨u, hu, h⟩ hn
    refine ⟨u * g, (N k).bundle.cylinder.gaugeGroup.mul_mem hu hg, fun p hp => ?_⟩
    rw [gaugeTransform_mul hu hg, norm_gaugeTransform_sub_gaugeTransform (hg.2 p)]
    refine le_of_eq_of_le (congrArg (‖· - B p‖) (PiLp.ext fun i => ?_)) (h p (hm p hp))
    rw [gaugeTransform_apply, gaugeTransform_apply, (hDA n p (hn p (hm p hp))).1.1]
  have h2 (L : Set (ℝ × (N k).Slice)) (hL : IsCompact L) : ∃ C : ℝ≥0, ∀ᶠ n in hyperfilter ℕ,
      ∀ i, eLpNorm (c n i) 2 ((N k).frame.cylinder.volume.restrict L) ≤ C := by
    obtain ⟨m, hm⟩ := hU hL
    refine ⟨⟨Real.exp m, Real.exp_nonneg _⟩, ?_⟩
    filter_upwards [hev m, htt.eventually_gt_atTop (m : ℝ)] with n hn hmn i
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (fun p hp => hm p hp) le_rfl)).trans
      ((eLpNorm_cylinder_le hmn ⟨(hbc n i).1.stronglyMeasurable.aestronglyMeasurable,
        (hb2 n i).lt_top⟩ fun p hp => ((hDA n p (hn p hp)).2 i).1).trans ?_)
    refine (T.eLpNorm_le_fadingNorm (fun m : ℕ => W.piece k (Icc (t n - m) (t n + m))) _ m).trans
      ((mul_le_of_le_one_right' (hb1 n i)).trans_eq ?_)
    exact ENNReal.ofReal_eq_coe_nnreal _
  obtain ⟨χ, hχ⟩ := (N k).cylinder.isEndSystem.exists_isSlowCutoff
  have hj := (N k).bundle.cylinder.toMetricBundle.isIdentification_refl
  have h3 : (N k).bundle.cylinder.forms.IsExtDeriv
      {A | sliceForm id 0 A ∈ (N k).bundle.irreducibles} (Ψ.comap (sliceForm id 0))
        (Ψ'.comap (sliceForm id 0)) := hΨ.comap fun hU hB hB' =>
    ⟨(isSmoothFamily_sliceForm hj (fun _ => mem_univ _) hU hB).1, fun _ hp => hB' hp,
      (isSmoothFamily_sliceForm hj (fun _ => mem_univ _) hU hB).2⟩
  have h4 := hΨb.comap_slice hj (t := 0) fun _ => mem_univ _
  have h5 := SliceDatum.isNeighbourhood_slice hN (isCompact_singleton (x := 0))
    (A := (N k).bundle.cylinder.gaugeTransform g B) ⟨_, hgy.1, hgy.2.1⟩
  simp only [mem_singleton_iff, forall_eq] at h5
  obtain ⟨C', hC'⟩ := hgB.exists_eventually_enorm_le hE4 hχ (N k).cylinder.isEndSystem.isExhaustion
    (isSolution_of_mem_solutions ⟨_, hgy.1, hgy.2.1⟩)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hD
    (fun L hL => (hU hL).elim fun m hm => (hev m).mono fun n hn p hp =>
      (hDA n p (hn p (hm p hp))).1.2) h1 (fun n i => (hc n i).1)
    (fun n i => ((hc n i).1.1.memLp 2 (hc n i).2).2.ne) h2
    (fun L hL => (hU hL).elim fun m hm => (hev m).mono fun n hn i p hp =>
      ((hDA n p (hn p (hm p hp))).2 i).2) h3 h4 h5
  have h6 : ∀ᶠ n in hyperfilter ℕ, ⌈C'⌉₊ ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  obtain ⟨n, hn, hn', hn0⟩ := (hC'.and (h6.and (hev 0))).exists
  have h7 (y : (N k).Slice) := hDA n (0, y) (hn0 _ (by simp))
  simp only [zero_add] at h7
  refine (hbn n).not_ge (le_trans (le_of_eq (congrArg (‖·‖ₑ) ?_)) (hn.trans ?_))
  · have h8 : sliceForm (W.endAt k).map (ε k * t n) (A n) = sliceForm id 0 (D n) :=
      funext fun y => by
        rw [restriction_apply, restriction_apply, ← (h7 y).1.1]
        rfl
    have h9 (i : Fin l) : sliceForm (W.endAt k).map (ε k * t n) (fun x => toForm ((b n i).2.1 x)) =
        sliceForm id 0 (c n i) := funext fun y => by
      rw [restriction_apply, restriction_apply, ← ((h7 y).2 i).1]
      rfl
    exact (congrArg (Ψ · _) h8).trans (congrArg (Ψ _) (funext h9))
  · exact_mod_cast (Nat.le_ceil C').trans (Nat.cast_le.2 hn')

end FurtherProofs.InstantonKnot
