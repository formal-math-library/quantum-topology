/-
The gauge fixing of a one-form on a four-orbifold with a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeFixing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.WeakJet
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.CurvatureFamily

/-!
# Gauge fixing of one-forms

Let the covariant derivative of a connection `A` on a four-orbifold bound test sections in `L²`.
Then each smooth square integrable one-form `b` is the sum of a form without covariant divergence
and of the covariant derivative of a section, and all of these are smooth.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.memLoc_succ_of_deriv`: a section has one
  derivative more than its covariant derivative.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_covDivergence_eq_zero`: gauge fixing.
-/

open scoped Quaternion ENNReal NNReal
open Set MeasureTheory Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (convergesInMean_top_bilin im_eq_self isDiracSymbol_valueSymbol mapForm
  valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The bracket of the curvature and a section, by components. -/
private theorem QuaternionBundle.curvatureBracket_eq {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {A : M → FormSpace} {η : M → ℍ[ℝ]} (x : M) : F.curvatureBracket A η x =
    WithLp.toLp 2 fun i => ⁅selfDualForm (F.selfDualCurvature A) x i, η x⁆ :=
  PiLp.ext fun i => Fin.cases (by
    show (0 : ℍ[ℝ]) = 0 * η x - η x * 0
    rw [zero_mul, mul_zero, sub_zero]) (fun _ => rfl) i

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- A section has one derivative more than its covariant derivative. -/
theorem MetricBundle.IsLocalJet.memLoc_succ_of_deriv {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g) {m : ℕ}
    (hf : F.MemLoc m f) (hg : F.forms.MemLoc m g) : F.MemLoc (m + 1) f :=
  InstantonKnot.MetricBundle.IsLocalJet.memLoc_succ_of_deriv h.comp_proj hf hg

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A b ζ : M → FormSpace} {η : M → ℍ[ℝ]}

omit [T2Space M] [SigmaCompactSpace M] in
/-- Brackets of a smooth form and a section. -/
private theorem memLoc_lie (hA : F.forms.IsSmooth A) {m : ℕ} (hη : F.MemLoc m η) :
    F.forms.MemLoc m fun x => WithLp.toLp 2 fun i => ⁅A x i, η x⁆ :=
  (F.isParallelPairing_lie.flip.forms.flip.memLoc_of_isSmooth hA hη).congr_ae
    (ae_of_all _ fun _ => rfl)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The bracket of the curvature and a section is as regular as the section. -/
private theorem memLoc_curvatureBracket (hA : F.forms.IsSmooth A) {m : ℕ} (hη : F.MemLoc m η) :
    F.values.MemLoc m (F.curvatureBracket A η) :=
  ((F.isParallelPairing_lie.tensor T.values).memLoc_of_isSmooth (F.isSmooth_selfDualCurvature hA)
    hη).congr_ae (ae_of_all _ fun x => (curvatureBracket_eq x).symm)

omit [SigmaCompactSpace M] in
/-- A section is as regular as its covariant derivative. -/
private theorem IsCovariantJet.memLoc (hη : F.IsCovariantJet A η ζ) (hA : F.forms.IsSmooth A)
    {m : ℕ} (hζ : F.forms.MemLoc m ζ) : F.MemLoc (m + 1) η := by
  have hj := hη.isLocalJet fun K hK => hA.memLp_restrict ∞ hK
  induction m with
  | zero => exact hj.memLoc
  | succ m ih =>
    have h1 := ih (hζ.of_le m.le_succ)
    exact hj.memLoc_succ_of_deriv h1 ((hζ.sub (memLoc_lie hA h1)).congr_ae
      (ae_of_all _ fun _ => rfl))

omit [SigmaCompactSpace M] in
/-- **Gauge fixing.**  A smooth square integrable one-form is, up to the covariant derivative of a
smooth section, without covariant divergence. -/
theorem exists_covDivergence_eq_zero (hA : F.IsConnection A) {C : ℝ≥0} (hC : F.HasGap A C)
    (hb : F.IsConnection b) (hb2 : MemLp b 2 T.volume) :
    ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ F.IsCovariantJet A ξ (F.covForm A ξ) ∧
      ∀ x, F.covDivergence A (b - F.covForm A ξ) x = 0 := by
  have hA' (K : Set M) (hK : IsCompact K) : MemLp A ∞ (T.volume.restrict K) :=
    hA.1.memLp_restrict ∞ hK
  obtain ⟨η, ζ, hη, -, horth, -⟩ := exists_covariantProjection hA' hC.hasPrimitives hb2
  have hj := hη.isLocalJet hA'
  -- the equation for the part in the slice
  set k : M → FormSpace := fun x => b x - ζ x
  set g : M → FormSpace := fun x => selfDualPart (F.deformation A b x) - F.curvatureBracket A η x
  have hk2 : MemLp k 2 T.volume := hb2.sub hη.memLp_deriv
  have hk0 (x : M) (i : Fin 4) : (k x i).re = 0 := by
    simp [k, hb.2 x i, hη.re_deriv_eq_zero x i]
  have hs : F.values.IsSmooth fun x => selfDualPart (F.deformation A b x) :=
    F.isParallel_selfDualPart.isSmooth (MetricBundle.isSmooth_iff.2 fun x =>
      isSmoothAt_deformation (hA.1.isSmoothAt x) (hb.1.isSmoothAt x))
  have hc (K : Set M) (hK : IsCompact K) :
      MemLp (F.curvatureBracket A η) 2 (T.volume.restrict K) := by
    have h1 := (convergesInMean_top_bilin (mapForm 4 ∘ₗ
      (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip).flip).flip.toContinuousBilinearMap
        ((F.isSmooth_selfDualCurvature hA.1).memLp_restrict ∞ hK)
          (.const (hη.memLp.restrict K))).2.1
    exact h1.ae_eq (ae_of_all _ fun x => (curvatureBracket_eq x).symm)
  have hg (K : Set M) (hK : IsCompact K) : MemLp g 2 (T.volume.restrict K) :=
    (hs.memLp_restrict 2 hK).sub (hc K hK)
  have hAf {f : M → FormSpace} (hf : MemLp f 2 T.volume) (K : Set M) (hK : IsCompact K) :
      MemLp (fun x => formBracket (A x) (f x)) 2 (T.volume.restrict K) :=
    (convergesInMean_top_bilin formBracket (hA' K hK) (.const (hf.restrict K))).2.1
  have h1 {f : M → FormSpace} (hf : ∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K))
      (K : Set M) (hK : IsCompact K) : MemLp f 1 (T.volume.restrict K) := by
    have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hf K hK).mono_exponent one_le_two
  have hw : F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) k fun x =>
      g x - formBracket (A x) (k x) := by
    refine IsCoclosed.isWeakSolution horth hA hk2 hk0 hg
      (((F.isWeakSolution_selfDualPart A hb.1).sub (F.isWeakSolution_covForm hA.1 hj)
      (h1 fun K _ => hb2.restrict K) (h1 fun K _ => hη.memLp_deriv.restrict K)
      (h1 fun K hK => (hs.memLp_restrict 2 hK).sub (selfDualPart.comp_memLp' (hAf hb2 K hK)))
      (h1 fun K hK => (hc K hK).sub (selfDualPart.comp_memLp' (hAf hη.memLp_deriv K hK)))).congr
        (ae_eq_refl _) (ae_of_all _ fun x => ?_))
    simp only [g, k, map_sub]
    rw [sub_sub_sub_comm]
    rfl
  -- it is smooth, and so is the section
  obtain ⟨a, hka, ha⟩ := hw.exists_isLocalJet F.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (fun K _ => hk2.restrict K)
    fun K hK => (hg K hK).sub (hAf hk2 K hK)
  have hF := F.isParallelPairing_formBracket
  have hζ {m : ℕ} (h : F.forms.MemLoc m k) : F.forms.MemLoc m ζ :=
    ((hb.1.memLoc m).sub h).congr_ae (ae_of_all _ fun x => sub_sub_cancel _ _)
  have hE (x : M) : finrank ℝ E = 4 := have : Nonempty M := ⟨x⟩; T.finrank_eq
  obtain ⟨w, hws, hkw⟩ : ∃ w, F.forms.IsSmooth w ∧ k =ᵐ[T.volume] w := by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · exact ⟨0, MetricBundle.isSmooth_iff.2 fun x => hM.elim x, ae_of_all _ fun x => hM.elim x⟩
    refine hka.exists_isSmooth (hE x) F.isParallelSymbol_valueSymbol isDiracSymbol_valueSymbol
      (Z := fun x => formBracket (A x)) (κ := g)
      (fun x u hu => F.onCover.isParallelPairing_formBracket.isSmoothAt
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hA.1 x) hu) (hF.const_smul 0)
      (ha.mono fun x hx => ?_) fun m hm => (hs.memLoc _).sub
        (memLoc_curvatureBracket hA.1 ((hη.memLoc hA.1 (hζ hm)).of_le (m + 1).le_succ))
    rw [hx]
    simp
  obtain ⟨v₀, hv₀, hηv₀⟩ := MetricBundle.exists_isSmooth_of_forall_memLoc fun m =>
    (hη.memLoc hA.1 (hζ ((hws.memLoc m).congr_ae hkw.symm))).of_le m.le_succ
  set v : M → ℍ[ℝ] := fun x => (v₀ x).im
  have hv : F.IsSmooth v := F.isParallel_im.isSmooth hv₀
  have hηv : η =ᵐ[T.volume] v := hηv₀.mono fun x hx => by
    rw [← im_eq_self (hη.re_eq_zero x), hx]
  have hζv : ζ =ᵐ[T.volume] F.covForm A v := by
    filter_upwards [(hj.congr hηv (ae_eq_refl _)).ae_eq hv.isLocalJet, hηv] with x hx hx'
    ext i : 1
    have h2 : ζ x i - ⁅A x i, η x⁆ = F.deriv i v x := congrArg (· i) hx
    rw [covForm_apply, ← h2, hx', sub_add_cancel]
  -- the equation at each point
  have hbv := hb.1.sub (isSmooth_covForm hA.1 hv)
  have hkb : k =ᵐ[T.volume] b - F.covForm A v := hζv.mono fun x hx => congrArg (b x - ·) hx
  obtain ⟨φ, hφ, hφη, hφζ⟩ := hη.exists_seq
  refine ⟨v, hv, ⟨fun _ => rfl, fun x i => re_covForm A (hv.isDiffAt x) (fun _ => rfl) i, φ, hφ,
    hφη.congr (fun _ => .rfl) hηv, hφζ.congr (fun _ => .rfl) hζv⟩, ?_⟩
  refine fun x => MetricBundle.eqOn_of_ae_eq (g := 0) isOpen_univ
    (fun x _ => (isSmooth_covDivergence hA.1 hbv).isSmoothAt x) (fun x _ => ?_) ?_ (mem_univ x)
  · exact isTest_zero.isSmooth.isSmoothAt x
  filter_upwards [ha, hkb, (hka.congr hkb (ae_eq_refl a)).ae_eq hbv.isLocalJet] with x hx h2 h3 _
  rw [h3, h2] at hx
  have h4 : F.deformation A (b - F.covForm A v) x = g x :=
    (deformation_eq _ _ x).trans (eq_sub_iff_add_eq.1 hx)
  exact (congrArg (· 0) h4).trans (sub_zero 0)

end QuaternionBundle

end FurtherProofs.Orbifold
