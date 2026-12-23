/-
For coprime rank and degree the flat sections detect the maps of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Concentration
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FlatRatio
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.Detection
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.QuantumRep.SUnCoprime
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Flat sections detect the maps of the moduli space

Let rank and degree be coprime, and let automorphisms of the extended surface group, one for each of
infinitely many levels, fix the flat sections of the projectivised Verlinde bundles and act on the
moduli space by one map `β`.  If `β` moved a point, sections of high level with a peak near this
point would extend to flat sections whose peak is near the preimage of the point at the translate of
the marking; but averages over flat sections hardly move at high level.

## Main definitions

* `FurtherTheory.Faithful.HasPeaks`: holomorphic sections with peaks everywhere.

## Main result

* `FurtherTheory.Faithful.detectsMaps_of_coprime`: the map is the identity.
-/

open Bundle Filter FlatConnection MeasureTheory Manifold FurtherNotions.ExplicitFormula Set
  QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups ComplexConjugate Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- **The average of a function that vanishes where a function is concentrated** is small. -/
theorem exists_ratio_le_of_isConcentrated {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {w : X → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x) {V : Set X} (hV : IsOpen V)
    (hne : V.Nonempty) :
    ∃ D, 0 ≤ D ∧ ∀ (U : Set X) (ε : ℝ) (F : X → ℂ) (f : X → ℝ), IsOpen U → Continuous F →
      Continuous f → IsConcentrated U V ε F → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x ∈ U, f x = 0) →
      (∫ x, f x * (w x * Complex.normSq (F x)) ∂μ) / (∫ x, w x * Complex.normSq (F x) ∂μ) ≤
        ε ^ 2 * D := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨xa, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw.continuousOn
  obtain ⟨xb, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hw.continuousOn
  have hμV : μ V ≠ 0 := hV.measure_ne_zero μ ⟨x₀, hx₀⟩
  have hD : 0 ≤ w xb * μ.real univ / (w xa * μ.real V) :=
    div_nonneg (mul_nonneg (hw0 _).le measureReal_nonneg) (mul_nonneg (hw0 _).le measureReal_nonneg)
  refine ⟨_, hD, fun U ε F f hU hF hf hc hf01 hfU => ?_⟩
  have hint : ∀ {h : X → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [Complex.normSq_eq_norm_sq]
  have hcw : Continuous fun x => w x * ‖F x‖ ^ 2 := hw.mul (hF.norm.pow 2)
  have h0 : ∀ x, 0 ≤ w x * ‖F x‖ ^ 2 := fun x => mul_nonneg (hw0 x).le (sq_nonneg _)
  refine div_le_of_le_mul₀ (integral_nonneg h0) (mul_nonneg (sq_nonneg _) hD) (le_trans ?_
    (setIntegral_compl_le_of_isConcentrated hc hU.measurableSet hV.measurableSet hμV (hw0 xa)
      (fun x => ⟨ha (mem_univ x), hb (mem_univ x)⟩) (hint hcw)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Uᶜ) fun x hx => by
    rw [hfU x (not_not.1 hx), zero_mul]]
  exact setIntegral_mono (hint (hf.mul hcw)).integrableOn (hint hcw).integrableOn fun x =>
    mul_le_of_le_one_left (h0 x) (hf01 x).2

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **Peaks**: for one point of Teichmüller space every non-empty open set of the moduli space
contains a point at which some holomorphic section of some level is larger than anywhere outside
the set. -/
def HasPeaks : Prop :=
  ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
    ∀ U : Set (SpecialUnitaryModuli g n d), IsOpen U → U.Nonempty →
      ∃ k, ∃ F ∈ Q.globalSections k h hh, ∃ (x : Q.Total) (r : ℝ), 0 ≤ r ∧ r < ‖F x‖ ∧
        ∀ y, Q.proj y ∉ U → ‖F y‖ ≤ r

/-- Smooth coordinates of Teichmüller space join any two of its points by a smooth path. -/
theorem exists_isSmoothMarkingCurve {N : ℕ}
    {Θ : (SurfaceGroupExtension g →* SL(2, ℝ)) → EuclideanSpace ℝ (Fin N)}
    {σ : EuclideanSpace ℝ (Fin N) → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hσ : ∀ y, IsTeichmullerPoint (σ y))
    (hσs : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun y => (markedGenerator (σ y) x).1 i j)
    (hΘ : ∀ h, IsTeichmullerPoint h → SameMarkedStructure h (σ (Θ h)))
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') :
    ∃ c, IsSmoothMarkingCurve c ∧ SameMarkedStructure h (c 0) ∧ SameMarkedStructure h' (c 1) :=
  ⟨fun t => σ (Θ h + t • (Θ h' - Θ h)), ⟨fun t => hσ _, fun x i j =>
    (hσs x i j).comp (contDiff_const.add (contDiff_id.smul contDiff_const))⟩,
    by simpa using hΘ h hh, by simpa using hΘ h' hh'⟩

/-- A flat section takes proportional values at two markings of one point of Teichmüller space. -/
theorem exists_eq_smul_of_sameMarkedStructure {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u T) {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : SameMarkedStructure h h') : ∃ a : ℂ, a ≠ 0 ∧ T h' = a • T h := by
  obtain ⟨a, ha⟩ := hT.2.1 h h' e.1 e.2.1 e
  exact ⟨a, fun h0 => (hT.1 h' e.2.1).2 (by rw [ha, h0, zero_smul]), ha⟩

/-- **For coprime rank and degree the flat sections of infinitely many levels detect the maps of the
moduli space.** -/
theorem detectsMaps_of_coprime (hd : Nat.Coprime d.val n) (hQ : Q.IsAmple)
    (hF : HasLevelFormula Q) (hU : ∀ k, IsUniqueUpToScalars Q k) (hE : HasPeaks Q)
    (hP : ∀ k u, HasHeatLaws Q k u → HasSmoothFlatSections Q k u)
    (hT : ∀ h h' : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h →
      IsTeichmullerPoint h' → ∃ c, IsSmoothMarkingCurve c ∧ SameMarkedStructure h (c 0) ∧
        SameMarkedStructure h' (c 1)) :
    DetectsMaps Q := by
  intro u hu K hK α Ψ hΨT hKα k₁ hk₁ x₀
  by_contra hx₀
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  set β : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d := fun m => α k₁ • m with hβ
  have hβc : Continuous β := Q.isQuotientMap_proj.continuous_iff.2 <|
    (Q.isQuotientMap_proj.continuous.comp (Ψ k₁).toHomeomorph.continuous).congr fun p =>
      (Ψ k₁).rel_proj p
  have : CompactSpace (SpecialUnitaryModuli g n d) :=
    ⟨by simpa only [Q.isQuotientMap_proj.surjective.range_eq] using
      isCompact_range Q.isQuotientMap_proj.continuous⟩
  obtain ⟨A, hA, hAo, B, hB, hBo, hAB⟩ := exists_open_nhds_disjoint_closure hx₀
  -- the circle bundle is a closed manifold
  have hall : {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d} = univ := by
    rw [irreducibleModuli_eq_univ hd]
    exact preimage_univ
  have : CompactSpace (IrrTotal Q) :=
    isCompact_iff_compactSpace.1 (hall ▸ isCompact_univ : IsCompact {p : Q.Total | _})
  let _ : MeasurableSpace (IrrTotal Q) := borel _
  have : BorelSpace (IrrTotal Q) := ⟨rfl⟩
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡 (moduliDim g n + 1)) (M := IrrTotal Q)
  have := Riemannian.volumeMeasure_isFiniteMeasure G
  have := Riemannian.volumeMeasure_isOpenPosMeasure G
  -- concentrated sections and the path
  obtain ⟨h, hh, hpeak⟩ := hE
  obtain ⟨k₀, F₀, hF₀, x, r, hr0, hr, hrU⟩ := hpeak (B ∩ β ⁻¹' A) (hBo.inter (hAo.preimage hβc))
    ⟨x₀, hB, hA⟩
  obtain ⟨V, hV, hxV, hconc⟩ := exists_concentrated_globalSections Q hQ
    (hall ▸ dense_univ) hF₀ hr0 hr hrU
  obtain ⟨c, hc, hc0, hc1⟩ := hT h _ hh ((hKα k₁ hk₁ k₁ hk₁).2 h hh).1
  obtain ⟨w, hw, hw0, hest⟩ := exists_weight_flat_ratio_le G hF hU hc
  -- a function that is different on the two sets
  let pr : IrrTotal Q → SpecialUnitaryModuli g n d := fun p => Q.proj p.1
  have hpr : Continuous pr := Q.isQuotientMap_proj.continuous.comp continuous_subtype_val
  have hprs : Function.Surjective pr := fun m => by
    obtain ⟨y, hy⟩ := Q.isQuotientMap_proj.surjective m
    exact ⟨⟨y, hall.ge (mem_univ y)⟩, hy⟩
  obtain ⟨f, hfA, hfB, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    (𝓡 (moduliDim g n + 1)) (isClosed_closure (s := A) |>.preimage (hβc.comp hpr))
    (isClosed_closure (s := B) |>.preimage (hβc.comp hpr)) (hAB.preimage _)
  obtain ⟨C, hC, hCf⟩ := hest f f.contMDiff
  have hwc : ∀ t, Continuous fun p => w (t, p) := fun t =>
    hw.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨D₀, hD₀, hR₀⟩ := exists_ratio_le_of_isConcentrated (Riemannian.volumeMeasure G) (hwc 0)
    (fun p => hw0 _) (hV.preimage hpr) ((hprs (Q.proj x)).imp fun y hy => by rwa [mem_preimage, hy])
  obtain ⟨D₁, hD₁, hR₁⟩ := exists_ratio_le_of_isConcentrated (Riemannian.volumeMeasure G) (hwc 1)
    (fun p => hw0 _) (hV.preimage (hβc.comp hpr))
    ((hprs ((α k₁)⁻¹ • Q.proj x)).imp fun y hy => by
      show α k₁ • pr y ∈ V
      rwa [hy, smul_inv_smul])
  -- a high level among those at which the classes act by one map
  set ε := 1 / (4 * (D₀ + D₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεD : ε ^ 2 * D₀ + ε ^ 2 * D₁ ≤ 1 / 4 := by
    have h1 : ε * (D₀ + D₁ + 1) = 1 / 4 := by rw [hε]; field_simp
    have h2 : ε ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hconc ε hε0)
  obtain ⟨k, hk, hkN⟩ : ∃ k ∈ K, max N ⟨⌈4 * C⌉₊ + 1, Nat.succ_pos _⟩ < k := hK.exists_gt _
  obtain ⟨F, hF, hFc⟩ := hN k ((le_max_left _ _).trans hkN.le)
  have hkC : C / k ≤ 1 / 4 := by
    have h1 : ⌈4 * C⌉₊ + 1 < (k : ℕ) := (le_max_right _ _).trans_lt hkN
    have h2 : 4 * C ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    rw [div_le_div_iff₀ (Nat.cast_pos.2 k.pos) (by norm_num)]
    linarith
  -- the flat section through it
  obtain ⟨x', hx'⟩ := hprs (Q.proj x)
  have hs0 : F ∘ Subtype.val ≠ (0 : IrrTotal Q → ℂ) := fun h0 => by
    obtain ⟨r, hr, hFV, -⟩ := hFc
    have h1 := hFV x'.1 (show pr x' ∈ V from hx' ▸ hxV)
    rw [show F x'.1 = 0 from congrFun h0 x', norm_zero] at h1
    linarith
  obtain ⟨T, hTf, hTh, hTs⟩ := hP k (u k) (hu k) h hh _ hF.2 hs0
  obtain ⟨a₀, ha₀, e₀⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf hc0
  obtain ⟨a₁, ha₁, e₁⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf hc1
  obtain ⟨a₂, ha₂, e₂⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf ((hKα k hk k₁ hk₁).2 h hh)
  obtain ⟨b, e₃⟩ := hΨT k hk T hTf h hh
  have hb : b ≠ 0 := fun h0 => (hTf.1 _ ((hKα k hk k hk).2 h hh).1).2 (by rw [e₃, h0, zero_smul])
  have hT₀ : IsConcentrated (pr ⁻¹' (B ∩ β ⁻¹' A)) (pr ⁻¹' V) ε (T (c 0)) := by
    rw [e₀, hTh]
    exact (hFc.comp Subtype.val).const_smul ha₀
  have hΨ : ∀ p, Q.proj ((Ψ k).restrict p).1 = β (pr p) := fun p => by
    rw [(Ψ k).restrict_apply, (Ψ k).rel_proj]
    exact (hKα k hk k₁ hk₁).1 _
  have hT₁ : IsConcentrated ((β ∘ pr) ⁻¹' (B ∩ β ⁻¹' A)) ((β ∘ pr) ⁻¹' V) ε (T (c 1)) := by
    rw [e₁, e₂, e₃, hTh]
    have h1 := (((hFc.comp fun p => ((Ψ k).restrict p).1).const_smul hb).const_smul
      ha₂).const_smul ha₁
    rwa [← preimage_comp, ← preimage_comp, show Q.proj ∘ (fun p => ((Ψ k).restrict p).1) =
      β ∘ pr from funext hΨ] at h1
  have hTc : ∀ t, Continuous (T (c t)) := fun t => (hTf.1 (c t) (hc.1 t)).1.1.1.continuous
  have r₀ := hR₀ _ ε _ f ((hBo.inter (hAo.preimage hβc)).preimage hpr) (hTc 0)
    f.contMDiff.continuous hT₀ hf01 fun y hy => hfA (subset_closure hy.2)
  have r₁ := hR₁ _ ε _ (fun p => 1 - f p) ((hBo.inter (hAo.preimage hβc)).preimage (hβc.comp hpr))
    (hTc 1) (continuous_const.sub f.contMDiff.continuous) hT₁
    (fun y => ⟨sub_nonneg.2 (hf01 y).2, sub_le_self _ (hf01 y).1⟩)
    fun y hy => sub_eq_zero.2 (hfB (subset_closure hy.1)).symm
  have hd := hCf k (u k) (hu k) T hTf (hTs c hc)
  have hint : ∀ {m : IrrTotal Q → ℝ}, Continuous m → Integrable m (Riemannian.volumeMeasure G) :=
    fun hm => hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Continuous fun y => w (1, y) * Complex.normSq (T (c 1) y) :=
    (hwc 1).mul (Complex.continuous_normSq.comp (hTc 1))
  have hpos : 0 < ∫ y, w (1, y) * Complex.normSq (T (c 1) y) ∂(Riemannian.volumeMeasure G) := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 (hTf.1 (c 1) (hc.1 1)).2
    exact hm.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun y => mul_nonneg (hw0 _).le (Complex.normSq_nonneg _))
      (mul_ne_zero (hw0 _).ne' fun h0 => hy (Complex.normSq_eq_zero.1 h0))
  simp only [sub_mul, one_mul] at r₁
  have hfm : Continuous fun y => f y * (w (1, y) * Complex.normSq (T (c 1) y)) :=
    f.contMDiff.continuous.mul hm
  rw [integral_sub (hint hm) (hint hfm), sub_div, div_self hpos.ne'] at r₁
  linarith [(abs_le.1 hd).2]

end FurtherTheory.Faithful

end
