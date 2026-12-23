/-
Paths from metrics without perturbation to perturbations on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.TameNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlabDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.LocalVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularRebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.NearMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.SlicedAlong

/-!
# Paths from metrics to perturbations on long necks

A closed four-manifold has long necks, on which a small perturbation is given by slice terms.  Let
the metric change first, off a piece of one neck, and let the perturbation appear afterwards.  Then
the solutions along this path are compact, and slice terms on the piece of the neck detect their
obstructions.  So further small perturbations make all solutions along a path regular.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.pathFamily P hG hG1`: the metrics `G`, followed by
  the multiples of the perturbation `P`.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasNecks.exists_regular_path`: the path.
-/

open scoped Manifold ContDiff Topology Real Quaternion NNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (P : Perturbation F) {G : ℝ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
  (hG1 : ∀ t > 1 / 3, ∀ x, (G t).toFun x = 1)

/-- The coefficient of the perturbation. -/
private def weight (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 2)

private theorem weight_eq_zero {t : ℝ} (ht : t ≤ 1 / 2) : weight t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem weight_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : weight t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem weight_mem (t : ℝ) : weight t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

namespace Perturbation

/-- First the metric changes, and then the perturbation `P` appears. -/
def pathFamily : Family F ℝ where
  metric := G
  isSmoothFamily_metric := hG
  core := univ
  isCompact_core := isCompact_univ
  metric_eq_one _ _ hx := (hx (mem_univ _)).elim
  fixedTerm := 0
  Index := Unit
  localTerm _ := P
  hasCompactDomain _ := ⟨univ, isCompact_univ, fun f h hfh => by rw [(eqOn_univ f h).1 hfh]⟩
  support_subset _ := subset_univ _
  coefficient _ := weight
  contDiff_coefficient _ := Real.smoothTransition.contDiff.comp (by fun_prop)
  isSeparated t x := by
    rcases lt_or_ge t (1 / 2) with ht | ht
    · refine .inr ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt_const ht] with z hz
      exact ⟨fun h => h, fun _ => .inl (weight_eq_zero hz.le)⟩
    · refine .inl ?_
      have ht' : 1 / 3 < t := by linarith
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt ht'] with z hz
      rw [hG1 _ hz, hG1 _ ht']

variable {P hG hG1}

theorem pathFamily_term (t : ℝ) : (P.pathFamily hG hG1).term t = (weight t • P).toFun :=
  funext₂ fun A x => (zero_add _).trans (Fintype.sum_unique fun _ : Unit => weight t • P.toFun A x)

theorem pathFamily_term_one : (P.pathFamily hG hG1).term 1 = P.toFun := by
  rw [pathFamily_term, weight_eq_one (by norm_num)]
  exact funext₂ fun A x => one_smul ℝ (P.toFun A x)

theorem rebase_pathFamily_term [I.Boundaryless] [T2Space M] :
    ((P.pathFamily hG hG1).rebase 0).term 0 = 0 := funext₂ fun A x => by
  show (P.pathFamily hG hG1).term 0 ((G 0).inv.components A) x = 0
  rw [pathFamily_term, weight_eq_zero (by norm_num)]
  exact zero_smul ℝ (P.toFun _ x)

theorem pathFamily_equation {t : ℝ} (ht : 1 / 3 < t) {A : M → FormSpace} (hA : F.IsConnection A) :
    ((P.pathFamily hG hG1).problem fun _ _ => ()).equation (t, A) = (weight t • P).equation A :=
  funext fun x => congrArg₂ (· + ·)
    (QuaternionBundle.equation_of_eq_one (hG1 t ht) (hA.1.isSmoothAt x))
    (congrFun₂ (pathFamily_term t) A x)

variable [I.Boundaryless] [T2Space M]

/-- Before the perturbation appears the path is tame if one gap serves for all connections of small
energy. -/
private theorem isTameAt_of_lt {t e : ℝ} (ht : t < 1 / 2)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2)
    (he : 2 * ∫ x, F.chargeDensity 0 x ∂T.volume < e)
    (hC : ∃ C, ∀ A, F.IsConnection A → ∫ x, (F.stretch (G t)).energyDensity ((G t).components A) x
      ∂(T.stretch (G t)).volume ≤ e → F.HasGap A C) : (P.pathFamily hG hG1).IsTameAt t := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨δ, hδ, h1⟩ := hG.exists_integral_energyDensity_le F t he
  refine Family.isTameAt_of_hasGap (b := 0) ?_ (by simpa using hq) hδ
    ⟨C, h1.mono fun m hm A hA hA' => hC A hA (hm A hA hA')⟩
  filter_upwards [eventually_lt_nhds ht] with m hm A _ x
  rw [pathFamily_term, weight_eq_zero hm.le]
  exact (norm_smul (0 : ℝ) (P.toFun A x)).trans_le (by simp)

/-- The energy of solutions without perturbation where the metric is that of the frames. -/
private theorem setIntegral_energyDensity_le_of_lt {τ : ℝ} (hτ : τ < 1 / 2) {A : M → FormSpace}
    (hz : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsSolution (τ, A)) {U : Set M}
    (hU : MeasurableSet U) (hGU : ∀ x ∈ U, (G τ).toFun x = 1) :
    ∫ x in U, F.energyDensity A x ∂T.volume ≤ 2 * ∫ x, F.chargeDensity 0 x ∂T.volume := by
  have hA := hz.isField.1
  have h1 := QuaternionBundle.integral_energyDensity_stretch_le (G := G τ) hA (b := 0) fun x => by
    have h2 := congrFun hz.equation_eq_zero x
    have h3 : (P.pathFamily hG hG1).term τ A x = 0 := by
      rw [pathFamily_term, weight_eq_zero hτ.le]
      exact zero_smul ℝ (P.toFun A x)
    refine (norm_eq_zero.2 (Eq.trans ?_ h2)).le
    exact (add_zero _).symm.trans (congrArg _ h3.symm)
  rw [zero_pow two_ne_zero, zero_mul, zero_add] at h1
  refine le_trans ?_ h1
  have h4 : ∫ x in U, F.energyDensity A x ∂T.volume = ∫ x in U,
      (F.stretch (G τ)).energyDensity ((G τ).components A) x ∂(T.stretch (G τ)).volume := by
    rw [(G τ).restrict_volume hU hGU]
    refine setIntegral_congr_fun hU fun x hx => ?_
    simp only [QuaternionBundle.energyDensity, F.curvature_stretch (G τ) (hA.1.isSmoothAt x),
      hGU x hx, PropertyP.rotated_one]
  rw [h4]
  exact setIntegral_le_integral ((QuaternionBundle.continuous_energyDensity
    ((F.isConnection_components (G τ)).2 hA)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x => QuaternionBundle.energyDensity_nonneg _ _ _)

/-- Regular solutions at the start. -/
private theorem surjective_start {Q : Perturbation (F.stretch (G 0))} (hQ : Q.toFun = 0) {d : ℕ}
    (hreg : ∀ B, (F.stretch (G 0)).IsSolution Q.toFun B → Q.IsRegularPoint d B) {A : M → FormSpace}
    (hA : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsSolution (0, A))
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsLinearization (0, A) L) :
    Surjective fun J => L (0, J) := by
  have h1 : Q.toFun = ((P.pathFamily hG hG1).rebase 0).term 0 :=
    hQ.trans rebase_pathFamily_term.symm
  exact Perturbation.IsRegularPoint.surjective_linearization (P := P.pathFamily hG hG1) (l := 0)
    (hreg _ ((Family.isSolution_components_iff (P := P.pathFamily hG hG1) h1).2 hA)) hA h1 hL

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N]
  [BorelSpace N] [ConnectedSpace N] {T₀ : MetricFrame J N 3} {F₀ : QuaternionBundle T₀}
  {c : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ} {s t : ℝ}

variable (hc : F₀.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c)
  (hO : c.source = O ×ˢ univ) (hPc : F.IsSlicedAlong c P.toFun) (hst : Ioo s t ⊆ O)
  {S : SliceTerm F₀} (hPS : F.IsWeightedTermAlong c S 1 (Ioo s t) P.toFun)
  (hGs : ∀ τ, ∀ x ∈ c '' (Ioo s t ×ˢ univ), (G τ).toFun x = 1)
  {𝓣 : Set (SliceTerm F₀)} (h𝓣 : SliceTerm.Detects 𝓣) (h𝓣' : ∀ S ∈ 𝓣, S.IsSmoothTerm)
include hc hO hPc hst hPS hGs h𝓣 h𝓣'

/-- Slice terms on the piece of a cylinder detect the obstructions along the path. -/
private theorem isDetectedAt [PreconnectedSpace M] {τ : ℝ} {A : M → FormSpace}
    (hz : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsSolution (τ, A)) {C : ℝ≥0}
    (hC : F.HasGap A C) {u v : ℝ} (huv : u < v) (huv' : Ioo u v ⊆ Ioo s t)
    (hirr : ∀ r ∈ Ioo u v, QuaternionBundle.sliceForm c r A ∈ F₀.irreducibles) :
    (P.pathFamily hG hG1).IsDetectedAt
      {Q | Q.HasSmoothBounds ∧ IsCompact Q.support ∧ Q.support ⊆ c '' (Ioo s t ×ˢ univ)} τ A := by
  have hsub : c '' (Prod.fst ⁻¹' Ioo u v) ⊆ c '' (Ioo s t ×ˢ univ) :=
    image_mono fun q hq => ⟨huv' hq, mem_univ _⟩
  rcases lt_or_ge τ (1 / 2) with hτ | hτ
  · have h0 : (P.pathFamily hG hG1).term τ = fun _ _ => 0 := by
      rw [pathFamily_term, weight_eq_zero hτ.le]
      exact funext₂ fun A x => zero_smul ℝ (P.toFun A x)
    have hc' := hc.restrOpen (isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo s t ×ˢ (univ : Set N)))
    have hcs : (c.restrOpen (Ioo s t ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)).source =
        Ioo s t ×ˢ univ := inter_eq_right.2 (hO ▸ prod_mono_left hst)
    have h1 (x) (hx : x ∈ (c.restrOpen (Ioo s t ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)).target) :
        (G τ).toFun x = 1 := by
      rw [← OpenPartialHomeomorph.image_source_eq_target, hcs] at hx
      exact hGs τ x hx
    refine (Family.isDetectedAt_of_detects hc' hcs h1 hz hC
      ((MetricFrame.isProductSystem_stretch _).2
        (MetricFrame.isProductSystem_univ hc'.toIsIdentification hcs))
      (k := ()) rfl (fun q hq => congrArg Prod.fst (OpenPartialHomeomorph.left_inv _ hq)) ?_
      ⟨fun _ _ => by rw [h0], fun _ _ _ _ _ _ _ _ => by rw [h0]⟩ huv huv'
      (fun Q hQ => IsSymmetricOn.zero.congr fun A _ => by rw [hQ, h0]; rfl) hirr h𝓣
      h𝓣').mono fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.trans hsub⟩
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 huv
    exact ⟨_, trivial, OpenPartialHomeomorph.map_source _
      (hcs.symm ▸ ⟨huv' hr, trivial⟩ : (r, Classical.arbitrary N) ∈ _)⟩
  · have hτ' : 1 / 3 < τ := by linarith
    obtain ⟨κ, Ω, θ, L, J', k, hL, hS, hk, hθ, hne⟩ := hPc
    have hOc (r) (hr : r ∈ Ioo s t) (y : N) : (r, y) ∈ c.source := hO ▸ ⟨hst hr, mem_univ y⟩
    refine (Family.isDetectedAt_of_detects hc hO (fun x _ => hG1 τ hτ' x) hz hC
      ((MetricFrame.isProductSystem_stretch _).2 hL) hk hθ hne ?_ huv (huv'.trans hst)
      (fun Q hQ => ?_) hirr h𝓣 h𝓣').mono fun Q hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.trans hsub⟩
    · rw [pathFamily_term]
      exact hS.const_smul _
    · refine (((hPS.isSymmetricOn hc hOc).smul (weight τ)).mono ?_).congr fun A _ => by
        rw [hQ, pathFamily_term]
      rintro _ ⟨q, hq, rfl⟩
      have h1 := hOc _ (huv' hq) q.2
      exact ⟨c.map_source h1, by rw [mem_preimage, c.left_inv h1]; exact huv' hq⟩

end Perturbation

open Perturbation

variable {P} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η : Type*} [Fintype η] {N : η → Type*}
  [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold J ∞ (N k)]
  [∀ k, T2Space (N k)] [∀ k, CompactSpace (N k)] [∀ k, MeasurableSpace (N k)]
  [∀ k, BorelSpace (N k)] [∀ k, ConnectedSpace (N k)] {T' : ∀ k, MetricFrame J (N k) 3}
  {F' : ∀ k, QuaternionBundle (T' k)} {j : ∀ k, OpenPartialHomeomorph (ℝ × N k) M} {a b : η → ℝ}
  {S : ∀ k, SliceTerm (F' k)} [I.Boundaryless] [T2Space M] [ConnectedSpace M]

/-- **A regular path from a metric to a perturbation on long necks.**  On the necks the perturbation
`P` is given by slice terms, whose functions differ by `σ k` at most; off them it is at most `β`.
For each metric `G t` one gap serves for all connections of small energy, and for the last metric
also for those of the energy `e`.  On the slab between the times `s` and `t` of one neck the metrics
do not change, and connections of the energy `e₁` have irreducible slices there.  The connections
have the dimension `d`.  If the solutions for the first metric and those for `P` are regular, then
further small perturbations on the slab make all solutions along a path regular. -/
theorem Perturbation.HasNecks.exists_regular_path (h : P.HasNecks j a b S) {σ : η → ℝ}
    (hσ : ∀ k X Y, (F' k).IsConnection X → (F' k).IsConnection Y →
      |(S k).function X - (S k).function Y| ≤ σ k) {β δ C₀ e e₁ : ℝ}
    (hβ : ∀ A, F.IsConnection A → ∀ x ∉ ⋃ k, (j k).target, ‖P.toFun A x‖ ≤ β)
    (hδ : β ^ 2 / 2 * T.volume.real (⋃ k, (j k).target)ᶜ + 2 * ∑ k, σ k < δ)
    (hC₀ : ∀ A, F.IsConnection A → ∀ x, ‖P.toFun A x‖ ≤ C₀)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2)
    (he : C₀ ^ 2 * T.volume.real univ + 2 * ∫ x, F.chargeDensity 0 x ∂T.volume < e)
    (hC : ∃ C, ∀ A, F.IsConnection A → ∫ x, F.energyDensity A x ∂T.volume ≤ e → F.HasGap A C)
    (hP : P.IsSmoothTerm) (hT : ∀ k, T.source k ≠ univ)
    (hpos : ∀ t x, ((G t).toFun x).PosDef)
    (hGC : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ e > 2 * ∫ x, F.chargeDensity 0 x ∂T.volume, ∃ C, ∀ A,
      F.IsConnection A → ∫ x, (F.stretch (G t)).energyDensity ((G t).components A) x
        ∂(T.stretch (G t)).volume ≤ e → F.HasGap A C)
    {k : η} {c : OpenPartialHomeomorph (ℝ × N k) M} {O : Set ℝ}
    (hc : (F' k).toMetricBundle.cylinder.IsIdentification F.toMetricBundle c)
    (hO : c.source = O ×ˢ univ) (hPc : F.IsSlicedAlong c P.toFun) (hjO : Ioo (a k) (b k) ⊆ O)
    (hjc : EqOn (j k) c (j k).source) {s t : ℝ} (hs : a k < s) (hst : s ≤ t) (ht : t < b k)
    (hGs : ∀ τ, ∀ x ∈ c '' (Ioo s t ×ˢ univ), (G τ).toFun x = 1)
    (he₁ : C₀ ^ 2 * T.volume.real (c '' (Ioo s t ×ˢ univ)) +
      2 * (∫ x, F.chargeDensity 0 x ∂T.volume + δ) ≤ e₁)
    (hirr : ∀ A, F.IsConnection A → ∫ x in c '' (Ioo s t ×ˢ univ), F.energyDensity A x ∂T.volume ≤
      e₁ → ∃ u v, u < v ∧ Ioo u v ⊆ Ioo s t ∧
        ∀ r ∈ Ioo u v, QuaternionBundle.sliceForm c r A ∈ (F' k).irreducibles)
    {𝓣 : Set (SliceTerm (F' k))} (h𝓣 : SliceTerm.Detects 𝓣) (h𝓣' : ∀ S ∈ 𝓣, S.IsSmoothTerm)
    {Q : Perturbation (F.stretch (G 0))} (hQ : Q.toFun = 0) {d : ℕ} (hd0 : d ≠ 0)
    (hreg : ∀ B, (F.stretch (G 0)).IsSolution Q.toFun B → Q.IsRegularPoint d B)
    (hreg' : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint d A) {A₀ : M → FormSpace}
    (hA₀ : F.IsConnection A₀) (hd : P.problem.HasDimension ((), A₀) d) :
    ∃ (n : ℕ) (R : Fin n → Perturbation F) (hR : ∀ i, (P.pathFamily hG hG1).IsSeparatedFrom (R i))
      (l : ℝ → ℝ × (Fin n → ℝ)) (hl : ContDiff ℝ ∞ l), (∀ i, (R i).IsSmoothTerm) ∧
      (∀ t < 1 / 4, l t = (0, 0)) ∧ (∀ t > 3 / 4, l t = (1, 0)) ∧
      (∀ t, ((P.pathFamily hG hG1).withCoefficients hR).IsTameAt (l t)) ∧
      ∀ t A, ((((P.pathFamily hG hG1).withCoefficients hR).comp hl).problem
        fun _ _ => ()).IsSolution (t, A) → (∃ C, F.HasGap A C) ∧
          ∀ L, ((((P.pathFamily hG hG1).withCoefficients hR).comp hl).problem
            fun _ _ => ()).IsLinearization (t, A) L → Surjective L ∧ finrank ℝ L.ker = d + 1 := by
  have h0 : 0 ≤ δ := by
    have h1 : 0 ≤ β ^ 2 / 2 * T.volume.real (⋃ k, (j k).target)ᶜ := by positivity
    have h2 : 0 ≤ ∑ k, σ k := Finset.sum_nonneg fun k _ => (abs_nonneg _).trans
      (hσ k 0 0 (F' k).isConnection_zero (F' k).isConnection_zero)
    linarith
  have hsub : Ioo s t ⊆ Ioo (a k) (b k) := Ioo_subset_Ioo hs.le ht.le
  have himg : j k '' (Ioo s t ×ˢ univ) = c '' (Ioo s t ×ˢ univ) := image_congr fun p hp =>
    hjc (h.source_eq k ▸ ⟨hsub hp.1, trivial⟩)
  have hPS : F.IsWeightedTermAlong c (S k) 1 (Ioo s t) P.toFun := fun A hA r hr y => by
    have h1 (y : N k) : (r, y) ∈ (j k).source := h.source_eq k ▸ ⟨hsub hr, trivial⟩
    have h2 : timeSlice (A ∘ j k) r = timeSlice (A ∘ c) r := funext fun y => by
      simp only [timeSlice, comp_apply, hjc (h1 y)]
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · rw [P.apply_zero _ hA]
      exact (smul_zero (1 : ℝ) : (1 : ℝ) • (0 : ℍ[ℝ]) = 0).symm
    · rw [← hjc (h1 y), h.toFun_eq hA (h1 y) i, h2]
      exact (one_smul ℝ _).symm
  have ho : IsOpen (c '' (Ioo s t ×ˢ univ)) := c.isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_univ) (hO ▸ prod_mono_left (hsub.trans hjO))
  have htame (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : (P.pathFamily hG hG1).IsTameAt τ := by
    rcases lt_or_ge τ (1 / 2) with h1 | h1
    · obtain ⟨e, he, hC⟩ := hGC τ ⟨hτ.1, h1.le⟩
      exact isTameAt_of_lt h1 (by linarith) he hC
    · refine h.isTameAt hσ hβ hδ hC₀ hq he hC ?_
      filter_upwards [lt_mem_nhds (show 1 / 3 < τ by linarith)] with m hm
      exact ⟨_, weight_mem m, fun A hA => pathFamily_equation hm hA⟩
  have hdet (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) (A)
      (hz : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsSolution (τ, A)) :
      (P.pathFamily hG hG1).IsDetectedAt {Q | Q.HasSmoothBounds ∧ IsCompact Q.support ∧
        Q.support ⊆ c '' (Ioo s t ×ˢ univ)} τ A := by
    obtain ⟨C, hC⟩ := (htame τ hτ).exists_hasGap_of_isSolution hz
    obtain ⟨u, v, huv, huv', hirr⟩ := hirr A hz.isField.1 (by
      rcases lt_or_ge τ (1 / 2) with h1 | h1
      · refine (setIntegral_energyDensity_le_of_lt h1 hz ho.measurableSet (hGs τ)).trans
          (le_trans ?_ he₁)
        have : 0 ≤ C₀ ^ 2 * T.volume.real (c '' (Ioo s t ×ˢ univ)) := by positivity
        linarith
      · rw [← himg]
        refine (h.setIntegral_energyDensity_le hσ hβ hδ hC₀ (weight_mem τ) hz.isField.1 ?_ hs hst
          ht).trans (by rwa [himg])
        exact (pathFamily_equation (by linarith) hz.isField.1).symm.trans hz.equation_eq_zero)
    exact isDetectedAt hc hO hPc (hsub.trans hjO) hPS hGs h𝓣 h𝓣' hz hC huv huv' hirr
  have hend (t : ℝ) (ht : t ∈ ({0, 1} : Set ℝ)) (A)
      (hA : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsSolution (t, A)) (L)
      (hL : ((P.pathFamily hG hG1).problem fun _ _ => ()).IsLinearization (t, A) L) :
      Surjective fun J => L (0, J) := by
    rcases ht with rfl | rfl
    · exact surjective_start hQ hreg hA hL
    · have h1 : P.toFun = (P.pathFamily hG hG1).term 1 := pathFamily_term_one.symm
      have h2 (x) : ((P.pathFamily hG hG1).metric 1).toFun x = 1 := hG1 1 (by norm_num) x
      exact (hreg' _ ((Family.isSolution_iff_of_eq_one h2 h1).2 hA)).surjective_of_eq_one h2 h1 hA
        hL
  have hdA := Family.hasDimension_of_hasDimension (P := P.family Unit) (l := ()) (d := d)
    (by simpa only [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] using hd)
    (fun _ => .one) hA₀ (P' := P.pathFamily hG hG1) (hpos 0) hA₀
  obtain ⟨n, R, l, hl, h1, h2, h3, h4⟩ := Family.exists_regular_path_withCoefficients
    (P := P.pathFamily hG hG1) (c₀ := id)
    (𝓠 := {Q | Q.HasSmoothBounds ∧ IsCompact Q.support ∧ Q.support ⊆ c '' (Ioo s t ×ˢ univ)})
    (by exact hasSmoothBounds_zero.isSmoothTerm) (fun _ => hP) (fun Q hQ => hQ.1.isSmoothTerm)
    (fun Q hQ => Family.isSeparatedFrom_of_subset hQ.2.1.isClosed ho hQ.2.2 hGs) hT hpos
    contDiff_id htame hdet hend hd0 hA₀ hdA
  exact ⟨n, fun i => R i, _, l, hl, fun i => (R i).2.1.isSmoothTerm, h1, h2, h3, h4⟩

end FurtherProofs.InstantonKnot
