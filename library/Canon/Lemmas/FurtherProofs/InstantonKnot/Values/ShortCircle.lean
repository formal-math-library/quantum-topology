/-
The numbers of products with a torus which have long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.ProductStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NeckPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.BandSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.LinePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.LongCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.MetricPath

/-!
# Numbers of products with a torus which have long necks

The product of a surface and a torus has long necks, on which a small perturbation is given by slice
terms.  The second circle of the torus is long, and one piece of a neck lies over an arc of it.  Off
this arc the circle is made shorter, until the numbers without perturbation are known.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasNecks.hasNumbers`: the numbers of the perturbation.
-/

open scoped Manifold ContDiff Topology Real Quaternion NNReal ENNReal
open Set Manifold MeasureTheory Filter Function Module
open Manifold (FlatTorus)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [MeasurableSpace B] [BorelSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {T₂ : MetricFrame I B 2} {α : ℝ × ℝ → B} {a : ℝ} {c : ℝ≥0}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η : Type*} [Fintype η] {N : η → Type*}
  [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold J ∞ (N k)]
  [∀ k, T2Space (N k)] [∀ k, CompactSpace (N k)] [∀ k, MeasurableSpace (N k)]
  [∀ k, BorelSpace (N k)] [∀ k, ConnectedSpace (N k)] {T' : ∀ k, MetricFrame J (N k) 3}
  {F' : ∀ k, QuaternionBundle (T' k)} {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  {F : QuaternionBundle T} {P : Perturbation F}
  {j : ∀ k, OpenPartialHomeomorph (ℝ × N k) (B × FlatTorus 2)} {a₁ b₁ : η → ℝ}
  {S : ∀ k, SliceTerm (F' k)}

/-- One gap for all connections of small energy. -/
private theorem MetricFrame.IsBand.exists_hasGap_of_isIsometry (hα : T₂.IsBand α a c) {v : ℝ → ℝ}
    {G₁ : (T₂.prod squareTorus).Stretch}
    (hG₁ : ∀ x y, G₁.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (y 1))⁻¹])
    (hT : ((T₂.prod squareTorus).stretch G₁).IsIsometry T (.refl _))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t])) {e : ℝ}
    (he : a ^ 2 * (c * e) < ∫ t in 0..1, v t) :
    ∃ C, ∀ A, F.IsConnection A → ∫ x, F.energyDensity A x ∂T.volume ≤ e → F.HasGap A C := by
  obtain ⟨C, hC⟩ := hα.exists_hasGap hG₁ (G := 1) (by rwa [T.stretch_one]) hF he
  refine ⟨C, fun A hA hA' => hC A hA (le_trans (le_of_eq ?_) hA')⟩
  have h0 : (T.stretch 1).volume = T.volume := by rw [T.stretch_one]
  rw [h0]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : (1 : T.Stretch).toFun x = 1 := rfl
  simp only [QuaternionBundle.energyDensity, F.curvature_stretch 1 (hA.1.isSmoothAt x), h1,
    PropertyP.rotated_one]

open Perturbation

/-- **The numbers of a perturbation on long necks** over the product of a surface and a torus are
those for the metrics without perturbation for which the second circle has the line element `w`.  It
has the line element `v` at first, and these are equal over a piece of one neck.  The perturbation
is at most `β`, and the functions of the slice terms differ by `σ k` at most. -/
theorem Perturbation.HasNecks.hasNumbers (h : P.HasNecks j a₁ b₁ S) {σ : η → ℝ}
    (hσ : ∀ k X Y, (F' k).IsConnection X → (F' k).IsConnection Y →
      |(S k).function X - (S k).function Y| ≤ σ k) {β : ℝ}
    (hβ : ∀ A, F.IsConnection A → ∀ x, ‖P.toFun A x‖ ≤ β)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume + (β ^ 2 / 2 *
      T.volume.real (⋃ k, (j k).target)ᶜ + 2 * ∑ k, σ k) < 2 * π ^ 2)
    (hP : P.IsSmoothTerm) (hα : T₂.IsBand α a c)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t]))
    {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv0 : ∀ t, 0 < v t) (hv1 : Function.Periodic v 1)
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 < w t) (hw1 : Function.Periodic w 1)
    {G₁ : (T₂.prod squareTorus).Stretch}
    (hG₁ : ∀ x y, G₁.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (y 1))⁻¹])
    (hT : ((T₂.prod squareTorus).stretch G₁).IsIsometry T (.refl _))
    (hev : a ^ 2 * (c * (β ^ 2 * T.volume.real univ + 2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) <
      ∫ t in 0..1, v t)
    (hew : a ^ 2 * (c * (2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) < ∫ t in 0..1, w t)
    {k : η} {i : OpenPartialHomeomorph (ℝ × N k) (B × FlatTorus 2)} {O : Set ℝ}
    (hi : (F' k).toMetricBundle.cylinder.IsIdentification F.toMetricBundle i)
    (hO : i.source = O ×ˢ univ) (hPi : F.IsSlicedAlong i P.toFun) (hjO : Ioo (a₁ k) (b₁ k) ⊆ O)
    (hji : EqOn (j k) i (j k).source) {s t : ℝ} (hs : a₁ k < s) (hst : s ≤ t) (ht : t < b₁ k)
    {Φ : B × FlatTorus 1 ≃ₜ N k}
    (hΦ : (T₂.prod squareCircle).IsIsometry (T' k) Φ.toOpenPartialHomeomorph) {θ : ℝ → ℝ}
    (hθ : ∀ r ∈ Ioo s t, ∀ p, i (r, Φ p) = (p.1, torusPoint p.2 (θ r)))
    (hvw : ∀ r ∈ Ioo s t, v (θ r) = w (θ r))
    (he : a ^ 2 * (c * (β ^ 2 * T.volume.real (i '' (Ioo s t ×ˢ univ)) + 4 * π ^ 2)) <
      √π * (t - s))
    {𝓣 : Set (SliceTerm (F' k))} (h𝓣 : SliceTerm.Detects 𝓣) (h𝓣' : ∀ S ∈ 𝓣, S.IsSmoothTerm)
    {β₀ : B × FlatTorus 2 → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} {p q : ℝ}
    (hβ₀ : IsClosedBivector T β₀)
    (hstart : ∀ (G : T.Stretch) (G₀ : (T₂.prod squareTorus).Stretch), (∀ x y,
      G₀.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (w (y 1))⁻¹]) →
      ((T₂.prod squareTorus).stretch G₀).IsIsometry (T.stretch G) (.refl _) →
        (F.stretch G).HasNumbers (T.carryBivector (T.stretch G) β₀) p q)
    (hd : P.problem.HasDimension ((), 0) 4)
    (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint 4 A) :
    (P.family Unit).IsProperAt () ∧ P.HasNumbers β₀ p q := by
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨G, G₀, u, hG, hpos, hG1, hGs, hu, hu0, hG₀, hiso⟩ :=
    exists_linePath hv hv0 hv1 hw hw0 hw1 hG₁ hT
  have hTs (k) : T.source k ≠ univ := (hF 0 (by simp) 0).source_ne_univ k
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_sub_iff_add_lt'.2 hq)
  rw [lt_sub_iff_add_lt'] at hδ'
  have hac : Continuous fun e : ℝ => a ^ 2 * (c * e) := by fun_prop
  obtain ⟨e₀, he₀, hev'⟩ := ((hac.tendsto _).eventually_lt_const hev).exists_gt
  have hC := hα.exists_hasGap_of_isIsometry hG₁ hT hF hev'
  have hGC : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ e > 2 * ∫ x, F.chargeDensity 0 x ∂T.volume, ∃ C, ∀ A,
      F.IsConnection A → ∫ x, (F.stretch (G t)).energyDensity ((G t).components A) x
        ∂(T.stretch (G t)).volume ≤ e → F.HasGap A C := by
    intro τ _
    have h1 : a ^ 2 * (c * (2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) <
        ∫ y in 0..1, ((1 - u τ) * w y + u τ * v y) := by
      have h2 : a ^ 2 * (c * (2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) < ∫ y in 0..1, v y := by
        refine lt_of_le_of_lt ?_ hev
        gcongr
        exact le_add_of_nonneg_left (by positivity)
      rw [intervalIntegral.integral_add ((hw.continuous.const_mul _).intervalIntegrable _ _)
        ((hv.continuous.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      exact (convex_Ioi (𝕜 := ℝ) _) (mem_Ioi.2 hew) (mem_Ioi.2 h2) (sub_nonneg.2 (hu τ).2)
        (hu τ).1 (by ring)
    obtain ⟨e, he, he'⟩ := ((hac.tendsto _).eventually_lt_const h1).exists_gt
    exact ⟨e, he, hα.exists_hasGap (hG₀ τ) (hiso τ) hF he'⟩
  have hGs' : ∀ τ, ∀ x ∈ i '' (Ioo s t ×ˢ univ), (G τ).toFun x = 1 := by
    rintro τ _ ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
    obtain ⟨p, rfl⟩ := Φ.surjective y
    obtain ⟨z, hz⟩ := FlatTorus.proj_surjective p.2
    rw [hθ r hr, ← hz, torusPoint_proj]
    exact hGs τ _ _ (hvw r hr)
  have hirr : ∀ A, F.IsConnection A → ∫ x in i '' (Ioo s t ×ˢ univ), F.energyDensity A x ∂T.volume ≤
      β ^ 2 * T.volume.real (i '' (Ioo s t ×ˢ univ)) + 4 * π ^ 2 → ∃ u v, u < v ∧
        Ioo u v ⊆ Ioo s t ∧ ∀ r ∈ Ioo u v,
          QuaternionBundle.sliceForm i r A ∈ (F' k).irreducibles := by
    intro A hA hA'
    have h1 : Continuous fun ε : ℝ => √π * (t - ε - (s + ε)) := by fun_prop
    obtain ⟨ε, hε', hε⟩ := ((h1.tendsto 0).eventually_const_lt (by simpa using he)).exists_gt
    have h2 : Icc (s + ε) (t - ε) ⊆ Ioo s t := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h3 := (setIntegral_mono_set ((QuaternionBundle.continuous_energyDensity
      hA).integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn (ae_of_all _
        fun x => F.energyDensity_nonneg A x)
          (image_mono (f := i) (prod_mono_left (t := univ) h2)).eventuallyLE).trans hA'
    obtain ⟨u, v, huv, huv', h4⟩ := hα.exists_Ioo_subset_irreducibles hΦ hF
      (hi.restrOpen (isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo s t ×ˢ (univ : Set (N k)))))
      (inter_eq_right.2 (hO ▸ prod_mono_left ((Ioo_subset_Ioo hs.le ht.le).trans hjO))) hθ h2 hA
      (lt_of_le_of_lt (by gcongr; exact h3) hε)
    exact ⟨u, v, huv, huv'.trans (Ioo_subset_Icc_self.trans h2), h4⟩
  have hstart := hstart (G 0) (G₀ 0) (by simpa [hu0] using hG₀ 0) (hiso 0)
  obtain ⟨n, R, hR, l, hl, hRs, hl0, hl1, htame, hreg'⟩ := h.exists_regular_path (hG := hG)
    (hG1 := hG1) hσ (fun A hA x _ => hβ A hA x) hδ hβ hδ' he₀ hC hP hTs hpos hGC hi hO hPi hjO hji
    hs hst ht hGs' (by linarith) hirr h𝓣 h𝓣' (Q := 0) rfl four_ne_zero
    (fun _ hB => hstart.isRegularPoint hB) hreg F.isConnection_zero hd
  have h0 : (0 : Perturbation (F.stretch (G 0))).toFun =
      (((P.pathFamily hG hG1).withCoefficients hR).rebase (0, 0)).term (0, 0) :=
    funext₂ fun A x => by
      have h1 : (P.pathFamily hG hG1).term 0 ((G 0).inv.components A) x = 0 :=
        congrFun₂ rebase_pathFamily_term A x
      show 0 = ((P.pathFamily hG hG1).withCoefficients hR).term (0, 0) ((G 0).inv.components A) x
      simp [Family.withCoefficients_term, h1]
  have h1 : P.toFun = ((P.pathFamily hG hG1).withCoefficients hR).term (1, 0) :=
    funext₂ fun A x => by
      simp [Family.withCoefficients_term, pathFamily_term_one]
  refine ⟨(h.isTameAt hσ (fun A hA x _ => hβ A hA x) hδ hβ hδ' he₀ hC (.of_forall fun _ => ⟨1,
    ⟨zero_le_one, le_rfl⟩, fun A hA => funext fun x => congrArg₂ (· + ·)
      (QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt x))
        ((congrFun₂ (P.family_term ()) A x).trans (one_smul ℝ _).symm)⟩)).isProperAt hTs, ?_⟩
  exact .of_path_of_eq_one (P := (P.pathFamily hG hG1).withCoefficients hR) (hc := hl)
    hasSmoothBounds_zero.isSmoothTerm (Sum.rec (fun _ => hP) hRs) hl0 hl1 (fun t _ => hreg' t)
    (fun t _ => (htame t).isProperAt hTs) hβ₀ (hβ₀.carryBivector (T.isPositive_stretch (G 0)).symm)
    (G 0).areHomologous_carryBivector h0 hstart (fun x => hG1 1 (by norm_num) x) h1

end FurtherProofs.InstantonKnot
