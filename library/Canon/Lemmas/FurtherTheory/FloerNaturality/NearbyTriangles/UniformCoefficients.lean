/-
Coefficients of the equation of a triangle along families that converge uniformly.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyEndCloseness

/-!
# Convergence of the coefficients along uniformly converging families

Families of almost complex structures over the triangle may converge uniformly up to the vertices
without being paths in the ends.  What matters for the equation of a triangle in a chart family is
that the structures are close with one derivative in the point of the manifold, uniformly over the
punctured triangle: deep in the ends the chart family does not change, so its coefficients there
are those of the structure at a point of a compact set.

## Main definitions

* `FurtherTheory.FloerNaturality.ComeTogether l G G'`: two families of fields of endomorphisms
  come together with one derivative, uniformly on compact sets of charts.

## Main results

* `FurtherTheory.FloerNaturality.ComeTogether.eventually_chart_close`: so do their coefficients on
  compact sets of a chart family.
* `FurtherTheory.FloerNaturality.ComeTogether.eventually_coefficients_close`: the convergence of
  the coefficients on the punctured strip.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap FloerAnalysis
open HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis.GLUB (chartA chartB fibreDeriv baseDeriv)
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)
open Complex (equivRealProdCLM)

noncomputable section

namespace FurtherTheory.FloerNaturality

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {κ : Type*} {l : Filter κ}
  {G G' : κ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Two families of fields of endomorphisms come together along the filter, with one derivative in
the point of the manifold, uniformly on compact sets of charts. -/
def ComeTogether (l : Filter κ)
    (G G' : κ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ (x₀ : X) (C : Set E), IsCompact C → C ⊆ (extChartAt 𝓘(ℝ, E) x₀).target → ∀ ε > 0,
    ∀ᶠ k in l, ∀ y ∈ C,
      ‖coefficients (fun _ => G k) x₀ (0, y) - coefficients (fun _ => G' k) x₀ (0, y)‖ ≤ ε ∧
      ‖fderiv ℝ (fun y => coefficients (fun _ => G k) x₀ (0, y)) y -
        fderiv ℝ (fun y => coefficients (fun _ => G' k) x₀ (0, y)) y‖ ≤ ε

/-- **Coefficients on compact sets.**  On a compact set of a chart family the coefficients of two
families of fields that come together do so, with one derivative along the fibre. -/
theorem ComeTogether.eventually_chart_close [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    {Φ : (ℝ × ℝ) × E → X} {V : Set ((ℝ × ℝ) × E)} (hG : ComeTogether l G G') (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible)
    (hs : ∀ᶠ k in l, ∀ x₀, DifferentiableOn ℝ (fun y => coefficients (fun _ => G k) x₀ (0, y))
        (extChartAt 𝓘(ℝ, E) x₀).target ∧
      DifferentiableOn ℝ (fun y => coefficients (fun _ => G' k) x₀ (0, y))
        (extChartAt 𝓘(ℝ, E) x₀).target)
    {K : Set ((ℝ × ℝ) × E)} (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ q ∈ K,
      IsCloseAt ε (fun w => chartA Φ (fun _ => G k) (q.1, w))
          (fun w => chartA Φ (fun _ => G' k) (q.1, w)) q.2 ∧
        IsCloseAt ε (fun w => chartB Φ (fun _ => G k) (q.1, w))
          (fun w => chartB Φ (fun _ => G' k) (q.1, w)) q.2 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s s' hs h => h.mono fun i hi q hq => hi q (hs hq))
    (fun s s' h h' => (h.and h').mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q)) fun q₀ hq₀ => ?_
  obtain ⟨U, x₀, g, hU, hqU, hg, hgT, hUM⟩ := exists_chart_close hV hΦ hinv (hKV hq₀)
  obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hqU)
  have hL := isCompact_closedBall q₀ δ
  obtain ⟨M, hM, h⟩ := hUM _ hδU hL
  refine ⟨closedBall q₀ δ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q₀ hδ), ?_⟩
  filter_upwards [hs, hG x₀ (g '' closedBall q₀ δ)
    (hL.image_of_continuousOn (hg.continuousOn.mono hδU))
    (image_subset_iff.2 fun q hq => hgT (hδU hq)) (ε / M) (by positivity)] with k hsk hk q hq
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds (hgT (hδU hq))
  have := h (G k) (G' k) q hq ((hsk x₀).1.differentiableAt hnhds)
    ((hsk x₀).2.differentiableAt hnhds) _ (hk _ (mem_image_of_mem g hq))
  rwa [mul_div_cancel₀ ε hM.ne'] at this

end Chart

section Triangle

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T M : ℝ} {γ : ℝ → ℝ × ℝ}
  {Z : Set (ℝ × ℝ)} {ι P : Type*} {f : Filter ι} {F : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **Closeness of the coefficients along uniformly converging families.**  When families come
together with one, uniformly over the punctured triangle, the coefficient of `∂ξ/∂t`, the scaled
term of order zero and their derivatives in the fibre converge uniformly on the strip without the
origin times a smaller ball. -/
theorem ComeTogether.eventually_coefficients_close
    (hF : ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => F k.1 k.2) fun k => F₀ k.2)
    (hE : IsEndReduction Φ ρ R T M γ Z) (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hs : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (F i) x₀) (familyDomain (Fin d → ℂ) x₀))
    (hs₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients F₀ x₀) (familyDomain (Fin d → ℂ) x₀))
    (hsq : ∀ i, ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      F i z q (F i z q w) = -w)
    (hsq₀ : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      F₀ z q (F₀ z q w) = -w)
    (c : P) {r : ℝ} (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖triangleLead Φ (fun _ : P => F i) q (c, w) -
          triangleLead Φ (fun _ : P => F₀) q (c, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : P => F i) q (c, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : P => F₀) q (c, w)) w‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : P => F i) q (c, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : P => F₀) q (c, w)‖ ≤ ε ∧
        ‖Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => F i) q (c, w)) w -
          Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => F₀) q (c, w)) w‖ ≤ ε := by
  -- the chart family along the curve across the end at the puncture
  set π : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (γ q.1.2, q.2)
  have hπ : ContDiff ℝ ∞ π :=
    (hE.contDiff_curve.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  have hV' : IsOpen (π ⁻¹' V) := h.isOpen_source.preimage hπ.continuous
  have hΦ' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => Φ (γ q.1.2, q.2)) (π ⁻¹' V) :=
    h.contMDiffOn.comp (f := π) hπ.contMDiff.contMDiffOn fun q hq => hq
  have hinv : ∀ q ∈ π ⁻¹' V, (fibreDeriv (fun q => Φ (γ q.1.2, q.2)) q).IsInvertible :=
    fun q hq => by
      obtain ⟨⟨σ, s⟩, w⟩ := q
      rw [(chart_coefficients_along_curve hE.contDiff_curve ((h.contMDiffOn.contMDiffAt
        (h.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)) fun _ => F₀ 0).1]
      exact h.isInvertible _ hq
  -- smoothness of the structures at each point of the disc
  have hslice : ∀ G : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X,
      (∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients G x₀) (familyDomain (Fin d → ℂ) x₀)) →
      ∀ z ∈ puncturedTriangle, ∀ x₀,
        DifferentiableOn ℝ (fun y => coefficients (fun _ => G z) x₀ (0, y))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := fun G hG z hz x₀ =>
    ((hG x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
      ⟨hz, hy⟩).differentiableOn (by simp)
  have hs' : ∀ᶠ k in f ×ˢ 𝓟 puncturedTriangle, ∀ x₀,
      DifferentiableOn ℝ (fun y => coefficients (fun _ => F k.1 k.2) x₀ (0, y))
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∧
      DifferentiableOn ℝ (fun y => coefficients (fun _ => F₀ k.2) x₀ (0, y))
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target :=
    eventually_prod_principal_iff.2 (Eventually.of_forall fun i z hz x₀ =>
      ⟨hslice _ (hs i) z hz x₀, hslice _ hs₀ z hz x₀⟩)
  -- closeness on compact sets
  have hr' : closedBall (0 : Fin d → ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hA := hF.eventually_chart_close h.isOpen_source h.contMDiffOn h.isInvertible hs'
    (K := (Z ∪ γ '' Icc 0 1) ×ˢ closedBall (0 : Fin d → ℂ) r)
    ((hE.isCompact.union (isCompact_Icc.image hE.contDiff_curve.continuous)).prod
      (isCompact_closedBall _ _))
    (fun q hq => h.subset_source ⟨hq.1.elim (fun hZ => hE.subset hZ)
      fun ⟨s, hs, hq⟩ => hq ▸ (hE.curve_mem s hs).1, hr' hq.2⟩) hε
  have hB := hF.eventually_chart_close hV' hΦ' hinv hs'
    (K := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : Fin d → ℂ) r)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))
    (fun q hq => h.subset_source ⟨(hE.curve_mem _ hq.1.2).1, hr' hq.2⟩) hε
  filter_upwards [eventually_prod_principal_iff.1 hA, eventually_prod_principal_iff.1 hB]
    with i hA hB p hp w hw
  rw [puncturedStrip_zero] at hp
  have hz := trianglePoint_mem hp
  set z := trianglePoint p
  have hwρ : w ∈ ball (0 : Fin d → ℂ) ρ := hr' hw
  have hnhds : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := isOpen_ball.mem_nhds hwρ
  rcases lt_or_ge (cornerCoord p).2 (-M) with hlt | hge
  · -- deep in the end at the puncture
    have hs1 := cornerCoord_fst_mem hp
    obtain ⟨h₁, -⟩ := hA z hz (γ (cornerCoord p).1, w) ⟨Or.inr (mem_image_of_mem γ hs1), hw⟩
    obtain ⟨-, h₂, h₃⟩ := hB z hz ((stripCoordinate (Complex.I * z), (cornerCoord p).1), w)
      ⟨⟨(hE.deep p hp hlt).2.2, hs1⟩, hw⟩
    have ki := fun u hu => hE.coefficients_deep h (F := fun _ => F i z) (Jp := fun _ => F i z)
      (fun _ _ => hsq i z hz) (fun _ _ _ => rfl) hp hlt c (u := u) hu
    have k₀ := fun u hu => hE.coefficients_deep h (F := fun _ => F₀ z) (Jp := fun _ => F₀ z)
      (fun _ _ => hsq₀ z hz) (fun _ _ _ => rfl) hp hlt c (u := u) hu
    have hd := fun (G : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
        (hG : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients G x₀) (familyDomain (Fin d → ℂ) x₀)) =>
      ((contDiffOn_chartA_chartB_family (S := ball (0 : Fin d → ℂ) ρ) (π := fun u : Fin d → ℂ =>
        ((stripCoordinate (Complex.I * z), (cornerCoord p).1), u)) hV' hΦ' hinv
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun u hu => h.subset_source ⟨(hE.curve_mem _ hs1).1, hu⟩) (fun _ => G z) fun x₀ =>
          (hG x₀).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
            fun e he => ⟨hz, he.2⟩).2.differentiableOn (by simp)).differentiableAt hnhds
    have h₁ := h₁.congr (g := fun u => triangleLead Φ (fun _ : P => F i) p (c, u))
      (g' := fun u => triangleLead Φ (fun _ : P => F₀) p (c, u))
      (eventually_of_mem hnhds fun u hu => (ki u hu).1)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).1)
    obtain ⟨h₂, h₃⟩ := norm_smul_sub_smul_le_of_eventuallyEq
      (h.differentiableAt_triangleZero (hs i) hp c hwρ)
      (h.differentiableAt_triangleZero hs₀ hp c hwρ)
      (eventually_of_mem hnhds fun u hu => (ki u hu).2)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).2) (abs_scale_mul_cornerDeriv_im_le p) h₂
      (le_of_eq_of_le (congrArg norm (fderiv_fun_sub (hd _ (hs i)) (hd _ hs₀))) h₃)
    exact ⟨h₁.1, h₁.2, h₂, h₃⟩
  · -- elsewhere
    obtain ⟨h₁, h₂⟩ := hA z hz (GLUB.clampTime (M + 1) p, w) ⟨Or.inl (hE.clamp_mem p hp hge), hw⟩
    have ki := fun u hu => hE.coefficients_clamp (F := fun _ => F i z) (Jp := fun _ => F i z)
      (Jq := fun _ => F i z) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp hge c (u := u) hu
    have k₀ := fun u hu => hE.coefficients_clamp (F := fun _ => F₀ z) (Jp := fun _ => F₀ z)
      (Jq := fun _ => F₀ z) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp hge c (u := u) hu
    have h₁ := h₁.congr (g := fun u => triangleLead Φ (fun _ : P => F i) p (c, u))
      (g' := fun u => triangleLead Φ (fun _ : P => F₀) p (c, u))
      (eventually_of_mem hnhds fun u hu => (ki u hu).1)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).1)
    obtain ⟨hσ, hσ₁, -⟩ := Punctured.scale_spec ({0} : Finset ℝ) p
    obtain ⟨h₂, h₃⟩ := (h₂.congr (g := fun u => triangleZero Φ (fun _ : P => F i) p (c, u))
      (g' := fun u => triangleZero Φ (fun _ : P => F₀) p (c, u))
      (eventually_of_mem hnhds fun u hu => (ki u hu).2)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).2)).smul_le ((abs_of_pos hσ).le.trans hσ₁)
    exact ⟨h₁.1, h₁.2, h₂, h₃⟩

end Triangle

end FurtherTheory.FloerNaturality
