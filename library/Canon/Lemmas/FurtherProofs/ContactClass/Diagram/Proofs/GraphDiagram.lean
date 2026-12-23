/-
Diagrams of an open book whose circles are graphs over the arcs of a basis.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.DoubleType
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Splitting

/-!
# Diagrams from graphs over an arc basis

On the double of a page the graphs of functions over the arcs of a basis, with their half turns, are
smooth circles, and at almost every height so are level arcs with theirs, transverse to the former.
The two halves of the book are balls cut along them.  So they give an analytic diagram of the
manifold with the opposite orientation, with any given basepoint off the strips.

## Main results

* `FurtherProofs.ContactClass.isHalfTurn_of_isPageTurn`: the page turns by half the circle.
* `FurtherProofs.ContactClass.ae_exists_graphDiagram`: the diagrams.
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

section Circles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A graph in a band is a smoothly embedded circle. -/
theorem isSmoothEmbedding_graph {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hper : Periodic η (2 * π)) (hs : ∀ t, |η t| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent fun t => G (t, η t)) ∧
      ∀ t, Manifold.circleDescent (fun t => G (t, η t)) (Circle.exp t) = G (t, η t) := by
  obtain ⟨h1, h2, h3, h4⟩ := graphCurve_spec hG.contMDiff hG.periodic hG.isLocalDiffeomorphAt
    hG.injective hη hper hs
  exact ⟨Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
    (fun t h0 => h3 t (by rw [curveVelocity]; exact h0 ▸ rfl)) h4,
    fun t => Manifold.circleDescent_exp h2 t⟩

/-- Circles whose velocities along the line have signed area different from zero cross. -/
theorem im_velocity_ne_zero {a b : Circle → S} (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s t : ℝ}
    (h : signedArea (curveVelocity (fun u => b (Circle.exp u)) t)
      (curveVelocity (fun u => a (Circle.exp u)) s) ≠ 0) :
    ((starRingEnd ℂ) (velocity a (Circle.exp s)) * velocity b (Circle.exp t)).im ≠ 0 := by
  rw [RegionIndex.curveVelocity_comp_exp ((hb.comp contMDiff_circleExp).of_le (by simp)),
    RegionIndex.curveVelocity_comp_exp ((ha.comp contMDiff_circleExp).of_le (by simp))] at h
  intro h0
  refine h ?_
  simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
  linarith

end Circles

/-- The graph over the arc of the strip `F` of the function `f` of the cosine. -/
def graphArc {M : Type*} (F : ℝ × ℝ → M) (f : ℝ → ℝ) : Set M :=
  (fun s => F (s, stripHeight (f (Real.cos (π * s))))) '' Icc 0 1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- A page turn that rotates the tubes turns the page of angle `π` by a half at the times at which
the circle has turned by a half. -/
theorem isHalfTurn_of_isPageTurn (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {u : ℝ} (hu : (Circle.exp u : ℂ) = -1) : IsHalfTurn ρ T (H u) where
  angle q hq hqπ := by
    have := hH.2.2.2 u q hq
    rw [hu, hqπ, neg_one_mul, neg_neg] at this
    exact this
  notMem q hq h := hq (by
    have : H u (H u q) = H u q := hH.2.2.1 u _ h
    rwa [← (H u).injective this])
  tube i p hp := by rw [hT i p hp, hu, neg_one_mul]

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- **Diagrams from graphs over an arc basis.**  An open book with a page turn and a basis of arcs
with strips has an analytic diagram for the opposite orientation with given graphs over the arcs as
lower circles and level arcs as upper circles, at almost all heights.  The basepoint is given on the
page off the middle halves of the strips. -/
theorem ae_exists_graphDiagram (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ))
    (hadd : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2))
    {d g : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem ρ T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0))
    (hd : d + 1 = 2 * g + n)
    (hg : Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0) {w : M}
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hf1 : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1, |f i x| < 1) (b : Fin d → ℝ) :
    ∀ᵐ c : ℝ, (∀ i, |b i + c| < 1) →
      Nonempty (↥(({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, levelArc (F i) (b i + c)) ≃ₜ
        Metric.ball (0 : ℂ) 1) ∧
      ∃ (D : AnalyticDiagram (-o)) (e : Fin (D.genus + 1 - 1) ≃ Fin d),
        D.genus = d ∧ D.inclusion D.basepoint = w ∧
        D.lowerBody = {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0} ∧
        D.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} ∧
        (∀ i, range (D.inclusion ∘ D.lower i) = graphArc (F (e i)) (f (e i)) ∪
          H π '' graphArc (F (e i)) (f (e i))) ∧
        ∀ i, range (D.inclusion ∘ D.upper i) = levelArc (F (e i)) (b (e i) + c) ∪
          H π ⁻¹' levelArc (F (e i)) (b (e i) + c) := by
  set B := ⋃ i, range (L i) with hB
  by_contra hgoal
  obtain ⟨X, _, _, _, _, _, ι, C, ⟨oX₀⟩, hι, hιs, -, hιr, hC, hCi, hC0, hClo, hCup, hlift⟩ :=
    exists_doubleSurface o hsm hρ
  obtain ⟨hconn, hX⟩ := isOfType_double o hn hsm hρ hH hg hd oX₀ hι hιr
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar oX₀ (-o) hC
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, -, hS, -, -⟩ :=
    Diag.exists_generic_complexStructure hX oX (P := ∅) finite_empty
  let θ : S → M := ι ∘ Φ
  have hθ : IsEmbedding θ := hι.comp Φ.toHomeomorph.isEmbedding
  have hθs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ θ := hιs.comp Φ.contMDiff
  have hθr : range θ = {q | q ∈ B ∨ ρ q = 1 ∨ ρ q = -1} := by
    rw [← hιr]
    exact Φ.surjective.range_comp ι
  have hθl : ∀ f : ℝ × ℝ → S, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ ∘ f) →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f := fun f hf => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Φ ∘ f) :=
      contMDiffOn_univ.1 (hlift (g := Φ ∘ f) hf.contMDiffOn)
    have h2 := Φ.symm.contMDiff.comp h1
    rwa [show Φ.symm ∘ Φ ∘ f = f from funext fun p => Φ.symm_apply_apply _] at h2
  -- the two bands of each strip
  have hK₁ : IsHalfTurn ρ T (H π) := isHalfTurn_of_isPageTurn hH hT (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) := isHalfTurn_of_isPageTurn hH hT (by simp [Circle.coe_exp])
  obtain ⟨G₁, hG₁, -, hGF₁⟩ := exists_isBand hF hK₁ hθs hθ.injective hθr hθl
  obtain ⟨G₂, hG₂, hGl, hGF₂⟩ := exists_isBand hF hK₂ hθs hθ.injective hθr hθl
  have hO := fun i => exists_isOpen_strip hF hK₂ hθ hθr (hGl i) (hGF₂ i)
  -- the lower circles
  have hfc : ∀ i t, |f i (Real.cos t)| < 1 := fun i t =>
    hf1 i _ ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hlow := fun i => isSmoothEmbedding_graph (hG₁ i) (η := fun t => f i (Real.cos t))
    ((hf i).comp Real.contDiff_cos) (fun t => by simp) (hfc i)
  set l : Fin d → Circle → S := fun i => Manifold.circleDescent fun t => G₁ i (t, f i (Real.cos t))
    with hl
  -- the upper circles
  refine hgoal ?_
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
    (hG₂ i).ae_transverse_graph_add (g := fun _ => b i) contDiff_const (fun _ => rfl)
      ((hlow j).1.contMDiff.comp contMDiff_circleExp)] with c hct hc
  have hup := fun i => isSmoothEmbedding_graph (hG₂ i) (contDiff_const (c := b i + c))
    (fun t => rfl) fun _ => hc i
  set u : Fin d → Circle → S := fun i => Manifold.circleDescent fun t => G₂ i (t, b i + c) with hu
  have hcross : CurveFamily.Crosses l u := by
    intro i j s t hst
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective t
    refine im_velocity_ne_zero (hlow i).1.contMDiff (hup j).1.contMDiff fun h0 => ?_
    refine hct j i s t (hc j) (hst.trans ((hup j).2 t)) ?_
    rw [show (fun r => G₂ j (r, b j + c)) = fun r => u j (Circle.exp r) from
      funext fun r => ((hup j).2 r).symm]
    simp only [signedArea] at h0 ⊢
    show (curveVelocity (fun r => l i (Circle.exp r)) s).re * _ -
      (curveVelocity (fun r => l i (Circle.exp r)) s).im * _ = 0
    linarith
  have hexp : ∀ f : Circle → S, range (θ ∘ f) = range fun t => θ (f (Circle.exp t)) := fun f =>
    (Circle.exp_surjective.range_comp (θ ∘ f)).symm
  have hlr : ∀ i, range (θ ∘ l i) = graphArc (F i) (f i) ∪ H π '' graphArc (F i) (f i) :=
    fun i => by
      rw [hexp]
      simp only [hl, (hlow i).2, hGF₁]
      exact range_turnBand_cos hF hK₁ i (f i)
  have hur' : ∀ i, range (θ ∘ u i) =
      levelArc (F i) (b i + c) ∪ H (-π) '' levelArc (F i) (b i + c) := fun i => by
    rw [hexp]
    simp only [hu, (hup i).2, hGF₂]
    exact range_turnBand_cos hF hK₂ i fun _ => b i + c
  have hur : ∀ i, range (θ ∘ u i) =
      levelArc (F i) (b i + c) ∪ H π ⁻¹' levelArc (F i) (b i + c) := fun i => by
    refine (hur' i).trans (congrArg (levelArc (F i) (b i + c) ∪ ·)
      (congrFun (image_eq_preimage_of_inverse (fun x => ?_) fun x => ?_) _))
    · rw [← hadd, add_neg_cancel]
      exact hH.2.1 x
    · rw [← hadd, neg_add_cancel]
      exact hH.2.1 x
  -- the two balls
  have hρ1 : ∀ q ∉ B, ‖ρ q‖ = 1 := fun q hq => (hsm q hq).2.1
  have hBc : IsClosed B := L.isClosed_carrier
  have hBn : B.Nonempty := ⟨L ⟨0, hn⟩ 0, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩
  have hc2 : ∀ i, |stripHeight (b i + c)| < 1 / 2 := fun i => abs_stripHeight_lt_half (hc i)
  have hf2 : ∀ i s, |stripHeight (f i (Real.cos (π * s)))| < 1 / 2 := fun i s =>
    abs_stripHeight_lt_half (hfc i _)
  have harc : ∀ (k : ℝ → ℝ) i, (fun σ => F i ((σ + 1) / 2, k ((σ + 1) / 2))) '' Icc (-1) 1 =
      (fun s => F i (s, k s)) '' Icc 0 1 := fun k i => by
    rw [← image_image (fun s => F i (s, k s)) fun σ : ℝ => (σ + 1) / 2]
    refine congrArg _ (Subset.antisymm (image_subset_iff.2 fun σ hσ => ?_) fun s hs => ?_)
    · exact ⟨div_nonneg (neg_le_iff_add_nonneg.1 hσ.1) zero_le_two, (div_le_one₀ zero_lt_two).2
        (le_sub_iff_add_le.1 (hσ.2.trans (by norm_num)))⟩
    · exact ⟨2 * s - 1, ⟨by linarith [hs.1], sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add hs.2 hs.2))⟩, by ring⟩
  obtain ⟨Q₁, hQ₁⟩ := exists_graphCut hF hQ hO
    (g := fun i s => stripHeight (f i (Real.cos (π * s))))
    (fun i => contDiff_stripHeight.continuous.comp ((hf i).continuous.comp (by fun_prop))) hf2
  obtain ⟨Q₂, hQ₂⟩ := exists_graphCut hF hQ hO (g := fun i _ => stripHeight (b i + c))
    (fun _ => continuous_const) fun i _ => hc2 i
  obtain ⟨E₁, d₁, hE₁⟩ := exists_isBallCut_lower hH hρ1 hBc hBn hQ₁
  obtain ⟨E₂, d₂, hE₂⟩ := exists_isBallCut_upper hH hρ1 hBc hBn hQ₂
  have hE₁' : BorderedFloer.Gluing.IsBallCut {q | q ∈ B ∨ (ρ q).im ≤ 0} (range θ)
      (fun i => range (θ ∘ l i)) E₁ d₁ := by
    rw [hθr, funext hlr]
    simp only [fun i => harc (fun s => stripHeight (f i (Real.cos (π * s)))) i] at hE₁
    exact hE₁
  have hE₂' : BorderedFloer.Gluing.IsBallCut {q | q ∈ B ∨ 0 ≤ (ρ q).im} (range θ)
      (fun i => range (θ ∘ u i)) E₂ d₂ := by
    rw [hθr, funext hur]
    simp only [fun i => harc (fun _ => stripHeight (b i + c)) i] at hE₂
    exact hE₂
  have hdis : ∀ {v : Fin d → Circle → S}, (∀ ⦃i j⦄, i ≠ j →
      Disjoint (range (θ ∘ v i)) (range (θ ∘ v j))) → Pairwise fun i j =>
        Disjoint (range (v i)) (range (v j)) := fun h i j hij => by
    have := h hij
    simp only [range_comp] at this
    exact this.of_image
  have hl1 := hdis fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hE₁' hij
  have hu1 := hdis fun i j hij => FarFloer.LensSpace.disjoint_curves_of_isBallCut hE₂' hij
  have hfl := Diag.isCurveFamily_of_isSmoothEmbedding (fun i => (hlow i).1) hl1
  have hfu := Diag.isCurveFamily_of_isSmoothEmbedding (fun i => (hup i).1) hu1
  -- the basepoint
  have hoff : ∀ {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}, IsHalfTurn ρ T K → ∀ {k : ℝ → ℝ}, (∀ s, |k s| < 1 / 2) →
      ∀ i, w ∉ (fun s => F i (s, k s)) '' Icc 0 1 ∪ K '' ((fun s => F i (s, k s)) '' Icc 0 1) := by
    rintro K hK k hk i (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · exact hw.2 (mem_iUnion.2 ⟨i, _, ⟨hs, le_trans (by norm_num) (abs_lt.1 (hk s)).1.le,
        (abs_lt.1 (hk s)).2.le⟩, rfl⟩)
    · obtain ⟨O, -, hO⟩ := hO i
      have hmem := (hO.ge (mem_image_of_mem (F i) (x := (s, k s)) ⟨hs,
        lt_of_le_of_lt (by norm_num) (abs_lt.1 (hk s)).1, (abs_lt.1 (hk s)).2.trans_le
            (by norm_num)⟩)).2
      have hB' : F i (s, k s) ∉ B := fun h => hw.1.2 (by rwa [hK.apply_of_mem h])
      have h1 := hw.1.1
      rw [mem_ofPred_eq, hK.angle _ hB' (hmem.resolve_left hB')] at h1
      norm_num [Complex.ext_iff] at h1
  obtain ⟨w₀, rfl⟩ := hθr.ge (Or.inr (Or.inr hw.1.1))
  have hw₀ : w₀ ∉ Manifold3.circleSet l ∪ Manifold3.circleSet u := by
    rintro (h | h) <;> obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
    · exact hoff hK₁ (hf2 i) i ((hlr i).le (mem_range_self s))
    · exact hoff hK₂ (fun _ => hc2 i) i ((hur' i).le (mem_range_self s))
  have hsurf : range θ = {q | q ∈ B ∨ (ρ q).im ≤ 0} ∩ {q | q ∈ B ∨ 0 ≤ (ρ q).im} :=
    hθr.trans (halfBook_inter hρ1).symm
  have hun : {q | q ∈ B ∨ (ρ q).im ≤ 0} ∪ {q | q ∈ B ∨ 0 ≤ (ρ q).im} = univ :=
    eq_univ_of_forall fun q => (le_total (ρ q).im 0).imp Or.inr Or.inr
  have hlev : Diag.level C ∘ Φ = θ := funext fun x => hC0 (Φ x)
  have hsd : Diag.IsSmoothDiagram (-o) d 1 oX C {q | q ∈ B ∨ (ρ q).im ≤ 0}
      {q | q ∈ B ∨ 0 ≤ (ρ q).im} (fun i => Φ ∘ l i) (fun i => Φ ∘ u i) (fun _ => Φ w₀) := by
    refine ⟨hX, hC, hCi, hoX, hClo, hCup, ?_,
      fun i => Surgery.isSmoothEmbedding_symm_comp Φ (hlow i).1,
      fun i => Surgery.isSmoothEmbedding_symm_comp Φ (hup i).1, ?_, ?_⟩
    · rw [← hsurf, hθr, ← hιr]
      exact congrArg range (funext hC0)
    · intro i j s t hst
      refine Surgery.exists_axesChart_of_velocity Φ
        (Surgery.isSmoothEmbedding_symm_comp Φ (hlow i).1)
        (Surgery.isSmoothEmbedding_symm_comp Φ (hup j).1) hst ?_
      have hΦ : ⇑Φ.symm ∘ ⇑Φ = id := funext Φ.symm_apply_apply
      rw [← comp_assoc, ← comp_assoc, hΦ]
      exact hcross i j s t (Φ.injective hst)
    · have := isPointedHeegaardDiagram_of_cuts hS hθ hsurf hun (fun i => (hlow i).1.isEmbedding)
        (fun i => (hup i).1.isEmbedding) hE₁' hE₂'
        (fun p hp => MOV.exists_isCrossingChart_of_crosses hfl hfu hcross hp) hw₀
      rwa [← hlev] at this
  obtain ⟨D, hD, hDQ, -⟩ := hsd.exists_analyticDiagram_over
  obtain ⟨h1, e, h2, h3, h4, h5⟩ := hDQ (fun m H₁ H₂ a' b' z => z = θ w₀ ∧ ∃ e : Fin m ≃ Fin d,
    H₁ = {q | q ∈ B ∨ (ρ q).im ≤ 0} ∧ H₂ = {q | q ∈ B ∨ 0 ≤ (ρ q).im} ∧
    (∀ i, range (a' i) = graphArc (F (e i)) (f (e i)) ∪ H π '' graphArc (F (e i)) (f (e i))) ∧
    ∀ i, range (b' i) = levelArc (F (e i)) (b (e i) + c) ∪
      H π ⁻¹' levelArc (F (e i)) (b (e i) + c)) ⟨congrFun hlev w₀, Equiv.refl _, rfl, rfl,
      fun i => (congrArg (fun f => range (f ∘ l i)) hlev).trans (hlr i),
      fun i => (congrArg (fun f => range (f ∘ u i)) hlev).trans (hur i)⟩
  have hball := nonempty_homeomorph_ball hQ₂
  rw [iUnion_congr fun i => harc (fun _ => stripHeight (b i + c)) i] at hball
  exact ⟨hball, D, e, hD, h1, h2, h3, h4, h5⟩

end FurtherProofs.ContactClass
