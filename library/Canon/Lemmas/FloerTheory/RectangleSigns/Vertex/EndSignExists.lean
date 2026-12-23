/-
The gluing at an infinite end has one sign.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndValues

/-!
# The sign of the gluing at an infinite end exists

A strip potential standing still at its ends, glued at any time to a rectangle potential standing
still in the end, gives a configuration whose value does not depend on that time: between two
times it runs along a path in a fixed window, and two long windows at one time have common blocks.
At a long window every other configuration has that value.

## Main results

* `FloerTheory.RectangleSigns.exists_isVertexSign`: there is a sign of the gluing.
-/

open Set Filter Topology MeasureTheory
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ} {σ : ℤˣ}
  {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}

/-- A border with evaluations as equations has one value at two long windows. -/
theorem exists_value_unique {f : RectangleBorder d hh} {g : StripBorder d}
    (hf : ∀ j, f.ψ j ∈ (⊤ : Submodule ℝ (RectangleE d h)))
    (hg : ∀ j, g.ψ j ∈ targetSubmodule d) {x : Fin f.n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip ({0, h} : Finset ℝ)) (a : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ)
    {y : Fin g.n → ℝ × ℝ} (hy : ∀ i, y i ∈ strip) (b : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, ∀ (σ : ℤˣ) (U W W' : ℝ), L ≤ W → L ≤ W' → ∀ (hU : W ≤ U) (hW : 4 ≤ W)
      (hF : IsFarBelow ({0, h} : Finset ℝ) W) (hU' : W' ≤ U) (hW' : 4 ≤ W')
      (hF' : IsFarBelow ({0, h} : Finset ℝ) W') (o o₁ : RectangleBorder d hh → ℤ)
      (o₂ : StripBorder d → ℤ),
      (∃ Ψ QG ℓG Ψ' QG' ℓG',
        (endPatching d 4 σ (isSpaced_pair hh) hU hW hF).IsBorderBlock
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) f.ψ
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) Ψ QG ℓG η ∧
        (endPatching d 4 σ (isSpaced_pair hh) hU hW hF).swap.IsBorderBlock (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) g.ψ
          (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) Ψ' QG' ℓG' η) ∧
      ∀ z z' : ℤ,
        HasValue (endPatching d 4 σ (isSpaced_pair hh) hU hW hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) o o₁ o₂ f g
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
          (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) η z →
        HasValue (endPatching d 4 σ (isSpaced_pair hh) hU' hW' hF')
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) o o₁ o₂ f g
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
          (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) η z' → z = z' := by
  obtain ⟨L, hL⟩ := exists_common_block_main (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) hf hx a hη
  obtain ⟨L', hL'⟩ := exists_common_block_strip (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (stripSpaces d) hg hy b hη
  refine ⟨max L L', fun σ U W W' hl hl' hU hW hF hU' hW' hF' o o₁ o₂ => ?_⟩
  obtain ⟨Ψ, QG, ℓG, u, u'⟩ := hL σ U W W' ((le_max_left _ _).trans hl)
    ((le_max_left _ _).trans hl') hU hW hF hU' hW' hF'
  obtain ⟨Ψ', QG', ℓG', v, v'⟩ := hL' σ U W W' ((le_max_right _ _).trans hl)
    ((le_max_right _ _).trans hl') hU hW hF hU' hW' hF'
  exact ⟨⟨Ψ, QG, ℓG, Ψ', QG', ℓG', u, v⟩, fun z z' hz hz' => hz.eq_of_block hz' ⟨u, u'⟩ ⟨v, v'⟩⟩

variable (hs : IsModelSign e e' s) (hr : IsRectangleModelSign hh φ sgn)
  (hr' : IsRectangleModelSign hh φ' sgn') (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
  (he : IsGluedEnds σ φ φ' e e')
  {B₀ S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

include hs hr hr' hφ hφ' he

/-- **A glued configuration has one value at all times** in a long window. -/
theorem exists_value_moving (hB₀ : IsRectanglePotential h φ B₀)
    (hst : ∀ x : ℝ × ℝ, h + 3 ≤ ((σ : ℤ) : ℝ) * x.2 → B₀ x = diagI (φ (endIndex σ)))
    (hS₀ : IsPotential e e' S₀) (hSs : IsStatic e e' R S₀) {L : ℝ}
    (hG : ∀ U ≥ L, IsRectanglePotential h φ' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U))
    {f : RectangleBorder d hh} {g : StripBorder d}
    (hf : f.IsFraming (rectangleModelMap hh B₀) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hg : IsModelFraming g S₀) {ℓ : Fin f.n → RectangleW d hh →L[ℝ] ℝ}
    {ℓ' : Fin g.n → FarFloer.Signs.StripW d →L[ℝ] ℝ} (hℓ : ∀ i u, f.Q u i = ℓ i u)
    (hℓ' : ∀ i, ∀ u : sectionSubmodule d, g.Q u i = ℓ' i ((stripSpaces d).emb u)) :
    ∃ η > 0, ∀ᶠ W in atTop, ∀ (hW : 4 ≤ W) (hF : IsFarBelow ({0, h} : Finset ℝ) W) (U U' : ℝ)
      (hU : W ≤ U) (hU' : W ≤ U'), ∃ z : ℤ,
      HasValue (endPatching d 4 σ (isSpaced_pair hh) hU hW hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U)) (sgn B₀) (s S₀) f g ℓ ℓ' η z ∧
      HasValue (endPatching d 4 σ (isSpaced_pair hh) hU' hW hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U')) (sgn B₀) (s S₀)
          f g ℓ ℓ' η z := by
  obtain ⟨hge, hge'⟩ := he.isGeneric hφ hφ'
  obtain ⟨c, hc⟩ := exists_isPatched_endGlueField (hh := hh) he hB₀ hst hS₀ hSs
  let ι := {k : ℝ × ℝ × ℝ // 4 ≤ k.1 ∧ IsFarBelow ({0, h} : Finset ℝ) k.1 ∧ L ≤ k.1}
  let W : ι → ℝ := fun k => k.1.1
  let U : ι → ℝ → ℝ := fun k τ => max (W k) ((1 - τ) * k.1.2.1 + τ * k.1.2.2)
  have hWU : ∀ k τ, W k ≤ U k τ := fun k τ => le_max_left _ _
  have hUc : ∀ k, ContinuousOn (U k) (Icc 0 1) := fun k => Continuous.continuousOn
    (continuous_const.max (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)))
  let l : Filter ι := comap W atTop
  have hlim : Tendsto W l atTop := tendsto_comap
  let G : ι → ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun k τ =>
    endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) (U k τ)
  have hGp : ∀ k τ, IsRectanglePotential h φ' (G k τ) := fun k τ =>
    hG _ (k.2.2.2.trans (hWU k τ))
  have hW : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) :=
    instCompleteRectangleW (hh := hh)
  have hWι : ∀ _ : ι, CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) := fun _ => hW
  let P : ι → ℝ → _ := fun k τ =>
    endPatching d 4 σ (isSpaced_pair hh) (hWU k τ) k.2.1 k.2.2.1
  let Rp := pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top
  have hR₂ := realises_stripModelMap hge hge' hS₀
  obtain ⟨η, hη, H⟩ := exists_value_eq (P := P) (l := l) (c := c) (R₁ := Rp)
    (R₂ := stripSpaces d) (Rv := fun _ => Rp)
    (D₁ := fun _ : ℝ => ⇑(rectangleModelMap hh B₀)) (L₁ := fun _ : ℝ => rectangleModelMap hh B₀)
    (D₂ := fun _ : ℝ => modelOperator S₀) (L₂ := fun _ : ℝ => spacedStripMap (p := 4) S₀)
    (D := fun k τ => ⇑(rectangleModelMap hh (G k τ)))
    (L := fun k τ => rectangleModelMap hh (G k τ)) (o := fun k τ => sgn' (G k τ))
    (o₁ := fun _ : ℝ => sgn B₀) (o₂ := fun _ : ℝ => s S₀)
    (fun _ _ => ⟨pointRealisation_realises _ _ _, (hB₀.isFredholm_index hφ hh).1⟩)
    continuousOn_const (fun _ _ => hR₂) continuousOn_const
    (Eventually.of_forall fun k => by
      have hcG : ContinuousOn (fun τ => rectangleModelMap hh (G k τ)) (Icc 0 1) :=
        continuousOn_endGlueField hS₀ hSs (hUc k) fun τ _ => hGp k τ
      exact ⟨fun τ _ => ⟨pointRealisation_realises _ _ _,
        ((hGp k τ).isFredholm_index hφ' hh).1⟩, hcG,
        isPathSign_rectangle hr' hφ' (fun τ _ => hGp k τ) hcG⟩)
    (fun ε hε => (hlim.eventually (hc ε hε)).mono fun k hk τ _ =>
      hk _ (hWU k τ) k.2.1 k.2.2.1 (hGp k τ))
    (fun _ => zero_mem_pointForms) zero_mem_pointForms zero_mem_stripForms
    (isPathSign_rectangle hr hφ (fun _ _ => hB₀) continuousOn_const)
    (isPathSign_strip hs (fun _ _ => hS₀) fun τ _ ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (hasBlocks_main_moving hWU (fun k => k.2.1) (fun k => k.2.2.1) hlim two_lt_four four_ne_top
      Rp fun q hq => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top hq)
    (hasBlocks_strip_moving hWU (fun k => k.2.1) (fun k => k.2.2.1) hlim hUc two_lt_four
      four_ne_top (stripSpaces d)
      fun q hq => exists_eval_of_stripForms two_lt_four four_ne_top hq)
    (f := f) (b := f) (f' := g) (b' := g) hf hf hg hg (fun i u => hℓ i u) (fun i u => hℓ i u)
    hℓ' hℓ'
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_comap.1 H, eventually_ge_atTop L] with W₀ hk hL₀ hW₀ hF₀ U₀ U₁ hU₀ hU₁
  obtain ⟨z, z₀, z₁⟩ := hk ⟨(W₀, U₀, U₁), hW₀, hF₀, hL₀⟩ rfl
  have hcast : ∀ (V V' : ℝ) (hV : W₀ ≤ V) (hV' : W₀ ≤ V'), V = V' →
      HasValue (endPatching d 4 σ (isSpaced_pair hh) hV hW₀ hF₀) Rp (stripSpaces d) Rp
        (sgn' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) V)) (sgn B₀) (s S₀) f g ℓ ℓ' η z →
      HasValue (endPatching d 4 σ (isSpaced_pair hh) hV' hW₀ hF₀) Rp (stripSpaces d) Rp
        (sgn' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) V')) (sgn B₀) (s S₀)
        f g ℓ ℓ' η z := by
    rintro V _ hV hV' rfl hv
    exact hv
  exact ⟨z, hcast _ U₀ _ hU₀ (by simp [U, W, hU₀]) z₀, hcast _ U₁ _ hU₁ (by simp [U, W, hU₁]) z₁⟩

/-- **A glued configuration has one value, a sign, at all long windows.** -/
theorem exists_value_glued (hB₀ : IsRectanglePotential h φ B₀)
    (hst : ∀ x : ℝ × ℝ, h + 3 ≤ ((σ : ℤ) : ℝ) * x.2 → B₀ x = diagI (φ (endIndex σ)))
    (hS₀ : IsPotential e e' S₀) (hSs : IsStatic e e' R S₀) {L : ℝ}
    (hG : ∀ U ≥ L, IsRectanglePotential h φ' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U))
    {f : RectangleBorder d hh} {g : StripBorder d}
    (hf : f.IsFraming (rectangleModelMap hh B₀) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)))
    (hg : IsModelFraming g S₀) {x : Fin f.n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip ({0, h} : Finset ℝ)) {a : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (ha : ∀ i, ∀ u : RectangleW d hh, f.Q u i = a i (rep u (x i)))
    {y : Fin g.n → ℝ × ℝ} (hy : ∀ i, y i ∈ strip) {b : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : ∀ i, ∀ u : sectionSubmodule d, g.Q u i = b i (rep ((stripSpaces d).emb u) (y i))) :
    ∃ z : ℤ, (z = 1 ∨ z = -1) ∧ ∃ η > 0, ∀ᶠ T in atTop,
      ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) (stripSpaces d)
          (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
          (sgn' (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) T)) (sgn B₀) (s S₀) f g
          (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
          (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) η z := by
  obtain ⟨hge, hge'⟩ := he.isGeneric hφ hφ'
  obtain ⟨c, hc⟩ := exists_isPatched_endGlueField (hh := hh) he hB₀ hst hS₀ hSs
  obtain ⟨η₁, hη₁, H₁⟩ := exists_value_moving hs hr hr' hφ hφ' he hB₀ hst hS₀ hSs hG hf hg
    (ℓ := fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (ℓ' := fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) ha hb
  obtain ⟨η₂, hη₂, H₂⟩ := exists_value_eq_end hs hr hr' hφ hφ' hge hge' hB₀ hB₀ hS₀ hS₀ hf hf hg hg
    (ℓ₁ := fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (ℓ₁' := fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
    (ℓ₂ := fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (ℓ₂' := fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) ha ha hb hb (σ := σ) c
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨L₀, hL₀⟩ := exists_value_unique hf.1 hg.1 hx a hy b hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((H₁.and H₂).and (hc η₂ hη₂)).and
    ((eventually_ge_atTop (max L L₀)).and ((eventually_ge_atTop (4 : ℝ)).and
      (eventually_isFarBelow ({0, h} : Finset ℝ)))))
  obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, hLN, hN4, hNF⟩ := hN N le_rfl
  obtain ⟨z, zN, -, hz⟩ := k₂ hN4 hNF _ _ (hG N ((le_max_left _ _).trans hLN))
    (hG N ((le_max_left _ _).trans hLN)) (k₃ N le_rfl hN4 hNF (hG N ((le_max_left _ _).trans hLN)))
    (k₃ N le_rfl hN4 hNF (hG N ((le_max_left _ _).trans hLN)))
  refine ⟨z, ?_, η, hη, ?_⟩
  · obtain ⟨⟨Ψ, QG, ℓG, Ψ', QG', ℓG', u, v⟩, -⟩ := hL₀ σ N N N ((le_max_right _ _).trans hLN)
      ((le_max_right _ _).trans hLN) le_rfl hN4 hNF le_rfl hN4 hNF (sgn B₀) (sgn B₀) (s S₀)
    exact hz _ _ _ _ _ _ (isBorderBlock_mono u (min_le_right _ _))
      (isBorderBlock_mono v (min_le_right _ _))
  filter_upwards [eventually_ge_atTop N] with T hT hT4 hTF
  obtain ⟨⟨⟨-, j₂⟩, j₃⟩, hLT, -⟩ := hN T hT
  obtain ⟨z', zT, -⟩ := j₂ hT4 hTF _ _ (hG T ((le_max_left _ _).trans hLT))
    (hG T ((le_max_left _ _).trans hLT)) (j₃ T le_rfl hT4 hTF (hG T ((le_max_left _ _).trans hLT)))
    (j₃ T le_rfl hT4 hTF (hG T ((le_max_left _ _).trans hLT)))
  obtain ⟨z₀, wN, wT⟩ := k₁ hN4 hNF N T le_rfl hT
  have e₁ : z = z₀ := (hL₀ σ N N N ((le_max_right _ _).trans hLN) ((le_max_right _ _).trans hLN)
    le_rfl hN4 hNF le_rfl hN4 hNF _ _ _).2 z z₀ (zN.mono (min_le_right _ _))
      (wN.mono (min_le_left _ _))
  have e₂ : z₀ = z' := (hL₀ σ T N T ((le_max_right _ _).trans hLN) ((le_max_right _ _).trans hLT)
    hT hN4 hNF le_rfl hT4 hTF _ _ _).2 z₀ z' (wT.mono (min_le_left _ _))
      (zT.mono (min_le_right _ _))
  rw [e₁, e₂]
  exact zT.mono (min_le_right _ _)

omit R in
/-- **There is a sign of the gluing at an infinite end.** -/
theorem exists_isVertexSign :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ IsVertexSign σ hh φ φ' e e' s sgn sgn' κ := by
  by_cases hB : ∃ B, IsRectanglePotential h φ B
  swap
  · exact ⟨1, Or.inl rfl, fun B S hB' => absurd ⟨B, hB'⟩ hB⟩
  by_cases hB' : ∃ B', IsRectanglePotential h φ' B'
  swap
  · exact ⟨1, Or.inl rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos,
      Eventually.of_forall fun _ _ _ B' hp => absurd ⟨B', hp⟩ hB'⟩⟩
  have h0 : (0 : ℝ) ≤ h := le_trans (by norm_num) hh
  obtain ⟨B₀, hB₀, hst⟩ := exists_static_rectanglePotential hB.choose_spec h0 σ
  obtain ⟨S₀, hS₀, hSs⟩ := exists_static_potential e e'
  obtain ⟨L, hL⟩ := exists_isRectanglePotential_endGlueField h0 hB'.choose_spec he hS₀ hSs
  have hG : ∀ U ≥ L, IsRectanglePotential h φ'
      (endGlueField σ B₀ S₀ (diagI (φ (endIndex σ))) U) := fun U hU => hL U hU B₀ hB₀
  obtain ⟨hge, hge'⟩ := he.isGeneric hφ hφ'
  have : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hh) 4) :=
    instCompleteRectangleW (hh := hh)
  obtain ⟨f₀, hf₀⟩ := (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top).exists_framing
    (pointRealisation_realises _ _ (rectangleModelMap hh B₀)) (hB₀.isFredholm_index hφ hh).1
  obtain ⟨g₀, hg₀⟩ := (stripSpaces d).exists_framing (realises_stripModelMap hge hge' hS₀).1
    (realises_stripModelMap hge hge' hS₀).2
  choose x hx a ha using fun i => exists_eval_of_pointForms (hh := hh) two_lt_four four_ne_top
    (hf₀.2.1 i)
  choose y hy b hb using fun i => exists_eval_of_stripForms (d := d) two_lt_four four_ne_top
    (hg₀.2.1 i)
  obtain ⟨κ, hκ, η₀, hη₀, H₀⟩ := exists_value_glued hs hr hr' hφ hφ' he hB₀ hst hS₀ hSs hG hf₀ hg₀
    hx (fun i u => ha i ⟨u, trivial⟩) hy hb
  obtain ⟨c₀, hc₀⟩ := exists_isPatched_endGlueField (hh := hh) he hB₀ hst hS₀ hSs
  refine ⟨κ, hκ, fun B S hB hS f g hf hg ℓ ℓ' hℓ hℓ' c => ?_⟩
  obtain ⟨η₁, hη₁, H₁⟩ := exists_value_eq_end hs hr hr' hφ hφ' hge hge' hB hB₀ hS hS₀ hf hf₀ hg hg₀
    (ℓ₂ := fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (ℓ₂' := fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
    hℓ (fun i u => ha i ⟨u, trivial⟩) hℓ' hb (σ := σ) (max c c₀)
  set η := min η₀ η₁
  have hη : 0 < η := lt_min hη₀ hη₁
  obtain ⟨L₁, hL₁⟩ := exists_value_unique hf₀.1 hg₀.1 hx a hy b hη
  refine ⟨η, hη, ?_⟩
  filter_upwards [H₀, H₁, hc₀ η₁ hη₁, eventually_ge_atTop (max L L₁)]
    with T v₀ v₁ hp hTL hT hF B' hB' hpat
  have hGT := hG T ((le_max_left _ _).trans hTL)
  obtain ⟨z, z₁, z₂, -⟩ := v₁ hT hF B' _ hB' hGT
    (isPatched_mono_const hpat (le_max_left _ _) (min_le_right _ _))
    (isPatched_mono_const (hp T le_rfl hT hF hGT) (le_max_right _ _) le_rfl)
  have ez : κ = z := (hL₁ σ T T T ((le_max_right _ _).trans hTL) ((le_max_right _ _).trans hTL)
    le_rfl hT hF le_rfl hT hF _ _ _).2 κ z ((v₀ hT hF).mono (min_le_left _ _))
      (z₂.mono (min_le_right _ _))
  rw [ez]
  exact z₁.mono (min_le_right _ _)

end FloerTheory.RectangleSigns

end
