/-
The trajectories of one class have one sign.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TranslatedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns

/-!
# One sign for all translates

The translates of a path of monopoles in time have the same ends.  So the borders of these ends and
a border of one translate give a sign of it.  This sign is the same for all translates and for all
borders which are positive on the same solutions, up to the translation.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isGluingSign_iff`: **one sign**.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}
  (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
  (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
  (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
  (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
  {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))
  (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))

/-- The second time runs from `s` on. -/
private def laterTime (s : ℝ) : C(EReal × EReal, EReal × EReal) where
  toFun z := (z.1, z.2 + s)
  continuous_toFun := continuous_fst.prodMk (continuous_iff_continuousAt.2 fun z =>
    (EReal.continuousAt_add (p := (z.2, (s : EReal))) (.inr (EReal.coe_ne_bot s))
      (.inr (EReal.coe_ne_top s))).comp (f := fun z : EReal × EReal => (z.2, (s : EReal)))
        (continuous_snd.prodMk continuous_const).continuousAt)

private theorem laterTime_add (s t : ℝ) (p q : EReal) : laterTime s (t + p, t + q) =
    (t + (laterTime s (p, q)).1, t + (laterTime s (p, q)).2) :=
  Prod.ext rfl (add_assoc _ _ _)

omit hn hT h₀ h₁ h h' hgap hf hg in
private theorem IsSigned.congr {δ : ℝ} {hδ : 0 < δ}
    {L L' : D.pairs.cylinder.jets →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume} (h : L = L')
    {σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hs : IsSigned hδ L σ b s) : IsSigned hδ L' σ b s := h ▸ hs

include h₀ h₁ h h' hgap hf hg

/-- The signs of a translate. -/
private theorem eventually_isGluingSign_translate (s : ℝ)
    {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {σ : Bool × Bool → Bool × Bool →
        BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns (fun z => D.sliceTerms B δ (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)) σ →
      ∀ {e sb sf sg : ℤ},
        IsMultiple e (D.cylinderOperators (D.sliceTerms B δ (⊥, ⊤)) (D.sliceTerms B δ (⊥, ⊥)))
          (complexSigns D.isComplexField.jetsI D.isComplexField.lpI)
            (σ (false, true) (false, false)) →
        IsSigned hδ (D.cylinderOperator B δ ⊤ s) (σ (true, true) (true, false)) b sb →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ (true, false) (false, false)) f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ (true, true) (false, true)) g sg → ∀ τ,
          IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) b f g τ ↔
            τ = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (e * sg)) := by
  have h1 := eventually_isGluingSign_iff.{0} (γ := fun a => γ (a + s)) (K := fun a => K (a + s))
    (N := fun a => N (a + s)) (B := B.comp (laterTime s)) (k' := fun a b => k' a (b + s))
      (fun a v => h₀ (a + s) v) (fun a v => h₁ (a + s) v) (h.comp (laterTime_add s))
        (fun a b v => h' a (b + s) v) (by simpa using hgap) hb (f := f) (g := g)
          (by simpa using hf) (by simpa using hg)
  have h2 (a b b' : EReal) (δ : ℝ) (hb : b + s = b') :
      D.cylinderOperator (B.comp (laterTime s)) δ a b = D.cylinderOperator B δ a b' :=
    hb ▸ cylinderOperator_comp (laterTime_add s) B δ a b
  have h3 (a b : EReal) (δ : ℝ) (hb : b + s = b) :
      D.sliceTerms B δ (a, b) = D.sliceTerms (B.comp (laterTime s)) δ (a, b) :=
    congrArg (fun b => D.sliceTerms B δ (a, b)) hb.symm
  filter_upwards [h1] with δ h1 hδ σ hσ e sb sf sg he hb hf hg
  exact h1 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true))
    (y' := (false, true)) (h3 _ _ _ (EReal.bot_add _)) (h3 _ _ _ (EReal.bot_add _))
      (h3 _ _ _ (EReal.top_add_coe _)) (h3 _ _ _ (EReal.top_add_coe _)) he
        (hb.congr (h2 ⊤ 0 s δ (zero_add _)).symm) (hf.congr (h2 0 ⊥ ⊥ δ (EReal.bot_add _)).symm)
          (hg.congr (h2 0 ⊤ ⊤ δ (EReal.top_add_coe _)).symm)

omit hT h₀ h₁ h h' hgap hf hg in
private theorem pathOperator_eq_switchedOperator (s : ℝ) :
    pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) (fun _ => 0) =
      switchedOperator D.isLocalFrameOn D.field q γ ⊤ s := by
  simp only [switchedOperator, EReal.coe_add_top]
  rfl

/-- Two translates have the same sign. -/
private theorem exists_sign {s s' : ℝ} {b b' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊤ s) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (hb' : b'.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊤ s') (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice)) {k : ℕ} {v : Fin k → ExtendedPath D.Slice}
    (hv : ∀ j, v j ∈ weightedPaths D.Slice)
    (hv0 : ∀ j, switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 (v j) = 0)
    (hbv : HasPositiveValues b fun j => shift (-s) (v j))
    (hbv' : HasPositiveValues b' fun j => shift (-s') (v j)) (hm : b.m = b'.m) (hm1 : b.m ≤ 1)
    (hψ : ∀ i j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths D.Slice,
      switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 u =
        shift s' (b'.ψ j) - r • shift s (b.ψ i)) :
    ∃ ε : ℤ, (∀ τ, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) b f g τ ↔
      τ = ε) ∧ ∀ τ, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s')) b' f g τ ↔
        τ = ε := by
  have h1 := eventually_eq_of_isSigned.{0} h₀ h₁ h h' hb hv hv0 hbv hbv' hm hm1 hψ
  have h2 := eventually_exists_isSigned h₀ h₁ h h' ⊤ s hb
  have h3 := eventually_exists_isSigned h₀ h₁ h h' ⊤ s' hb'
  have h4 := eventually_exists_isSigned h₀ h₁ h h' 0 ⊥ (f := f)
    (by rwa [switchedOperator_zero_bot])
  have h5 := eventually_exists_isSigned h₀ h₁ h h' 0 ⊤ (f := g)
    (by rwa [switchedOperator_zero_top])
  rw [← pathOperator_eq_switchedOperator] at hb hb'
  have h6 := eventually_isGluingSign_translate h₀ h₁ h h' hgap hf hg s hb
  have h7 := eventually_isGluingSign_translate h₀ h₁ h h' hgap hf hg s' hb'
  have h8 := eventually_exists_areSigns h h' fun z : Bool × Bool => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  obtain ⟨δ, ⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, σ, hσ⟩, hδ⟩ := ((h1.and (h2.and (h3.and
    (h4.and h5)))).and ((h6.and (h7.and h8)).and self_mem_nhdsWithin)).exists
  obtain ⟨e, he⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (isComplexTerm_sliceTerms h₀ h₁ h δ _) (isComplexTerm_sliceTerms h₀ h₁ h δ _)
  obtain ⟨sb, k1⟩ := h2 hδ (σ (true, true) (true, false))
  obtain ⟨sb', k2⟩ := h3 hδ (σ (true, true) (true, false))
  obtain ⟨sf, k3⟩ := h4 hδ (σ (true, false) (false, false))
  obtain ⟨sg, k4⟩ := h5 hδ (σ (true, true) (false, true))
  have h9 : sb = sb' := h1 hδ hσ (x := (true, false)) (y := (true, true)) rfl rfl k1 k2
  refine ⟨_, h6 hδ hσ he k1 k3 k4, ?_⟩
  rw [hm, h9]
  exact h7 hδ hσ he k2 k3 k4

/-- **All translates of a path have one sign**, for all borders without unknowns or with one unknown
which are positive on the same solutions, up to the translation, and whose vector is `ψ`, up to the
translation, a positive factor and the values of the operator. -/
theorem exists_forall_isGluingSign_iff {k : ℕ} {v : Fin k → ExtendedPath D.Slice}
    (hv : ∀ j, v j ∈ weightedPaths D.Slice)
    (hv0 : ∀ j, pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) (v j) = 0)
    {m : ℕ} (hm : m ≤ 1) (ψ : ExtendedPath D.Slice) :
    ∃ ε : ℤ, ∀ (s : ℝ) {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
      b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) fun _ => 0)
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) → b.m = m →
      HasPositiveValues b (fun j => shift (-s) (v j)) →
      (∀ j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths D.Slice,
        pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) u =
          shift s (b.ψ j) - r • ψ) → ∀ τ,
        IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ (t + s)) b f g τ ↔ τ = ε := by
  have h0 : pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) (fun _ => 0) =
      switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 := by
    simpa using pathOperator_eq_switchedOperator (q := q) (γ := γ) 0
  have hlin := (switchedOperator_eq_iff (δ := 0) h₀ h₁ ⊤ 0).1
  simp only [pathOperator_eq_switchedOperator, h0] at hv0 ⊢
  by_cases hex : ∃ (s : ℝ) (b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)),
      b.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊤ s) (weightedPaths D.Slice)
        (weightedPaths D.Slice) (evalForms D.Slice) ∧ b.m = m ∧
      HasPositiveValues b (fun j => shift (-s) (v j)) ∧
      ∀ j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths D.Slice,
        switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 u = shift s (b.ψ j) - r • ψ
  swap
  · exact ⟨0, fun s b h1 h2 h3 h4 => (hex ⟨s, b, h1, h2, h3, h4⟩).elim⟩
  obtain ⟨s, b, hb, hbm, hbv, hbψ⟩ := hex
  have key {s' : ℝ} {b' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hb' : b'.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊤ s')
        (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) (hbm' : b'.m = m)
      (hbv' : HasPositiveValues b' fun j => shift (-s') (v j))
      (hbψ' : ∀ j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths D.Slice,
        switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 u = shift s' (b'.ψ j) - r • ψ) :=
    exists_sign h₀ h₁ h h' hgap hf hg hb hb' hv hv0 hbv hbv' (hbm.trans hbm'.symm)
      (hbm.trans_le hm) fun i j => by
        obtain ⟨r, hr, u, hu, hu'⟩ := hbψ i
        obtain ⟨r', hr', w, hw, hw'⟩ := hbψ' j
        refine ⟨r' / r, div_pos hr' hr, w - (r' / r) • u, (slowPaths D.Slice 0).sub_mem hw
          ((slowPaths D.Slice 0).smul_mem _ hu), ?_⟩
        have h1 := hlin.map_sub ⟨w, hw⟩ ((r' / r) • ⟨u, hu⟩)
        have h2 := hlin.map_smul (r' / r) ⟨u, hu⟩
        refine h1.trans ((congrArg₂ (· - ·) hw' (h2.trans (congrArg _ hu'))).trans ?_)
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ hr.ne']
        abel
  obtain ⟨ε, hε, -⟩ := key hb hbm hbv hbψ
  refine ⟨ε, fun s' b' hb' hbm' hbv' hbψ' => ?_⟩
  obtain ⟨ε', h1, h2⟩ := key hb' hbm' hbv' hbψ'
  rwa [(h1 ε).1 ((hε ε).2 rfl)]

end FurtherProofs.MonopoleKnot.SliceDatum
