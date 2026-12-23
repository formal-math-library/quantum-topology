/-
The letters on tubes over the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Alphabet
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubeLetter
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.InstantonLists

/-!
# Letters on tubes over the neck of genus two

A neck of genus two is replaced by a tube with one insertion at its surface in the middle.  The ends
of the tube carry opposite terms of the neck, for either sign.  The solutions of index two between
the critical points, counted with their signs, are the letters of the neck.  At a peak of the term
they come from the constant path, elsewhere from instantons of charge two; their sum is not zero.

## Main results

* `FurtherProofs.PropertyP.exists_turnedLetters`: the letters with any turn of the frame and any
  complex structure on the slices.
* `FurtherProofs.PropertyP.exists_turnedTubes`: from one turn to all others.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter MeasureTheory
open FloerAnalysis.Diag.Hyperelliptic
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] [ConnectedSpace N] {o₁ : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o₁} {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} {δ : ℝ}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}

/-- **Letters with another turn**: the tubes for two opposite terms with one rotation of the frame
and one complex structure give tubes for all others. -/
theorem exists_turnedTubes {K : Type} [Finite K] [Nonempty K] [DecidableEq K]
    {T : ℤˣ → NeckTerm f.isFrame K} (hTr : ∀ σ, (T σ).IsRegular ht V K₀)
    (hTf : ∀ σ, (T σ).term.IsFlatSystem (T σ).point (T σ).level) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV' : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    {h : List (ℝ × N → ℂ)} {a : ℤˣ → K → ℤ} {S : Set K}
    (hp : ∀ σ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (p : NetPiece (Fin n) N ℤˣ K) (η : p.solutions → ℤ) (r : ℝ≥0),
      p.IsTube f.toFun A c h ∧
      p.IsRegular r (fun s => -s) (fun s => T (s * σ)) V
        (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
      p.HasSigns η ∧ ∀ x ∈ S, ∑ v with p.point v 1 = x, η v = a σ x)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A' y i k)
    (hA' : ∀ y, A' y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A' (g • y) = A' y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c')
    (hc' : ∀ y, c' y * c' y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c' (g • y) = c' y) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ σ,
      ∃ (p : NetPiece (Fin n) N ℤˣ K) (η : p.solutions → ℤ),
        p.IsTube f.toFun A' c' h ∧
        p.IsRegular r (fun s => -s) (fun s => T (s * σ)) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
        p.HasSigns η ∧ ∀ x ∈ S, ∑ v with p.point v 1 = x, η v = a σ x := by
  have hmax : ∀ {α : Type} [LinearOrder α] (x : ℤˣ → α) σ, x σ ≤ max (x 1) (x (-1)) := fun x σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  choose n₀ H using hp
  refine ⟨max (n₀ 1) (n₀ (-1)), fun n hn => ?_⟩
  choose p η r h1 h2 h3 h4 using fun σ => H σ n ((hmax n₀ σ).trans hn)
  choose p' e r₀ h5 h6 h7 h8 h9 using fun σ => (h1 σ).exists_turn (h2 σ) ht hA hA' hAg hc hc' hcg
  refine ⟨max (r₀ 1) (r₀ (-1)), fun r' hr' σ => ?_⟩
  refine ⟨p' σ, fun s => η σ (e σ s), h5 σ, ?_, h8 σ _ (h3 σ), fun x hx => ?_⟩
  · obtain ⟨X, Y, -, ⟨ht₁, -⟩, -⟩ := id (h2 σ)
    have h10 := h6 σ r' ((hmax r₀ σ).trans hr')
    obtain ⟨X', Y', -, ⟨ht₁', -⟩, -⟩ := id h10
    rw [(h1 σ).degree_eq ht₁ (hTf 1) (hTr 1) hK₀ hδ hV hV' hVG] at h10
    rwa [(h5 σ).degree_eq ht₁' (hTf 1) (hTr 1) hK₀ hδ hV hV' hVG]
  · rw [← h4 σ x hx]
    refine Finset.sum_equiv (e σ) (fun s => ?_) fun s _ => rfl
    simp [h7]

end Turn

variable {up low : ℂ → Curve 2} {α : Fin 2 → C(Curve 2, Circle)} {n n' : Fin 3 → Curve 2 → ℝ}
  {u u' : Fin 3 → (x : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) x} {ϱ : Fin 2 → Curve 2 → ℂ}
  [MeasurableSpace (circleProductRoots α 0).Cover] [BorelSpace (circleProductRoots α 0).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover} {f₀ f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α 0).Cover}
  {ht : IsTwist f.toFun pairTwist}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {δ : ℝ} {M : SurfaceNeck} {Φ : ℝ × (circleProductRoots α 0).Cover → M.piece}

/-- **The turned letters**: the tubes over the neck of genus two with one insertion and opposite
terms at the ends have solutions whose signs do not cancel. -/
theorem exists_turnedLetters (h : IsFramedDoubleTorus up low α n u)
    (hα : ∀ i x, (α i x : ℂ) = ϱ i x ^ 2 * curveRoots.toFun i x) (hϱ : ∀ i, Continuous (ϱ i))
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n' u') (hu : ∀ x, IsQuarterTurn (fun i => n' i x) fun i => u' i x)
    (hf : f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n' u'))
    (hN : IsFramedNeck (𝓡 3) f₀.toFun pairTwist d d' p q)
    (hp : ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α 0).proj (p x) = (Circle.exp (2 * Real.pi * x.1), up x.2))
    (hpq : ∀ i, endDegree 0 i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α 0).toFun i
      ((circleProductRoots α 0).proj (![p, q] m x)) = Circle.exp (-(2 * Real.pi * x.1)))
    (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hM : M.IsCylinder Φ f.toFun) (hΦ : M.IsStandard Φ) (hM1 : ∀ s, M.left s = 1) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ (κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ) (hκ : ∀ σ, IsLoopProfile (κ σ))
      (T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)) (a : ℤˣ → (Fin 3 → ℤˣ) → ℤ),
      IsSmallProfile (κ 1) ∧ (∀ k t r, κ 1 k t r ∈ Icc (-μ) 0) ∧
      (∀ k t r, κ (-1) k t r = -κ 1 k t r) ∧ HasSignLevels T ∧
      (∀ σ, (T σ).term = (hN.term f₀.isFrame (hκ σ)).moved hN.isTwist ht ∧
        (∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' p q ((T σ).point s) s g g') ∧
        (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) q) K₀ ∧
        (T σ).term.IsFlatSystem (T σ).point (T σ).level) ∧
      (∀ σ x, x 1 = x 0 → a σ x ≠ 0) ∧
      ∀ (A : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ)
        (c : (circleProductRoots α 0).Cover → ℍ[ℝ]),
        (∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) →
        (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) →
        (∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c →
        (∀ y, c y * c y = -1) → (∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ σ,
          ∃ (p : NetPiece (Fin n) (circleProductRoots α 0).Cover ℤˣ (Fin 3 → ℤˣ))
            (η : p.solutions → ℤ),
            p.IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1] ∧
            p.IsRegular r (fun s => -s) (fun s => T (s * σ)) (lowStrip (Fin 2 → ℤˣ) q)
              (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
            p.HasSigns η ∧ ∀ x, x 1 = x 0 → ∑ v with p.point v 1 = x, η v = a σ x := by
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α 0).Cover := { toNonempty := ⟨p 0⟩ }
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  -- a tube over the neck
  have hφ := isFrameEmbedding_sheetsMk (f := f.toFun) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    fun s : ℤˣ => -s
  have ht₁ : IsTwist (sheetsFrame (fun s : ℤˣ => -s) f.toFun) pairTwist := isTwist_sheetsFrame ht
  obtain ⟨o₁, g, hg⟩ := exists_orientedFrame
    (isLocalFrameOn_sheetsFrame (ε := fun s : ℤˣ => -s) f.isFrame)
  rw [← hg] at hφ ht₁
  obtain ⟨R, τ, j, hR⟩ := TwistedHalf.exists_isTube (g := g.toFun) (A := fun _ => 1)
    (c := fun _ => unitI) (B := sheetsTurn (fun s : ℤˣ => -s) fun _ => 1) (b := fun _ => unitI)
    (by simp) f.isFrame ht (fun i k => contMDiff_const) (fun _ => one_mem _) (fun _ _ => rfl)
    contMDiff_const (fun _ => unitI_mul_self) (fun _ _ => rfl) (φ := Sheets.mk)
    (fun s => by simpa only [hneg] using hφ s)
    ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
    (fun s y => by rw [hneg]; rfl) fun s y => rfl
  borelize (R.toPiece : Type)
  borelize (Sheets ℤˣ (circleProductRoots α 0).Cover)
  have : Nonempty (Sheets ℤˣ (circleProductRoots α 0).Cover) := ⟨Sheets.mk 1 (p 0)⟩
  have hj := hR.isProductPart
  have hjs : ∀ x, j (j.symm x) = x := fun x => j.right_inv (hj.target_eq.superset (mem_univ _))
  have hjs' : ∀ z, j.symm (j z) = z := fun z => j.left_inv (hj.mem_source (mem_univ _))
  -- the surface in the middle of the tube
  obtain ⟨l, hl, hlM⟩ := hM.isMiddleSurface.exists_place hj
  have hl' : l.toFun = fun x => conj (M.plane (Φ (j.symm x))) + 1 := funext fun x => by
    rw [← hlM, Prod.mk.eta, hjs]
  have hlc : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ l.toFun := hl' ▸ hM.isMiddleSurface.contMDiff.comp
    (contMDiffOn_univ.1 (hj.contMDiffOn_symm.mono fun x _ => hj.target_eq.superset (mem_univ _)))
  have hl0 : ∀ x ∈ l.zeros, τ x = 0 := fun x hx => by
    rw [← hjs x, hj.height _ (mem_univ _)]
    exact hM.isMiddleSurface.eq_zero (y := (j.symm x).2) ((congrFun hl' x).symm.trans hx.2)
  have hlp : IsSlicePlace (Fin 2 → ℤˣ) p q j {x | |τ x| < 1 / 2} l.toFun :=
    hΦ.isSlicePlace hM1 hj hN hpq (fun y => by
      rw [mem_ofPred_eq, hj.height _ (mem_univ _), abs_zero]
      norm_num) fun z => hlM z.1 z.2
  -- the critical points
  choose x hx hxs using fun s => hN.toIsGenusTwoNeck.exists_isNeckFrame_sign (he := f₀.isFrame)
    hN.isTwist hN.toIsNeckTwist s
  have hxs' : ∀ s, ∃ g g', IsNeckFrame f₀.isFrame pairTwist d d' p q (x s) s g g' := fun s =>
    ⟨_, _, hxs s⟩
  -- the solutions of charge two
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2) := by
    rw [χ.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [χ]) (by norm_num [χ])
  obtain ⟨c₀, hc₀, hcΦ⟩ := hΦ
  have hlw : ∀ x, l.toFun x = 1 - neckRadius (c₀ * τ x) * conj
      ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj (j.symm x).2)) := fun x => by
    have h1 := hcΦ (j.symm x)
    have h2 : τ x = (j.symm x).1 := by
      conv_lhs => rw [← hjs x, hj.height _ (mem_univ _)]
    rw [hM1, one_mul] at h1
    rw [congrFun hl' x, h1, h2, map_neg, map_mul, Complex.conj_ofReal]
    ring
  let P : R.toPiece → ℂ := fun x => Complex.exp (2 * Real.pi * τ x) * conj
    ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj (j.symm x).2)) - 1
  have hPd : MDifferentiable (𝓡 4) 𝓘(ℝ, ℂ) P := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (2 * Real.pi * p.1) *
        ((1 - p.2) * ((neckRadius (c₀ * p.1))⁻¹ : ℝ)) - 1 :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp.mul
        ((contDiff_const.sub contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp
          ((contDiff_neckRadius.comp (contDiff_const.mul contDiff_fst)).inv fun p =>
            (neckRadius_pos _).ne')))).sub contDiff_const
    have h2 := h1.comp_contMDiff (hj.contMDiff_time.prodMk_space hlc)
    refine (h2.congr fun x => ?_).mdifferentiable (by simp)
    have h3 : ((neckRadius (c₀ * τ x) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (neckRadius_pos _).ne'
    simp only [P, hlw, comp_apply, Complex.ofReal_inv]
    field_simp
    ring
  choose ν _ γ w b hγ hb hlist using fun σ => exists_section_instantonLists hα hϱ
    (h.isTorusLabel.contMDiff 0) hn hu hf hN hp hpq ht R.toPiece.isLocalFrameOn R.toPiece.isTwist hj
    (P := P) (fun t y => by simp only [P, hjs', hj.height _ (mem_univ _)]) χ.contDiff hχ0 hχs σ hx
    hxs'
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  have hV : IsOpen (lowStrip (Fin 2 → ℤˣ) q) :=
    isOpen_lowStrip hN.isSheet_low fun g => (ht.contMDiff_smul g).continuous
  have hV' : (lowStrip (Fin 2 → ℤˣ) q).Nonempty :=
    ⟨q (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩
  have hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ lowStrip (Fin 2 → ℤˣ) q, g • y ∈ lowStrip (Fin 2 → ℤˣ) q :=
    fun g y hy => smul_mem_lowStrip g hy
  choose ε hε hT₀ using fun σ => hR.exists_letter ht₁ (fun s y => by rw [hneg]; rfl)
    (fun s => by simpa only [hneg] using hφ s) hN (hγ σ) χ.contDiff hχ0 hχs hx hxs' hl hlc hl0 hlp
    hΨ hV hV' hVG hK₀ hδ
  -- the terms
  obtain ⟨κ, hκ, hκ', hκ0, w₀, hw0, hw⟩ := hN.exists_isLoopProfile f₀.isFrame
    (ε := min (Real.pi ^ 2) (min μ (min (ε 1) (ε (-1))))) (by
      have := hε 1
      have := hε (-1)
      positivity)
  have hσκ : ∀ (σ : ℤˣ) k t r, σ • (((σ : ℤ) : ℝ) * κ k t r) = κ k t r := fun σ k t r => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Units.smul_def]
  have hκσ : ∀ σ : ℤˣ, IsSmallProfile fun k t s => ((σ : ℤ) : ℝ) * κ k t s := fun σ =>
    hκ'.const_mul (c := fun _ => ((σ : ℤ) : ℝ)) fun _ => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hr₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hr₂ := eventually_all.2 fun σ => hlist σ _ (hκ.const_mul fun _ => ((σ : ℤ) : ℝ))
      (hκσ σ) fun k t r => (hσκ σ k t r).trans_le (hκ0 k t r).2
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := (hr₁.and hr₂).exists
  have hrκ : ∀ k t s, r * κ k t s ∈ Icc (-min (Real.pi ^ 2) (min μ (min (ε 1) (ε (-1))))) 0 :=
    fun k t s => ⟨(hκ0 k t s).1.trans (by nlinarith [(hκ0 k t s).2]),
      mul_nonpos_of_nonneg_of_nonpos hr0.le (hκ0 k t s).2⟩
  let κ₁ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ := fun σ k t s => r * (((σ : ℤ) : ℝ) * κ k t s)
  have hκ₁ : ∀ σ, IsLoopProfile (κ₁ σ) := fun σ =>
    (hκ.const_mul fun _ => ((σ : ℤ) : ℝ)).const_mul fun _ => r
  have hκ₂ : ∀ σ, IsSmallProfile (κ₁ σ) := fun σ =>
    (hκσ σ).const_mul_of_abs_le_one (fun _ => hr0.ne') fun _ => by
      rwa [abs_of_pos hr0]
  obtain ⟨T, hT, hT'⟩ := hN.exists_neckTerms_point_eq (ht := ht) (hκ := hκ₁) (w := r * w₀) (hκ₂ 1)
    (fun k t s => by simpa [κ₁] using (hrκ k t s).2) (fun k t s => by simp [κ₁])
    (fun k => (integral_congr_ae (.of_forall fun y => (hN.weight_const_mul (he := f₀.isFrame)
      (hκ := hκ.const_mul fun _ => _) (fun _ => r) k y).trans (congrArg (r * ·)
        (hN.weight_const_mul (he := f₀.isFrame) (hκ := hκ) (fun _ => _) k y)))).trans (by
          simp [integral_const_mul, hw k])) (by
      rw [abs_mul, abs_of_pos hr0, abs_of_neg hw0.2]
      exact (mul_le_of_le_one_left (neg_pos.2 hw0.2).le hr1).trans
        ((neg_le.1 hw0.1).trans (min_le_left _ _))) hK₀ hx hxs'
  have hTn : ∀ σ, (∀ D, (T (-σ)).term.toFun D = -(T σ).term.toFun D) ∧
      ∀ D D', (T (-σ)).term.deriv D D' = -(T σ).term.deriv D D' := fun σ => by
    have h1 : ∀ κ' (h' : IsLoopProfile κ'), (κ' = fun k t s => -1 * κ₁ σ k t s) →
        (∀ D, ((hN.term f₀.isFrame h').moved hN.isTwist ht).toFun D = -(T σ).term.toFun D) ∧
          ∀ D D', ((hN.term f₀.isFrame h').moved hN.isTwist ht).deriv D D' =
            -(T σ).term.deriv D D' := by
      rintro _ h' rfl
      simpa only [neg_one_smul, (hT' σ).1] using hN.moved_term_const_mul (hκ := hκ₁ σ) ht (-1)
    rw [(hT' (-σ)).1]
    exact h1 _ (hκ₁ (-σ)) (funext fun k => funext fun t => funext fun s => by simp [κ₁])
  let a : ℤˣ → (Fin 3 → ℤˣ) → ℤ := fun σ s => if s 0 = σ then b σ s else 8
  refine ⟨κ₁, hκ₁, T, a, hκ₂ 1, fun k t s => ?_, fun k t s => by simp [κ₁], hT, fun σ => ⟨(hT' σ).1,
    fun s => ⟨_, _, (hT' σ).2.1 s ▸ (hxs s).matForm f⟩, (hT' σ).2.2⟩, fun σ s hs => ?_, ?_⟩
  · have h1 := hrκ k t s
    refine ⟨?_, by simpa [κ₁] using h1.2⟩
    simpa [κ₁] using h1.1.trans' (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  · by_cases h1 : s 0 = σ
    · simpa [a, h1] using hb σ s h1 (hs.trans h1)
    · simp [a, h1]
  · refine fun A c hA hA' hAg hc hc' hcg => exists_turnedTubes (fun σ => (hT' σ).2.2.1)
      (fun σ => (hT' σ).2.2.2) hK₀ hδ hV hV' hVG (S := {x | x 1 = x 0}) (A := fun _ => 1)
      (c := fun _ => unitI) (fun σ => ?_) hA hA' hAg hc hc' hcg
    refine (hT₀ σ (κ₁ σ) (hκ₁ σ) (hκ₂ σ) (fun k t s => ?_) T hT (fun σ => (hT' σ).2.2)
      (fun σ => (hT' σ).2.1) (hT' σ).1 (hTn σ).1 (hTn σ).2 (a σ) (fun s h1 => if_neg ?_)
      fun s h1 h2 => ?_).imp fun n₀ hn₀ n hn => ?_
    · have h1 := hrκ k t s
      have h2 : min (Real.pi ^ 2) (min μ (min (ε 1) (ε (-1)))) ≤ ε σ := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      have h3 : σ • κ₁ σ k t s = r * κ k t s := by
        rw [← hσκ σ k t s]
        simp only [κ₁, Units.smul_def, zsmul_eq_mul]
        ring
      exact h3 ▸ ⟨h1.1.trans' (neg_le_neg h2), h1.2⟩
    · rw [h1]
      exact neg_units_ne_self σ
    · obtain ⟨Q, hQ, hQs⟩ := hr σ
      obtain ⟨A₀, y, y', m, D, z, η, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQs s h1 h2
      have hm : Nonempty (Fin m) := by
        by_contra h11
        rw [not_nonempty_iff] at h11
        exact hb σ s h1 h2 (h10.symm.trans (Fintype.sum_empty _))
      refine ⟨Q, A₀, y, y', Fin m, inferInstance, hm, D, z, η, (hT' σ).1 ▸ hQ, h3, h4, h5, h6, h7,
        h8, ?_, h10.trans (if_pos h1).symm⟩
      refine h9.neckPlace (fun _ => ?_) hc₀ (t := τ) (w := fun x => conj
        ((circleProductRoots α 0).toFun 0 ((circleProductRoots α 0).proj (j.symm x).2))) ?_
        (fun _ _ => rfl) fun _ => hlw
      · exact hPd
      · exact fun x => (Complex.norm_conj _).trans (Circle.norm_coe _)
    · obtain ⟨P, C, Z, _, k, z, ξ, v, η, h1, h2, b₀, h3⟩ := hn₀ n hn
      refine ⟨R.netPiece g.isFrame Sheets.mk P C k z ξ v, η, b₀, ⟨⟨hφ, ?_, fun _ _ => rfl,
        fun _ _ => rfl⟩, τ, j, hR, .cons ⟨hl, fun z => hlM z.1 z.2⟩ .nil⟩, h3 b₀ le_rfl, h1,
        fun x hx => h2 x hx⟩
      exact ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
        fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩

end FurtherProofs.PropertyP
