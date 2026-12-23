/-
The letter on one tube.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.InsertionPlace
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineCharge
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakList
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ModelLetter
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TubeStart

/-!
# The letter on one tube

A tube over the neck of genus two has one insertion, and the terms at its ends are opposite and
small.  At a peak of the term the solutions of index two are the constant path, where the insertion
has eight zeros with the same sign.  If the solutions between the other critical points are listed
with their signs, then the tube is a piece of a net with these signs.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_letter`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [MulAction (Fin 2 → ℤˣ) M] {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}
  {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} {δ : ℝ}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {B : M → Matrix (Fin 4) (Fin 4) ℝ}
  {b : M → ℍ[ℝ]} {φ : ℤˣ → N → M} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {σ : ℤˣ} {ν : Type} [Fintype ν]
  {γ : ν → PathSystem e.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ} {χ : ℝ → ℝ}
  {x : (Fin 3 → ℤˣ) → Form N} {κ₀ : Type*} [Finite κ₀] {Ψ : κ₀ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}

/-- **The letter on one tube.**  Let `q` be the signs of the critical point at the start.  The signs
of the solutions add up to `8` at the peaks, where `q 0 = -σ`, and to the sums of the given lists at
the other critical points. -/
theorem TwistedHalf.IsTube.exists_letter (h : R.IsTube f.toFun A c φ τ j)
    (ht₁ : IsTwist g.toFun pairTwist) (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low)
    (hs : IsNeckSection e.isFrame σ up low d d' γ w) (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (hxs : ∀ s, ∃ g g', IsNeckFrame e.isFrame pairTwist d d' up low (x s) s g g')
    {l : Place R.toPiece} (hl : l.region = j '' {z | z.1 ∈ Ioo (-1) 1})
    (hlc : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ l.toFun) (hl0 : ∀ z ∈ l.zeros, τ z = 0)
    (hlp : IsSlicePlace (Fin 2 → ℤˣ) up low j {z | |τ z| < 1 / 2} l.toFun)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hV' : V.Nonempty)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _))) :
    ∃ ε > 0, ∀ κ (hκ : IsLoopProfile κ), IsSmallProfile κ → (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) →
      ∀ T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ), HasSignLevels T →
      (∀ s, (T s).IsRegular ht V K₀ ∧ (T s).term.IsFlatSystem (T s).point (T s).level) →
      (∀ s s', (T s).point s' = matForm (e.transition f) (x s')) →
      (T σ).term = (hN.term e.isFrame hκ).moved hN.isTwist ht →
      (∀ D, (T (-σ)).term.toFun D = -(T σ).term.toFun D) →
      (∀ D D', (T (-σ)).term.deriv D D' = -(T σ).term.deriv D D') →
      ∀ a : (Fin 3 → ℤˣ) → ℤ, (∀ s, s 0 = -σ → a s = 8) →
      (∀ s, s 0 = σ → s 1 = σ → ∃ (Q : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
        (A₀ : Fin 4 → R.toPiece → ℍ[ℝ]) (y y' : Form N) (α : Type) (_ : Fintype α) (_ : Nonempty α)
        (D : α → Fin 4 → R.toPiece → ℍ[ℝ]) (p : α → Fin 1 → R.toPiece) (η : α → ℤ),
        Q.IsProductTerm (T σ).term A j (fun t => startCut (-t - 4) - startCut (t - 4)) ∧
        IsConnection (𝓡 4) pairTwist A₀ ∧ charge R.toPiece.isLocalFrameOn A₀ = 2 ∧
        IsGaugeEquivalent f.toFun pairTwist y (matForm (e.transition f) (x s)) ∧
        IsGaugeEquivalent f.toFun pairTwist y' (matForm (e.transition f) (x ![σ, σ, -s 2])) ∧
        (∀ᶠ t in atBot, IsConstantAt A j A₀ y t) ∧ (∀ᶠ t in atTop, IsConstantAt A j A₀ y' t) ∧
        IsSignedList R.toPiece.isLocalFrameOn Q (h.isProductPart.sliceInsertion (Fin 1)
          (fun k => (γ k).inFrame e.isFrame f.isFrame) w χ {z | |τ z| < 1 / 2} l.toFun) A₀ D p η ∧
        ∑ k, η k = a s) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
        (C : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin [l].length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → ℤˣ → Fin 3 → ℤˣ)
        (z : Z → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin [l].length → R.toPiece))
        (ξ : Z → Fin 4 → R.toPiece → ℍ[ℝ]) (v : Z → M → ℍ[ℝ]) (η : Z → ℤ),
        (R.netPiece g.isFrame φ P C k z ξ v).HasSigns η ∧
        (∀ q, q 1 = q 0 → ∑ u with k u 1 = q, η u = a q) ∧ ∃ b₀ : ℝ≥0, ∀ r ≥ b₀,
        (R.netPiece g.isFrame φ P C k z ξ v).IsRegular r (fun s => -s) (fun s => T (s * σ)) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - R.degree δ) := by
  classical
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hφ' : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s) := by
    simpa only [hneg] using hφ
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  have hL := h.isProductPart
  have he := R.toPiece.isLocalFrameOn
  have ht₀ := R.toPiece.isTwist
  let _ : Unique (Fin [l].length) := inferInstanceAs (Unique (Fin 1))
  obtain ⟨C₁, hC₁⟩ := R.exists_isSobolevPiece_univ
  have hK := R.isExhaustion.isEmbedded he hC₁ pairTwist
  have hO : IsOpen {z | |τ z| < 1 / 2} :=
    isOpen_lt hL.contMDiff_time.continuous.abs continuous_const
  obtain ⟨ε₁, hε₁, h₁⟩ := hL.exists_forall_charge_eq (ι := Fin [l].length) ht₀ ht hN he hs hχ0 hlp
    hx hxs
  choose g₀ g₁ hg using hxs
  choose ε₂ hε₂ h₂ using fun s : {s : Fin 3 → ℤˣ // s 0 = -σ ∧ s 1 = -σ} =>
    hL.exists_forall_isSignedList (ι := Fin [l].length) ht₀ ht hN he hK hs hχ hχ0 hχs hO subset_rfl
      hlp hlc (hx s) (hg s) s.2.1 s.2.2
  obtain ⟨ε₃, hε₃, h₃⟩ := Pi.exists_forall_pos_add_lt hε₂
  refine ⟨min ε₁ ε₃, by positivity, fun κ hκ hκ' hκε T hT hTr hTx hTσ hTn hTn' a ha hb => ?_⟩
  have hmono : ∀ {r : ℝ}, min ε₁ ε₃ ≤ r → ∀ k t r', σ • κ k t r' ∈ Icc (-r) 0 := fun hr k t r' =>
    ⟨(neg_le_neg hr).trans (hκε k t r').1, (hκε k t r').2⟩
  obtain ⟨S, X, hSl, hX, hSf, hSd, hXφ⟩ := NeckTerm.exists_copies (σ := fun s : ℤˣ => -s)
    (ht₁ := ht₁) (T := fun s => T (s * σ)) hφ' h.bijective_slices fun s => (hTr (s * σ)).1
  obtain ⟨P, hP⟩ := (R.later 0).exists_isStartTerm hSl
  have hT1 : ∀ (s : ℤˣ) D i y, (T (s * σ)).term.toFun D i y =
      ((s : ℤ) : ℝ) • (T σ).term.toFun D i y := fun s D i y => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · rw [neg_one_mul, hTn]
      simp
  have hT2 : ∀ (s : ℤˣ) D D' i y, (T (s * σ)).term.deriv D D' i y =
      ((s : ℤ) : ℝ) • (T σ).term.deriv D D' i y := fun s D D' i y => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · rw [neg_one_mul, hTn']
      simp
  have hPt := h.isProductTerm hB (T := (T σ).term) hP (fun D s i y => by rw [hSf, hT1, hneg])
    fun D d s i y => by rw [hSd, hT2, hneg]
  have hPs : Disjoint {x | |τ x| < 1 / 2} P.support := by
    rw [hP.support_eq, disjoint_compl_right_iff_subset]
    intro x (hx : |τ x| < 1 / 2) (h1 : 1 / 2 ≤ lateTime (R.neckTime x - (0 : ℝ≥0)))
    have h2 := lateTime_pos_iff.1 (one_half_pos.trans_le h1)
    rw [h.neckTime_eq, NNReal.coe_zero, sub_zero] at h2
    linarith [lineEndTime_pos_iff.1 (two_pos.trans h2)]
  let C := hL.sliceInsertion (Fin [l].length) (fun k => (γ k).inFrame e.isFrame f.isFrame) w χ
    {x | |τ x| < 1 / 2} l.toFun
  have hC : C.IsAdmissible P := hL.isAdmissible_sliceInsertion _ _ (hs.isTransportWeight.inFrame
    (he := e.isFrame) (he' := f.isFrame)) hχ hχs hO subset_rfl hlc hPs
  have hCl : C.IsAt [l] := hL.isAt_sliceInsertion hl fun z hz => by
    rw [hl0 z hz, abs_zero]
    exact one_half_pos
  have hu : ∑ s, SliceTerm.signFlow ht K₀ δ (-s) - (R.degree δ : ℝ) = 0 := by
    obtain ⟨S', X', -, -, h1, h2, -⟩ := NeckTerm.exists_copies (σ := fun s : ℤˣ => -s) (ht₁ := ht₁)
      (T := fun _ => T 1) hφ' h.bijective_slices fun _ => (hTr 1).1
    simp only [← hneg] at h1 h2
    rw [h.degree_eq hB hφ (hTr 1).2 (hTr 1).1.isLoopSum hV hVG h1 h2 hV' hδ hK₀ ht₁, sub_self]
  refine h.exists_isRegular_hasSigns ht₁ hB hφ' hΨ hV hVG hK₀ hδ hu hT (fun s => (hTr s).1) hX hSl
    hSf hSd hXφ hP hC hCl (fun i => ?_) (fun i k => hL.runsIn_sliceInsertion i k) (fun i z hz => ?_)
    (fun {D k} hD hk => ?_) fun s hs => ?_
  · show |τ (j (0, _))| < 1 / 2
    rw [hL.height _ (mem_univ _), abs_zero]
    exact one_half_pos
  · replace hz : |τ z| < 1 / 2 := hz
    exact (h.neckTime_eq z).trans_lt ((lineEndTime_lt_iff two_pos).2 (by linarith))
  · have h1 : ∀ s : ℤˣ, ∀ δ > 0, ∀ᶠ t in atTop, IsNearSlice pairTwist f.isFrame (productForm A j D)
        (matForm (e.transition f) (x (k s))) (-((s : ℤ) : ℝ) * t) δ := fun s δ hδ => by
      obtain ⟨t₀, ht₀, h2⟩ := hk δ hδ
      filter_upwards [eventually_ge_atTop (t₀ + 2)] with t ht
      have h3 := h.isNearSlice (hf := f.isFrame) hB s (hφ s) hD.isConnection (Y := X k)
        (x := matForm (e.transition f) (x (k s))) (fun i y => by rw [hXφ, hneg, hTx]) (t := t - 2)
          (by linarith) (h2 _ (by linarith))
      rwa [sub_add_cancel] at h3
    have h2 := (hTr σ).1.isNeckSystem.isQuietSystem
    rw [hTσ, funext (hTx σ)] at h2
    obtain ⟨n, h3, h4, h5⟩ := h₁ κ hκ hκ' (hmono (min_le_left _ _)) h2 _ P D (k 1) (k (-1))
      isTurn_startCut (hTσ ▸ hPt) hD (by simpa using h1 1) (by simpa using h1 (-1))
    exact ⟨n, h3, h4, fun z hz hz0 hn => by
      obtain ⟨h6, h7, h8, -⟩ := h5 z default (hz default) (congrFun hz0 default) hn
      exact ⟨h6, h7, h8⟩⟩
  · have h0 : s 0 = σ ∨ s 0 = -σ := (eq_or_ne _ _).imp_right Int.units_ne_iff_eq_neg.1
    rcases h0 with h0 | h0
    · obtain ⟨Q, A₀, y, y', α, hα, hα', D, p, η, hQ, hA, hc, hy, hy', hAy, hAy', hlist, hsum⟩ :=
        hb s h0 (hs.trans h0)
      have h1 : ∀ (σ : ℤˣ) (s : Fin 3 → ℤˣ), s 0 = σ → s 1 = s 0 →
          nextSigns σ (-σ) s = ![σ, σ, -s 2] := by decide
      refine ⟨Q, A₀, fun u => if u = 1 then y else y', α, hα, hα', D, p, η,
        fun hA => hPt.toFun_eq_toFun hQ hL (fun t D i y => rfl) hA, hA, ?_, fun u => ?_,
        fun u => ?_, hlist, hsum⟩
      · rw [hc, if_pos h0]
        norm_num
      · rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using tendsto_neg_atTop_atBot.eventually hAy
        · simpa using hAy'
      · rw [hTx]
        rcases Int.units_eq_one_or u with rfl | rfl
        · simpa using hy
        · simpa [h1 σ s h0 hs] using hy'
    · obtain ⟨A₀, hA₀, hA₀c⟩ := hL.exists_isConnection he ht₀ ht hL.contMDiff_time.continuous
        isOpen_univ isClosed_univ subset_rfl ((hx s).matForm (contMDiff_transition e f)
          (hN.isTwist.transition_smul ht))
      have h1 := h₂ ⟨s, h0, hs.trans h0⟩ κ hκ hκ' (hmono ((min_le_right _ _).trans
        (by simpa using (h₃ ⟨s, h0, hs.trans h0⟩).le))) _ P A₀ isTurn_startCut (hTσ ▸ hPt) hPs hA₀
          (fun t y => (hA₀c t trivial y).1) fun t => funext₂ fun i y => (hA₀c t trivial y).2 i
      have h2 : ∀ (σ : ℤˣ) (s : Fin 3 → ℤˣ), s 0 = -σ → s 1 = s 0 → nextSigns σ (-σ) s = s := by
        decide
      refine ⟨P, A₀, fun _ => matForm (e.transition f) (x s), _, inferInstance, inferInstance, _, _,
        _, fun _ => rfl, hA₀, ?_, fun u => ?_, fun u => ?_, h1, ?_⟩
      · have h3 := (h1.mem default).1
        have h4 : ∀ σ : ℤˣ, σ ≠ -σ := by decide
        rw [if_neg fun h5 => h4 σ (h5.symm.trans h0), hL.charge_eq_zero_of_isNear
          ht₀ ht h3.1 h3.2 hA₀ (fun t y => (hA₀c t trivial y).1) (fun t => funext₂ fun i y =>
            (hA₀c t trivial y).2 i) (curvature_matForm_eq_zero e f (fun i => ⟨(hx s i).1,
              (hx s i).2.1⟩) ((hg s).isNeckPeak hN (hx s) h0 (hs.trans h0)).curvature_eq_zero)]
        simp
      · exact .of_forall fun t => hA₀c _ trivial
      · rw [hTx, h2 σ s h0 hs, ite_self]
        exact .refl _
      · rw [ha s h0]
        rfl

end FurtherProofs.PropertyP
