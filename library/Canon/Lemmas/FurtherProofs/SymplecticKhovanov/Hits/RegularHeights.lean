/-
Almost every height is regular for the zeros of a function along a one-manifold of discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.MovingTurns
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Regular heights

Let conditions cut out a one-manifold of discs, and let the zeros of a function `E` along these
discs be simple.  Where the discs have only one zero in a small ball, its height is differentiable
along the one-manifold, and where the derivative is not zero the hit has a sign.  Countably many
balls suffice, and so all hits at almost every height have a sign.  The heights may be counted from
a point that moves with the disc.

## Main results

* `SeidelSmith.IsCutOut.hasDerivWithinAt_im`: the height of a zero.
* `SeidelSmith.IsCutOut.ae_exists_hasFieldSign`: almost every height is regular.
* `SeidelSmith.IsCutOut.ae_exists_hasHitSign`: the same for a point that does not move.
* `SeidelSmith.IsCutOut.ae_exists_hasMovingHitSign`: the same for a segment that moves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-- Continuous zeros of functions that depend differentiably on a parameter are differentiable where
they are simple. -/
theorem hasDerivWithinAt_of_eventually_eq_zero {f : ℝ × ℂ → ℂ} {z : ℝ → ℂ} {D c : ℂ} {T : Set ℝ}
    {t : ℝ} (hf : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight D +
      c • ContinuousLinearMap.snd ℝ ℝ ℂ) (t, z t)) (hc : c ≠ 0) (ht : t ∈ T)
    (hz : ContinuousWithinAt z T t) (h0 : ∀ᶠ s in 𝓝[T] t, f (s, z s) = 0) :
    HasDerivWithinAt z (-(D / c)) T t := by
  have h1 := HasFDerivWithinAt.of_comp_of_leftInverse (g := fun s => (s, z s)) (t := univ)
    (f := fun p : ℝ × ℂ => (p.1, f p)) (h := fun s : ℝ => (s, (0 : ℂ)))
    (f'symm := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℂ -
      (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight D)))
    (by rw [nhdsWithin_univ]; exact continuousWithinAt_id.prodMk hz)
    (hasFDerivAt_fst.prodMk hf).hasFDerivWithinAt
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)).hasFDerivWithinAt
    (h0.mono fun s hs => Prod.ext rfl hs) (fun p => by
      refine Prod.ext (by simp) ?_
      simp [hc]) ht
  have h2 := hasFDerivAt_snd.comp_hasFDerivWithinAt t h1
  refine h2.hasDerivWithinAt.congr_deriv ?_
  simp [div_eq_inv_mul]

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {θ : C(closedBall (0 : ℂ) 1, X) → ℝ}

/-- **The height of a zero** along the discs of a one-manifold, above a point that moves with the
disc, is critical as a function of a positive coordinate where the zero has no sign. -/
theorem IsCutOut.hasDerivWithinAt_im (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally)
    (hG : IsCutOut J φ G S) {f : Set S × (S → ℝ)} (hf : f ∈ positiveCoordinates o J φ G S) {w : S}
    (hw : w ∈ f.1) (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 (k + 1)) {E : X → ℂ}
    {κ : ℝ → S} {z : ℝ → ℂ} {T : Set ℝ} {t : ℝ} (hκ : ContinuousAt κ t) (hκw : κ t = w)
    (hκf : ∀ᶠ s in 𝓝 t, f.2 (κ s) = s) (ht : t ∈ T) (hz : ContinuousWithinAt z T t)
    (hzI : (z t).re ∈ Ioo (0 : ℝ) 1)
    (hE : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E
      (stripForm w.1 (Complex.equivRealProdCLM (z t))))
    (hd : deriv (planeForm E (stripForm w.1)) (z t) ≠ 0)
    (h0 : ∀ s ∈ T, planeForm E (stripForm (κ s).1) (z s) = 0) {g' : MeanCondition d X 1}
    (hg' : g'.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => θ u) w.1)
    (hbad : ¬∃ ε ≠ 0, ∃ h : MeanCondition d X k,
      h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1 ∧
        HasFieldSign o J φ w.1 (fun v => Fin.append (h.slope (stripForm w.1) v) fun i =>
          hitHeight E (stripForm w.1) (z t) v + g'.slope (stripForm w.1) v i) ε) :
    HasDerivWithinAt (fun s => (z s).im + θ (κ s).1) 0 T t := by
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨h, g, hh, hg, he, hs⟩ := hf.2.2.2 w hw
  obtain ⟨Lh, -, hLh⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh.1
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg
  obtain ⟨Lθ, hLθ', hLθ⟩ := g'.hasStrictFDerivAt_value hp hp' hc hξ hg'.1
  obtain ⟨γ, η, hγ, hγξ, hη, hη0, hη1, hsec⟩ := hG.exists_section_inverse hp hp' hα hβ hT hJ hF hc
    hξ hh hg (bijective_of_hasFieldSign hp hp' hα hβ hT hJ hF hh.1 hg hwM hc hξ
      (hreg _ _ _ _ _ _ hc ξ hξ).1 one_ne_zero hs)
  have htw : g.value (stripForm w.1) 0 = t := by
    rw [← he.self_of_nhds, ← hκw]
    exact hκf.self_of_nhds
  rw [htw] at hγ hγξ
  have hκw' : Tendsto κ (𝓝 t) (𝓝 w) := hκw ▸ hκ
  have hκs : ∀ᶠ s in 𝓝 t, IsSectionOf Φ ρ (γ s) (κ s).1 := by
    filter_upwards [hκw'.eventually (hsec _ univ_mem), hκf, hκw'.eventually he] with s h1 h2 h3
    have h4 := h1.2
    rwa [← h3, h2] at h4
  set q := Complex.equivRealProdCLM (z t)
  have hqo : q ∈ openStrip := ⟨hzI, mem_univ _⟩
  set c := deriv (planeForm E (stripForm w.1)) (z t)
  set D := derivAt (E := Fin d → ℂ) E (stripForm w.1 q)
    (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep η q))
  -- the change of the zero
  have hz' : HasDerivWithinAt z (-(D / c)) T t := by
    have hsm := TR.contDiffOn_rep hc hξ (StripDisc.contMDiffOn_stripForm hwM.2.2.2.1)
    have h1 := hasFDerivAt_comp_section hp hp' hc hγ.hasDerivAt (hγξ.symm ▸ hξ) hqo
      (hγξ.symm ▸ (hsm.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp)) hE
    rw [hγξ] at h1
    have h2 : HasFDerivAt (fun x : ℝ × ℂ => (x.1, Complex.equivRealProdCLM x.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, z t) :=
      hasFDerivAt_fst.prodMk (Complex.equivRealProdCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
    have h3 : (fderiv ℝ (E ∘ stripForm w.1) q).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) =
        c • ContinuousLinearMap.id ℝ ℂ := by
      have h4 : HasFDerivAt (planeForm E (stripForm w.1)) _ (z t) :=
        (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have h5 : DifferentiableAt ℝ (E ∘ stripForm w.1) q :=
        (hE.comp q (((StripDisc.contMDiffOn_stripForm hwM.2.2.2.1).contMDiffAt
          (isOpen_openStrip.mem_nhds hqo)).mdifferentiableAt (by simp))).differentiableAt
      refine (HasFDerivAt.unique (h5.hasFDerivAt.comp (z t)
        Complex.equivRealProdCLM.hasFDerivAt) h4).trans (ContinuousLinearMap.ext fun v => ?_)
      simp [c, mul_comm]
    refine hasDerivWithinAt_of_eventually_eq_zero ((h1.comp (t, z t) h2).congr_fderiv ?_) hd ht
      hz ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      have h4 := DFunLike.congr_fun h3 v.2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply] at h4 ⊢
      exact congrArg _ h4
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hκs, self_mem_nhdsWithin, hz.eventually_mem
        ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hzI)] with s h4 h5 h6
      exact (congrArg E (h4.2 (Complex.equivRealProdCLM (z s))
        ⟨Ioo_subset_Icc_self h6, mem_univ _⟩)).symm.trans (h0 s h5)
  -- the change of the point
  have hθ : HasDerivAt (fun s => θ (κ s).1) (Lθ η 0) t := by
    have h1 := (hasDerivAt_pi.1 (hLθ'.hasFDerivAt.comp_hasDerivAt_of_eq t hγ.hasDerivAt
      hγξ.symm)) 0
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Tendsto (fun s => (κ s).1) (𝓝 t)
        (𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] w.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto w).comp hκw',
        .of_forall fun s => hG.subset (κ s).2⟩
    filter_upwards [h2.eventually hg'.2, hκs] with s h3 h4
    exact (congrFun h3 0).trans (congrFun (g'.value_congr fun q hq =>
      h4.2 q (g'.support_subset_strip hq)) 0)
  have him : HasDerivWithinAt (fun s => (z s).im + θ (κ s).1) (-(D / c).im + Lθ η 0) T t :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz').congr_deriv (by simp)).add
      hθ.hasDerivWithinAt
  let A : (Fin d → ℂ) →L[ℝ] ℂ := derivAt (E := Fin d → ℂ) E (stripForm w.1 q)
  let l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ := LinearMap.pi fun _ =>
    -(Complex.imLm ∘ₗ LinearMap.mulRight ℝ c⁻¹ ∘ₗ
      (A.comp (GLUB.fibreDeriv Φ (q, CR.rep ξ q))).toLinearMap ∘ₗ
        LinearMap.proj (φ := fun _ => Fin d → ℂ) q ∘ₗ CR.rep)
  have hl : ∀ v, l v = fun _ => hitHeight E (stripForm w.1) (z t) fun q =>
      GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q) := fun v => funext fun _ => by
    rw [hitHeight, div_eq_mul_inv]
    rfl
  obtain ⟨b, hb, hbη⟩ := HasFieldSign.exists_last hp hp' hα hβ hT hJ hF hwM hc hξ one_ne_zero hs
    (Λ' := h.slope (stripForm w.1))
    (g' := fun v i => hitHeight E (stripForm w.1) (z t) v + g'.slope (stripForm w.1) v i)
    (L := Lh.toLinearMap) (l := Lg.toLinearMap) (l' := l + Lθ.toLinearMap) hLh (fun v _ => hLh v)
    hLg fun v => funext fun i =>
      congrArg₂ (· + ·) (congrFun (hl v) i) (congrFun (hLθ v) i)
  have h1 : -(D / c).im + Lθ η 0 = b := by
    have h2 := hbη η hη ((hLh η).trans hη0)
    rw [show Lg.toLinearMap η 0 = 1 from (congrFun (hLg η) 0).trans hη1, one_mul] at h2
    exact (congrArg (· + _) (congrFun (hl η) 0).symm).trans h2
  rw [h1] at him
  refine him.congr_deriv (by_contra fun h2 => hbad ⟨_, ?_, h, hh, hb⟩)
  rw [mul_one]
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · simp [sign_neg h3]
  · simp [sign_pos h3]

/-- **Almost every height is regular.**  Let the zeros of `E` along the discs of a set that
conditions cut out be simple, and let a height be given that moves with the disc.  The zeros above
it at almost every distance have a sign. -/
theorem IsCutOut.ae_exists_hasFieldSign [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) {g' : S → MeanCondition d X 1}
    (hg' : ∀ w : S,
      (g' w).IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => θ u) w.1)
    {E : X → ℂ} (hE : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ E) {Q : Set ℂ}
    (hQ : ∀ q ∈ Q, q.re ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ w ∈ S, ∀ q ∈ Q, planeForm E (stripForm w) q = 0 →
      deriv (planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, ∀ w : S, ∀ q ∈ Q, q.im + θ w.1 = τ → planeForm E (stripForm w.1) q = 0 →
      ∃ ε ≠ 0, ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1 ∧
          HasFieldSign o J φ w.1 (fun v => Fin.append (h.slope (stripForm w.1) v) fun i =>
            hitHeight E (stripForm w.1) q v + (g' w).slope (stripForm w.1) v i) ε := by
  obtain ⟨e, he, heu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  set P : S → ℂ → Prop := fun w q => ∃ ε ≠ 0, ∃ h : MeanCondition d X k,
    h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1 ∧
      HasFieldSign o J φ w.1 (fun v => Fin.append (h.slope (stripForm w.1) v) fun i =>
        hitHeight E (stripForm w.1) q v + (g' w).slope (stripForm w.1) v i) ε
  -- the zeros with a ball about each of them where there is no other one
  suffices h : ∀ᵐ τ : ℝ, ∀ x ∈ {x : S × ℂ × ℝ | x.2.1 ∈ Q ∧ 0 < x.2.2 ∧
      ∀ z ∈ closedBall x.2.1 x.2.2, z.re ∈ Ioo (0 : ℝ) 1 ∧
        (planeForm E (stripForm x.1.1) z = 0 ↔ z = x.2.1)}, x.2.1.im + θ x.1.1 = τ → P x.1 x.2.1 by
    filter_upwards [h] with τ hτ w q hq hqτ h0
    have hd := hz w.1 w.2 q hq h0
    obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (hQ q hq)) (eventually_nhdsWithin_iff.1
        ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne (c := 0) hd)))
    exact hτ (w, q, R) ⟨hq, hR, fun z hz => ⟨(hRs hz).1,
      fun h => by_contra fun hne => (hRs hz).2 hne h, fun h => h ▸ h0⟩⟩ hqτ
  refine ae_forall_mem_of_nhdsWithin fun ⟨w, q, R⟩ ⟨hq, hR, hqR⟩ => ?_
  obtain ⟨hC, hM⟩ :=
    hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  obtain ⟨f, hf, hwf⟩ := hC.exists_mem w
  have : Nonempty S := ⟨w⟩
  have hline : ∀ t : ℝ, ∃ Φ : OpenPartialHomeomorph ℝ ℝ, t ∈ Φ.source := fun t =>
    ⟨.refl ℝ, mem_univ t⟩
  set κ : ℝ → S := Function.invFunOn f.2 f.1
  have hO := GLUB.isOpen_image_of_injOn_line hM hline hf.1 hf.2.1 hf.2.2.1
  have hκ : ∀ t ∈ f.2 '' f.1, ContinuousAt κ t := fun t ht =>
    (GLUB.continuousOn_invFunOn_line hM hline hf.1 hf.2.1 hf.2.2.1).continuousAt (hO.mem_nhds ht)
  -- the critical zeros in half the ball
  set T : Set ℝ := {t ∈ f.2 '' f.1 | ∃ b ∈ Q, b ∈ closedBall q (R / 2) ∧
    (∀ z ∈ closedBall q (R / 2), planeForm E (stripForm (κ t).1) z = 0 ↔ z = b) ∧ ¬P (κ t) b}
  choose! ζ hζ using show ∀ t ∈ T, ∃ b, _ from fun t ht => ht.2
  have hre : ∀ z ∈ closedBall q (R / 2), z.re ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    (hqR z (closedBall_subset_closedBall (by linarith) hz)).1
  have hcont : ∀ t ∈ T, ContinuousWithinAt ζ T t := fun t ht U hU => by
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    have hval : ∀ s, ∀ z ∈ closedBall q (R / 2), E (e ((κ s).1, Complex.equivRealProdCLM z)) =
        planeForm E (stripForm (κ s).1) z := fun s z hz =>
      congrArg E (heu _ _ ⟨Ioo_subset_Icc_self (hre z hz), mem_univ _⟩)
    have h1 : ∀ᶠ s in 𝓝 t, ∀ z ∈ closedBall q (R / 2) \ ball (ζ t) ε,
        E (e ((κ s).1, Complex.equivRealProdCLM z)) ≠ 0 := by
      refine ((isCompact_closedBall q _).diff isOpen_ball).eventually_forall_of_forall_eventually
        fun z hz => ContinuousAt.eventually_ne ?_ fun h => hz.2 ?_
      · have h2 : ContinuousAt (fun x : ℝ × ℂ => (κ x.1).1) (t, z) :=
          continuous_subtype_val.continuousAt.comp (ContinuousAt.comp (g := κ) (hκ t ht.1)
            continuousAt_fst)
        exact (hE.continuous.comp he).continuousAt.comp (f := fun x : ℝ × ℂ => ((κ x.1).1, _))
          (h2.prodMk (Complex.equivRealProdCLM.continuous.comp continuous_snd).continuousAt)
      · rw [((hζ t ht).2.2.1 z hz.1).1 ((hval t z hz.1).symm.trans h)]
        exact mem_ball_self hε
    refine mem_map.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hsT
    obtain ⟨-, h2, h3, -⟩ := hζ s hsT
    exact hεU (by_contra fun h => hs _ ⟨h2, h⟩ ((hval s _ h2).trans ((h3 _ h2).2 rfl)))
  have hder : ∀ t ∈ T, HasDerivWithinAt (fun s => (ζ s).im + θ (κ s).1) 0 T t := fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hζ t ht
    have h5 := (h3 _ h2).2 rfl
    refine hG.hasDerivWithinAt_im hp hp' hα hβ hT hJ hF hf (Function.invFunOn_mem ht.1)
      (hreg _ (κ t).2).1 (hκ t ht.1) rfl ?_ ht (hcont t ht) (hQ _ h1)
      (hE.mdifferentiable (by simp) _) (hz _ (κ t).2 _ h1 h5)
      (fun s hs => ((hζ s hs).2.2.1 _ (hζ s hs).2.1).2 rfl) (hg' (κ t)) h4
    filter_upwards [hO.mem_nhds ht.1] with s hs using Function.invFunOn_eq hs
  have hnull : volume ((fun s => (ζ s).im + θ (κ s).1) '' T) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun t ht => (hder t ht).hasFDerivWithinAt) fun t _ => by simp
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (prod_mem_nhds (hf.1.mem_nhds hwf) (prod_mem_nhds (ball_mem_nhds q (half_pos (half_pos hR)))
      (lt_mem_nhds (show 3 * R / 4 < R by linarith))))), ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with τ hτ
  rintro ⟨u, b, r⟩ ⟨⟨hb, hr, hbr⟩, huf, hbR, hrR⟩ rfl
  by_contra hbad
  have h1 : κ (f.2 u) = u := hf.2.2.1.leftInvOn_invFunOn huf
  have h2 : closedBall q (R / 2) ⊆ closedBall b r := closedBall_subset_closedBall' (by
    linarith [mem_ball'.1 hbR, mem_Ioi.1 hrR])
  have h3 : b ∈ closedBall q (R / 2) := ball_subset_closedBall (ball_subset_ball (by linarith) hbR)
  have h4 : f.2 u ∈ T := ⟨mem_image_of_mem _ huf, b, hb, h3,
    fun z hz => by rw [h1]; exact (hbr z (h2 hz)).2, by rwa [h1]⟩
  have h5 : b = ζ (f.2 u) := ((hζ _ h4).2.2.1 b h3).1 (by
    rw [h1]
    exact (hbr b (mem_closedBall_self hr.le)).2.2 rfl)
  exact hτ ⟨_, h4, by simp only [h1, ← h5]⟩

/-- If the zeros of `E` along the discs of a set that conditions cut out are simple, those at almost
every height have a sign. -/
theorem IsCutOut.ae_exists_hasHitSign [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) {E : X → ℂ}
    (hE : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ E) {Q : Set ℂ} (hQ : ∀ q ∈ Q, q.re ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ w ∈ S, ∀ q ∈ Q, planeForm E (stripForm w) q = 0 →
      deriv (planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, ∀ w ∈ S, ∀ q ∈ Q, q.im = τ → planeForm E (stripForm w) q = 0 →
      ∃ ε ≠ 0, HasHitSign o J φ G E q w ε := by
  choose h hh using fun w : S => hG.exists_isGermAt w.1 w.2
  let g : S → MeanCondition d X 1 := fun w =>
    { h w with coeff := 0, continuous_coeff := continuous_const }
  have hg : ∀ (w : S) u, (g w).value u = 0 := fun w u => by simp [MeanCondition.value, g]
  have h1 := hG.ae_exists_hasFieldSign (o := o) (θ := 0) (g' := g) hp hp' hα hβ hT hJ hF h𝒥 hreg
    (fun w => ⟨(hh w).1, .of_forall fun u => (hg w _).symm⟩) hE hQ hz
  filter_upwards [h1] with τ hτ w hw q hq hqτ h0
  simpa [MeanCondition.slope, HasHitSign, g] using hτ ⟨w, hw⟩ q hq (by simpa using hqτ) h0

/-- If the zeros of `E` along the discs of a set that conditions cut out are simple, those on a
segment that goes down by the time `θ` have a sign, for almost every height of the segment. -/
theorem IsCutOut.ae_exists_hasMovingHitSign [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hθ : ∀ w ∈ S, ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => θ u) w) {E : X → ℂ}
    (hE : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ E) {Q : Set ℂ} (hQ : ∀ q ∈ Q, q.re ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ w ∈ S, ∀ q ∈ Q, planeForm E (stripForm w) q = 0 →
      deriv (planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, ∀ w ∈ S, ∀ q ∈ Q, q.im = τ - θ w → planeForm E (stripForm w) q = 0 →
      ∃ ε ≠ 0, HasMovingHitSign o J φ G θ E q w ε := by
  choose g hg using fun w : S => hθ w.1 w.2
  filter_upwards [hG.ae_exists_hasFieldSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg hg hE hQ hz]
    with τ hτ w hw q hq hqτ h0
  obtain ⟨ε, hε, h, hh, hs⟩ := hτ ⟨w, hw⟩ q hq (by linarith) h0
  exact ⟨ε, hε, h, g ⟨w, hw⟩, hh, hg ⟨w, hw⟩, hs⟩

end SeidelSmith
