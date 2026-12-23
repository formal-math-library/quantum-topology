/-
Tubes about the zero set of a complex function with prescribed parts.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Manifold.TimeDerivative
import Canon.Lemmas.FurtherProofs.ContactClass.CoreSpeed
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ZeroFibre

/-!
# Tubes with prescribed parts

The zero set of a complex function `s` without critical zeros on a closed oriented three-manifold is
a link.  It has positively oriented tubes on which `s` is a positive multiple of the disc
coordinate.  Here these tubes are prescribed over some pieces of the link.

The tubes are swept out by the flows of two fields, which move a function with the direction of `s`
and are straight in the given pieces.

## Main results

* `FurtherProofs.ContactClass.exists_discs`: discs across the zero set, which are straight near
  given parts of it.
* `FurtherProofs.ContactClass.exists_tube_of_inverse`: a criterion for tubes.
* `FurtherProofs.ContactClass.exists_tube_of_pieces`: the tubes.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherProofs.ContactClass

section Discs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Where a field moves a function at a constant rate, its flow does so for short times. -/
theorem eventually_apply_flow {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X : (x : M) → TangentSpace I x} {Θ : ℝ → M → M} (hΘ : Continuous fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X) {O : Set M}
    (hO : IsOpen O) {k : ℝ} (hk : ∀ x ∈ O, (mfderiv I 𝓘(ℝ, ℝ) f x (X x) : ℝ) = k) {x₀ : M}
    (hx₀ : x₀ ∈ O) : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), f (Θ p.1 p.2) = f p.2 + p.1 * k := by
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), Θ p.1 p.2 ∈ O :=
    hΘ.continuousAt.eventually (hO.mem_nhds (by simpa [h0] using hx₀))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1 ⊢
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨ε, hε, ha⟩ := Metric.eventually_nhds_iff_ball.1 ha
  refine ⟨_, Metric.ball_mem_nhds 0 hε, b, hb, fun {r} hr {x} hx => ?_⟩
  have h2 := apply_eq_add_mul_of_isMIntegralCurve hf (hX x) (t := r) fun s hs =>
    hk _ (hab (ha s (mem_ball_zero_iff.2 (lt_of_le_of_lt
      (by simpa using abs_sub_left_of_mem_uIcc hs) (mem_ball_zero_iff.1 hr)))) hx)
  rwa [h0] at h2

/-- **Discs across the zero set.**  Let the second coordinate of `Φ` have no critical zeros, and let
`Φ` be a submersion at the points of the compact set `A` of zeros.  There are diffeomorphisms
`P (w, ·)` with inverses `Q (w, ·)` that move the second coordinate by `w` near the zeros, for small
`w`, and keep the first coordinate near `A`. -/
theorem exists_discs [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {Φ : M → ℝ × ℂ} (hΦ : ContMDiff I 𝓘(ℝ, ℝ × ℂ) ∞ Φ)
    (hreg : ∀ x, (Φ x).2 = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun x => (Φ x).2) x)) {A : Set M}
    (hA : IsCompact A) (hA0 : ∀ x ∈ A, (Φ x).2 = 0)
    (hAs : ∀ x ∈ A, Surjective (mfderiv I 𝓘(ℝ, ℝ × ℂ) Φ x)) :
    ∃ P Q : ℂ × M → M, ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ P ∧ ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ Q ∧
      (∀ x, P (0, x) = x) ∧ (∀ w x, Q (w, P (w, x)) = x) ∧
        (∀ x, (Φ x).2 = 0 → ∀ᶠ q in 𝓝 ((0 : ℂ), x), (Φ (P q)).2 = (Φ q.2).2 + q.1) ∧
          ∀ x ∈ A, ∀ᶠ q in 𝓝 ((0 : ℂ), x), (Φ (P q)).1 = (Φ q.2).1 := by
  let τ : Fin 3 → (ℝ × ℂ →L[ℝ] ℝ) := ![Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ,
    Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℝ ℂ, ContinuousLinearMap.fst ℝ ℝ ℂ]
  have hf (l : Fin 3) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (τ l ∘ Φ) := (τ l).contMDiff.comp hΦ
  have hd (l : Fin 3) (x : M) (v : TangentSpace I x) :
      (mfderiv I 𝓘(ℝ, ℝ) (τ l ∘ Φ) x v : ℝ) = τ l (mfderiv I 𝓘(ℝ, ℝ × ℂ) Φ x v) :=
    Manifold.mfderiv_clm_comp_apply (τ l) (hΦ.mdifferentiable (by simp) x) v
  have hZ : IsCompact {x | (Φ x).2 = 0} :=
    (isClosed_eq (continuous_snd.comp hΦ.continuous) continuous_const).isCompact
  obtain ⟨N, W, hN, hW, hAN, hZW, hX⟩ := exists_dualFields hf hZ hA hA0 (fun x hx w => by
    obtain ⟨v, hv⟩ := hreg x hx (⟨w 0, w 1⟩ : ℂ)
    have h1 : (mfderiv I 𝓘(ℝ, ℝ × ℂ) Φ x v : ℝ × ℂ).2 = ⟨w 0, w 1⟩ := by
      rw [← hv]
      exact ((mfderiv_comp_apply x (ContinuousLinearMap.snd ℝ ℝ ℂ).mdifferentiableAt
        (hΦ.mdifferentiable (by simp) x) v).trans (DFunLike.congr_fun
          (ContinuousLinearMap.snd ℝ ℝ ℂ).mfderiv_eq _)).symm
    refine ⟨v, fun l => (hd _ x v).trans ?_⟩
    fin_cases l
    · exact congrArg Complex.re h1
    · exact congrArg Complex.im h1) fun x hx w => by
    obtain ⟨v, hv⟩ := hAs x hx (w 2, ⟨w 0, w 1⟩)
    refine ⟨v, fun l => (hd _ x v).trans ?_⟩
    rw [hv]
    fin_cases l <;> rfl
  choose X hXs hXc hXW hXN using hX
  choose L hL hXL using hXc
  choose Θ hΘs hΘ0 hΘc hΘadd _ _ _ using fun i => Manifold.exists_contMDiff_flow (hXs i) (hL i)
    (fun x _ => BoundarylessManifold.isInteriorPoint) (hXL i)
  let P (q : ℂ × M) : M := Θ 0 q.1.re (Θ 1 q.1.im q.2)
  let Q (q : ℂ × M) : M := Θ 1 (-q.1.im) (Θ 0 (-q.1.re) q.2)
  have h1 : ContMDiff (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      fun q : ℂ × M => (q.1.re, Θ 1 q.1.im q.2) :=
    (Complex.reCLM.contMDiff.comp contMDiff_fst).prodMk
      ((hΘs 1).comp ((Complex.imCLM.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hP : ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ P := (hΘs 0).comp h1
  have hQ : ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ Q :=
    (hΘs 1).comp (((-Complex.imCLM).contMDiff.comp contMDiff_fst).prodMk
      ((hΘs 0).comp (((-Complex.reCLM).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  have key (l : Fin 3) {O : Set M} (hO : IsOpen O) {k : Fin 2 → ℝ}
      (hk : ∀ i, ∀ x ∈ O, (mfderiv I 𝓘(ℝ, ℝ) (τ l ∘ Φ) x (X i x) : ℝ) = k i) {x : M} (hx : x ∈ O) :
      ∀ᶠ q in 𝓝 ((0 : ℂ), x),
        τ l (Φ (P q)) = τ l (Φ q.2) + q.1.im * k 1 + q.1.re * k 0 := by
    have h2 := h1.continuous.tendsto ((0 : ℂ), x)
    simp only [Complex.zero_re, Complex.zero_im, hΘ0] at h2
    have h3 : Filter.Tendsto (fun q : ℂ × M => (q.1.im, q.2)) (𝓝 (0, x)) (𝓝 (0, x)) := by
      have : Continuous fun q : ℂ × M => (q.1.im, q.2) := by fun_prop
      simpa using this.tendsto (0, x)
    filter_upwards [h2.eventually (eventually_apply_flow (hf l) (hΘs 0).continuous (hΘ0 0) (hΘc 0)
      hO (hk 0) hx), h3.eventually (eventually_apply_flow (hf l) (hΘs 1).continuous (hΘ0 1) (hΘc 1)
      hO (hk 1) hx)] with q hq hq'
    exact hq.trans (congrArg (· + q.1.re * k 0) hq')
  refine ⟨P, Q, hP, hQ, fun x => by simp [P, hΘ0], fun w x => by simp [P, Q, ← hΘadd, hΘ0],
    fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [key 0 hW (fun i x hx => hXW i x hx 0) (hZW hx),
      key 1 hW (fun i x hx => hXW i x hx 1) (hZW hx)] with q hq hq'
    refine Complex.ext ?_ ?_
    · simpa [τ] using hq
    · simpa [τ] using hq'
  · filter_upwards [key 2 hN (k := fun _ => 0) hXN (hAN hx)] with q hq
    simpa [τ] using hq

end Discs

/-- **Tubes with a smooth inverse.**  Maps of solid tori along a link are tubes if a smooth map
reads off the point of the core and the point of the disc. -/
theorem exists_tube_of_inverse {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {T : Fin n → ℝ × ℂ → M}
    (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * Real.pi, w) = T i (t, w)) (hT0 : ∀ i t, T i (t, 0) = L i t)
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgi : Injective g) (hgd : ∀ w, Injective (fderiv ℝ g w))
    {R : M → M × ℂ} (hR : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ)) ∞ R)
    (hRT : ∀ i p, R (T i p) = (L i p.1, g p.2)) : ∃ T' : Knot.Tube L, ∀ i, T' i = T i := by
  refine ⟨{ toFun := T
            contMDiff' := hT
            periodic' := hper
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' h => ?_
            core' := hT0 }, fun _ => rfl⟩
  · let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) p.1
    let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p.2
    let W : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℂ :=
      mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ)) R (T i p)
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 3).prod 𝓘(ℝ, ℂ)) (R ∘ T i) p (W ∘L D) :=
      (hR.mdifferentiable (by simp) _).hasMFDerivAt.comp p
        ((hT i).mdifferentiable (by simp) p).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 3).prod 𝓘(ℝ, ℂ)) (Prod.map (L i) g) p
        (A.prodMap B) := ((L.contMDiff i).mdifferentiable (by simp) p.1).hasMFDerivAt.prodMap
          (hg.contMDiff.mdifferentiable (by simp) p.2).hasMFDerivAt
    rw [show R ∘ T i = Prod.map (L i) g from funext (hRT i)] at h1
    have h3 : W ∘L D = A.prodMap B := h1.mfderiv.symm.trans h2.mfderiv
    have hA : Injective A := by
      refine (injective_iff_map_eq_zero A).2 fun r hr => ?_
      rw [← mul_one r, ← smul_eq_mul, map_smul] at hr
      exact (smul_eq_zero.1 hr).resolve_right fun h =>
        L.mfderiv_ne_zero i p.1 (ContinuousLinearMap.ext_ring h)
    have hB : Injective B := by simpa only [B, mfderiv_eq_fderiv] using hgd p.2
    refine .of_comp (f := W) (g := D) ?_
    rw [← ContinuousLinearMap.coe_comp, h3]
    exact hA.prodMap hB
  · have h1 := (hRT i (s, w)).symm.trans ((congrArg R h).trans (hRT j (t, w')))
    rw [Prod.mk.injEq] at h1
    have h2 := L.injective h1.1
    exact ⟨h2.1, hgi h1.2, h2.2⟩

/-- **Tubes with prescribed parts.**  Let `s` be a complex function without critical zeros, and a
positive multiple of the second coordinate on the disjoint oriented boxes `e k`.  The zeros form a
link with oriented tubes on which `s` is small and a positive multiple of the disc coordinate.  Over
the intervals `[a' k, b' k]` these tubes are thin parts of the boxes, and they meet these parts of
the boxes in nothing else. -/
theorem exists_tube_of_pieces {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x))
    {κ : Type*} [Finite κ] {e : κ → ℝ × ℂ → M} {a b a' b' : κ → ℝ} (ha : ∀ k, a k < a' k)
    (hab : ∀ k, a' k ≤ b' k) (hb : ∀ k, b' k < b k)
    (he : ∀ k, ∀ p ∈ Ioo (a k) (b k) ×ˢ Metric.ball (0 : ℂ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) p)
    (hinj : ∀ k, InjOn (e k) (Ioo (a k) (b k) ×ˢ Metric.ball 0 1))
    (hdisj : Pairwise fun k l => Disjoint (e k '' (Ioo (a k) (b k) ×ˢ Metric.ball 0 1))
      (e l '' (Ioo (a l) (b l) ×ˢ Metric.ball 0 1)))
    (ho : ∀ k, ∀ p ∈ Ioo (a k) (b k) ×ˢ Metric.ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (e k) p)
    (hse : ∀ k, ∀ p ∈ Ioo (a k) (b k) ×ˢ Metric.ball (0 : ℂ) 1,
      ∃ c : ℝ, 0 < c ∧ s (e k p) = c • p.2) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L) (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧
      L.carrier = {x | s x = 0} ∧ T.PreservesOrientation o ∧
      (∀ i t w, (∃ c : ℝ, 0 < c ∧ s (T i (t, w)) = c • w) ∧ ‖s (T i (t, w))‖ < δ₀) ∧
      (∀ k, ∃ (i : Fin n) (t c : ℝ), 0 < c ∧ ∀ u ∈ Icc (a' k) (b' k), ∀ w,
        T i (t + c * u, w) = e k (u, OpenPartialHomeomorph.univBall (0 : ℂ) δ w)) ∧
      ∀ k, ∀ u ∈ Icc (a' k) (b' k), ∀ v ∈ Metric.closedBall (0 : ℂ) (1 / 2), ∀ i p,
        T i p = e k (u, v) → v = OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2 := by
  have hKD (k : κ) : Icc (a' k) (b' k) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2) ⊆
      Ioo (a k) (b k) ×ˢ Metric.ball 0 1 :=
    prod_mono (Icc_subset_Ioo (ha k) (hb k)) (Metric.closedBall_subset_ball (by norm_num))
  have h0 (k : κ) {u : ℝ} (hu : u ∈ Icc (a' k) (b' k)) :
      (u, (0 : ℂ)) ∈ Icc (a' k) (b' k) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2) :=
    ⟨hu, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨Φ, hΦ, hΦs, hΦr, hΦe⟩ := exists_coordinates hs hreg
    (fun k => isOpen_Ioo.prod Metric.isOpen_ball)
    (fun k => isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (1 / 2))) hKD he hinj hdisj hse
  have hz (x : M) : (Φ x).2 = 0 ↔ s x = 0 := by
    obtain ⟨c, hc, h⟩ := hΦs x
    simp [h, hc.ne']
  have hreg' (x : M) (hx : (Φ x).2 = 0) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (Φ x).2) x) :=
    hΦr x ((hz x).1 hx)
  obtain ⟨n, L, T₀, hL, hT₀, hG₀, hcore⟩ := exists_tube_core o hΦ hreg' hab
    (fun k u hu => he k _ (hKD k (h0 k hu))) (fun k u hu => ho k _ (hKD k (h0 k hu)))
    fun k u hu => hΦe k _ (h0 k hu)
  let A : Set M := ⋃ k, (fun u => e k (u, 0)) '' Icc (a' k) (b' k)
  have hec (k : κ) : ContinuousOn (fun u => e k (u, 0)) (Icc (a' k) (b' k)) := fun u hu =>
    ((he k _ (hKD k (h0 k hu))).contMDiffAt.continuousAt.comp (f := fun u => (u, (0 : ℂ)))
      (by fun_prop)).continuousWithinAt
  have hA : IsCompact A := isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (hec k)
  obtain ⟨P, Q, hP, hQ, hP0, hQP, hPZ, hPA⟩ := exists_discs hΦ hreg' hA (fun x hx => by
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
    simp [(hΦe k _ (h0 k hu)).self_of_nhds]) fun x hx => by
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
    let J : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (e k) (u, 0)
    let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Φ (e k (u, 0))
    have h1 : HasFDerivAt (fun r => Φ (e k r)) (F ∘L J) (u, 0) :=
      ((hΦ.mdifferentiable (by simp) _).hasMFDerivAt.comp _
        ((he k _ (hKD k (h0 k hu))).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (hΦe k _ (h0 k hu)))
    exact fun v => ⟨J v, DFunLike.congr_fun h2 v⟩
  have hZ : IsCompact {x | (Φ x).2 = 0} :=
    (isClosed_eq (continuous_snd.comp hΦ.continuous) continuous_const).isCompact
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x ∈ {x | (Φ x).2 = 0}, (Φ (P (w, x))).2 = (Φ x).2 + w :=
    hZ.eventually_forall_of_forall_eventually hPZ
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ k, ∀ u ∈ Icc (a' k) (b' k), P (w, e k (u, 0)) = e k (u, w) := by
    refine Filter.eventually_all.2 fun k =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 := hΦe k _ (h0 k hu)
    have hx : (Φ (e k (u, 0))).2 = 0 := by rw [hu0.self_of_nhds]
    have h3 : Filter.Tendsto P (𝓝 (0, e k (u, 0))) (𝓝 (e k (u, 0))) := by
      simpa only [hP0] using hP.continuous.tendsto (0, e k (u, 0))
    have h4 : ContinuousAt (fun q : ℂ × ℝ => (q.1, e k (q.2, 0))) (0, u) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := e k) (f := fun q : ℂ × ℝ => (q.2, (0 : ℂ)))
        (he k _ (hKD k (h0 k hu))).contMDiffAt.continuousAt (by fun_prop))
    have h5 : ContinuousAt (fun q : ℂ × ℝ => (q.2, (0 : ℂ))) (0, u) := by fun_prop
    filter_upwards [h4.eventually (hPZ _ hx), h4.eventually (hPA _ (mem_iUnion.2 ⟨k, u, hu, rfl⟩)),
      h4.eventually (h3.eventually (eventually_apply_eq (he k _ (hKD k (h0 k hu))) hu0)),
      h5.eventually hu0] with q h6 h7 h8 h9
    rw [h9] at h6 h7
    rw [← h8]
    exact congrArg (e k) (Prod.ext h7 (by simpa using h6))
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x, δ₀ ≤ ‖s x‖ → ‖w‖ < ‖(Φ x).2‖ := by
    obtain ⟨m, hm, h⟩ := (isClosed_le continuous_const hs.continuous.norm :
      IsClosed {x | δ₀ ≤ ‖s x‖}).isCompact.exists_forall_le' (a := 0)
        (continuous_snd.comp hΦ.continuous).norm.continuousOn fun x hx => norm_pos_iff.2 fun h =>
          hδ₀.not_ge (by simpa [(hz x).1 h] using hx)
    filter_upwards [Metric.ball_mem_nhds 0 hm] with w hw x hx
    exact (mem_ball_zero_iff.1 hw).trans_le (h x hx)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and h3)
  obtain ⟨δ, hδ, hδε⟩ := exists_between (lt_min hε hδ₀)
  let g : ℂ → ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hg (w : ℂ) : g w ∈ Metric.ball (0 : ℂ) ε :=
    Metric.ball_subset_ball (hδε.le.trans (min_le_left _ _)) (ThinTube.univBall_mem_ball hδ w)
  have hgs : ContDiff ℝ ∞ g := OpenPartialHomeomorph.contDiff_univBall
  have hL0 (i : Fin n) (t : ℝ) : (Φ (L i t)).2 = 0 := hL.le (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have hΦP (i : Fin n) (p : ℝ × ℂ) : (Φ (P (g p.2, L i p.1))).2 = g p.2 := by
    rw [(hball _ (hg p.2)).1.1 _ (hL0 i p.1), hL0, zero_add]
  obtain ⟨T, hT⟩ := exists_tube_of_inverse (L := L) (T := fun i p => P (g p.2, L i p.1)) (g := g)
    (R := fun x => (Q ((Φ x).2, x), (Φ x).2))
    (fun i => hP.comp ((hgs.contMDiff.comp contMDiff_snd).prodMk
      ((L.contMDiff i).comp contMDiff_fst))) (fun i t w => by simp [L.periodic i t])
    (fun i t => by simp [g, hP0]) hgs ThinTube.injective_univBall
    (ContactOpenBook.injective_fderiv_univBall hδ)
    ((hQ.comp ((contDiff_snd.contMDiff.comp hΦ).prodMk contMDiff_id)).prodMk
      (contDiff_snd.contMDiff.comp hΦ)) fun i p => by simp only [hΦP, hQP]
  have hTΦ (i : Fin n) (p : ℝ × ℂ) : (Φ (T i p)).2 = g p.2 := by rw [hT, hΦP]
  have hnn {c : ℝ} (hc : 0 < c) (w : ℂ) : 0 ≤ c • w * conj w := by
    rw [smul_mul_assoc, Complex.mul_conj]
    exact smul_nonneg hc.le (by exact_mod_cast Complex.normSq_nonneg w)
  refine ⟨n, L, T, δ, hδ, hδε.trans_le (min_le_right _ _), ?_, ?_, fun i t w => ⟨?_, ?_⟩,
    fun k => ?_, fun k u hu v hv i p h => ?_⟩
  · rw [hL]
    exact Set.ext hz
  · refine preservesOrientation_of_nonneg hT₀ (G := fun x => (Φ x).2)
      ((contDiff_snd.contMDiff.comp hΦ).mdifferentiable (by simp))
      (fun i t => hreg' _ (hL0 i t)) hL0 (fun i w => ?_) fun i w => ?_
    · obtain ⟨c, hc, h⟩ := hG₀ i 0 w
      rw [h]
      exact hnn hc w
    · obtain ⟨c, hc, h⟩ := ContactOpenBook.exists_univBall_eq_smul hδ w
      rw [hTΦ, show g w = c • w from h]
      exact hnn hc w
  · obtain ⟨c, hc, h⟩ := hΦs (T i (t, w))
    obtain ⟨c', hc', h'⟩ := ContactOpenBook.exists_univBall_eq_smul hδ w
    refine ⟨c⁻¹ * c', by positivity, ?_⟩
    rw [mul_smul, ← h', ← inv_smul_smul₀ hc.ne' (s (T i (t, w))), ← h, hTΦ]
  · refine not_le.1 fun h => ((hball _ (hg w)).2 _ h).ne ?_
    rw [hTΦ]
  · obtain ⟨i, t, c, hc, h⟩ := hcore k
    refine ⟨i, t, c, hc, fun u hu w => ?_⟩
    rw [← (hball _ (hg w)).1.2 k u hu, ← h u hu, hT]
  · have h4 := congrArg (fun x => (Φ x).2) h
    simp only [hTΦ, (hΦe k (u, v) ⟨hu, hv⟩).self_of_nhds] at h4
    exact h4.symm

end FurtherProofs.ContactClass
