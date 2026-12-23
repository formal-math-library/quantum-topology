import Canon.Bridge.Proofs.Skein.Interpolation
import Canon.Lemmas.Links2.Proofs.Skein.CoreLink
import Canon.Lemmas.Skein.IsotopyExtension.ThinCarries

/-!
# Annuli and Möbius bands along moving framed curves

A moving link in the sense of the proofs, with curves and vectors, is followed by a moving family
of germs of annuli and Möbius bands with these cores and vectors. The germs are made in a normed
space and brought back to the manifold by a retraction. Two germs with the same cores and the same
vectors across have thin bands that are carried to each other by an ambient isotopy.

## Main results

* `Published2.Links.BandLink.exists_germ_family`: germs along a moving link.
* `Published2.Links.BandLink.thinCarries_of_pushVector_eq`: germs with equal cores and vectors.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (IsBandFamily negVector)
open Skein (IsTwistedBandGerm ThinCarries)
open Skein.OtherBridge (squash squash_zero contDiff_squash hasDerivAt_squash_zero
  exists_retracted_family)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The squash is odd. -/
theorem squash_neg (δ a : ℝ) : squash δ (-a) = -squash δ a := by
  simp [squash, neg_div]

omit [IsManifold I ∞ M] in
/-- **Germs made in a normed space.** A smooth family of maps of strips into the normed space that
close up as annuli or Möbius bands, with embedded cores on the manifold and differentials there
tangent to it, gives a smooth family of germs on the manifold. -/
theorem exists_retracted_germs {j : M → V} {π : V → M} {W : Set V} {U : Set M}
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hU : IsOpen U) (hW : IsOpen W)
    (hπ : ContMDiffOn 𝓘(ℝ, V) I ∞ π W) (hjW : j '' U ⊆ W) (hπj : ∀ x ∈ U, π (j x) = x)
    (G : Fin n → ℝ × ℝ × ℝ → V) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hper : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, (∀ s a, G i (v, s + 2 * Real.pi, a) = G i (v, s, a)) ∨
      ∀ s a, G i (v, s + 2 * Real.pi, a) = G i (v, s, -a)) (x : ℝ → Fin n → ℝ → M)
    (hx : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s, x v i s ∈ U ∧ G i (v, s, 0) = j (x v i s))
    (A : ℝ → Fin n → ℝ → ℝ × ℝ →L[ℝ] E)
    (hA : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, Injective (A v i s) ∧ ∃ D : ℝ × ℝ →L[ℝ] V,
      HasFDerivAt (fun q : ℝ × ℝ => G i (v, q)) D (s, 0) ∧
        ∀ z, D z = mfderiv I 𝓘(ℝ, V) j (x v i s) (A v i s z))
    (hinj : ∀ v ∈ Icc (0 : ℝ) 1, InjOn (fun y : Fin n × ℝ => x v y.1 y.2)
      {y | y.2 ∈ Ico 0 (2 * Real.pi)})
    (hint : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, I.IsInteriorPoint (x v i s)) :
    ∃ δ > 0, ∃ B : ℝ → Fin n → ℝ × ℝ → M,
      (∀ u i s a, B u i (s, a) = π (G i (Real.smoothTransition u, s, squash δ a))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2) ∧
      (∀ u, IsTwistedBandGerm I (B u)) ∧
      ∀ u i s, B u i (s, 0) = x (Real.smoothTransition u) i s ∧
        ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0) z = A (Real.smoothTransition u) i s z := by
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- one period of the parameter is twice around
  let K : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((4 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((4 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hK : ∀ s a, K (s, a) = (4 * Real.pi * s, a) := fun _ _ => rfl
  have hL : ∀ s a, L (s, a) = ((4 * Real.pi)⁻¹ * s, a) := fun _ _ => rfl
  have hKL : ∀ z, K (L z) = z := fun z =>
    Prod.ext (mul_inv_cancel_left₀ hpi.ne' z.1) rfl
  obtain ⟨δ, hδ, Φ, hΦ, -, hΦsm, hΦsm1, -, hΦ0, hΦd⟩ := exists_retracted_family hj hU hW hπ hjW hπj
    (fun i p => G i (p.1, K p.2)) (fun i => (hG i).comp (by fun_prop)) (fun i v hv s a => by
      have e : K (s + 1, a) = (4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi, a) := by
        rw [hK]
        congr 1
        ring
      simp only [e, hK]
      rcases hper i v hv with h | h
      · rw [h, h]
      · rw [h, h, neg_neg]) (fun v i s => x v i (4 * Real.pi * s)) fun i v hv s => hx i v hv _
  let B : ℝ → Fin n → ℝ × ℝ → M := fun u i p => Φ u i (L p)
  have hB0 : ∀ u i s, B u i (s, 0) = x (Real.smoothTransition u) i s := fun u i s => by
    simp only [B]
    rw [hL, hΦ0, mul_inv_cancel_left₀ hpi.ne']
  have hBd : ∀ u i s z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0) z =
      A (Real.smoothTransition u) i s z := fun u i s z => by
    obtain ⟨-, D, hD, hDA⟩ := hA _ (hT u) i s
    have e : 4 * Real.pi * ((4 * Real.pi)⁻¹ * s) = s := mul_inv_cancel_left₀ hpi.ne' s
    have h1 := hΦd u i ((4 * Real.pi)⁻¹ * s) ((A (Real.smoothTransition u) i s).comp K) (D.comp K)
      (fun z => by
        rw [e]
        exact hDA _) (by
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => G i (Real.smoothTransition u, q)) D
            (K ((4 * Real.pi)⁻¹ * s, 0)) := by
          rwa [hK, e]
        exact h2.comp _ K.hasFDerivAt)
    have h3 := mfderiv_comp ((s, 0) : ℝ × ℝ) (g := Φ u i) (f := L)
      ((hΦsm1 u i).mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, L.fderiv] at h3
    exact (DFunLike.congr_fun h3 z).trans ((h1 (L z)).trans
      (congrArg (A (Real.smoothTransition u) i s) (hKL z)))
  have hBeq : ∀ u i s a, B u i (s, a) = π (G i (Real.smoothTransition u, s, squash δ a)) :=
    fun u i s a => by
      simp only [B]
      rw [hL, hΦ, hK, mul_inv_cancel_left₀ hpi.ne']
  refine ⟨δ, hδ, B, hBeq, fun i => (hΦsm i).comp (ContDiff.contMDiff
    (f := fun p : ℝ × ℝ × ℝ => (p.1, L p.2)) (by fun_prop)), fun u =>
    ⟨fun i => (hΦsm1 u i).comp L.contMDiff, fun i => ?_, fun i s => ?_, fun y hy y' hy' h => ?_,
      fun i s => ?_⟩, fun u i s => ⟨hB0 u i s, hBd u i s⟩⟩
  · refine (hper i _ (hT u)).imp (fun h s a => ?_) fun h s a => ?_
    · rw [hBeq, hBeq, h]
    · rw [hBeq, hBeq, h, squash_neg]
  · intro z z' h
    exact (hA _ (hT u) i s).1 ((hBd u i s z).symm.trans (h.trans (hBd u i s z')))
  · exact hinj _ (hT u) hy hy' ((hB0 u y.1 y.2).symm.trans (h.trans (hB0 u y'.1 y'.2)))
  · rw [hB0]
    exact hint _ (hT u) i s

/-- **Germs along a moving link.** A smooth family of links of the proofs in the interior is
followed by a smooth family of germs of annuli and Möbius bands with its curves as cores and its
vectors across. -/
theorem exists_germ_family [T2Space M] [FiniteDimensional ℝ E]
    (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hband : ∀ v ∈ Icc (0 : ℝ) 1, IsBandFamily fun i t => Φ i (v, t))
    (hint : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (Φ i (v, t)).proj) :
    ∃ B : ℝ → Fin n → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2) ∧
      (∀ u, IsTwistedBandGerm I (B u)) ∧ ∀ u i t,
        pushVector I (B u i) (2 * Real.pi * t, 0) (0, 1) = Φ i (Real.smoothTransition u, t) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ i => i.elim0, fun i => i.elim0, fun u => ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun y => y.1.elim0, fun i => i.elim0⟩, fun _ i => i.elim0⟩
  have : Nonempty M := ⟨(Φ ⟨0, hn⟩ (0, 0)).proj⟩
  have hproj : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p => (Φ i p).proj := fun i =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hΦ i)
  have hproj1 : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, (Φ i (v, t + 1)).proj = (Φ i (v, t)).proj :=
    fun i v hv t => by
      rcases (hband v hv).periodic i with h | h
      · rw [h]
      · rw [h]
        rfl
  -- a retraction near the curves
  set K : Set M := ⋃ i, (fun p => (Φ i p).proj) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hKdef
  have hK : IsCompact K :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hproj i).continuous
  have hKint : ∀ y ∈ K, I.IsInteriorPoint y := by
    intro y hy
    obtain ⟨i, ⟨v, t⟩, ⟨hv, -⟩, rfl⟩ := mem_iUnion.1 hy
    exact hint i v hv t
  have hmemK : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, (Φ i (v, t)).proj ∈ K := by
    intro i v hv t
    refine mem_iUnion.2 ⟨i, (v, Int.fract t), ⟨hv, Int.fract_nonneg t,
      (Int.fract_lt_one t).le⟩, ?_⟩
    have h := Periodic.sub_int_mul_eq (f := fun t => (Φ i (v, t)).proj) (c := 1) (x := t)
      (hproj1 i v hv) ⌊t⌋
    simpa only [mul_one, Int.self_sub_floor] using h
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ :=
    Skein.OtherBridge.exists_embedding_retraction hK hKint
  let J : TangentBundle I M → Fin N → E × ℝ := fun p => (tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j p).2
  let g : Fin n → ℝ × ℝ → Fin N → E × ℝ := fun i p => J (Φ i p)
  let c : Fin n → ℝ × ℝ → Fin N → E × ℝ := fun i p => j (Φ i p).proj
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ) 𝓘(ℝ, Fin N → E × ℝ)).comp
      ((hj.contMDiff_tangentMap (by simp)).comp (hΦ i))).contDiff
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (hj.comp (hproj i)).contDiff
  have hc1 : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, c i (v, t + 1) = c i (v, t) := fun i v hv t =>
    congrArg j (hproj1 i v hv t)
  have hJ : ∀ p, J (negVector I p) = -J p := fun p =>
    map_neg (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j p.proj) p.2
  have hdiv : ∀ s : ℝ, (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := fun s => by
    rw [add_div, div_self hpi.ne']
  let A : ℝ → Fin n → ℝ → ℝ × ℝ →L[ℝ] E := fun v i s =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 * Real.pi)⁻¹ •
      (Canon.curveVelocity I (fun r => (Φ i (v, r)).proj) (s / (2 * Real.pi)) : E)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((Φ i (v, s / (2 * Real.pi))).2 : E)
  have hAi : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, Injective (A v i s) := fun v hv i s => by
    have h1 := LinearIndependent.pair_iff.1 ((hband v hv).independent i (s / (2 * Real.pi)))
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    obtain ⟨h2, h3⟩ := h1 (x * (2 * Real.pi)⁻¹) y (by
      rw [mul_smul]
      exact hxy)
    exact Prod.ext ((mul_eq_zero.1 h2).resolve_right (inv_ne_zero hpi.ne')) h3
  have hAd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, ∃ D : ℝ × ℝ →L[ℝ] Fin N → E × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => c i (v, q.1 / (2 * Real.pi)) +
        q.2 • g i (v, q.1 / (2 * Real.pi))) D (s, 0) ∧
        ∀ z, D z = mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (Φ i (v, s / (2 * Real.pi))).proj (A v i s z) :=
    fun v hv i s => by
      let D : E →L[ℝ] Fin N → E × ℝ :=
        mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (Φ i (v, s / (2 * Real.pi))).proj
      let vel : E := Canon.curveVelocity I (fun r => (Φ i (v, r)).proj) (s / (2 * Real.pi))
      let w : E := (Φ i (v, s / (2 * Real.pi))).2
      let γ : ℝ → M := fun r => (Φ i (v, r)).proj
      have hγ : ContMDiff 𝓘(ℝ) I ∞ γ :=
        (hproj i).comp (f := fun r : ℝ => (v, r)) (ContDiff.contMDiff (by fun_prop))
      have hjγ : HasDerivAt (fun r => c i (v, r)) (D vel) (s / (2 * Real.pi)) := by
        let Dγ : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I γ (s / (2 * Real.pi))
        have hm : HasFDerivAt (j ∘ γ) (D.comp Dγ) (s / (2 * Real.pi)) :=
          ((hj.mdifferentiableAt (x := γ _) (by simp)).hasMFDerivAt.comp _
            (hγ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
        exact hm.hasDerivAt
      have hdivd : HasFDerivAt (fun q : ℝ × ℝ => q.1 / (2 * Real.pi))
          ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) ((s, 0) : ℝ × ℝ) := by
        simpa only [div_eq_mul_inv] using hasFDerivAt_fst.mul_const (2 * Real.pi)⁻¹
      have hgd : DifferentiableAt ℝ (fun q : ℝ × ℝ => g i (v, q.1 / (2 * Real.pi))) (s, 0) := by
        have := hg i
        exact (ContDiff.differentiable (n := ∞) (by fun_prop) (by simp)).differentiableAt
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => c i (v, q.1 / (2 * Real.pi))) _ (s, 0) :=
        HasFDerivAt.comp (g := fun r => c i (v, r)) ((s, 0) : ℝ × ℝ) hjγ.hasFDerivAt hdivd
      refine ⟨D.comp (A v i s), (h1.fun_add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).fun_smul hgd.hasFDerivAt)).congr_fderiv ?_,
        fun z => rfl⟩
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      show ((2 * Real.pi)⁻¹ * x) • D vel +
        ((0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => g i (v, q.1 / (2 * Real.pi))) (s, 0) (x, y) +
        y • D w) = D (x • (2 * Real.pi)⁻¹ • vel + y • w)
      rw [map_add, map_smul, map_smul, map_smul, zero_smul, zero_add, smul_smul, mul_comm x]
  have hinj : ∀ v ∈ Icc (0 : ℝ) 1, InjOn
      (fun y : Fin n × ℝ => (Φ y.1 (v, y.2 / (2 * Real.pi))).proj)
      {y | y.2 ∈ Ico 0 (2 * Real.pi)} := fun v hv => by
    rintro ⟨i, s⟩ hs ⟨i', s'⟩ hs' h
    obtain ⟨rfl, k, hk⟩ := (hband v hv).injective _ _ _ _ h
    have h1 : s' = s + k * (2 * Real.pi) := by
      field_simp at hk
      linarith
    have h2 : (-1 : ℝ) < k := by
      by_contra! h3
      have := mul_le_mul_of_nonneg_right h3 hpi.le
      linarith [hs.2, hs'.1]
    have h3 : (k : ℝ) < 1 := by
      by_contra! h3
      have := mul_le_mul_of_nonneg_right h3 hpi.le
      linarith [hs.1, hs'.2]
    have h4 : (-1 : ℤ) < k := by exact_mod_cast h2
    have h5 : k < 1 := by exact_mod_cast h3
    obtain rfl : k = 0 := by lia
    rw [h1]
    simp
  obtain ⟨δ, -, B, -, hBsm, hB, hB0⟩ := exists_retracted_germs hj hU hW hπ hjW hπj
    (fun i p => c i (p.1, p.2.1 / (2 * Real.pi)) + p.2.2 • g i (p.1, p.2.1 / (2 * Real.pi)))
    (fun i => by
      have := hc i
      have := hg i
      fun_prop) (fun i v hv => by
      refine ((hband v hv).periodic i).imp (fun h s a => ?_) fun h s a => ?_
      · have h1 : g i (v, s / (2 * Real.pi) + 1) = g i (v, s / (2 * Real.pi)) := congrArg J (h _)
        simp only [hdiv, hc1 i v hv, h1]
      · have h1 : g i (v, s / (2 * Real.pi) + 1) = -g i (v, s / (2 * Real.pi)) :=
          (congrArg J (h _)).trans (hJ _)
        simp only [hdiv, hc1 i v hv, h1, smul_neg, neg_smul])
    (fun v i s => (Φ i (v, s / (2 * Real.pi))).proj)
    (fun i v hv s => ⟨hKU (hmemK i v hv _), by simp [c]⟩) A
    (fun v hv i s => ⟨hAi v hv i s, hAd v hv i s⟩) hinj fun v hv i s => hint i v hv _
  have key : ∀ u i s, pushVector I (B u i) (s, 0) (0, 1) =
      Φ i (Real.smoothTransition u, s / (2 * Real.pi)) := fun u i s => by
    obtain ⟨h1, h2⟩ := hB0 u i s
    refine Bundle.TotalSpace.ext h1 (heq_of_eq ((h2 (0, 1)).trans ?_))
    show (0 : ℝ) • _ + (1 : ℝ) • ((Φ i (Real.smoothTransition u, s / (2 * Real.pi))).2 : E) = _
    rw [zero_smul, zero_add, one_smul]
  exact ⟨B, hBsm, hB, fun u i t => by rw [key, mul_div_cancel_left₀ t hpi.ne']⟩

omit [IsManifold I ∞ M] in
/-- An odd change of the width with nonzero derivative at zero keeps germs. -/
theorem isTwistedBandGerm_comp_width {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {c : ℝ} (hc : c ≠ 0) (hh1 : HasDerivAt h c 0)
    (hodd : ∀ a, h (-a) = -h a) : IsTwistedBandGerm I fun i (q : ℝ × ℝ) => b i (q.1, h q.2) := by
  have h0 : h 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hd : ∀ i s (z : ℝ × ℝ), pushVector I (fun q : ℝ × ℝ => b i (q.1, h q.2)) (s, 0) z =
      pushVector I (b i) (s, 0) (z.1, z.2 * c) := fun i s z => by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1, h q.2)) _ (s, 0) :=
      hasFDerivAt_fst.prodMk (hh1.hasFDerivAt.comp ((s, 0) : ℝ × ℝ) hasFDerivAt_snd)
    have h2 := pushVector_comp (hb.1 i) h1 (h := fun q : ℝ × ℝ => b i (q.1, h q.2))
      (Eventually.of_forall fun _ => rfl) z
    rw [h0] at h2
    exact h2
  refine ⟨fun i => (hb.1 i).comp (ContDiff.contMDiff (f := fun q : ℝ × ℝ => (q.1, h q.2))
    (by fun_prop)), fun i => (hb.2.1 i).imp (fun hp s a => hp s _) fun hp s a => ?_,
    fun i s z z' hz => ?_, fun y hy y' hy' he => ?_, fun i s => ?_⟩
  · simp only [hodd]
    exact hp s _
  · have h1 : ∀ z : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (q.1, h q.2)) (s, 0) z : E)
        = mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (z.1, z.2 * c) := fun z =>
      congrArg (fun p : TangentBundle I M => (p.2 : E)) (hd i s z)
    have h2 := hb.2.2.1 i s ((h1 z).symm.trans (hz.trans (h1 z')))
    exact Prod.ext (Prod.mk.inj h2).1 (mul_right_cancel₀ hc (Prod.mk.inj h2).2)
  · simp only [h0] at he
    exact hb.2.2.2.1 hy hy' he
  · simp only [h0]
    exact hb.2.2.2.2 i s

variable [T2Space M]

/-- Squashing the width does not change the thin bands. -/
theorem thinCarries_squash (hE : Module.finrank ℝ E = 3) {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) (δ : ℝ) :
    ThinCarries I b fun i (q : ℝ × ℝ) => b i (q.1, squash δ q.2) := by
  have hs := contDiff_squash δ
  have key := Skein.thinCarries_of_germ_family hE
    (G := fun u i (q : ℝ × ℝ) => b i (q.1, (1 - u) * q.2 + u * squash δ q.2))
    (fun i => (hb.1 i).comp (f := fun p : ℝ × ℝ × ℝ =>
      (p.2.1, (1 - p.1) * p.2.2 + p.1 * squash δ p.2.2)) (ContDiff.contMDiff (by fun_prop)))
    (fun u _ => isTwistedBandGerm_comp_width hb
      (h := fun a => (1 - u) * a + u * squash δ a) (by fun_prop) one_ne_zero
      (((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).add
        ((hasDerivAt_squash_zero δ).const_mul u) |>.congr_deriv (by ring))
      fun a => by
        rw [squash_neg]
        ring)
  simpa using key

/-- Squashing the width and going through a normed space does not change the thin bands. -/
theorem thinCarries_retract (hE : Module.finrank ℝ E = 3) {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) {Y : Type*} {j : M → Y} {π : Y → M} {U : Set M} (hU : IsOpen U)
    (hπj : ∀ x ∈ U, π (j x) = x) (hbU : ∀ i s, b i (s, 0) ∈ U) (δ : ℝ) :
    ThinCarries I b fun i (q : ℝ × ℝ) => π (j (b i (q.1, squash δ q.2))) := by
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hs := (contDiff_squash δ).continuous
  obtain ⟨δ', hδ', hmem⟩ := Skein.OtherBridge.exists_pos_forall_mem
    (fun i (p : ℝ × ℝ × ℝ) => b i (4 * Real.pi * p.2.1, squash δ p.2.2))
    (fun i => (hb.1 i).continuous.comp (by fun_prop)) (fun i _ _ s a => by
      have e : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi := by ring
      simp only [e]
      rcases hb.2.1 i with h | h
      · rw [h, h]
      · rw [h, h, neg_neg]) hU fun i _ _ s => by
      simp only [squash_zero]
      exact hbU i _
  refine (thinCarries_squash hE hb δ).trans (Skein.thinCarries_of_eqOn hδ' fun i s t ht => ?_)
  have := hmem i 0 (left_mem_Icc.2 zero_le_one) ((4 * Real.pi)⁻¹ * s) t ht
  simp only [mul_inv_cancel_left₀ hpi.ne'] at this
  exact (hπj _ this).symm

omit [IsManifold I ∞ M] [T2Space M] in
/-- Germs with the same cores and the same vectors across close up in the same way. -/
theorem periodic_or_anti {b b' : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b)
    (hb' : IsTwistedBandGerm I b')
    (h : ∀ i s, pushVector I (b i) (s, 0) (0, 1) = pushVector I (b' i) (s, 0) (0, 1)) (i : Fin n) :
    ((∀ s a, b i (s + 2 * Real.pi, a) = b i (s, a)) ∧
      ∀ s a, b' i (s + 2 * Real.pi, a) = b' i (s, a)) ∨
    (∀ s a, b i (s + 2 * Real.pi, a) = b i (s, -a)) ∧
      ∀ s a, b' i (s + 2 * Real.pi, a) = b' i (s, -a) := by
  have hp : ∀ {f : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f →
      (∀ s a, f (s + 2 * Real.pi, a) = f (s, a)) →
      pushVector I f (0 + 2 * Real.pi, 0) (0, 1) = pushVector I f (0, 0) (0, 1) := fun hf hp => by
    simpa using pushVector_once (I := I) hf (ε := 1) (fun s u => by rw [one_mul, hp]) 0 0 0 1
  have ha : ∀ {f : ℝ × ℝ → M}, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f →
      (∀ s a, f (s + 2 * Real.pi, a) = f (s, -a)) →
      pushVector I f (0 + 2 * Real.pi, 0) (0, 1) = negVector I (pushVector I f (0, 0) (0, 1)) :=
    fun hf hp => by
      rw [← pushVector_neg]
      simpa using pushVector_once (I := I) hf (ε := -1)
        (fun s u => by rw [hp, neg_one_mul, neg_neg]) 0 0 0 (-1)
  have hne : pushVector I (b i) (0, 0) (0, 1) ≠ negVector I (pushVector I (b i) (0, 0) (0, 1)) :=
    fun h0 => by
      let w : E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (0, 0) (0, 1)
      have h1 : w = -w := congrArg (fun p : TangentBundle I M => (p.2 : E)) h0
      have h2 : (2 : ℝ) • w = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h1]
        exact neg_add_cancel w
      rw [smul_eq_zero_iff_right two_ne_zero] at h2
      have h3 := hb.2.2.1 i 0 (h2.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (0, 0))).symm)
      exact one_ne_zero (congrArg Prod.snd h3)
  rcases hb.2.1 i with h1 | h1 <;> rcases hb'.2.1 i with h2 | h2
  · exact .inl ⟨h1, h2⟩
  · exact absurd ((hp (hb.1 i) h1).symm.trans ((h i _).trans ((ha (hb'.1 i) h2).trans
      (congrArg (negVector I) (h i 0).symm)))) hne
  · exact absurd ((h i 0).trans ((hp (hb'.1 i) h2).symm.trans ((h i _).symm.trans
      (ha (hb.1 i) h1)))) hne
  · exact .inr ⟨h1, h2⟩

/-- **Germs with the same cores and the same vectors across** have the same thin bands, up to
ambient isotopy. -/
theorem thinCarries_of_pushVector_eq [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b) (hb' : IsTwistedBandGerm I b')
    (heq : ∀ i t, pushVector I (b i) (2 * Real.pi * t, 0) (0, 1) =
      pushVector I (b' i) (2 * Real.pi * t, 0) (0, 1)) :
    ThinCarries I b b' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h : ∀ i s, pushVector I (b i) (s, 0) (0, 1) = pushVector I (b' i) (s, 0) (0, 1) :=
    fun i s => by
      have := heq i (s / (2 * Real.pi))
      rwa [mul_div_cancel₀ s hpi.ne'] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show b = b' from funext fun i => i.elim0]
    exact ThinCarries.refl _
  have : Nonempty M := ⟨b ⟨0, hn⟩ (0, 0)⟩
  have hcore : ∀ i s, b i (s, 0) = b' i (s, 0) := fun i s => congrArg Bundle.TotalSpace.proj (h i s)
  -- the differentials along the cores are the same
  have hD : ∀ i s (z : ℝ × ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) z : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) z := fun i s z => by
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
    let D' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0)
    have h1 : D (1, 0) = D' (1, 0) :=
      Skein.OtherBridge.coreVel_congr i (hb.1 i) (hb'.1 i) (hcore i) s
    have h2 : D (0, 1) = D' (0, 1) := congrArg (fun p : TangentBundle I M => (p.2 : E)) (h i s)
    have h3 : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    show D z = D' z
    rw [h3, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]
  -- a retraction near the cores
  have hK : IsCompact (⋃ i, range fun s => b i (s, 0)) := by
    refine isCompact_iUnion fun i => ?_
    have hp : Periodic (fun s => b i (s, 0)) (2 * Real.pi) := fun s => by
      rcases hb.2.1 i with h | h
      · exact h s 0
      · simpa using h s 0
    rw [← hp.image_Icc hpi 0]
    exact isCompact_Icc.image ((hb.1 i).continuous.comp (by fun_prop))
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ :=
    Skein.OtherBridge.exists_embedding_retraction hK fun y hy => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact hb.2.2.2.2 i s
  have hbU : ∀ i s, b i (s, 0) ∈ U := fun i s => hKU (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hjb : ∀ i, ContDiff ℝ ∞ fun p => j (b i p) := fun i => (hj.comp (hb.1 i)).contDiff
  have hjb' : ∀ i, ContDiff ℝ ∞ fun p => j (b' i p) := fun i => (hj.comp (hb'.1 i)).contDiff
  have hGd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)) ∧
      ∃ D : ℝ × ℝ →L[ℝ] Fin N → E × ℝ,
        HasFDerivAt (fun q : ℝ × ℝ => (1 - v) • j (b i q) + v • j (b' i q)) D (s, 0) ∧
        ∀ z, D z = mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (b i (s, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) z) := fun v hv i s => by
    let J : E →L[ℝ] Fin N → E × ℝ := mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (b i (s, 0))
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
    have h1 : HasFDerivAt (fun q => j (b i q)) (J.comp D) (s, 0) :=
      ((hj.mdifferentiableAt (x := b i (s, 0)) (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
        ((hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h2 : HasFDerivAt (fun q => j (b' i q)) (J.comp D) (s, 0) := by
      refine ((hj.mdifferentiableAt (x := b' i (s, 0)) (by simp)).hasMFDerivAt.comp
        ((s, 0) : ℝ × ℝ) ((hb'.1 i).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
        |>.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      show mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (b' i (s, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' i) (s, 0) z) =
        J (D z)
      rw [← hcore]
      exact congrArg J (hD i s z).symm
    refine ⟨hb.2.2.1 i s, J.comp D, ((h1.const_smul (1 - v)).add (h2.const_smul v)).congr_fderiv ?_,
      fun z => rfl⟩
    module
  obtain ⟨δ, -, B, hBeq, hBsm, hB, -⟩ := exists_retracted_germs hj hU hW hπ hjW hπj
    (fun i (p : ℝ × ℝ × ℝ) => (1 - p.1) • j (b i p.2) + p.1 • j (b' i p.2))
    (fun i => ((contDiff_const.sub contDiff_fst).smul ((hjb i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hjb' i).comp contDiff_snd)))
    (fun i v _ => (periodic_or_anti hb hb' h i).imp (fun hp s a => by rw [hp.1, hp.2])
      fun hp s a => by rw [hp.1, hp.2]) (fun _ i s => b i (s, 0))
    (fun i v _ s => ⟨hbU i s, by simp only [← hcore]; module⟩)
    (fun _ i s => mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)) hGd (fun _ _ => hb.2.2.2.1)
    fun _ _ => hb.2.2.2.2
  have h0 : B 0 = fun i (q : ℝ × ℝ) => π (j (b i (q.1, squash δ q.2))) := by
    funext i q
    rw [hBeq 0 i q.1 q.2]
    simp
  have h1 : B 1 = fun i (q : ℝ × ℝ) => π (j (b' i (q.1, squash δ q.2))) := by
    funext i q
    rw [hBeq 1 i q.1 q.2]
    simp
  refine (thinCarries_retract hE hb hU hπj hbU δ).trans (ThinCarries.trans ?_
    (thinCarries_retract hE hb' hU hπj (fun i s => hcore i s ▸ hbU i s) δ).symm)
  rw [← h0, ← h1]
  exact Skein.thinCarries_of_germ_family hE hBsm fun u _ => hB u

end Published2.Links.BandLink
