/-
The regular connected fibre of a map to the circle has a collar.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# Collars of fibres

Next to a regular fibre the angle of a map to the circle is a regular function, whose zero set is
the fibre.  Its tube is a collar.

## Main results

* `FurtherProofs.PropertyP.exists_fibreTube`, `FurtherProofs.PropertyP.exists_isCollar`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- **Tubes.** Next to a regular fibre a map of a closed manifold to the circle is the projection of
a product. -/
theorem exists_fibreTube {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] {E : M → ℂ}
    (hE : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℂ) ∞ E) (h1 : ∀ x, ‖E x‖ = 1)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℂ) E x ≠ 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) S)
      (_ : IsManifold (𝓡 n) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (J : S × ℝ → M) (ρ : ℝ),
      0 < ρ ∧ ρ < Real.pi ∧ ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ J ∧
      InjOn J (univ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ s, ∀ t ∈ Ioo (-ρ) ρ,
        IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ J (s, t)) ∧
      (∀ s, ∀ t ∈ Ioo (-ρ) ρ, E (J (s, t)) = exp (t * I)) ∧
      ∀ x, |arg (E x)| < ρ → ∃ s, J (s, arg (E x)) = x := by
  -- the open set where the angle is smooth
  let U : TopologicalSpace.Opens M := ⟨{x | 0 < (E x).re},
    isOpen_lt continuous_const (Complex.continuous_re.comp hE.continuous)⟩
  have hexp : ∀ x, exp (arg (E x) * I) = E x := fun x => by
    have h := norm_mul_exp_arg_mul_I (E x)
    rwa [h1, ofReal_one, one_mul] at h
  have hEU : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℂ) ∞ fun x : U => E x := hE.comp contMDiff_subtype_val
  have hval : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : U → M) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  set f : Fin 1 → U → ℝ := fun _ x => arg (E x)
  have hf : ∀ l, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (f l) := fun _ x => by
    have h2 : ContDiffAt ℝ ∞ (fun z => (log z).im) (E x) :=
      imCLM.contDiff.contDiffAt.comp _ ((contDiffAt_log (Or.inl x.2)).restrict_scalars ℝ)
    simp only [log_im] at h2
    exact h2.contMDiffAt.comp x (hEU x)
  have hzero : ∀ x ∈ Manifold.zeroSet f, E x = 1 := fun x hx => by
    rw [← hexp, show arg (E x) = 0 from hx 0, ofReal_zero, zero_mul, exp_zero]
  have H : Manifold.IsRegularZeroSet (𝓡 (n + 1)) n f := by
    refine ⟨hf, fun _ _ => BoundarylessManifold.isInteriorPoint, by simp, fun x hx w => ?_⟩
    let D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f 0) x
    have hD : D ≠ 0 := fun h0 => by
      have h2 : HasMFDerivAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (f 0) x D :=
        ((hf 0 x).mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (f 0 x * I) * I) (f 0 x) := by
        simpa using ((ofRealCLM.hasDerivAt (x := f 0 x)).mul_const I).cexp
      have h4 := (h3.hasFDerivAt.hasMFDerivAt.comp x h2).congr_of_eventuallyEq
        (f₁ := fun x : U => E x) (.of_forall fun y => (hexp y).symm)
      have h5 := (hE.mdifferentiableAt (x := (x : M)) (by simp)).hasMFDerivAt.comp x
        ((hval x).mdifferentiableAt (by simp)).hasMFDerivAt
      refine hr x (hzero x hx) (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ := ((hval x).mfderivToContinuousLinearEquiv (by simp)).surjective v
      have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h5 h4) w
      rw [h0] at h6
      exact h6.trans (zero_smul ℝ _)
    obtain ⟨v, hv⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
      hD (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (w 0)
    exact ⟨v, fun l => by fin_cases l; exact hv⟩
  let _ := H.chartedSpace
  have := H.isManifold
  have hcos : ∀ x, |arg (E x)| ≤ 1 ↔ Real.cos 1 ≤ (E x).re := fun x => by
    have h2 : (E x).re = Real.cos |arg (E x)| := by
      rw [Real.cos_abs, ← exp_ofReal_mul_I_re, hexp]
    rw [h2, Real.strictAntiOn_cos.le_iff_ge ⟨zero_le_one, by linarith [Real.two_le_pi]⟩
      ⟨abs_nonneg _, abs_arg_le_pi _⟩]
  have hcosU : {x | Real.cos 1 ≤ (E x).re} ⊆ U := fun x hx => Real.cos_one_pos.trans_le hx
  have hK : IsCompact {x | ∀ l, |f l x| ≤ 1} := by
    have h2 : {x | ∀ l, |f l x| ≤ 1} = Subtype.val ⁻¹' {x | Real.cos 1 ≤ (E x).re} :=
      Set.ext fun x => by simp [f, hcos]
    rw [h2, IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hcosU)]
    exact (isClosed_le continuous_const (continuous_re.comp hE.continuous)).isCompact
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (n + 1))) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) U
  obtain ⟨ρ, T, hρ, hρ1, hT, hT0, hTl, hTi, hTr, hTf⟩ := H.exists_tube one_pos hK
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hS : CompactSpace (Manifold.zeroSet f) :=
    isCompact_iff_compactSpace.1 (hK.of_isClosed_subset H.isClosed fun x hx l => by
      rw [hx l, abs_zero]
      exact zero_le_one)
  let Φ : (Manifold.zeroSet f × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 n)⟯
      ((Fin 1 → ℝ) × Manifold.zeroSet f) := (Diffeomorph.prodComm _ _ _ _ _).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toDiffeomorph.prodCongr
      (Diffeomorph.refl _ _ _))
  have hΦ : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, ∀ l, |(Φ (s, t)).1 l| < ρ := fun s t ht _ => abs_lt.2 ht
  refine ⟨Manifold.zeroSet f, inferInstance, inferInstance, inferInstance, inferInstance, hS,
    fun p => T (Φ p), ρ, hρ, hρ1.trans (by linarith [Real.two_le_pi]), ?_, ?_, ?_, ?_, ?_⟩
  · exact hval.contMDiff.comp (hT.comp Φ.contMDiff)
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ h
    exact Φ.injective (hTi (hΦ s t ht) (hΦ s' t' ht') (Subtype.ext h))
  · exact fun s t ht => ((Φ.isLocalDiffeomorph (s, t)).comp (𝓡 (n + 1)) U
      (hTl _ (hΦ s t ht))).comp (𝓡 (n + 1)) M (hval _)
  · intro s t ht
    rw [← hexp, show arg (E (T (Φ (s, t)))) = t from hTf _ (hΦ s t ht) 0]
  · intro x hx
    obtain ⟨⟨u, s⟩, hq, hqx⟩ := hTr.ge (show (⟨x, hcosU ((hcos x).1 (hx.le.trans hρ1.le))⟩ : U) ∈
      {x | ∀ l, |f l x| < ρ} from fun _ => hx)
    have h2 : Φ (s, arg (E x)) = (u, s) := Prod.ext (funext fun l => by
      have h3 := hTf _ hq l
      rw [hqx] at h3
      exact h3) rfl
    exact ⟨s, by simp only [h2, hqx]⟩

/-- **Collars.** A regular connected fibre of a map of a closed manifold to the circle has a
collar by a closed connected surface. -/
theorem exists_isCollar {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : N → ℂ}
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (h1 : ∀ x, ‖E x‖ = 1)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsConnected {x | E x = 1}) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (J : S × ℝ → N) (ρ : ℝ), IsCollar E J ρ ∧ ρ < Real.pi := by
  obtain ⟨S, _, _, _, _, _, J, ρ, hρ, hρ1, hJ, hi, hl, hEJ, hx⟩ := exists_fibreTube hE h1 hr
  have hJ' : IsCollar E J ρ := ⟨hρ, hJ, hi, hl, hEJ, hx⟩
  have := isConnected_iff_connectedSpace.1 hc
  obtain ⟨e⟩ := hJ'.nonempty_homeomorph
  exact ⟨S, _, _, ‹_›, ‹_›, ‹_›, e.symm.surjective.connectedSpace e.symm.continuous, J, ρ, hJ', hρ1⟩

end FurtherProofs.PropertyP

end
