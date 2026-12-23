/-
Fibres which are visible in the cut three-manifold are visible.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Germ
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubeNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complexity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.OddComplement

/-!
# Visible fibres from the cut three-manifold

A fibre which is visible in the three-manifold cut open along it is visible: in the four-manifold a
tube joins the holes at the two ends.

## Main results

* `FurtherProofs.PropertyP.IsCutVisible.isVisible_of_isCollar`
* `FurtherProofs.PropertyP.IsCutVisible.isVisible`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The fibre in the cut cylinder does not change. -/
theorem IsStack.map_cutPlace_comp [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {a b a' b' E : N → ℂ} (H : IsStack a b [(0, E)]) (H' : IsStack a' b' [(0, E)])
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {δ : ℝ}
    {m : (H'.cutCylinder hf δ).piece → (H.cutCylinder hf δ).piece} (hm : Function.Surjective m)
    (hbase : ∀ x, (H.cutCylinder hf δ).base (m x) = (H'.cutCylinder hf δ).base x)
    {X : TwistedSpace} {j : (H.cutCylinder hf δ).piece → X.toPiece} (hj : Piece.IsPart j)
    (hjm : Piece.IsPart (j ∘ m)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) (hδ : δ ∈ Ioo 0 Real.pi) :
    (H'.cutPlace hf δ ht hδ).map hjm = (H.cutPlace hf δ ht hδ).map hj := by
  have key : ∀ {p p' : Place X.toPiece}, p.region = p'.region → p.toFun = p'.toFun → p = p' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  refine key (Subset.antisymm ?_ ?_) (extend_comp_of_surjective hj.injective hjm.injective hm
    fun x => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨m x, ?_, rfl⟩
    show ((H.cutCylinder hf δ).base (m x)).1 < 0
    rw [hbase]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x, rfl⟩ := hm x
    refine ⟨x, ?_, rfl⟩
    have h1 : ((H.cutCylinder hf δ).base (m x)).1 < 0 := hx
    rw [hbase] at h1
    exact h1
  · exact congrArg (fun p : ℝ × H.Cut => ((CyclicCover.height p.2 - Real.pi : ℝ) +
      (p.1 - t : ℝ) * Complex.I : ℂ)) (hbase x)

/-- **A fibre which is visible in the cut three-manifold is visible**, if the complements of the
fibres next to it are connected. -/
theorem IsCutVisible.isVisible_of_isCollar {n : Counting} (hn : IsInvariant n) {α : ℝ} (hα : 0 < α)
    {σ : ℤ → Finset ℂ} (hσ : IsSpectrum n α σ) [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {a b E : N → ℂ}
    {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) (hpos : 0 < complexity E)
    (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
      (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m)
    (hN : ∀ δ : ℝ, 0 < δ → 3 * δ < ρ → IsPreconnected {y | shiftAngle E δ y ≠ 1})
    (h : IsCutVisible n α N a b E) : IsVisible n α N a b E := by
  obtain ⟨_, _, _, H, h⟩ := h
  refine ⟨‹_›, ‹_›, ‹_›, H, fun f hf v hv => ?_⟩
  obtain ⟨o', w, k, hw, hw1, hk, hk'⟩ := hb
  obtain ⟨a', b', H', f', hf', v', ν, u, r, hv', hr, hp, hab, ⟨m, hms, hm, hmv, hmb⟩, hcut⟩ :=
    H.exists_isProductCollar hJ hf hv
  have hj0 : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let K : SurfaceNeck :=
    { carrier := S
      normal := ν
      tangent := u
      isStableFrame := hp.isStableFrame
      left := fun s => a' (J (s, 0))
      right := fun s => b' (J (s, 0))
      contMDiff_left := H'.left.contMDiff.comp hj0
      contMDiff_right := H'.right.contMDiff.comp hj0
      norm_left := fun _ => H'.left.norm_eq_one _
      norm_right := fun _ => H'.right.norm_eq_one _
      exists_odd := ⟨o', w, k, hw, hw1, hk, by simpa only [(hab _).2] using hk'⟩ }
  have hK : K.complexity = complexity E := hJ.complexity_eq.symm
  obtain ⟨r', hr', h⟩ := h f' hf' v' hv'
  obtain ⟨δ, hδ, hδr, hδr'⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, 3 * δ < r ∧ δ < r' :=
    ⟨min (1 / 2) (min (r / 4) (r' / 2)), ⟨by have := hr.1; positivity, by
      linarith [min_le_left (1 / 2) (min (r / 4) (r' / 2))]⟩, by
      linarith [(min_le_right (1 / 2) (min (r / 4) (r' / 2))).trans (min_le_left _ _), hr.1], by
      linarith [(min_le_right (1 / 2) (min (r / 4) (r' / 2))).trans (min_le_right _ _)]⟩
  have hδ' : δ ∈ Ioo 0 Real.pi := ⟨hδ.1, by linarith [hδ.2, Real.two_le_pi]⟩
  obtain ⟨X, j, hj, l, hX, hl, hlj, hg⟩ := h δ hδ' hδr'
  obtain ⟨i, his, hi, hiv, hib⟩ := hcut δ
  have hji : (H'.cutCylinder hf' δ).IsIn (fun p => v' p.proj) X (j ∘ i) := hj.comp hi hiv
  have hplace : ∀ q, (H'.cutPlace hf' δ (t := slotTime q - 1) ⟨by linarith [(slotTime_mem q).1],
      by linarith [(slotTime_mem q).2]⟩ hδ').map hji.isPart =
        (H.cutPlace hf' δ (t := slotTime q - 1) ⟨by linarith [(slotTime_mem q).1],
          by linarith [(slotTime_mem q).2]⟩ hδ').map hj.isPart := fun _ =>
    H.map_cutPlace_comp H' hf' his hib hj.isPart hji.isPart _ hδ'
  obtain ⟨Y, j', hj', l', hY, hl', hlj', hg'⟩ := hσ.exists_growth hn hα H'
    (hN δ hδ.1 (hδr.trans_le hr.2)) (K := K) (J := J) (hJ.mono hr.1 hr.2) (hr.2.trans hρ) hp
    (fun _ => rfl) (fun _ => rfl) (hK ▸ hpos) hδ hδr hδ' hf' hv'.contMDiff hv'.mul_self hX hji hl
    (fun p hp => (hlj p hp).mono_right (range_comp_subset_range _ _)) (by
      simpa only [hK, hplace] using hg)
  refine ⟨Y, j' ∘ m, hj'.comp hm hmv, l', hY, hl', fun p hp =>
    (hlj' p hp).mono_right (range_comp_subset_range _ _), ?_⟩
  simpa only [hK, H.number_comp H' hf hf' hms hmb hj' (hj'.comp hm hmv)] using hg'

/-- **Fibres which are visible in the cut three-manifold are visible.** -/
theorem IsCutVisible.isVisible {n : Counting} (hn : IsInvariant n) {α : ℝ} (hα : 0 < α)
    {σ : ℤ → Finset ℂ} (hσ : IsSpectrum n α σ) [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {a a₀ b E : N → ℂ}
    (hE : IsOddFibre a₀ b E) (h : IsCutVisible n α N a b E) : IsVisible n α N a b E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨k, hk, hk'⟩ := hE.exists_odd_circlePairing_eq hJ o'
  refine h.isVisible_of_isCollar hn hα hσ hJ hρ.le (hE.complexity_pos o)
    ⟨o', fun s => a₀ (J (s, 0)), k, hE.contMDiff_left.comp
      (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)), fun _ => hE.norm_left _, hk, hk'⟩
    fun δ hδ hδρ => ?_
  exact hE.isPreconnected_mul_ne_one o (by simpa using Complex.norm_exp_ofReal_mul_I (2 * δ))
    (hJ.shift ⟨hE.contMDiff, hE.norm_eq_one⟩ hρ.le hδ (by linarith)) (by linarith)

end FurtherProofs.PropertyP
