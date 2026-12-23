import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Arcs
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Flow
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Surface
import Canon.Lemmas.Links2.Proofs.Sutured.Sheet.Tube

/-!
# Sheets are decomposing surfaces

A sheet `P.sheet φ` of a sutured piece `P` is an official decomposing surface, in every copy of the
piece as an official sutured manifold whose annuli are narrow. Its positive normal is the one along
which the imaginary part of `φ` increases.

The official notion is wider: its surfaces may also meet the annuli in circles and meet toral
boundary components, which pieces do not have.

## Main results

* `Published2.Links.Sutured.exists_decomposingSurface`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Canon Canon.Sutured OpenPartialHomeomorph

namespace Published2.Links.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- **A sheet is a decomposing surface** of every copy of its piece with narrow annuli: the official
surface has the sheet as its set of points, and the imaginary part of the sheet map increases along
its positive normal. -/
theorem exists_decomposingSurface (hφ : P.IsSheet φ) :
    ∃ δ₀ > 0, ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
      {γ : _root_.Sutured.SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}
      {δ : ℝ}, γ.IsSideCopy o₀ P.height P.sign e → IsWidth γ P.sign e δ → δ < δ₀ →
        ∃ S : _root_.Sutured.DecomposingSurface γ, S.carrier = e ⁻¹' P.sheet φ ∧
          ∀ x, StrictMono fun t => (φ (e (S.tube (x, t)))).im := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨G, Y, a, η, hG, ha, hη, hf⟩ := exists_sheetFlow hφ
  obtain ⟨S, _, _, _, ι, hι, hιr, hιs, hιd, hιb⟩ := exists_borderedSurface hφ
  refine ⟨min η C.margin, lt_min hη C.margin_pos, fun {M} _ _ _ _ _ {o γ o₀ e δ} hc hw hδ => ?_⟩
  obtain ⟨tube, ht, hto, htd, hte⟩ := exists_tube hc hφ hG ha (fun z hz hi hr τ hτ => by
    obtain ⟨h1, h2, h3, -⟩ := hf z hz hi hr τ hτ
    exact ⟨h1, h2, h3.elim (fun h => hz.trans_eq h.symm) fun h => h.2.le⟩) hι hιr hιs hιd
  set β := univBall (0 : ℝ) a
  have hβ0 : β 0 = 0 := univBall_apply_zero 0 a
  have hβ : ∀ t, |β t| < a := fun t => by
    have := β.map_source (x := t) (by simp [β])
    rwa [univBall_target 0 ha, mem_ball_zero_iff, Real.norm_eq_abs] at this
  have hsheet : ∀ x, ι x ∈ P.sheet φ := fun x => hιr.subset (mem_range_self x)
  have hmove := fun x t => hf (ι x) (hsheet x).1 (by simp [(hsheet x).2, ha.le])
    (by simp [(hsheet x).2]) (β t) (hβ t).le
  have hte0 : ∀ x, e (tube (x, 0)) = ι x := fun x => by
    rw [hte]
    exact (congrArg (G · (ι x)) hβ0).trans (hG.map_zero _)
  have hb : ∀ x : M, x ∈ (𝓡∂ 3).boundary M ↔ P.height (e x) = 0 := fun x => by
    rw [← hc.isEmbedding.injective.mem_set_image, hc.image_boundary, mem_ofPred_eq]
  have htb : ∀ p : S × ℝ, tube p ∈ (𝓡∂ 3).boundary M ↔ p.1 ∈ (𝓡∂ 2).boundary S := fun p => by
    rw [hb, hιb, hte]
    rcases (hmove p.1 p.2).2.2.1 with h | h
    · rw [h]
    · exact iff_of_false h.2.ne' h.1.ne'
  have hcar : tube '' {p | p.2 = 0} = e ⁻¹' P.sheet φ := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl, rfl⟩
      exact (congrArg (· ∈ P.sheet φ) (hte0 x)).mpr (hsheet x)
    · intro hy
      obtain ⟨x, hx⟩ := hιr.superset hy
      exact ⟨(x, 0), rfl, hc.isEmbedding.injective ((hte0 x).trans hx)⟩
  have hS : CompactSpace S := by
    refine isCompact_univ_iff.1 (hι.isCompact_iff.2 ?_)
    rw [image_univ, hιr]
    exact P.isCompactSide.isCompact.inter_right
      (isClosed_singleton.preimage hφ.contMDiff.continuous)
  refine ⟨⟨S, tube, ht, hto, htd, htb, ?_, ?_, ?_⟩, hcar, ?_⟩
  · intro y hy
    simp [hc.tori_eq] at hy
  · intro x hx t _
    have h0 := (htb (x, 0)).2 hx
    have h1 := (htb (x, t)).2 hx
    have hx0 : P.height (ι x) = 0 := (hιb x).1 hx
    have hδη := hδ.trans_le (min_le_left _ _)
    have hδ0 := hw.pos
    rw [hw.mem_rPlus_iff hc h0, hw.mem_rPlus_iff hc h1, hw.mem_rMinus_iff hc h0,
      hw.mem_rMinus_iff hc h1, hw.mem_annuli_iff hc h0, hw.mem_annuli_iff hc h1, hte0, hte]
    have hp : ∀ r, η < r → δ ≤ r ∧ ¬r ≤ -δ ∧ ¬|r| ≤ δ := fun r hr =>
      ⟨by linarith, by linarith, fun h => by linarith [(abs_le.1 h).2]⟩
    have hm : ∀ r, r < -η → ¬δ ≤ r ∧ r ≤ -δ ∧ ¬|r| ≤ δ := fun r hr =>
      ⟨by linarith, by linarith, fun h => by linarith [(abs_le.1 h).1]⟩
    rcases (hmove x t).2.2.2 hx0 with h | h | h
    · simp [h]
    · simp [hp _ h.1, hp _ h.2]
    · simp [hm _ h.1, hm _ h.2]
  · intro i y hy
    rw [hcar] at hy ⊢
    exact Or.inl (isCrossingArc_of_width_lt hc hφ C hw (hδ.trans_le (min_le_right _ _)) i hy)
  · intro x
    have him : (fun t => (φ (e (tube (x, t)))).im) = β := funext fun t => by
      rw [hte]
      refine (hmove x t).1.trans ?_
      rw [(hsheet x).2, Complex.one_im, zero_add]
    change StrictMono fun t => (φ (e (tube (x, t)))).im
    rw [him]
    refine (continuous_univBall (0 : ℝ) a).strictMono_of_inj
      (fun s t h => β.injOn (by simp [β]) (by simp [β]) h) |>.resolve_right fun h => ?_
    have := h zero_lt_one
    simp only [univBall, ha, ↓reduceDIte, univUnitBall, unitBallBall] at this
    exact this.not_ge (by simp; positivity)

/-- Every sheet of a piece is a decomposing surface of some official copy of the piece. -/
theorem exists_sideCopy_decomposingSurface (hφ : P.IsSheet φ) (o₀ : Manifold.Orientation (𝓡 3) N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : _root_.Sutured.SuturedManifold o) (e : M → N)
      (S : _root_.Sutured.DecomposingSurface γ), γ.IsSideCopy o₀ P.height P.sign e ∧
        S.carrier = e ⁻¹' P.sheet φ ∧ ∀ x, StrictMono fun t => (φ (e (S.tube (x, t)))).im := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_decomposingSurface hφ
  set c := min 1 (δ₀ / 2)
  have hc : 0 < c := lt_min one_pos (half_pos hδ₀)
  have hc1 : c ≤ 1 := min_le_left _ _
  obtain ⟨M, _, _, _, _, _, o, γ, e, he⟩ :=
    _root_.Sutured.exists_sideCopy o₀ (s := fun y => c⁻¹ * P.sign y)
      P.isCompactSide (contMDiff_const.mul P.contMDiff_sign) fun y hy hs => by
        rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one] at hs
        let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hL : Surjective L := fun p => ⟨(p.1, c * p.2), by simp [L, hc.ne']⟩
        rw [show (fun x => (P.height x, c⁻¹ * P.sign x)) = L ∘ fun x => (P.height x, P.sign x) from
            funext fun x => by simp [L], mfderiv_comp y L.differentiableAt.mdifferentiableAt
            ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign y).mdifferentiableAt
              (by simp)), L.mfderiv_eq]
        exact hL.comp (P.transverse y hy (hs.trans hc1))
  obtain ⟨δ, hδ, h1, h2, h3⟩ := he.exists_width
  have hw : IsWidth γ P.sign e (c * δ) := by
    refine ⟨mul_pos hc hδ.1, mul_le_one₀ hc1 hδ.1.le hδ.2, fun i z t ht => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · rw [mul_assoc, ← h1 i z t ht, mul_inv_cancel_left₀ hc.ne']
    · exact (le_inv_mul_iff₀ hc).1 (h2 x hx)
    · have := h3 x hx
      rw [inv_mul_le_iff₀ hc] at this
      linarith
  have he' : γ.IsSideCopy o₀ P.height P.sign e :=
    { he with exists_width := ⟨c * δ, ⟨hw.pos, hw.le_one⟩, hw.apply_collar, hw.le_apply,
        hw.apply_le⟩ }
  have hlt : c * δ < δ₀ :=
    ((mul_le_of_le_one_right hc.le hδ.2).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
  obtain ⟨S, hS⟩ := h he' hw hlt
  exact ⟨M, _, _, _, _, _, o, γ, e, S, he', hS⟩

end Published2.Links.Sutured

end
