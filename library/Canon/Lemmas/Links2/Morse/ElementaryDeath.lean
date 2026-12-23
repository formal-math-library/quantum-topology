import Canon.Lemmas.Links2.Morse.Coordinates
import Canon.Lemmas.Links2.Morse.Unfolding
import Canon.Published2.BirthDeath.Elementary
import Mathlib.Analysis.Convex.Mul

/-!
# The critical points in an elementary path of death

The two critical points that cancel stay in the coordinates in which the path is the standard
family.
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In coordinates the differentials of the members of a smooth family are continuous in the
parameter and the point together. -/
theorem exists_continuousOn_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (hab : a < b) {F : ℝ → M → ℝ} {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (Icc a b ×ˢ univ)) :
    ∃ D : ℝ × V → V →L[ℝ] ℝ, ContinuousOn D (Icc a b ×ˢ ψ.target) ∧ ∀ s ∈ Icc a b, ∀ x ∈ ψ.source,
      Manifold.IsCriticalPoint I (F s) x ↔ D (s, ψ x) = 0 := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × V => F q.1 (ψ.symm q.2)) (Icc a b ×ˢ ψ.target) := by
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × V => (q.1, ψ.symm q.2)) (Icc a b ×ˢ ψ.target) :=
      contMDiffOn_fst.prodMk (ψ.symm.contMDiffOn.comp contMDiffOn_snd fun q hq => hq.2)
    have h3 := hF.comp h2 fun q hq => ⟨hq.1, mem_univ _⟩
    rwa [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have h2 : UniqueDiffOn ℝ (Icc a b ×ˢ ψ.target) :=
    (uniqueDiffOn_Icc hab).prod ψ.open_target.uniqueDiffOn
  refine ⟨fun q => (fderivWithin ℝ (fun q : ℝ × V => F q.1 (ψ.symm q.2))
    (Icc a b ×ˢ ψ.target) q).comp (ContinuousLinearMap.inr ℝ ℝ V),
    (h1.continuousOn_fderivWithin h2 (by simp)).clm_comp continuousOn_const, fun s hs x hx => ?_⟩
  have h3 : ψ x ∈ ψ.target := ψ.map_source hx
  have h4 := (h1.differentiableOn (by simp) (s, ψ x) ⟨hs, h3⟩).hasFDerivWithinAt
  have h5 : HasFDerivAt (fun y => F s (ψ.symm y)) _ (ψ x) :=
    (h4.comp (ψ x) (hasFDerivAt_prodMk_right s (ψ x)).hasFDerivWithinAt
      fun y hy => ⟨hs, hy⟩).hasFDerivAt (ψ.open_target.mem_nhds h3)
  rw [Morse.isCriticalPoint_coord_iff hx h5.differentiableAt, Manifold.isCriticalPoint_iff_fderiv,
    and_iff_right h5.differentiableAt, h5.fderiv]
  filter_upwards [ψ.open_source.mem_nhds hx] with y hy
  exact congrArg (F s) (ψ.left_inv hy).symm

/-- The critical points of a function that is the standard function in some coordinates. -/
theorem isCriticalPoint_iff_unfolding {n k : ℕ} {c s : ℝ} {f : M → ℝ} {x : M}
    {φ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞} (hx : x ∈ φ.source)
    (h : ∀ y ∈ φ.source, f y = c + unfolding n k s (φ y)) :
    Manifold.IsCriticalPoint I f x ↔
      Manifold.IsCriticalPoint (𝓡 (n + 1)) (unfolding n k s) (φ x) := by
  have h1 : Differentiable ℝ (unfolding n k s) :=
    (contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  rw [Morse.isCriticalPoint_coord_iff hx ((h1 _).const_add c)
    (eventually_of_mem (φ.open_source.mem_nhds hx) h), Morse.isCriticalPoint_const_add_iff]

/-- The critical points of the standard family lie in the range of the coordinates, as long as no
critical point leaves their domain. -/
theorem single_mem_target {n k : ℕ} {a b c r : ℝ} (hb : 0 < b) {F : ℝ → M → ℝ}
    {φ ψ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (Icc a b ×ˢ univ))
    (h0 : 0 ∈ φ.target) (hψ : closedBall 0 1 ⊆ ψ.target)
    (hφ : φ.source ⊆ ψ.symm '' closedBall 0 1)
    (h1 : ∀ s ∈ Icc a b, ∀ x ∈ φ.source, F s x = c + unfolding n k s (φ x))
    (h2 : ∀ s ∈ Icc a b, ∀ x ∈ ψ.symm '' closedBall 0 1,
      Manifold.IsCriticalPoint I (F s) x → x ∈ φ.source) (hr : a ≤ -(3 * r ^ 2)) :
    EuclideanSpace.single 0 r ∈ φ.target := by
  set P : Set ℝ := {r | r ∈ univ ∧ r ^ 2 ≤ -a / 3}
  have : PreconnectedSpace P :=
    Subtype.preconnectedSpace ((Even.convexOn_pow even_two).convex_le _).isPreconnected
  have ha : a < b := (hr.trans (by nlinarith [sq_nonneg r])).trans_lt hb
  set e : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun r => EuclideanSpace.single 0 r with he
  have he' : e = fun r => r • EuclideanSpace.single 0 1 := by
    funext r
    ext i
    refine Fin.cases (by simp [he]) (fun i => by simp [he]) i
  have hc : Continuous e := he' ▸ continuous_id.smul continuous_const
  have hs (r : P) : -(3 * (r : ℝ) ^ 2) ∈ Icc a b :=
    ⟨by linarith [r.2.2], by nlinarith [sq_nonneg (r : ℝ)]⟩
  obtain ⟨D, hD, hDc⟩ := exists_continuousOn_fderiv ha (ψ := ψ) hF
  have hU : IsClopen {r : P | e r ∈ φ.target} := by
    refine ⟨isClosed_iff_ultrafilter.2 fun r u hu hr => ?_,
      φ.open_target.preimage (hc.comp continuous_subtype_val)⟩
    have h3 : ∀ᶠ r' : P in u, ψ (φ.symm (e r')) ∈ closedBall 0 1 ∧
        D (-(3 * (r' : ℝ) ^ 2), ψ (φ.symm (e r'))) = 0 ∧ φ (ψ.symm (ψ (φ.symm (e r')))) = e r' := by
      filter_upwards [hr] with r' hr'
      have h4 : φ.symm (e r') ∈ φ.source := φ.symm.map_source hr'
      obtain ⟨y, hy, hy'⟩ := hφ h4
      have h5 : φ.symm (e r') ∈ ψ.source := hy' ▸ ψ.symm.map_source (hψ hy)
      have h6 : ψ (φ.symm (e r')) = y := hy' ▸ ψ.right_inv (hψ hy)
      refine ⟨h6 ▸ hy, (hDc _ (hs r') _ h5).1 ?_, ?_⟩
      · rw [isCriticalPoint_iff_unfolding h4 (h1 _ (hs r')),
          isCriticalPoint_unfolding_neg_iff]
        exact Or.inl (φ.right_inv hr')
      · rw [h6, hy']
        exact φ.right_inv hr'
    obtain ⟨z, hz, h4⟩ := (isCompact_closedBall 0 1).ultrafilter_le_nhds
      (u.map fun r' : P => ψ (φ.symm (e r'))) (tendsto_principal.2 (h3.mono fun _ h => h.1))
    have h5 : Tendsto (fun r' : P => ψ (φ.symm (e r'))) u (𝓝 z) := h4
    have h6 : Tendsto (fun r' : P => -(3 * (r' : ℝ) ^ 2)) u (𝓝 (-(3 * (r : ℝ) ^ 2))) :=
      (Continuous.tendsto (by fun_prop) r).mono_left hu
    have h7 : D (-(3 * (r : ℝ) ^ 2), z) = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq ((hD (_, z) ⟨hs r, hψ hz⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h6.prodMk_nhds h5, h3.mono fun r' h => ⟨hs r', hψ h.1⟩⟩))
        tendsto_const_nhds (h3.mono fun _ h => h.2.1)
    have h8 : ψ.symm z ∈ φ.source := by
      refine h2 _ (hs r) _ (mem_image_of_mem _ hz)
        ((hDc _ (hs r) _ (ψ.symm.map_source (hψ hz))).2 ?_)
      rwa [show ψ (ψ.symm z) = z from ψ.right_inv (hψ hz)]
    have h9 : Tendsto (fun r' : P => φ (ψ.symm (ψ (φ.symm (e r'))))) u (𝓝 (φ (ψ.symm z))) := by
      refine Tendsto.comp (φ.contMDiffOn.continuousOn.continuousAt (φ.open_source.mem_nhds h8)) ?_
      exact Tendsto.comp (ψ.symm.contMDiffOn.continuousOn.continuousAt
        (ψ.open_target.mem_nhds (hψ hz))) h5
    have h10 : φ (ψ.symm z) = e r := tendsto_nhds_unique_of_eventuallyEq h9
      (((hc.comp continuous_subtype_val).tendsto r).mono_left hu) (h3.mono fun _ h => h.2.2)
    have h11 : φ (ψ.symm z) ∈ φ.target := φ.map_source h8
    rwa [h10] at h11
  have h3 := hU.eq_univ ⟨⟨0, mem_univ _, by nlinarith [sq_nonneg r]⟩, by simpa [he'] using h0⟩
  exact eq_univ_iff_forall.1 h3 ⟨r, mem_univ _, by linarith⟩

end Published2.BirthDeath
