/-
A short ambient isotopy of a Hausdorff manifold that follows a moving open piece near a compact set.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Following a moving piece for a short time

Let `G t`, `t ∈ ℝ`, be a smooth family of embeddings of an open set `W` of a vector space onto open
subsets of a Hausdorff manifold `N`, and let `K ⊆ W` be compact.  For a time `s` close to `s₀` an
ambient isotopy of `N` ends with a map that carries the piece `G s₀` to the piece `G s` near `K`.
The manifold need not be countable at infinity, since the isotopy moves only points of `G s₀ '' W`.

## Main results

* `Manifold.eventually_exists_diffeotopy_comp_eq`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]

omit [FiniteDimensional ℝ E] in
/-- A supported family of the domain of an embedding onto an open subset gives an ambient isotopy of
the manifold. -/
theorem exists_diffeotopy_implant {q : E → N} {W : Set E} (hW : IsOpen W)
    (hq : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q p) (hinj : InjOn q W) {Θ : ℝ → E → E}
    (hΘ : IsSupportedFamily W Θ) :
    ∃ Ξ : ℝ → N ≃ₘ⟮I, I⟯ N, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun x : ℝ × N => Ξ x.1 x.2) ∧
      (∀ x, Ξ 0 x = x) ∧ ∀ t, ∀ p ∈ W, Ξ t (q p) = q (Θ t p) := by
  have key : ∀ {Θ : ℝ → E → E}, IsSupportedFamily W Θ → ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun x : ℝ × N => implantOn q W (Θ x.1) x.2 := fun {Θ} h => by
    obtain ⟨h1, -, -, C, hC, hCW, hid⟩ := id h
    exact contMDiff_implantOn hW hq hinj hC hCW h1 hid fun t => h.mapsTo t
  have inv : ∀ {Θ Θ' : ℝ → E → E}, IsSupportedFamily W Θ → (∀ t x, Θ' t (Θ t x) = x) → ∀ t x,
      implantOn q W (Θ' t) (implantOn q W (Θ t) x) = x := fun {Θ Θ'} h h' t x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [implantOn_apply hinj _ hp, implantOn_apply hinj _ (h.mapsTo t hp), h']
    · rw [implantOn_of_notMem _ hx, implantOn_of_notMem _ hx]
  have hslice : ∀ {Θ : ℝ → E → E}, IsSupportedFamily W Θ → ∀ t, ContMDiff I I ∞
      (implantOn q W (Θ t)) := fun h t =>
    (key h).comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨Θ', hΘ', hΘΘ'⟩ := hΘ.exists_inverse
  refine ⟨fun t => ⟨⟨implantOn q W (Θ t), implantOn q W (Θ' t), inv hΘ (fun t x => (hΘΘ' t x).1) t,
    inv hΘ' (fun t x => (hΘΘ' t x).2) t⟩, hslice hΘ t, hslice hΘ' t⟩, key hΘ, fun x => ?_,
    fun t p hp => implantOn_apply hinj _ hp⟩
  have h0 : Θ 0 = fun z => z := funext hΘ.2.1
  exact (congrArg (fun h => implantOn q W h x) h0).trans (implantOn_id hinj x)

/-- **Following a moving piece for a short time.** -/
theorem eventually_exists_diffeotopy_comp_eq {G : ℝ → E → N} {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞ (uncurry G) (univ ×ˢ W))
    (hinj : ∀ t, InjOn (G t) W)
    (hloc : ∀ t, ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (G t) p) (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, ∃ Ξ : ℝ → N ≃ₘ⟮I, I⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun x : ℝ × N => Ξ x.1 x.2) ∧ (∀ x, Ξ 0 x = x) ∧
        ∀ p ∈ K, Ξ 1 ∘ G s₀ =ᶠ[𝓝 p] G s := by
  -- the times and points at which the piece can be read through the piece at time `s₀`
  set S : Set N := G s₀ '' W
  have hS : IsOpen S := isOpen_image_of_isLocalDiffeomorphAt hW (hloc s₀)
  let R : N → E := invFunOn (G s₀) W
  have hR : ContMDiffOn I 𝓘(ℝ, E) ∞ R S := by
    rintro _ ⟨p, hp, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn hW (hinj s₀) hp
      (hloc s₀ p hp)).contMDiffAt.contMDiffWithinAt
  have hRS : ∀ y ∈ S, R y ∈ W ∧ G s₀ (R y) = y := fun y hy => ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hRG : ∀ p ∈ W, R (G s₀ p) = p := fun p hp => (hinj s₀).leftInvOn_invFunOn hp
  have hD : IsOpen ((univ ×ˢ W) ∩ uncurry G ⁻¹' S) :=
    hG.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hW) hS
  obtain ⟨u, v, hu, hv, hs₀u, hKv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := s₀))
    hK hD (by
      rintro ⟨s, p⟩ ⟨rfl, hp⟩
      exact ⟨⟨mem_univ _, hKW hp⟩, mem_image_of_mem _ (hKW hp)⟩)
  have hvW : v ⊆ W := fun p hp => (huv (mk_mem_prod (hs₀u rfl) hp)).1.2
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu s₀ (hs₀u rfl)
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
  -- the piece runs from time `s₀` to time `s`
  let σ : ℝ → ℝ := fun r => s₀ + Real.smoothTransition r * (s - s₀)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hσ0 : σ 0 = s₀ := by simp [σ]
  have hσ1 : σ 1 = s := by simp [σ]
  have hσu : ∀ r, σ r ∈ u := fun r => hδu <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one r)).trans_lt hs
  have hmem : ∀ r, ∀ p ∈ v, G (σ r) p ∈ S := fun r p hp => (huv (mk_mem_prod (hσu r) hp)).2
  let f : ℝ → E → E := fun r p => R (G (σ r) p)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ v) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ fun x : ℝ × E => (σ x.1, x.2) :=
      (contMDiff_iff_contDiff.2 (hσ.comp contDiff_fst)).prodMk
        (contMDiff_iff_contDiff.2 contDiff_snd)
    exact contMDiffOn_iff_contDiffOn.1 (hR.comp (hG.comp h1.contMDiffOn fun x hx =>
      ⟨mem_univ _, hvW hx.2⟩) fun x hx => hmem x.1 x.2 hx.2)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hΘf⟩ := exists_supportedFamily_extending hK hv hKv hf
    (fun p hp => by
      change R (G (σ 0) p) = p
      rw [hσ0, hRG p (hvW hp)]) hW isOpen_empty (by simp)
    (fun r _ p hp p' hp' h => hinj (σ r) (hKW hp) (hKW hp') <| by
      rw [← (hRS _ (hmem r p (hKv hp))).2, ← (hRS _ (hmem r p' (hKv hp'))).2]
      exact congrArg (G s₀) h)
    (fun r _ p hp => by
      obtain ⟨p', hp', he⟩ := hmem r p (hKv hp)
      have h1 : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ R (G (σ r) p) :=
        he ▸ isLocalDiffeomorphAt_invFunOn hW (hinj s₀) hp' (hloc s₀ p' hp')
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f r) p :=
        IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) E (hloc (σ r) p (hKW hp)) h1
      rw [← mfderiv_eq_fderiv]
      exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective)
    (fun r _ p hp => Or.inl (hRS _ (hmem r p (hKv hp))).1)
  obtain ⟨Ξ, hΞ, hΞ0, hΞΘ⟩ := exists_diffeotopy_implant hW (hloc s₀) (hinj s₀) hΘ
  refine ⟨Ξ, hΞ, hΞ0, fun p hp => ?_⟩
  filter_upwards [hΘf.filter_mono (nhds_le_nhdsSet hp), hv.mem_nhds (hKv hp)] with y hy hyv
  change Ξ 1 (G s₀ y) = G s y
  rw [hΞΘ 1 y (hvW hyv), hy, hτ1, ← hσ1]
  exact (hRS _ (hmem 1 y hyv)).2

end Manifold
