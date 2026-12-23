import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Straightening a map near a compact set which it fixes

A diffeomorphism of a vector space which fixes a compact set `K` pointwise and whose derivative
at each point of `K` joins the identity by a segment of invertible maps is isotopic, fixing `K`
and inside any neighbourhood of `K`, to a map which is the identity near `K`.  The segment of maps
is followed near `K` by isotopy extension.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map which fixes a compact set pointwise is straightened near it: some isotopy with support
in a given neighbourhood and fixed on the set composes with it to the identity near the set. -/
theorem exists_straighten_near {f : E → E} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K)
    (hfix : ∀ x ∈ K, f x = x)
    (hsum : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective ((1 - s) • fderiv ℝ f x + s • ContinuousLinearMap.id ℝ E))
    {W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ Φ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ t, ∀ y ∉ C, Φ t y = y) ∧
      (∀ t, ∀ x ∈ K, Φ t x = x) ∧ ∀ᶠ x in 𝓝ˢ K, Φ 1 (f x) = x := by
  let F : ℝ × E → E := fun p => (1 - p.1) • f p.2 + p.1 • p.2
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_snd)
  have hFfix : ∀ s, ∀ x ∈ K, F (s, x) = x := fun s x hx => by
    simp only [F, hfix x hx, sub_smul, one_smul, sub_add_cancel]
  have hFd : ∀ s x, HasFDerivAt (fun y => F (s, y))
      ((1 - s) • fderiv ℝ f x + s • ContinuousLinearMap.id ℝ E) x := fun s x =>
    ((hf.differentiable (by simp) x).hasFDerivAt.fun_const_smul (1 - s)).fun_add
      ((hasFDerivAt_id x).fun_const_smul s)
  -- the track is locally injective, hence injective near `[0, 1] × K`
  let G : ℝ × E → ℝ × E := fun p => (p.1, F p)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF
  have hGinj : InjOn G (Icc (0 : ℝ) 1 ×ˢ K) := fun a ha b hb h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext h₁ (((hFfix a.1 a.2 ha.2).symm.trans h₂).trans (hFfix b.1 b.2 hb.2))
  have hloc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, ∃ U ∈ 𝓝 p, InjOn G U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hd := (hG.differentiable (by simp) (s, x)).hasFDerivAt
    have hker : Injective (fderiv ℝ G (s, x)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hdp := (hF.differentiable (by simp) (s, x)).hasFDerivAt
      rw [(hd.unique (hasFDerivAt_fst.prodMk hdp))] at hv
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero,
        Prod.snd_zero] at h₁ h₂
      have hsl := (hdp.comp x (hasFDerivAt_prodMk_right s x)).unique (hFd s x)
      have : ((1 - s) • fderiv ℝ f x + s • ContinuousLinearMap.id ℝ E) v.2 = 0 := by
        rw [← hsl, ← h₂]
        show fderiv ℝ F (s, x) (0, v.2) = fderiv ℝ F (s, x) v
        rw [← h₁]
      exact Prod.ext h₁ ((injective_iff_map_eq_zero _).1 (hsum x hx s hs) _ this)
    let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ G (s, x)).toLinearMap hker
    have hs' : HasStrictFDerivAt G (L.toContinuousLinearEquiv : ℝ × E →L[ℝ] ℝ × E) (s, x) :=
      (hG.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact ⟨_, (hs'.toOpenPartialHomeomorph G).open_source.mem_nhds
      hs'.mem_toOpenPartialHomeomorph_source, (hs'.toOpenPartialHomeomorph G).injOn⟩
  obtain ⟨U, hU, hKU, hUinj⟩ := hGinj.exists_isOpen_superset (isCompact_Icc.prod hK)
    (fun p _ => hG.continuous.continuousAt) hloc
  obtain ⟨U₁, U₂, -, hU₂, hI, hK₂, hsub⟩ := generalized_tube_lemma isCompact_Icc hK hU hKU
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU₂ hK₂
  -- inside this neighbourhood the maps are immersions keeping the track in `W`
  let V : Set (ℝ × E) := {p | F p ∈ W ∧
    Injective ((1 - p.1) • fderiv ℝ f p.2 + p.1 • ContinuousLinearMap.id ℝ E)}
  have hV : IsOpen V := by
    refine (hW.preimage hF.continuous).inter (ContinuousLinearMap.isOpen_injective.preimage ?_)
    exact ((continuous_const.sub continuous_fst).smul
      ((hf.continuous_fderiv (by simp)).comp continuous_snd)).add
        (continuous_fst.smul continuous_const)
  obtain ⟨V₁, V₂, -, hV₂, hI', hKV, hsub'⟩ := generalized_tube_lemma isCompact_Icc hK hV
    (show Icc (0 : ℝ) 1 ×ˢ K ⊆ V from fun p hp =>
      ⟨by rw [show F p = p.2 from hFfix p.1 p.2 hp.2]; exact hKW hp.2, hsum p.2 hp.2 p.1 hp.1⟩)
  obtain ⟨K₂, hK₂c, hKK₂, hK₂V⟩ := exists_compact_between hK hV₂ hKV
  have hFm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF.contMDiff
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, hC, -, -, hσ1, -, hΦF⟩ :=
    Isotopy.exists_isotopy_of_family (I' := 𝓘(ℝ, E)) (F := F) isOpen_univ
      hFm.contMDiffOn (hK₁.inter_right hK₂c.isClosed) (subset_univ _)
      (fun t ht a ha b hb h => congrArg Prod.snd
        (hUinj (hsub (show (t, a) ∈ U₁ ×ˢ U₂ from ⟨hI ht, hK₁U ha.1⟩))
          (hsub (show (t, b) ∈ U₁ ×ˢ U₂ from ⟨hI ht, hK₁U hb.1⟩)) (Prod.ext rfl h)))
      (fun t ht x hx => by
        rw [mfderiv_eq_fderiv, (hFd t x).fderiv]
        exact (hsub' (show (t, x) ∈ V₁ ×ˢ V₂ from ⟨hI' ht, hK₂V hx.2⟩)).2)
      hW fun t ht x hx => (hsub' (show (t, x) ∈ V₁ ×ˢ V₂ from ⟨hI' ht, hK₂V hx.2⟩)).1
  refine ⟨Φ, hΦ, hΦ', hΦ0, hC, fun t x hx => ?_, ?_⟩
  · have h := hΦF t x ⟨interior_subset (hKK₁ hx), interior_subset (hKK₂ hx)⟩
    rwa [hFfix 0 x hx, hFfix _ x hx] at h
  · refine eventually_nhdsSet_iff_exists.2
      ⟨interior K₁ ∩ interior K₂, isOpen_interior.inter isOpen_interior,
        subset_inter hKK₁ hKK₂, fun x hx => ?_⟩
    have h := hΦF 1 x ⟨interior_subset hx.1, interior_subset hx.2⟩
    simpa [F, hσ1] using h

end HandleCalculus
