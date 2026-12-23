/-
Bounds on the derivatives of solutions on parts of the strip with exact boundary conditions.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.LocalEnergy

/-!
# Solutions on parts of the strip

Let solutions of Floer's equation be defined on open parts of the strip, with values in a compact set
on which the structures are tamed by an exact form with one constant, and with exact boundary
conditions.  At a given distance from the boundaries of these parts all their derivatives are bounded,
uniformly in the solutions and the parts.

## Main results

* `SeidelSmith.isTamedOn_of_solution`: solutions are tamed on their part of the strip.
* `SeidelSmith.exists_deriv_bound_on_parts`: the bounds.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {T₀ T₁ : Set X}

/-- **Solutions for tame structures are tamed** on their part of the strip. -/
theorem isTamedOn_of_solution (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ J D v)
    (hsq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      J z (v z) (J z (v z) a) = -a) {B C : ℝ}
    (hB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ‖θ (e (v z))‖ ≤ B)
    (hC : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      ‖derivAt e (v z) a‖ ^ 2 ≤ C * taming e θ (J z (v z)) a) :
    IsTamedOn θ B (2 * C) D (e ∘ v) where
  contDiffOn := (hv.contDiffOn_embedding he).of_le (WithTop.coe_le_coe.2 le_top)
  norm_le := hB
  tamed z hz := by
    have hz' : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D := ⟨⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩, hz.2⟩
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z :=
      (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hz.2)
        (Icc_prod_univ_mem_nhds hz.1))).mdifferentiableAt (by simp)
    have hder (ξ : ℝ × ℝ) : fderiv ℝ (e ∘ v) z ξ =
        derivAt e (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z ξ) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp z ((he (v z)).mdifferentiableAt (by simp)) hvd]
      rfl
    have heq := hv.equation z ⟨hz.2, hz.1⟩
    set a := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0)
    set b := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)
    have hb : J z (v z) b = -a := (neg_eq_of_add_eq_zero_right heq).symm
    have ha : J z (v z) a = b := by
      rw [← neg_neg a, ← hb, map_neg, hsq z hz'.1, neg_neg]
    have h1 := hC z hz' a
    have h2 := hC z hz' b
    rw [taming, ha] at h1
    rw [taming, hb, map_neg] at h2
    rw [hder, hder]
    simp only [curl, map_neg, neg_apply, Function.comp_apply] at h1 h2 ⊢
    linarith

/-- The velocity along the part in `D` of an edge that lies in `T` is in the tangent cone of `T`. -/
theorem stripDeriv_mem_tangentConeAt_inter {u : ℝ × ℝ → W} {T : Set W} {D : Set (ℝ × ℝ)} {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hD : IsOpen D) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ ∩ D))
    (hT : ∀ t, (σ, t) ∈ D → u (σ, t) ∈ T) {t : ℝ} (ht : (σ, t) ∈ D) :
    stripDeriv u (0, 1) (σ, t) ∈ tangentConeAt ℝ T (u (σ, t)) := by
  have hmem : ((σ, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hσ, mem_univ _⟩
  have hd : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (σ, t) := by
    rw [← differentiableWithinAt_inter (hD.mem_nhds ht)]
    exact hu.differentiableOn (by norm_num) _ ⟨hmem, ht⟩
  set S : Set ℝ := {t' | (σ, t') ∈ D} with hS
  have hSo : S ∈ 𝓝 t := (hD.preimage (by fun_prop : Continuous fun t' : ℝ => (σ, t'))).mem_nhds ht
  have hc : HasDerivWithinAt (fun t' : ℝ => ((σ, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) S t :=
    (hasDerivWithinAt_const t S σ).prodMk (hasDerivWithinAt_id t S)
  have hcomp := hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hc fun t' _ => mk_mem_prod hσ (mem_univ _)
  have h := hcomp.hasFDerivWithinAt.mapsTo_tangent_cone
    (tangentConeAt_of_mem_nhds (𝕜 := ℝ) hSo ▸ mem_univ (1 : ℝ))
  have hsub : (u ∘ fun t' => (σ, t')) '' S ⊆ T := by
    rintro _ ⟨t', ht', rfl⟩
    exact hT t' ht'
  simpa [stripDeriv] using tangentConeAt_mono hsub h

/-- A tamed map stays tamed when a differential is subtracted from the form. -/
theorem IsTamedOn.sub_fderiv {B B' C : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → W}
    (h : IsTamedOn θ B C D u) (hθ : ContDiff ℝ 1 θ) {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (hB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ‖θ (u z) - fderiv ℝ g (u z)‖ ≤ B') :
    IsTamedOn (fun y => θ y - fderiv ℝ g y) B' C D u :=
  ⟨h.contDiffOn, hB, by rw [curl_sub_fderiv hθ hg]; exact h.tamed⟩

/-- **No bubbles.**  Small squares at a given distance from the boundaries of the parts carry little
energy. -/
theorem exists_small_energy_on_parts {ι : Type*} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hθ : ContDiff ℝ 1 θ) {g₀ g₁ : W → ℝ} (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
    (h₀ : IsPrimitiveOn θ g₀ (e '' T₀)) (h₁ : IsPrimitiveOn θ g₁ (e '' T₁))
    {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hsq : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x),
      J i z x (J i z x a) = -a) {K : Set X} (hK : IsCompact K) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      ‖derivAt e x a‖ ^ 2 ≤ C * taming e θ (J i z x) a)
    {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X} (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i))
    (hvK : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, v i z ∈ K) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r > 0, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D i → ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v i) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  have hbd (f : W → W →L[ℝ] ℝ) (hf : Continuous f) : ∃ B, ∀ x ∈ K, ‖f (e x)‖ ≤ B :=
    hK.exists_bound_of_continuousOn (hf.comp he.continuous).continuousOn
  obtain ⟨B, hB⟩ := hbd θ hθ.continuous
  obtain ⟨B₀, hB₀⟩ := hbd _ (hθ.continuous.sub (hg₀.continuous_fderiv two_ne_zero))
  obtain ⟨B₁, hB₁⟩ := hbd _ (hθ.continuous.sub (hg₁.continuous_fderiv two_ne_zero))
  obtain ⟨r, hr, hmain⟩ := IsTamedOn.exists_small_energy (W := W) (B := max 1 (max B₀ B₁))
    (C := 2 * C) (lt_max_of_lt_left one_pos) (by positivity) hη hδ
  refine ⟨r, hr, fun i => ?_⟩
  have hK' {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D i) : v i z ∈ K := hvK i z ⟨hz.2, hz.1⟩
  have ht := isTamedOn_of_solution he (hv i) (fun z hz a => hsq i z hz _ a)
    (fun z hz => hB _ (hK' hz)) fun z hz a => hC i z hz.1 _ (hK' hz) a
  have hedge {σ : ℝ} {T : Set X} {g : W → ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
      (hT : ∀ t, (σ, t) ∈ D i → v i (σ, t) ∈ T) (hg : IsPrimitiveOn θ g (e '' T)) (t : ℝ)
      (htD : (σ, t) ∈ D i) : (θ (e (v i (σ, t))) - fderiv ℝ g (e (v i (σ, t))))
        (stripDeriv (e ∘ v i) (0, 1) (σ, t)) = 0 := by
    rw [sub_apply, sub_eq_zero]
    exact hg _ (mem_image_of_mem e (hT t htD)) _ (stripDeriv_mem_tangentConeAt_inter hσ (hv i).isOpen
      ht.contDiffOn (fun t' h' => mem_image_of_mem e (hT t' h')) htD)
  exact hmain (hv i).isOpen (hθ.sub (hg₀.fderiv_right (by norm_num)))
    (hθ.sub (hg₁.fderiv_right (by norm_num)))
    (ht.sub_fderiv hθ hg₀ fun z hz => (hB₀ _ (hK' hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    (ht.sub_fderiv hθ hg₁ fun z hz => (hB₁ _ (hK' hz)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    (hedge (by simp) (hv i).edge_zero h₀) (hedge (by simp) (hv i).edge_one h₁)

/-- **Bounds on all derivatives** at a given distance from the boundaries of the parts. -/
theorem exists_deriv_bound_on_parts [FiniteDimensional ℝ E] {ι : Type*}
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hθ : ContDiff ℝ 1 θ) {g₀ g₁ : W → ℝ}
    (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁) (h₀ : IsPrimitiveOn θ g₀ (e '' T₀))
    (h₁ : IsPrimitiveOn θ g₁ (e '' T₁))
    {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsStructureFamily T₀ T₁ J) {K : Set X} (hK : IsCompact K) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      ‖derivAt e x a‖ ^ 2 ≤ C * taming e θ (J i z x) a)
    {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X} (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i))
    (hvK : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, v i z ∈ K) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ A : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D i →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ A := by
  set D' : ι → Set (ℝ × ℝ) := fun i => interior {z | closedBall z (r / 2) ⊆ D i}
  have hsub (i : ι) : D' i ⊆ D i := fun z hz => interior_subset hz (mem_closedBall_self (by linarith))
  have hv' (i : ι) : IsStripSolution T₀ T₁ (J i) (D' i) (v i) :=
    ⟨isOpen_interior, (hv i).contMDiffOn.mono (inter_subset_inter_left _ (hsub i)),
      fun z hz => (hv i).equation z ⟨hsub i hz.1, hz.2⟩, fun t ht => (hv i).edge_zero t (hsub i ht),
      fun t ht => (hv i).edge_one t (hsub i ht)⟩
  obtain ⟨A, hA⟩ := exists_deriv_bound_of_small_energy hT hJ hv' hK
    (fun i z hz => hvK i z ⟨hsub i hz.1, hz.2⟩) (fun η hη => by
      obtain ⟨r₀, hr₀, h⟩ := exists_small_energy_on_parts hT.contMDiff hθ hg₀ hg₁ h₀ h₁ hJ.sq_apply hK
        hC0 hC hv hvK hη (half_pos hr)
      refine ⟨r₀, hr₀, fun i z hz s hs hD => ?_⟩
      rcases lt_or_ge s 0 with hs0 | hs0
      · simp [closedBall_eq_empty.2 hs0]
      · exact h i z hz (interior_subset (hD (mem_closedBall_self hs0))) s hs) (r := r / 4)
      (by positivity) k
  refine ⟨A, fun i z hz hD => hA i z hz fun w hw => mem_interior.2 ⟨ball z (r / 2),
    fun p hp => (closedBall_subset_closedBall' (by linarith [mem_ball.1 hp])).trans hD,
    isOpen_ball, closedBall_subset_ball (by linarith) hw⟩⟩

end SeidelSmith
