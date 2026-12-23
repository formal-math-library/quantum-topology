/-
The densities of solutions over moving surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter

/-!
# The Dirichlet density over moving surfaces

Let the symmetric products of surfaces near a given one be identified, and let paths of almost
complex structures tend to a nearly symmetric one. Where a map solves the equation of one of these
paths and has distinct points on its surface, its area density there is not negative and bounds the
Dirichlet density, with one constant near the given surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_eventually_sq_norm_fderiv_le`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  FloerAnalysis SymmetricProductSpace

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}

/-- The area density on the surface of the parameter `t` is that of tangent vectors of the fixed
surface, which the identification carries to the derivatives of the map. -/
theorem exists_areaDensity_eq (hF : IsTrivialisedFamily h Φ g g' U a₀ W) {t : E} (ht : t ∈ U)
    {f : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z) (hn : (points (Φ t (f z))).Nodup) :
    ∃ (p : Fin d → S) (v w : Fin d → ℂ), Injective p ∧ tupleMap h Φ t p = f z ∧
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p v = planeDeriv f z 1 ∧
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p w = planeDeriv f z Complex.I ∧
      areaDensity (g' t) (Φ t ∘ f) z = ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨q, hq⟩ := mk_surjective (Φ t (f z))
  have hinj : Injective q := nodup_points_mk.1 (hq ▸ hn)
  obtain ⟨p, rfl⟩ : ∃ p : Fin d → S, (fun k => h t (p k)) = q :=
    ⟨fun k => (h t).symm (q k), funext fun k => (h t).apply_symm_apply _⟩
  obtain ⟨v', w', hl⟩ := exists_isVectorLift (u := Φ t ∘ f) hq hinj
  have hs : ∀ k (ξ : ℂ), ∃ η : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) η) = ξ :=
    fun k ξ => ((h t).mfderivToContinuousLinearEquiv (by simp) (p k)).surjective ξ
  choose v hv using fun k => hs k (v' k)
  choose w hw using fun k => hs k (w' k)
  have hp : tupleMap h Φ t p = f z := by
    rw [tupleMap, hq, Diffeomorph.symm_apply_apply]
  have hd : ∀ (ξ : ℂ) (a a' : Fin d → ℂ),
      (∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (a k)) = a' k) →
      mkDeriv (fun k => h t (p k)) a' = planeDeriv (Φ t ∘ f) z ξ →
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p a = planeDeriv f z ξ := by
    intro ξ a a' ha h'
    have key := mfderiv_apply_tupleMap (h := h) (Φ := Φ) t p a
    rw [hp] at key
    refine mfderiv_injective (Φ t) (f z) (key.trans ((congrArg _ (funext ha)).trans (h'.trans ?_)))
    exact DFunLike.congr_fun (mfderiv_comp z ((Φ t).mdifferentiable (by simp) _) hf) ξ
  refine ⟨p, v, w, fun i j hij => hinj (congrArg (h t) hij), hp, hd _ _ _ hv hl.2.2.1,
    hd _ _ _ hw hl.2.2.2, (areaDensity_eq_of_lift hl).trans (Finset.sum_congr rfl fun k _ => ?_)⟩
  rw [← hv, ← hw]
  exact hF.area_eq t ht (p k) (v k) (w k)

/-- Tangent vectors that solve the equation of a path equal to the pulled back complex structure on
`V` have non-negative area, which bounds their squares. -/
theorem sum_sq_le_of_apply_eq (hF : IsTrivialisedFamily h Φ g g' U a₀ W) {t : E} (ht : t ∈ U)
    (hWV : W ⊆ V) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hsq : ∀ (p : Fin d → S) (v w : Fin d → ℂ),
      (∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (w k)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) (p k) (v k))) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C₁ * ∑ k, g.inner (p k) (Complex.I * v k) (w k))
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, mkDeriv p w = J s (SymmetricProductSpace.mk p) (mkDeriv p v) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C₂ * ∑ k, g.inner (p k) (Complex.I * v k) (w k))
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin d → S} {v w : Fin d → ℂ} (hp : Injective p)
    {x : SymmetricProductSpace S d} (hx : tupleMap h Φ t p = x) {a b : Fin d → ℂ}
    (hv : mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p v = a)
    (hw : mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p w = b) (hab : b = J s x a) :
    0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        (C₁ + C₂) * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hsum : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
  have key : ∀ C > 0, C ≤ C₁ + C₂ →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) →
      0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (w k) ∧
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          (C₁ + C₂) * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := fun C hC hCC hle => by
    have h0 := nonneg_of_mul_nonneg_right (hsum.trans hle) hC
    exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right hCC h0)⟩
  by_cases hV : x ∈ V
  · refine key C₁ hC₁ (le_add_of_nonneg_right hC₂.le) (hsq p v w
      (eq_I_mul_of_mfderiv_tupleMap (Φ := Φ) hp (s := s) ?_))
    rw [hw, hv, hx, hab, hJV s hs _ hV]
  · have hpx : SymmetricProductSpace.mk p = x := by
      rw [← comparisonMap_tupleMap (h := h) (Φ := Φ) t p, hx]
      exact hF.comparisonMap_of_notMem ht fun hW => hV (hWV hW)
    have hpW : SymmetricProductSpace.mk p ∉ W := fun hW => hV (hpx ▸ hWV hW)
    rw [hF.mfderiv_tupleMap_of_notMem ht hpW] at hv hw
    exact key C₂ hC₂ (le_add_of_nonneg_left hC₁.le)
      (htame s hs p (hpx ▸ hV) v w (by rw [hw, hv, hpx, hab]))

/-- **The Dirichlet density over moving surfaces.** Near the base parameter one constant bounds the
squared derivative of the solutions, in a normed space, by their area density on the surface of the
parameter, which is not negative. -/
theorem exists_eventually_sq_norm_fderiv_le [CompactSpace S]
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) (hWV : W ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : SymmetricProductSpace S d → F}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ (u : ℝ × ℝ → SymmetricProductSpace S d) (w : ℂ),
      w.re ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u (Complex.equivRealProdCLM w) →
      (points (Φ (τ i) (u (Complex.equivRealProdCLM w)))).Nodup →
      (show Fin d → ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u (Complex.equivRealProdCLM w) (1, 0)) +
        (show Fin d → ℂ from K i w.re (u (Complex.equivRealProdCLM w))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u (Complex.equivRealProdCLM w) (0, 1))) = 0 →
      0 ≤ areaDensity (g' (τ i)) ((Φ (τ i) ∘ u) ∘ Complex.equivRealProdCLM) w ∧
        ‖fderiv ℝ (e ∘ u) (Complex.equivRealProdCLM w)‖ ^ 2 ≤
          C * areaDensity (g' (τ i)) ((Φ (τ i) ∘ u) ∘ Complex.equivRealProdCLM) w := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨Ce, hCe0, hCe⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eventually_path_sum_sq_le (g := g) hV hdiag hJ₀
  refine ⟨2 * Ce * CG * (C₁ + C₂), by positivity, ?_⟩
  filter_upwards [hτ.eventually hCG, hτ.eventually hC₁,
    (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually hC₂,
    hτ.eventually (hF.isOpen_params.mem_nhds hF.base_mem), hKV, hKac] with i hG hsq htame ht hJV hac
    u w hw hu hn heq
  set z := Complex.equivRealProdCLM w with hz
  have h1 : Complex.equivRealProdCLM (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp
  have hI : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  have hd1 : planeDeriv (u ∘ Complex.equivRealProdCLM) w 1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u z (1, 0) :=
    (mfderiv_comp_equivRealProd_apply hu 1).trans (by rw [h1])
  have hdI : planeDeriv (u ∘ Complex.equivRealProdCLM) w Complex.I =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) u z (0, 1) :=
    (mfderiv_comp_equivRealProd_apply hu Complex.I).trans (by rw [hI])
  obtain ⟨p, v, v', hp, hpx, hv, hv', harea⟩ := exists_areaDensity_eq hF ht
    (f := u ∘ Complex.equivRealProdCLM) (z := w)
    (hu.comp w Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt) hn
  have hab : planeDeriv (u ∘ Complex.equivRealProdCLM) w Complex.I =
      (show Fin d → ℂ from K i w.re (u z) (planeDeriv (u ∘ Complex.equivRealProdCLM) w 1)) := by
    rw [hd1, hdI]
    exact eq_apply_of_add_apply_eq_zero (F := Fin d → ℂ) (K i w.re (u z)) (hac.1 _ hw _) heq
  obtain ⟨h0, hle⟩ := sum_sq_le_of_apply_eq hF ht hWV hC₁0 hC₂0 hsq htame hJV hw hp hpx hv hv' hab
  refine ⟨h0.trans_eq harea.symm, ?_⟩
  have hder : ∀ (ζ : ℂ) (a : Fin d → ℂ), mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ)
        (tupleMap h Φ (τ i)) p a = planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ →
      ‖fderiv ℝ (e ∘ u) z (Complex.equivRealProdCLM ζ)‖ ^ 2 ≤
        Ce * (CG * ∑ k, g.inner (p k) (a k) (a k)) := fun ζ a ha => by
    have h2 : G.inner (u z) (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ)
        (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ) ≤
          CG * ∑ k, g.inner (p k) (a k) (a k) := by
      rw [← ha, ← show tupleMap h Φ (τ i) p = u z from hpx]
      exact hG p a
    refine le_trans (le_of_eq_of_le ?_ (hCe (u z) (mem_univ _)
      (planeDeriv (u ∘ Complex.equivRealProdCLM) w ζ))) (mul_le_mul_of_nonneg_left h2 hCe0)
    congr 2
    rw [← mfderiv_eq_fderiv, mfderiv_comp z ((he _).mdifferentiableAt (by simp)) hu]
    exact congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) e (u z))
      (mfderiv_comp_equivRealProd_apply hu ζ).symm
  have h2 := hder 1 v hv
  have h3 := hder Complex.I v' hv'
  rw [h1] at h2
  rw [hI] at h3
  rw [Finset.sum_add_distrib] at hle
  refine (sq_norm_le_two_mul _).trans ?_
  rw [show areaDensity (g' (τ i)) ((Φ (τ i) ∘ u) ∘ Complex.equivRealProdCLM) w = _ from harea]
  calc 2 * (‖fderiv ℝ (e ∘ u) z (1, 0)‖ ^ 2 + ‖fderiv ℝ (e ∘ u) z (0, 1)‖ ^ 2)
      ≤ 2 * Ce * CG * (∑ k, g.inner (p k) (v k) (v k) + ∑ k, g.inner (p k) (v' k) (v' k)) := by
        linarith
    _ ≤ _ := by
        rw [mul_assoc (2 * Ce * CG)]
        exact mul_le_mul_of_nonneg_left hle (by positivity)

end FurtherProofs.FloerNaturality

end
