/-
Curves with an operator of small index exist for few structures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Estimate
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SmallImage

/-!
# Curves of small index

After a reparametrisation and a translation, a curve near a given curve is a small motion of it.  So
if the index of the linear equation is too small, then the structures that have a holomorphic curve
near the given one are nowhere dense.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.mem_nhds_motion`: near curves are small motions.
* `FarFloer.Taubes.IsTransverseFrame.exists_nhds_nowhereDense`: there are few structures with
  holomorphic curves near a curve of small index.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ}
  {τ : Fin k → v.Domain → ℝ × Space} {E : TangentBundle (𝓡 3) M → M} {N : ℕ}
  {ι : M → EuclideanSpace ℝ (Fin N)} {n : ℤ}

/-- **Curves near a curve are small motions of it**, after a reparametrisation and a translation. -/
theorem IsTransverseFrame.mem_nhds_motion [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x))
    {t : TopologicalSpace {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧
      v.IsCurve α J}}
    (ht : ∀ v, ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∀ δ > (0 : ℝ), {v' | ∃ w φ,
      IsNear ι v.1 w (δ • heightWeight v.1 δ₀) ∧
        IsCarried { v.1 with map := w } v'.1 φ} ∈ @nhds _ t v)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ)
    {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' immersedPart v)
    (hθτ : ∀ i, ∀ w ∈ tsupport θ, τ i ((chartAt ℂ z₀).symm w) = 0)
    (hθv : chartPairing z₀ θ (fun z => normalQuotient α J.1 v e z (1, 0)) ≠ 0) :
    ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∀ δ > 0,
      {v' : {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J} |
        ∃ (c : ℝ) (h : v.Domain → ℂ) (κ : EuclideanSpace ℝ (Fin k)) (φ : v.Domain → v'.1.Domain),
          IsCarried (moved E v (motion α J.1 v e τ h κ)) (v'.1.shift c) φ ∧
            ∀ J' : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
              v'.1.IsCurve α J'.1 →
                IsSmallMotion α J v e X τ E z₀ θ (heightWeight v δ₀) δ J'.1 0 h κ} ∈
          @nhds _ t ⟨v, J.1, J.2, hv.isCurve⟩ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := ht ⟨v, J.1, J.2, hv.isCurve⟩
  obtain ⟨δ₂, hδ₂, h2⟩ := hv.exists_isCarried hα hn hE hι hι1 hι2 hτ hθ hθc hθs hθτ hθv
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ₀ hδ₀ δ hδ => ?_⟩
  obtain ⟨δ', hδ', h3⟩ := h2 δ₀ ⟨hδ₀.1.le, hδ₀.2.trans (min_le_right _ _)⟩ δ hδ
  refine mem_of_superset (h1 δ₀ ⟨hδ₀.1, hδ₀.2.trans (min_le_left _ _)⟩ δ' hδ') ?_
  rintro ⟨v', J₁, hJ₁, hv'⟩ ⟨w, φ, hw, hφ⟩
  obtain ⟨c, h, κ, χ, hh, hκ, hp, hχ⟩ := h3 w hw
  have h4 : T1Space v.Domain := have := hv.isCurve.2.1; inferInstance
  have h5 : T1Space (moved E v (motion α J.1 v e τ h κ)).Domain := h4
  have h6 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w v.interior := hw.contMDiffOn
  have h7 : T1Space (Parametrisation.shift { v with map := w } c).Domain := h4
  have h8 : IsCarried (moved E v (motion α J.1 v e τ h κ)) (v'.shift c) (φ ∘ χ) :=
    hχ.trans (((contMDiff_fst.comp_contMDiffOn h6).add contMDiffOn_const).prodMk
      (contMDiff_snd.comp_contMDiffOn h6)) (hφ.shift c)
  refine ⟨c, h, κ, φ ∘ χ, h8, fun J' hJ' => ⟨hh, hκ, hp, ?_⟩⟩
  rw [zero_smul]
  exact h8.isNearlyHolomorphic hα J'.2 (hJ'.shift c) X

/-- A set is nowhere dense if the interior of its closure is disjoint from a larger set. -/
theorem interior_closure_eq_empty {P : Type*} [TopologicalSpace P] {U D : Set P} (hD : D ⊆ U)
    (h : Disjoint U (interior (closure D))) : interior (closure D) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 (interior_subset hx) _ isOpen_interior hx
  exact h.le_bot ⟨hD hyD, hy⟩

/-- Near a curve with an operator of small index the structures with holomorphic curves are nowhere
dense. -/
theorem IsTransverseFrame.exists_nhds_nowhereDense [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι x))
    {t : TopologicalSpace {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧
      v.IsCurve α J}}
    (ht : ∀ v, ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∀ δ > (0 : ℝ), {v' | ∃ w φ,
      IsNear ι v.1 w (δ • heightWeight v.1 δ₀) ∧
        IsCarried { v.1 with map := w } v'.1 φ} ∈ @nhds _ t v)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ)
    (h0 : ¬ IsOrbitCylinder α v) (hi : HasSurfaceIndex v σ X T n) (hnk : n + k ≤ 0) :
    ∃ N ∈ 𝓝 (J, (⟨v, J.1, J.2, hv.isCurve⟩ :
      {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J})),
      interior (closure (Prod.fst '' {s ∈ N | s.2.1.IsCurve α s.1.1})) = ∅ := by
  obtain ⟨z₀, θ, hθ, hθc, hθs, hθτ, hθv⟩ := hv.exists_chartPairing_ne_zero hα hn hτ h0
  obtain ⟨q, B, Y, hB, hY, hBY, hYs⟩ := hv.exists_fields hα hn h0
  obtain ⟨δ₁, hδ₁, h1⟩ := hv.exists_estimate hα hn hE hτ hi hB hY hBY hYs hθ hθc hθs hθv
  obtain ⟨δ₂, hδ₂, h2⟩ := hv.mem_nhds_motion hα hn hE hι hι1 hι2 ht hτ hθ hθc hθs hθτ hθv
  obtain ⟨d, hd, C, C', C'', ε, δ, P, K, L, U, hC, hε, hCε, hδ, hUo, hJU, hP, h3, -⟩ :=
    h1 (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_left _ _⟩
  set w := heightWeight v (min δ₁ δ₂)
  obtain ⟨W, hW, h5⟩ : ∃ W ∈ 𝓝 (⟨v, J.1, J.2, hv.isCurve⟩ :
      {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J}),
        ∀ s : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} ×
            {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J},
          s ∈ {s ∈ U ×ˢ W | s.2.1.IsCurve α s.1.1} →
            ∃ h κ, IsSmallMotion α J v e X τ E z₀ θ w δ s.1.1 0 h κ :=
    ⟨_, h2 (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_right _ _⟩ δ hδ,
      fun s ⟨⟨_, _, h, κ, _, _, h6⟩, hs⟩ => ⟨h, κ, h6 s.1 hs⟩⟩
  refine ⟨_, prod_mem_nhds (hUo.mem_nhds hJU) hW, ?_⟩
  refine interior_closure_eq_empty (U := U) (image_subset_iff.2 fun s hs => hs.1.1) ?_
  choose! h κ hm using h5
  refine disjoint_interior_closure_image (m := q) (d := d) (by omega) (f := Prod.fst)
    (κ := fun s => P (h s) + K (κ s)) ?_ L hCε
    (R := fun J' J'' x a => ∀ h' h'' κ' κ'',
      IsSmallMotion α J v e X τ E z₀ θ w δ J'.1 0 h' κ' →
        IsSmallMotion α J v e X τ E z₀ θ w δ J''.1 0 h'' κ'' →
          ‖x‖ ≤ C * (a + ‖P (h'' - h') + K (κ'' - κ') + L x‖)) ?_ ?_
  · refine isBounded_iff_forall_norm_le.2 ⟨C'' + ‖K‖ * δ, forall_mem_image.2 fun s hs => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hP _ (hm s hs).isSmallFunction)
      ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm s hs).norm_le (norm_nonneg _))))
  · intro s hs s' hs' x a hR
    refine (hR _ _ _ _ (hm s hs) (hm s' hs')).trans_eq ?_
    rw [map_sub, map_sub, sub_add_sub_comm]
  · intro p hp
    obtain ⟨r, γ, hr, hγ0, hγ, h4⟩ := h3 p hp
    refine ⟨r, γ, hr, hγ0, hγ, fun x hx y hy η hη => (h4 x hx y hy η hη).mono fun J' h5 =>
      h5.mono fun J'' h6 h' h'' κ' κ'' hm' hm'' => ?_⟩
    simpa using h6 h' h'' κ' κ'' 0 le_rfl hm' hm''

end FarFloer.Taubes
