/-
Strips with one pole at the end of a long neck give a bound for the mean of the Hamiltonian.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckMean
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCompact

/-!
# Poles at the end of long necks

Let a solution with a small term run along a neck to a pole, where the flow of the Hamiltonian field
makes the term disappear.  Before the pole the strip is near a point from which strips with a pole
come.  If all these points are zeros of the field, then the mean of the Hamiltonian over the first
segment bounds its value at one of them.

## Main results

* `SeidelSmith.exists_forall_pole_neck`: **the mean of the Hamiltonian** bounds its value at a point
  from which a pole comes.
-/

open Set Filter Function HeegaardFloer EmbeddedKahler FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {F : ℝ → X → X}
  {W G : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {e : X → W} {h : X → ℝ} {V : Set X}

/-- **A pole at the end of a long neck.**  The mean of the Hamiltonian over a short first segment
bounds its value at one of the points from which the strips with a pole come, up to `δ`.  The second
one of the parameters `a` is the place of the pole, and the length of the neck is the same for all
parameters near `a`. -/
theorem exists_forall_pole_neck (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hh : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ h)
    (hY : ∀ x (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      symplecticForm (derivAt e x (Y x)) (derivAt e x a) = derivAt h x a)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    (hF0 : ∀ x, F 0 x = x) (hFadd : ∀ a b x, F (a + b) x = F a (F b x))
    (hFY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun b => F b x) a (1 : ℝ) = Y (F a x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    {B : Set X} {k : W → ℝ} {c δ : ℝ}
    (hk : IsSquarePrimitive k (e '' (V ∩ B)) c) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ →
      ∀ {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {B' : Set X},
      IsConfinedPair (F (-σ) '' V) V K e θ gα gβ B' →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
        0 < taming e θ (K s x) a) →
      ∀ {ℓ : W →L[ℂ] G} {ρ R A : ℝ} {a : ℝ × ℝ}, 0 < ρ → a.2 ∈ Ioo (0 : ℝ) 1 →
      ∀ {D : Set ((ℝ × ℝ) × W × G)} {Q : Set X}, IsClosed D → (∀ q ∈ Q, Y q = 0) →
      (∀ r b w, IsPoleStrip (F (-σ) '' V) V K e ℓ ρ R A univ a.2 r b w → (a, r, b) ∈ D →
        ∀ q ∈ F (-σ) '' V ∩ V, (∀ ε > 0, ∃ T, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T),
          dist (e (w z)) (e q) < ε) → q ∈ Q) →
      ∃ T₀ > 0, ∀ᶠ a' in 𝓝 a, ∀ {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {κ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {T : ℝ},
        IsTermSolution V V J Y κ U v → S + T₀ ≤ T → timeRect 0 (T - 1) ⊆ U →
        (∀ z ∈ timeRect 0 (T - 1), v z ∈ B) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 (T - 1), |h (v z)| ≤ c ∧ |deriv χ z.1| ≤ c ∧
          ‖derivAt e (v z) (Y (v z))‖ ≤ c ∧
          |fderiv ℝ κ z (1, 0)| ≤ c * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c * σ ∧
          ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v z),
            ‖derivAt e (v z) (J z (v z) a)‖ ≤ c * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
              c * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici S, κ z = σ * χ z.1) →
        ∀ {I : Set ℝ} {r : W} {b : G}, Icc (-T₀) T₀ ⊆ I → (a', r, b) ∈ D →
        IsPoleStrip (F (-σ) '' V) V K e ℓ ρ R A I a'.2 r b
          (fun z => F (-(σ * χ z.1)) (v (z.1, z.2 + T))) →
        ∫ s in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 T (1, 0) (s, 0)‖ ^ 2 ≤ κ₀ →
        ∃ q ∈ Q, h q ≤ (∫ s in (0 : ℝ)..1, deriv χ s * h (v (s, 0))) + δ := by
  obtain ⟨κ₀, hκ₀, hmean⟩ := exists_forall_le_mean he hh hY hF hF0 hFadd hFY hχ hχ0 hχ1 hk hc hδ
  refine ⟨κ₀, hκ₀, fun σ hσ S hS hSσ K θ gα gβ B' hconf htame ℓ ρ R A a hρ ha D Q hD hQY hQ => ?_⟩
  obtain ⟨C₂, hC₂⟩ := exists_deriv_bound_off_pole (ℓ := ℓ) (ρ := ρ) (R := R) (A := A) hconf htame
    (δ := 1 / 2) (by norm_num) 2
  obtain ⟨η, hη, hslice⟩ := hmean σ hσ S hS hSσ hconf.isClosedEmbedding hconf.injective_mfderiv
    (P := Q ∩ (F (-σ) '' V ∩ V)) (hconf.finite_inter.subset inter_subset_right)
    (fun q hq => hQY q hq.1) C₂
  obtain ⟨T₁, hT₁⟩ := exists_slice_near hconf htame hρ ha hD (Q := Q ∩ (F (-σ) '' V ∩ V))
    (fun r b w hw hrb q hq hlim => ⟨hQ r b w hw hrb q hq hlim, hq⟩) 2 hη
  refine ⟨max T₁ 0 + 1, by positivity, hT₁.mono fun a' hT₁ {J κ U v T} hv hT hTU hvB hbd hκ I r b hI
    hrb hw h0 => ?_⟩
  have hT₁' : T₁ ≤ max T₁ 0 := le_max_left _ _
  have hI' : Icc (-(T₁ + 1)) (T₁ + 1) ⊆ I :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hI
  obtain ⟨s, hs, q, hq, hnear⟩ := hT₁ I r b _ hw hrb
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hI')
  have hs0 : 0 < s + T := by linarith [hs.1]
  have hsT : s + T ≤ T - 1 := by linarith [hs.2]
  have hrect : timeRect 0 (s + T) ⊆ timeRect 0 (T - 1) :=
    prod_mono_right (Icc_subset_Icc_right hsT)
  have hsI {t : ℝ} (ht : |t - s| ≤ 1 / 2) : t ∈ I := hI' (by
    have := abs_le.1 ht
    constructor <;> linarith [hs.1, hs.2])
  refine ⟨q, hq.1, hslice hv hs0 (hrect.trans hTU) (fun z hz => hvB z (hrect hz))
    (fun z hz => hbd z ⟨hz.1, Icc_subset_Icc_right hsT hz.2⟩) hκ (by linarith [hs.2]) h0
    (fun _ => rfl) (fun t ht => ?_) (fun t ht => ?_) q hq hnear⟩
  · have h1 : (t, s) ∈ univ ×ˢ I \ {(a'.2, 0)} := ⟨⟨mem_univ _, hsI (by norm_num)⟩, fun h => by
      have h2 : s = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      linarith [hs.2]⟩
    have h2 := (hw.isStripSolution.contMDiffOn (t, s) ⟨h1, ht, mem_univ _⟩).mono_of_mem_nhdsWithin
      (inter_comm _ _ ▸ inter_mem_nhdsWithin _ (hw.isStripSolution.isOpen.mem_nhds h1))
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 ((he _).comp_contMDiffWithinAt (t, s) h2)).of_le
      (WithTop.coe_le_coe.2 le_top)
  · refine hC₂ _ _ _ _ _ hw (t, s) ⟨ht, mem_univ _⟩
      (fun r hr => hsI (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : 2 < |s - 0| := by rw [sub_zero]; exact lt_abs.2 (Or.inr (by linarith [hs.2]))
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

end SeidelSmith
