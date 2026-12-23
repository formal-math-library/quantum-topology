/-
Diffeomorphisms of a surface that keep two crossing curves.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.Stab.Splitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.AxisGerms
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.BP.FingerEnd

/-!
# Diffeomorphisms that keep two crossing curves

A diffeomorphism of a surface that keeps two curves and their only crossing is isotopic, along
diffeomorphisms that keep both curves, to one that is the identity or a half turn near the crossing.
Then it can be made standard near the arcs between the crossings as well.

## Main results

* `FurtherProofs.FloerNaturality.exists_turn_near_crossing`: near the crossing.
* `FurtherProofs.FloerNaturality.exists_turn_near_edge`: near an arc.

Route: read the diffeomorphism in discs along the curves and apply the theorems on germs.
-/

noncomputable section

open Set Function Filter Metric FloerAnalysis
open FloerAnalysis.BP (IsDisc)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

/-- One disc read in another. -/
private theorem exists_reading {ψ ψ' : ℂ → M} {O O' : Set ℂ} (hψ : IsDisc ψ O)
    (hψ' : IsDisc ψ' O') :
    ∃ φ : ℂ → ℂ, IsDisc φ (O ∩ ψ ⁻¹' (ψ' '' O')) ∧
      ∀ z ∈ O ∩ ψ ⁻¹' (ψ' '' O'), φ z ∈ O' ∧ ψ' (φ z) = ψ z := by
  have hU : IsOpen (O ∩ ψ ⁻¹' (ψ' '' O')) := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage
    hψ.isOpen (hψ'.isOpen_image hψ'.isOpen le_rfl)
  have hmem : ∀ z ∈ O ∩ ψ ⁻¹' (ψ' '' O'), invFunOn ψ' O' (ψ z) ∈ O' := fun z hz =>
    invFunOn_mem hz.2
  have heq : ∀ z ∈ O ∩ ψ ⁻¹' (ψ' '' O'), ψ' (invFunOn ψ' O' (ψ z)) = ψ z := fun z hz =>
    invFunOn_eq hz.2
  have hs : ∀ z ∈ O ∩ ψ ⁻¹' (ψ' '' O'), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z => invFunOn ψ' O' (ψ z)) z := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hz.2
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn ψ' O') (ψ z) := hyz ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn hψ'.isOpen hψ'.injOn hy
        (hψ'.isLocalDiffeomorphAt hy)).contMDiffAt
    exact h.comp z (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hz.1))
  refine ⟨_, ⟨hU, fun z hz => (hs z hz).contMDiffWithinAt, fun a ha b hb h => hψ.injOn ha.1 hb.1
    (by rw [← heq a ha, ← heq b hb, h]), fun z hz => ?_⟩, fun z hz => ⟨hmem z hz, heq z hz⟩⟩
  have hd := (hs z hz).mdifferentiableAt (n := ∞) (by simp)
  have h1 : (ψ' ∘ fun z => invFunOn ψ' O' (ψ z)) =ᶠ[𝓝 z] ψ := by
    filter_upwards [hU.mem_nhds hz] with y hy using heq y hy
  have h2 := h1.mfderiv_eq.symm.trans (mfderiv_comp z (hψ'.mdifferentiableAt (hmem z hz)) hd)
  have h3 := (congrArg ContinuousLinearMap.det h2).trans (BP.det_comp _ _)
  exact pos_of_mul_pos_right (h3 ▸ hψ.det_pos z hz.1) (hψ'.det_pos _ (hmem z hz)).le

variable [T2Space M]

/-- **A diffeomorphism that keeps two crossing curves** is isotopic, keeping both, to one that is
the identity or the half turn near the crossing. -/
theorem exists_turn_near_crossing {ψ : ℂ → M} {O : Set ℂ} (hψ : IsDisc ψ O) (h0 : (0 : ℂ) ∈ O)
    {C E : Set M} (hC : ∀ z ∈ O, ψ z ∈ C ↔ z.im = 0) (hE : ∀ z ∈ O, ψ z ∈ E ↔ z.re = 0)
    (hCE : C ∩ E ⊆ {ψ 0}) (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M)
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    (hfC : ∀ x, f x ∈ C ↔ x ∈ C) (hfE : ∀ x, f x ∈ E ↔ x ∈ E) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' O)ᶜ,
      (∀ x, A.map 1 x ∈ C ↔ x ∈ C) ∧ (∀ x, A.map 1 x ∈ E ↔ x ∈ E) ∧
        ∀ᶠ z in 𝓝 0, A.map 1 (f (ψ z)) = ψ (σ * z) := by
  have hf0 : f (ψ 0) = ψ 0 := hCE ⟨(hfC _).2 ((hC 0 h0).2 rfl), (hfE _).2 ((hE 0 h0).2 rfl)⟩
  obtain ⟨φ, hφ, hφv⟩ := exists_reading (hψ.comp_diffeomorph' f hf) hψ
  set W := O ∩ (f ∘ ψ) ⁻¹' (ψ '' O)
  have h0W : (0 : ℂ) ∈ W := ⟨h0, 0, h0, hf0.symm⟩
  obtain ⟨σ, hσ, Θ, hΘ, hΘi, hΘr, hev⟩ := exists_supportedFamily_turn hφ.isOpen h0W
    (contMDiffOn_iff_contDiffOn.1 hφ.contMDiffOn)
    (fun y hy => by
      rw [← hC _ (hφv y hy).1, (hφv y hy).2]
      exact (hfC _).trans (hC y hy.1))
    (fun y hy => by
      rw [← hE _ (hφv y hy).1, (hφv y hy).2]
      exact (hfE _).trans (hE y hy.1))
    (by rw [← mfderiv_eq_fderiv]; exact hφ.det_pos 0 h0W) hψ.isOpen h0
  obtain ⟨A, hA⟩ := hψ.exists_ambientIsotopy le_rfl hΘ
  have hkeep : ∀ K : Set M, (∀ z ∈ O, ψ (Θ 1 z) ∈ K ↔ ψ z ∈ K) → ∀ x, A.map 1 x ∈ K ↔ x ∈ K := by
    intro K hK x
    by_cases hx : x ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hA 1 z hz]
      exact hK z hz
    · rw [A.map_eq_self 1 x hx]
  have hinv : ∀ K : Set M, (∀ z ∈ O, ψ (Θ 1 z) ∈ K ↔ ψ z ∈ K) →
      ∀ x, A.inv.map 1 x ∈ K ↔ x ∈ K := fun K hK x => by
    have h := hkeep K hK ((A.map 1).symm x)
    rw [(A.map 1).apply_symm_apply] at h
    exact h.symm
  refine ⟨σ, hσ, A.inv, hinv C fun z hz => ?_, hinv E fun z hz => ?_, ?_⟩
  · rw [hC _ (hΘ.mapsTo 1 hz), hC z hz, hΘi]
  · rw [hE _ (hΘ.mapsTo 1 hz), hE z hz, hΘr]
  · have hσσ : ∀ z : ℂ, σ * (σ * z) = z := fun z => by rcases hσ with rfl | rfl <;> ring
    have ht : Tendsto (fun z : ℂ => σ * z) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero σ)
    filter_upwards [ht.eventually hev, hφ.isOpen.mem_nhds h0W, ht (hψ.isOpen.mem_nhds h0)]
      with z hz hzW hzO
    rw [hσσ] at hz
    have h1 : f (ψ z) = A.map 1 (ψ (σ * z)) := by
      rw [hA 1 _ hzO, hz]
      exact (hφv z hzW).2.symm
    rw [h1, A.inv_map]

/-- **A diffeomorphism that carries one interval to another**, in the standard way near the ends,
is isotopic to one that carries a neighbourhood of the interval in the standard way. -/
theorem exists_turn_near_edge {ψ ψ' : ℂ → M} {O : Set ℂ} (hψ : IsDisc ψ O) (hψ' : IsDisc ψ' O)
    {a b ε : ℝ} (hab : a < b) (hO : ∀ x ∈ Ioo a b, (x : ℂ) ∈ O)
    (f : M ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M)
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    (hreal : ∀ x ∈ Ioo a b, ∃ y ∈ Ioo a b, f (ψ x) = ψ' y) (hε : 0 < ε)
    (hends : ∀ z ∈ O, dist z a < ε ∨ dist z b < ε → f (ψ z) = ψ' z) :
    ∃ K, IsCompact K ∧ K ⊆ O ∩ {z | z.re ∈ Ioo a b} ∧
      ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ' '' K)ᶜ,
        ∀ x ∈ Ioo a b, ∀ᶠ z in 𝓝 (x : ℂ), A.map 1 (f (ψ z)) = ψ' z := by
  obtain ⟨φ, hφ, hφv⟩ := exists_reading (hψ.comp_diffeomorph' f hf) hψ'
  set W := O ∩ (f ∘ ψ) ⁻¹' (ψ' '' O)
  have hxW : ∀ x ∈ Ioo a b, (x : ℂ) ∈ W := fun x hx =>
    let ⟨y, hy, h⟩ := hreal x hx
    ⟨hO x hx, y, hO y hy, h.symm⟩
  obtain ⟨Θ, hΘ, hev⟩ := exists_supportedFamily_edge hab hφ.isOpen hxW
    (contMDiffOn_iff_contDiffOn.1 hφ.contMDiffOn) hφ.injOn
    (fun x hx => by
      obtain ⟨y, hy, h⟩ := hreal x hx
      rw [hψ'.injOn (hφv x (hxW x hx)).1 (hO y hy) ((hφv x (hxW x hx)).2.trans h),
        Complex.ofReal_im])
    (fun x hx => by rw [← mfderiv_eq_fderiv]; exact hφ.det_pos x (hxW x hx)) hε
    (fun y hy h => hψ'.injOn (hφv y hy).1 hy.1 ((hφv y hy).2.trans (hends y hy.1 h)))
    hψ'.isOpen hO
  obtain ⟨K, hK, hKO, hid⟩ := hΘ.2.2.2
  obtain ⟨A, hA⟩ := hψ'.exists_ambientIsotopy (hKO.trans inter_subset_left)
    (Θ := Θ) ⟨hΘ.1, hΘ.2.1, hΘ.2.2.1, K, hK, subset_rfl, hid⟩
  refine ⟨K, hK, hKO, A.inv, fun x hx => ?_⟩
  filter_upwards [hev x hx, hφ.isOpen.mem_nhds (hxW x hx)] with z hz hzW
  have h1 : f (ψ z) = A.map 1 (ψ' z) := by
    rw [hA 1 z hzW.1, hz]
    exact (hφv z hzW).2.symm
  rw [h1, A.inv_map]

end FurtherProofs.FloerNaturality

end
