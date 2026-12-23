/-
Tangent spaces and phases of bundles of spheres over arcs at their poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BundleTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionLinks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcPole

/-!
# Bundles of spheres over arcs at their poles

## Main results

* `SymplecticKhovanov.IsArcFamily.isBundleAt`: the tangent vectors.
* `SymplecticKhovanov.exists_phase_arcPole`: the squared phase is nearly that of the base,
  multiplied by a constant.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

section General

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {P : V → Matrix (Fin 2) (Fin 2) ℂ} {a e q : ℝ × ℝ → ℂ}
  {Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E} {B : Set V} {K : Set E} {s : ℝ} {Q : V}

/-- Over the tangent vectors of the base there are tangent vectors of the bundle. -/
theorem exists_fderiv_mem_tangent_arcSphere (hP : ContDiff ℂ ω P) (ha : ContDiff ℝ ∞ a)
    (he : ContDiff ℝ ∞ e) (hq : ContDiff ℝ ∞ q) (hΨ : ContDiff ℂ ω Ψ)
    {v : EuclideanSpace ℝ (Fin 3)} (h : ∀ Q ∈ B, Ψ (Q, arcSphere P a e q s (Q, v)) ∈ K)
    {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : arcSphere P a e q s (Q, v) = m) {w : V}
    (hw : w ∈ tangent B Q) : ∃ w', fderiv ℂ Ψ (Q, m) (w, w') ∈ tangent K (Ψ (Q, m)) := by
  subst hm
  exact exists_fderiv_mem_tangent (M := fun Q => arcSphere P a e q s (Q, v))
    (hΨ.differentiable (by simp) _) (((contDiff_arcSphere ((hP.of_le le_top).restrict_scalars ℝ) ha
      he hq).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
        (by simp) Q) h hw

/-- The vertical tangent vectors of the bundle at the poles. -/
theorem fderiv_mem_tangent_arcSphere (ha : ContDiff ℝ ∞ a) (he : ContDiff ℝ ∞ e)
    (hq : ContDiff ℝ ∞ q) (hΨ : ContDiff ℂ ω Ψ) (htr : (P Q).trace = 1) (hdet : (P Q).det = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : q (s, σ) ≠ 0)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → Ψ (Q, arcSphere P a e q s (Q, v)) ∈ K)
    {m : Matrix (Fin 2) (Fin 2) ℂ} (hm : arcSphere P a e q s (Q, poleVector σ (P Q)) = m)
    {b : Matrix (Fin 2) (Fin 2) ℂ} (hb : P Q * b * (1 - P Q) = b) :
    fderiv ℂ Ψ (Q, m) (0, b + (q (s, σ) / conj (q (s, σ))) • blockAdjoint (P Q) b) ∈
      tangent K (Ψ (Q, m)) := by
  have h4 : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → Differentiable ℝ fun u => f (s, u) := fun hf =>
    (hf.comp (contDiff_prodMk_right s)).differentiable (by simp)
  obtain ⟨γ, hγ, hγ1, hγ2⟩ := exists_curve_crossMatrix htr hdet hσ hb (h4 ha) (h4 he) (h4 hq) h0
  have h5 := fderiv_mem_tangent_of_hasDerivAt (Q := Q) (K := K)
    (m := fun t => arcSphere P a e q s (Q, γ t)) (hΨ.differentiable (by simp) _) hγ2
    fun t => h _ (hγ1 t)
  simp only [hγ, hm] at h5
  exact h5

end General

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)} {p r : ℝ → ℂ} {Γ : ℝ → Set ℂ}
  {a e q : ℝ × ℝ → ℂ} {A : Set (Slice n)} {s : ℝ}

namespace IsArcFamily

variable (h : IsArcFamily p r Γ a e q) (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0)
  (hs : s ∈ Icc (0 : ℝ) 1)
include h hn hc hk hs

/-- The matrices over the ends of the arcs. -/
theorem arcSphere_pole {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {Q : Slice n} (hQ : Q ∈ fibre n c) :
    arcSphere (strandProjection c k) a e q s (Q, poleVector σ (strandProjection c k Q)) =
      -(-a (s, σ)) • (1 - strandProjection c k Q) +
        ((-a (s, σ)) ^ 2 + p s) • strandProjection c k Q := by
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk hQ
  have h1 := splitEntry_pole htr hdet (splitPauli_poleVector htr hdet σ)
  have hσ' : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
  rw [arcSphere]
  dsimp only
  rw [h1, crossMatrix_poleVector htr hdet, neg_neg, h.corner_eq s hs σ hσ']

/-- **The bundles over arcs** at their poles. -/
theorem isBundleAt (hA : A ⊆ fibre n c) {Q : Slice n} (hQ : Q ∈ A) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {c' : Fin (2 * (n + 1)) → ℂ} (hc' : Injective c')
    (hS : arcBundle c k (p s) (r s) (Γ s) A ⊆ fibre (n + 1) c')
    (hd : finrank ℝ (tangent (arcBundle c k (p s) (r s) (Γ s) A)
      (arcPole c k (p s) (-a (s, σ)) Q)) = 2 * (n + 1)) :
    IsBundleAt (strandChart c k) A (arcBundle c k (p s) (r s) (Γ s) A)
      {m | ∃ b, strandProjection c k Q * b * (1 - strandProjection c k Q) = b ∧
        m = b + (q (s, σ) / conj (q (s, σ))) • blockAdjoint (strandProjection c k Q) b}
      (Q, -(-a (s, σ)) • (1 - strandProjection c k Q) +
        ((-a (s, σ)) ^ 2 + p s) • strandProjection c k Q) := by
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk (hA hQ)
  have hv := norm_poleVector htr hdet hσ
  have h1 := h.arcSphere_pole hn hc hk hs hσ (hA hQ)
  have h3 := h.image_arcSphere hs (fun Q hQ => strandProjection_spec hn hc hk (hA hQ))
    (strandChart c k)
  have hmem : ∀ Q ∈ A, ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      strandChart c k (Q, arcSphere (strandProjection c k) a e q s (Q, v)) ∈
        arcBundle c k (p s) (r s) (Γ s) A := fun Q hQ v hv => h3.subset
    ⟨(Q, v), ⟨hQ, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩
  refine ⟨h1 ▸ hmem Q hQ _ hv, ⟨c', hc', hS⟩, hd, fun w hw => ?_, ?_⟩
  · exact exists_fderiv_mem_tangent_arcSphere (V := Slice n) (E := Slice (n + 1))
      contDiff_strandProjection h.contDiff_entry h.contDiff_corner h.contDiff_block
      contDiff_strandChart (fun Q' hQ' => hmem Q' hQ' _ hv) h1 hw
  · rintro _ ⟨b, hb, rfl⟩
    exact fderiv_mem_tangent_arcSphere (V := Slice n) (E := Slice (n + 1)) h.contDiff_entry
      h.contDiff_corner h.contDiff_block contDiff_strandChart htr hdet hσ (h.block_ne_zero _)
      (hmem Q hQ) h1 hb

end IsArcFamily

/-- **The phases at the poles.** -/
theorem exists_phase_arcPole (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0) (hA : IsCompact A)
    (hAc : A ⊆ fibre n c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {p r : ℝ → ℂ} {Γ : ℝ → Set ℂ} {a e q : ℝ × ℝ → ℂ}, IsArcFamily p r Γ a e q →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ Q ∈ A,
      ‖-(-a (s, σ)) • (1 - strandProjection c k Q) +
        ((-a (s, σ)) ^ 2 + p s) • strandProjection c k Q‖ < δ →
      ∀ {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' → ∀ {S}, S = arcBundle c k (p s) (r s) (Γ s) A →
      S ⊆ fibre (n + 1) c' → ∀ {y}, y = arcPole c k (p s) (-a (s, σ)) Q →
      finrank ℝ (tangent S y) = 2 * (n + 1) → ∀ {u : Circle},
      HasSquaredPhase (fibreVolume n Q) (tangent A Q) u →
      ∃ τ : ℝ, |τ| ≤ ε ∧ HasSquaredPhase (fibreVolume (n + 1) y) (tangent S y)
        (productPhase n * u * Circle.exp (2 * Real.pi * τ)) := by
  obtain ⟨δ, hδ, H⟩ := exists_forall_of_eventually hA
    (G := fun x : Slice n × Matrix (Fin 2) (Fin 2) ℂ => (c, x)) (by fun_prop)
    fun Q hQ => eventually_phase_pole hn hc (k₀ := k) (fun l hl => hk ▸ hc.ne hl) (hAc hQ) hε
  refine ⟨δ, hδ, fun {p r Γ a e q} h s hs σ hσ Q hQ hm c' hc' S hS hS' y hy hd u hu => ?_⟩
  subst hS hy
  obtain ⟨t, ht⟩ := h.exists_phase s hs σ hσ
  have hq := h.block_ne_zero (s, σ)
  have hq' : conj (q (s, σ)) ≠ 0 := (_root_.map_ne_zero _).2 hq
  have h1 := h.isBundleAt hn hc hk hs hAc hQ hσ hc' hS' hd
  have h2 : 2 * a (s, σ) * c k + ((-a (s, σ)) ^ 2 + p s) + 2 * a (s, σ) ^ 2 =
      ((t * ‖q (s, σ)‖ ^ 2 : ℝ) : ℂ) * (q (s, σ) / conj (q (s, σ))) := by
    push_cast
    rw [← Complex.conj_mul', hk]
    field_simp
    linear_combination ht
  have h3 : cubicChart (place c) (c k) (rootWeight c k) = strandChart c k := by
    funext z
    rw [strandChart, hk]
  have h4 : strandProjection c k Q = rootProjection (place c) (c k) (rootWeight c k) Q := by
    rw [strandProjection, hk]
  exact H Q hQ _ hm hc hAc hQ h4 (by rw [neg_neg]) (div_ne_zero hq hq') h2 (by rw [h3]; exact h1) hu
    (by rw [h3]; rfl)

end SymplecticKhovanov
