/-
Thin bands about circles given in band coordinates, for two fields.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.GraphTurns

/-!
# Thin bands

Thin bands about a system of circles that are graphs in band coordinates have, at every small
height, the turns along their edges read as turns along the sides of the coordinates.  So a path
of lifts between two fields, given on lines of the coordinates, carries the turns along the edges
of thin bands of one field to those of the other.

## Main definitions

* `FloerAnalysis.SpinClass.LowerFlow.Bands.TurnsAsSides`

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_turnsAsSides`
* `FloerAnalysis.SpinClass.LowerFlow.Bands.hasEdgeTurns_iff_of_path`
* `FloerAnalysis.SpinClass.isCompact_image_band`
* `FloerAnalysis.SpinClass.bandSign_of_sign`: one side for two fields.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A band is compact over a closed interval of heights. -/
theorem isCompact_image_band {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Γ : ℝ × ℝ → S}
    (hΓ : IsBand Γ) (e : ℝ) : IsCompact (Γ '' (univ ×ˢ Icc (-e) e)) := by
  rw [show Γ '' (univ ×ˢ Icc (-e) e) = Γ '' (Icc 0 (2 * π) ×ˢ Icc (-e) e) from
    Subset.antisymm (by
      rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      refine ⟨(toIcoMod Real.two_pi_pos 0 t, s), ⟨⟨hmem.1, by linarith [hmem.2]⟩, hs⟩, ?_⟩
      conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t, zsmul_eq_mul]
      exact (hΓ.periodic_int _ _ _).symm)
    (image_mono (prod_mono (subset_univ _) le_rfl))]
  exact (isCompact_Icc.prod isCompact_Icc).image hΓ.contMDiff.continuous

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  {Γ : ℝ × ℝ → S}

include hι

/-- **One side for two fields** with one sign on the surface. -/
theorem bandSign_of_sign {w w' : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w' (chartAt ℂ p₀) u) {ξ : ℤ} {p : ℝ × ℝ}
    (h : 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p)))) (bandVel ι L Γ p (1, 0))
      (bandVel ι L Γ p (0, 1))) :
    0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w' (ι (Γ p)))) (bandVel ι L Γ p (1, 0))
      (bandVel ι L Γ p (0, 1)) := by
  have h1 := hsign (Γ p) _ (mem_chart_target ℂ (Γ p))
  have h2 := hsign' (Γ p) _ (mem_chart_target ℂ (Γ p))
  rw [triple_bandVel hι] at h ⊢
  refine pos_of_mul_pos_left (b := (τ : ℝ) *
    surfaceTriple ι L w (chartAt ℂ (Γ p)) (chartAt ℂ (Γ p) (Γ p))) ?_ h1.le
  have := mul_pos h h2
  linarith

namespace LowerFlow.Bands

variable [T2Space M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {F' : LowerFlow w' g}

omit hι [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] [T2Space M] in
/-- The edges of the band turn as the sides of the coordinates do at the height `d`, for lifts
over every set with the lines from `d` to `1/4` over the multiples of `f`. -/
def TurnsAsSides (B : Bands F L) (i : Fin g) (ι : S → M) (Γ : ℝ × ℝ → S) (f : ℝ → ℝ) (ξ : ℤ)
    (d : ℝ) : Prop :=
  ∀ (r : M → ℂ × ℂ) (P : Set M), ContinuousOn r P →
    (∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0) →
    (∀ (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
      ι (Γ (t, l * f t + s * e)) ∈ P) →
    (B.HasEdgeTurns i r ↔ HasSideTurns ι L Γ ξ d r)

variable (B : Bands F L) (hemb : Topology.IsEmbedding ι)
  (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = F.level)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
  (hwc : Continuous fun p => L (ι p) (w (ι p)))

include hemb hdι hrange hLc hLi hwc

/-- **Thin bands read the sides.** -/
theorem exists_turnsAsSides {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Fin g → Circle → S} (ha : HeegaardFloer.CurveFamily.IsCurveFamily a)
    (hcirc : ∀ i, range (fun s => ι (a i s)) = F.circle i) {Γ : Fin g → ℝ × ℝ → S}
    (hΓ : ∀ i, IsBand (Γ i)) {f : Fin g → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (hfp : ∀ i, Periodic (f i) (2 * π)) (hfb : ∀ i t, |f i t| ≤ 1 / 4)
    (haΓ : ∀ i t, a i (Circle.exp t) = Γ i (t, f i t)) {ξ : Fin g → ℤ}
    (hξ1 : ∀ i, ξ i = 1 ∨ ξ i = -1)
    (hξ : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ i : ℝ) * triple (L (ι (Γ i p)) (w (ι (Γ i p))))
      (bandVel ι L (Γ i) p (1, 0)) (bandVel ι L (Γ i) p (0, 1))) :
    ∃ ε₁, 0 < ε₁ ∧ ∀ B₁ : Bands F L, B₁.R = B.R → B₁.o = B.o → (∀ i, B₁.ε i ≤ ε₁) →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, B₁.TurnsAsSides i ι (Γ i) (f i) (ξ i) d := by
  choose ε₁ hε₁ h using fun i => B.exists_hasEdgeTurns_iff hι hemb hdι hrange hLc hLi hwc i hτ
    hsign (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) (hcirc i) (hΓ i) (hf i)
    (hfp i) (hfb i) (haΓ i) (hξ1 i) (hξ i)
  obtain ⟨e, hle, he⟩ := ((eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (hε₁ i))).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi 0))).exists
  refine ⟨e, he, fun B₁ hR ho hB₁ => eventually_all.2 fun i => ?_⟩
  obtain ⟨d₀, hd₀, -, hd⟩ := h i B₁ (congrFun hR i) (congrFun ho i) ((hB₁ i).trans (hle i))
  filter_upwards [Ioc_mem_nhdsGT hd₀] with d hdm r P hr hrp hP
  exact hd d hdm.1 hdm.2 r P hr hrp hP

omit hemb hdι hrange hLi hwc [T2Space M] in
/-- **A path carries the turns.** -/
theorem hasEdgeTurns_iff_of_path {B : Bands F L} {B' : Bands F' L} {i j : Fin g}
    (hΓ : IsBand Γ) {f f' : ℝ → ℝ} {ξ : ℤ} {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 4)
    (hB : B.TurnsAsSides i ι Γ f ξ d) (hB' : B'.TurnsAsSides j ι Γ f' ξ d)
    (hξ : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1)))
    (hξ' : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w' (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1))) {P : Set M}
    (hP : ∀ (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
      ι (Γ (t, l * f t + s * e)) ∈ P ∧ ι (Γ (t, l * f' t + s * e)) ∈ P)
    {R : ℝ × M → ℂ × ℂ} (hR : ContinuousOn R (Icc 0 1 ×ˢ P))
    (hRp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
      IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (R (τ, q)) ∧ R (τ, q) ≠ 0) :
    B.HasEdgeTurns i (fun q => R (0, q)) ↔ B'.HasEdgeTurns j fun q => R (1, q) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hside : ∀ t : ℝ, ∀ s : ℤ, s = 1 ∨ s = -1 → ι (Γ (t, s * d)) ∈ P := fun t s hs => by
    simpa using (hP t 0 d s h0 (left_mem_Icc.2 hd) hs).1
  refine (hB (fun q => R (0, q)) P
    (hR.comp (f := fun q => ((0 : ℝ), q)) (by fun_prop) fun q hq => ⟨h0, hq⟩)
    (fun q hq => by simpa [segmentAt] using hRp 0 h0 q hq)
    fun t l e s hl he hs => (hP t l e s hl he hs).1).trans
    ((hasSideTurns_iff_of_path hι hLc hΓ (by rw [abs_of_pos hd0]; linarith) hside
      (a := fun q => L q (w q)) (b := fun q => L q (w' q)) hξ hξ' hR hRp).trans
      (hB' (fun q => R (1, q)) P
        (hR.comp (f := fun q => ((1 : ℝ), q)) (by fun_prop) fun q hq => ⟨h1, hq⟩)
        (fun q hq => by simpa [segmentAt] using hRp 1 h1 q hq)
        fun t l e s hl he hs => (hP t l e s hl he hs).2).symm)

end LowerFlow.Bands

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
