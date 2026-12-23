/-
Lemmas only: triangles of index at most zero at two waves have the domain of the thin ones.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.ClassDifference
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# The index of triangles at two waves

Let the second and third family be two waves in bands, one of them the cores, and let every class
of discs of the first family and the cores with non-negative domain that is zero at a basepoint and
of index at most zero be trivial.  A class of triangles through the top that is non-negative on a
test set where a thin one vanishes, zero at the basepoint and of index at most zero then differs
from the thin one by periodic classes of the bands, and these vanish when their signs on the test
set decide their jumps.

## Main results

* `FloerTheory.BorderedUniqueness.eq_zero_of_periodic`: no periodic class of the bands.
* `FloerTheory.BorderedUniqueness.eq_thin_of_index_nonpos_second`,
  `FloerTheory.BorderedUniqueness.eq_thin_of_index_nonpos_third`: the classes, for either order.
-/

open Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {x y z : SymmetricProductSpace S d}
  {O N : Set S} {G : Fin d → ℝ × ℝ → S} {τ : ℝ}

omit [Nonempty S] in
/-- **No periodic class of the bands.**  A periodic function of the second and third family that
is non-negative on the test set is zero, when such functions have no jumps. -/
theorem eq_zero_of_periodic (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hbc : Crosses b c)
    (hkill : ∀ (P : S → ℤ) (n : Fin d → ℤ),
      (∀ u ∈ offCurves (range ∘ b) (range ∘ c),
        ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u) →
      (∀ u ∈ N, 0 ≤ P u) →
      (∀ p, p ∉ circleSet b → p ∉ circleSet c →
        (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) →
      (∀ k t, b k (Circle.exp t) ∉ circleSet c → HasJump P (b k) t (n k)) → ∀ k, n k = 0)
    {w₀ : S} (hw₀b : w₀ ∉ circleSet b) (hw₀c : w₀ ∉ circleSet c)
    (hw₀ : ∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ w₀) {P : S → ℤ} {n : Fin d → ℤ}
    (hPN : ∀ u ∈ N, 0 ≤ P u)
    (hout : ∀ p, p ∉ circleSet b → p ∉ circleSet c →
      (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0)
    (hPk : ∀ u ∈ offCurves (range ∘ b) (range ∘ c),
      ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u)
    (hPb : ∀ k t, b k (Circle.exp t) ∉ circleSet c → HasJump P (b k) t (n k))
    (hPc : ∀ k t, c k (Circle.exp t) ∉ circleSet b → HasJump P (c k) t (-n k))
    {p : S} (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c) : P p = 0 := by
  have hn := hkill P n hPk hPN hout hPb
  refine HS.eq_zero_of_hasJump_zero (C := fun i : Bool => cond i b c)
    (by rintro (_ | _); exacts [hc, hb]) (finite_curves_inter hb hc hbc) (g := P)
    (by
      rintro (_ | _) (_ | _) h
      exacts [absurd rfl h, fun q hq => ⟨hq.2, hq.1⟩, fun q hq => hq, absurd rfl h])
    (fun u hu u' hu' => ?_) (fun i k θ hθ => ?_) (y₀ := w₀) ?_ (fun h => hw₀b h.1)
    (hout w₀ hw₀b hw₀c hw₀) p ?_
  · have e : (⋃ i : Bool, circleSet (cond i b c))ᶜ = offCurves (range ∘ b) (range ∘ c) := by
      ext q
      simp [offCurves, curveUnion, circleSet]
      tauto
    exact hPk u (e ▸ hu) u' (e ▸ hu')
  · cases i
    · exact neg_zero (G := ℤ) ▸ hn k ▸ hPc k θ fun h => hθ ⟨h, mem_iUnion.2 ⟨k, _, rfl⟩⟩
    · exact hn k ▸ hPb k θ fun h => hθ ⟨mem_iUnion.2 ⟨k, _, rfl⟩, h⟩
  · intro h
    obtain ⟨_ | _, hi⟩ := mem_iUnion.1 h
    exacts [hw₀c hi, hw₀b hi]
  · rintro (h | h)
    · obtain ⟨_ | _, hi⟩ := mem_iUnion.1 h
      exacts [hpc hi, hpb hi]
    · exact hpb h.1

variable {K : Set S} {v v' : ℝ × ℝ} {σ : Equiv.Perm (Fin d)}
  (hG : IsBandFamily K G) (hτ : τ ∈ Ioc (0 : ℝ) 1) (hv : |v.1| + |v.2| < τ)
  (hv' : |v'.1| + |v'.2| < τ) (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c) (hbG : b = bandCurve G v ∘ σ)
  (hcG : c = bandCurve G v' ∘ σ) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hy : y ∈ torus (range ∘ b) ∩ torus (range ∘ c))
  {w₀ : S}
  (hN : ∀ p ∈ N, p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c)
  (hO : ∀ p ∈ O, p ∈ N ∧ ∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p)
  (hw₀ : w₀ ∈ O)
  (hkill : ∀ (P : S → ℤ) (n : Fin d → ℤ),
    (∀ u ∈ offCurves (range ∘ b) (range ∘ c),
      ∀ u' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) u, P u' = P u) →
    (∀ u ∈ N, 0 ≤ P u) →
    (∀ p, p ∉ circleSet b → p ∉ circleSet c →
      (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) →
    (∀ k t, b k (Circle.exp t) ∉ circleSet c → HasJump P (b k) t (n k)) → ∀ k, n k = 0)

include hG hτ hv hv' ha hb hc hab hbc hac hbG hcG hx hy hN hO hw₀ hkill

/-- **Cores last.**  The classes of index at most zero, when the third family is the cores. -/
theorem eq_thin_of_index_nonpos_second (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hreach : ∀ p ∈ offCurves (range ∘ a) (range ∘ c),
      (connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p ∩ O).Nonempty)
    (hdisc : ∀ (g₁ g₂ : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) g₁ g₂) (g : S → ℤ) (ν : ℤ),
      g₁ ∈ torus (range ∘ a) ∩ torus (range ∘ c) → g₂ ∈ torus (range ∘ a) ∩ torus (range ∘ c) →
      IsDomain (range ∘ a) (range ∘ c) φ g → IsMaslovIndex (range ∘ a) (range ∘ c) φ ν →
      (∀ q ∈ offCurves (range ∘ a) (range ∘ c), 0 ≤ g q) → g w₀ = 0 → ν ≤ 0 →
      g₁ = g₂ ∧ ν = 0 ∧ ∀ q ∈ offCurves (range ∘ a) (range ∘ c), g q = 0)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0) {f₀ : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀)
    (hN₀ : ∀ p ∈ N, f₀ p = 0)
    {z' : SymmetricProductSpace S d} (hz' : z' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z'} {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) (hμ0 : μ ≤ 0) {f : S → ℤ}
    (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hnn : ∀ p ∈ N, 0 ≤ f p) (hfw : f w₀ = 0) :
    μ = 0 ∧ z' = z ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = f₀ p := by
  obtain ⟨φ, g, P, n, hg, hφ, hfg, hout, hPk, hPb, hPc⟩ := exists_band_difference_second hG hτ hv
    hv' ha hb hc hab hbc hac hbG hcG hy hx hz hz' hμ₀ hμ hf₀ hf
  rw [sub_zero] at hφ
  have hgO : ∀ p ∈ O, g p = f p := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := hN p (hO p hp).1
    rw [hfg p h₁ h₂ h₃, hout p h₂ h₃ (hO p hp).2, hN₀ p (hO p hp).1, add_zero, add_zero]
  obtain ⟨rfl, rfl, hg0⟩ := hdisc z z' φ g μ hz hz' hg hφ (fun q hq => by
      obtain ⟨q', hq', hqO⟩ := hreach q hq
      rw [← hg.eq_of_mem_connectedComponentIn
        (fun k => (isCompact_range (ha.continuous k)).isClosed)
        (fun k => (isCompact_range (hc.continuous k)).isClosed) hq hq', hgO q' hqO]
      exact hnn q' (hO q' hqO).1)
    ((hgO w₀ hw₀).trans hfw) hμ0
  refine ⟨rfl, rfl, fun p h₁ h₂ h₃ => ?_⟩
  have hfP : ∀ q, q ∉ circleSet a → q ∉ circleSet b → q ∉ circleSet c → f q = P q + f₀ q :=
    fun q e₁ e₂ e₃ => by rw [hfg q e₁ e₂ e₃, hg0 q fun h => h.elim e₁ e₃, zero_add]
  obtain ⟨-, hwb, hwc⟩ := hN w₀ (hO w₀ hw₀).1
  rw [hfP p h₁ h₂ h₃, eq_zero_of_periodic hb hc hbc hkill hwb hwc (hO w₀ hw₀).2 (fun q hq => ?_)
    hout hPk hPb hPc h₂ h₃, zero_add]
  have h := hfP q (hN q hq).1 (hN q hq).2.1 (hN q hq).2.2
  rw [hN₀ q hq, add_zero] at h
  exact h ▸ hnn q hq

/-- **Cores in the middle.**  The classes of index at most zero, when the second family is the
cores: every third vertex is that of a thin class from a first one, which determines it. -/
theorem eq_thin_of_index_nonpos_third
    (hreach : ∀ p ∈ offCurves (range ∘ a) (range ∘ b),
      (connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) p ∩ O).Nonempty)
    (hdisc : ∀ (g₁ g₂ : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) g₁ g₂) (g : S → ℤ) (ν : ℤ),
      g₁ ∈ torus (range ∘ a) ∩ torus (range ∘ b) → g₂ ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      IsDomain (range ∘ a) (range ∘ b) φ g → IsMaslovIndex (range ∘ a) (range ∘ b) φ ν →
      (∀ q ∈ offCurves (range ∘ a) (range ∘ b), 0 ≤ g q) → g w₀ = 0 → ν ≤ 0 →
      g₁ = g₂ ∧ ν = 0 ∧ ∀ q ∈ offCurves (range ∘ a) (range ∘ b), g q = 0)
    (hthin : ∀ z' ∈ torus (range ∘ a) ∩ torus (range ∘ c),
      ∃ x' ∈ torus (range ∘ a) ∩ torus (range ∘ b), (x' = x → z' = z) ∧
      ∃ (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' y z')
        (f' : S → ℤ), IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' 0 ∧
        HS.IsTriangleMultiplicities a b c ψ' f' ∧
        ∀ p ∈ N, f' p = 0)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ 0) {f₀ : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀)
    (hN₀ : ∀ p ∈ N, f₀ p = 0) (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {z' : SymmetricProductSpace S d} (hz' : z' ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z'} {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) (hμ0 : μ ≤ 0) {f : S → ℤ}
    (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hnn : ∀ p ∈ N, 0 ≤ f p) (hfw : f w₀ = 0) :
    μ = 0 ∧ z' = z ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = f₀ p := by
  obtain ⟨x', hx', hxz, ψ', f', hμ', hf', hN'⟩ := hthin z' hz'
  obtain ⟨φ, g, P, n, hg, hφ, hfg, hout, hPk, hPb, hPc⟩ := exists_band_difference_third hG hτ hv
    hv' ha hb hc hab hbc hac hbG hcG hy hx hx' hz' hμ' hμ hf' hf
  rw [sub_zero] at hφ
  have hgO : ∀ p ∈ O, g p = f p := fun p hp => by
    obtain ⟨h₁, h₂, h₃⟩ := hN p (hO p hp).1
    rw [hfg p h₁ h₂ h₃, hout p h₂ h₃ (hO p hp).2, hN' p (hO p hp).1, add_zero, add_zero]
  obtain ⟨rfl, rfl, hg0⟩ := hdisc x x' φ g μ hx hx' hg hφ (fun q hq => by
      obtain ⟨q', hq', hqO⟩ := hreach q hq
      rw [← hg.eq_of_mem_connectedComponentIn
        (fun k => (isCompact_range (ha.continuous k)).isClosed)
        (fun k => (isCompact_range (hb.continuous k)).isClosed) hq hq', hgO q' hqO]
      exact hnn q' (hO q' hqO).1)
    ((hgO w₀ hw₀).trans hfw) hμ0
  obtain rfl := hxz rfl
  refine ⟨rfl, rfl, ?_⟩
  -- a class with the same vertices whose domain differs from the thin one by periodic classes
  have key : ∀ {ψ₁ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y z'} {f₁ : S → ℤ}, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₁ 0 →
      HS.IsTriangleMultiplicities a b c ψ₁ f₁ →
      (∀ p ∈ N, 0 ≤ f₁ p) → f₁ w₀ = 0 →
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f₁ p = f' p := by
    intro ψ₁ f₁ hμ₁ hf₁ hnn₁ hw₁ p h₁ h₂ h₃
    obtain ⟨φ₁, g₁, P₁, n₁, hg₁, hφ₁, hfg₁, hout₁, hPk₁, hPb₁, hPc₁⟩ :=
      exists_band_difference_third hG hτ hv hv' ha hb hc hab hbc hac hbG hcG hy hx hx hz' hμ' hμ₁
        hf' hf₁
    rw [sub_zero] at hφ₁
    have hgO₁ : ∀ p ∈ O, g₁ p = f₁ p := fun p hp => by
      obtain ⟨h₁, h₂, h₃⟩ := hN p (hO p hp).1
      rw [hfg₁ p h₁ h₂ h₃, hout₁ p h₂ h₃ (hO p hp).2, hN' p (hO p hp).1, add_zero, add_zero]
    obtain ⟨-, -, hg10⟩ := hdisc x x φ₁ g₁ 0 hx hx hg₁ hφ₁ (fun q hq => by
        obtain ⟨q', hq', hqO⟩ := hreach q hq
        rw [← hg₁.eq_of_mem_connectedComponentIn
          (fun k => (isCompact_range (ha.continuous k)).isClosed)
          (fun k => (isCompact_range (hb.continuous k)).isClosed) hq hq', hgO₁ q' hqO]
        exact hnn₁ q' (hO q' hqO).1)
      ((hgO₁ w₀ hw₀).trans hw₁) le_rfl
    have hfP : ∀ q, q ∉ circleSet a → q ∉ circleSet b → q ∉ circleSet c → f₁ q = P₁ q + f' q :=
      fun q e₁ e₂ e₃ => by rw [hfg₁ q e₁ e₂ e₃, hg10 q fun h => h.elim e₁ e₂, zero_add]
    obtain ⟨-, hwb, hwc⟩ := hN w₀ (hO w₀ hw₀).1
    rw [hfP p h₁ h₂ h₃, eq_zero_of_periodic hb hc hbc hkill hwb hwc (hO w₀ hw₀).2 (fun q hq => ?_)
      hout₁ hPk₁ hPb₁ hPc₁ h₂ h₃, zero_add]
    have h := hfP q (hN q hq).1 (hN q hq).2.1 (hN q hq).2.2
    rw [hN' q hq, add_zero] at h
    exact h ▸ hnn₁ q hq
  intro p h₁ h₂ h₃
  rw [key hμ hf hnn hfw p h₁ h₂ h₃, key hμ₀ hf₀ (fun q hq => (hN₀ q hq).ge)
    (hN₀ w₀ (hO w₀ hw₀).1) p h₁ h₂ h₃]

end FloerTheory.BorderedUniqueness

end
