/-
The multiplicities at the two basepoints of discs and triangles of a winding frame.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.DiscLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingLevels

/-!
# The label identities of a winding frame

Across the core of the meridian at the radius of the longitude a domain jumps by the difference
of its values at the two basepoints.  So a disc of the knot's diagram has as this difference that
of the levels of its ends.  A disc of the surgered diagram has none, and the jump outside the band
counts the change of `k - a` less the turns in multiples of the slope.  A disc of the winding
family and the cores has neither, as a horizontal circle in the band crosses the winding curve
once.  A triangle to the level `coreGrading v` from the generator of `k` full turns over `σ` with
the distinguished point has the difference `t - coreGrading v`, `t = k - a - baseTurns σ`, exactly
when it does not jump across the winding curve outside the band.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.sub_eq_of_core_disc`.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ}

/-- Across the core of the meridian at the radius of the longitude a function that is constant
off a closed set jumps by its difference at the two basepoints, when the segment between them
meets the set in the core only. -/
theorem sub_eq_of_hasJump_core_segment {C : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u) {n : ℤ}
    (hn : HasJump g (F.core F.μ) F.s₀ n)
    (hloc : ∀ᶠ y in 𝓝 (F.band F.μ (F.s₀, 0)), y ∈ C → y ∈ range (F.core F.μ))
    (hseg : ∀ t : ℝ, |t| ≤ 1 / 4 → t ≠ 0 → F.band F.μ (F.s₀, t) ∉ C) :
    g F.zPoint - g F.wPoint = n := by
  set p : S := F.band F.μ (F.s₀, 0)
  have hpt : F.core F.μ (Circle.exp F.s₀) = p := F.core_exp _ _
  have hw : HasDerivAt (fun t : ℝ => chartAt ℂ p (F.band F.μ (F.s₀, t)))
      (Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀, 0)).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) F.s₀).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsgn : 0 < (conj (coordVelocity (F.core F.μ) p (Circle.exp F.s₀)) *
      Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (0, 1)).im := by
    have hv : coordVelocity (F.core F.μ) p (Circle.exp F.s₀) =
        velocity (F.core F.μ) (Circle.exp F.s₀) := by
      rw [← hpt]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    have hv' : velocity (F.core F.μ) (Circle.exp F.s₀) =
        Isotopy.bandDeriv (F.band F.μ) (F.s₀, 0) (1, 0) := by
      have := F.velocity_graph F.μ (h := 0) contDiff_const (fun _ => rfl)
        (fun _ => abs_zero.trans_lt one_pos) F.s₀
      simpa [core] using this
    have h := F.band_pos F.μ (F.s₀, 0) (by simp)
    rw [hv, hv', Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [signedArea] at h
    calc (0 : ℝ) < _ := h
      _ = _ := by rw [neg_mul, ← sub_eq_add_neg]; rfl
  exact (HS.sub_eq_of_crossing_path hC hg (F.isCurveFamily_core.injective F.μ)
    (F.isCurveFamily_core.contMDiff F.μ) (F.isCurveFamily_core.velocity_ne_zero F.μ) hn
    (hpt.symm ▸ hloc)
    (x₀ := p) (hpt ▸ mem_chart_source ℂ _) (τ := 1 / 4) (σ := fun t => F.band F.μ (F.s₀, t))
    (by norm_num) ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn hpt.symm
    (fun t ht h0 h => hseg t (abs_le.2 ht) h0 h) hw).1 hsgn

/-- Across the core of the meridian at the radius of the longitude a function on the regions
jumps by its difference at the two basepoints. -/
theorem sub_eq_of_hasJump_core (a b : ℕ) {C : Set S} (hC : IsClosed C) {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u)
    (hsub : C ⊆ circleSet F.lower ∪ circleSet (F.winding a b) ∪ circleSet F.core) {n : ℤ}
    (hn : HasJump g (F.core F.μ) F.s₀ n) : g F.zPoint - g F.wPoint = n := by
  set p : S := F.band F.μ (F.s₀, 0)
  have hcl : ∀ {c : Fin d → Circle → S}, CurveFamily.IsCurveFamily c → IsClosed (circleSet c) :=
    fun hc => DomainBoundary.isClosed_curves hc
  have hoth : p ∉ ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (F.core j) := by
    intro h
    obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    exact hj (F.band_disjoint j F.μ (s, 0) (F.s₀, 0) (by simp) (by simp) (hs.symm.trans hu))
  have hloc : ∀ᶠ y in 𝓝 p, y ∈ C → y ∈ range (F.core F.μ) := by
    filter_upwards [((hcl F.isCurveFamily_lower).union (hcl (F.isCurveFamily_winding a b))
        |>.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
          F.isCurveFamily_core.isClosed_range j)).isOpen_compl.mem_nhds
        (fun h => h.elim (fun h => h.elim (F.notMem_lower (by simp))
          (F.notMem_winding a b (by norm_num))) hoth)] with y hy hyC
    rcases hsub hyC with (h | h) | h
    · exact absurd (Or.inl (Or.inl h)) hy
    · exact absurd (Or.inl (Or.inr h)) hy
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hj
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) hy
  exact sub_eq_of_hasJump_core_segment hC hg hn hloc fun t ht h0 h =>
    (hsub h).elim (fun h => h.elim (F.notMem_lower (ht.trans_lt (by norm_num)))
      (F.notMem_winding a b ht)) (F.notMem_core (ht.trans_lt (by norm_num)) h0)

variable [Nonempty S] {x y : SymmetricProductSpace S d}

/-- **Discs of the knot's diagram.** -/
theorem sub_eq_of_core_disc (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H)
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    {ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x y} {g : S → ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ F.lower) (range ∘ F.core) ψ g) :
    g F.zPoint - g F.wPoint = F.coreGrading Hb x - F.coreGrading Hb y := by
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨-, -, s, t, -, -, -, -, -, hjb⟩ :=
    exists_boundary_jumps F.isCurveFamily_lower F.isCurveFamily_core hg
  have hoff : ∀ l, F.core F.μ (Circle.exp F.s₀) ∉ range (F.lower l) := fun l h => by
    rw [F.core_exp] at h
    exact F.notMem_lower (by simp) (mem_iUnion.2 ⟨l, h⟩)
  have hn := hjb F.μ F.s₀ hoff
  have hj := sub_eq_of_hasJump_core 0 0
    ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
      (DomainBoundary.isClosed_curves F.isCurveFamily_core))
    (fun u hu v hv => hg.eq_of_mem_connectedComponentIn F.isCurveFamily_lower.isClosed_range
      F.isCurveFamily_core.isClosed_range hu hv)
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hn
  have key := disc_label_identity F.isCurveFamily_lower F.isCurveFamily_core hg F.map
    (Ha := fun _ => 0) (Hb := fun j s => M j (s, 0))
    (fun j => isCircleLift_zero (F.map_lower j)) hM.isLift
    (na := 0) (nb := F.coreDegree) (fun _ _ => by simp) (fun j s => hM.add_two_pi j s 0)
    0 (fun _ => F.s₀) 0 (fun j => crossCount F.s₀ (s j) (t j))
    (fun _ h => absurd rfl h)
    (fun j hj' l => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hoff l
      · exact absurd (if_neg hne) hj')
    (fun _ h => absurd rfl h)
    (fun j hj' => by
      rcases eq_or_ne j F.μ with rfl | hne
      · exact hn
      · exact absurd (if_neg hne) hj')
  have hzero : ∀ z, pointSum F.lower (fun k => cutLift 0 ((0 : Fin d → ℤ) k)
      ((0 : Fin d → ℝ) k)) z = 0 := fun z => by
    simp only [pointSum, cutLift]
    split <;> simp
  change _ + (F.coreSum M x - F.coreSum M y) + _ = 0 at key
  rw [coreSum_eq hM hx, coreSum_eq hM hy, hzero, hzero] at key
  simp only [coreDegree, Pi.zero_apply, zero_mul, ite_mul, one_mul, Int.cast_zero, zero_add,
    sub_self, Int.cast_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true, Int.cast_sub,
    Int.cast_one] at key
  have hR : ((crossCount F.s₀ (s F.μ) (t F.μ) : ℤ) : ℝ) =
      ((F.coreGrading Hb x - F.coreGrading Hb y : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
  rw [hj]
  exact_mod_cast hR

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
