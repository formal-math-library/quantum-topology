/-
Lemmas only: one rigid triangle at regions that cross the third family of a triple.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsRotated

/-!
# One rigid triangle at rotated regions

In an admissible triple let regions crossing the third family join three generators, off the
basepoints, and let every multi-periodic domain that is non-negative off them and off the curves
be trivial.  Then along families tending to the complex structure there is eventually one rigid
triangle at these generators.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isAdmissible_of_nonneg`: admissibility from vanishing.
* `FloerTheory.BorderedUniqueness.Lower.eventually_ncard_rigidTriangles_of_regions`: the count.
-/

open Set Filter Function HeegaardFloer Manifold3 FarFloer.Based
open FarFloer.Based.Signs (awayFrom)
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open scoped Manifold Topology ENNReal Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A multi-diagram is admissible when non-negative multi-periodic domains vanish. -/
theorem isAdmissible_of_nonneg {N : ℕ} {D : MultiDiagram N}
    (h : ∀ φ, D.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ a, circleSet (D.curve a), 0 ≤ φ p) → ∀ p ∉ ⋃ a, circleSet (D.curve a), φ p = 0) :
    D.IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (h _ hφ.neg (fun x hx => neg_nonneg.2 (hneg x hx)) p hp))
  · by_contra hneg
    push Not at hneg
    exact hne (h _ hφ hneg p hp)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- **One rigid triangle at rotated regions.** -/
theorem eventually_ncard_rigidTriangles_of_regions (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {T : ℝ} (hT : 1 ≤ T) (hadm : D.IsAdmissible)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    (τ : Equiv.Perm (Fin D.d)) {K E : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (D.curve l)) (D.curve l k) (D.curve i (τ k))
      (D.curve j (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hfirst : ∀ k, circleSet (D.curve i) ∩ K k ⊆ range (D.curve i (τ k)))
    (hsecond : ∀ k, circleSet (D.curve j) ∩ K k ⊆ range (D.curve j (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hwK : ∀ m k, D.w m ∉ K k)
    (hzero : ∀ φ, D.IsMultiPeriodicDomain φ →
      (∀ q ∉ ⋃ a, circleSet (D.curve a), q ∉ ⋃ k, K k → 0 ≤ φ q) →
        ∀ q ∉ ⋃ a, circleSet (D.curve a), φ q = 0) :
    ∀ᶠ n in atTop, (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w
      (F n) x.1 y.1 v.1).ncard = 1 := by
  set P := awayFrom D K
  have hPK : ∀ q ∈ P, ∀ k, q ∉ K k := fun q hq k h => hq.1 (mem_iUnion.2 ⟨k, h⟩)
  have hPC : ∀ q ∈ P, q ∉ ⋃ a, circleSet (D.curve a) := fun q hq => hq.2
  have hoff : ∀ q ∈ P,
      q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l) := by
    rintro q hq ((h | h) | h) <;> exact hPC q hq (mem_iUnion.2 ⟨_, h⟩)
  have hw : range D.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    exact ⟨fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hwK m k hk,
      fun h => by obtain ⟨a, ha⟩ := mem_iUnion.1 h; exact D.w_notMem m a ha⟩
  have hclosed : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hR k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  have hdense : (⋃ k, K k)ᶜ ⊆ closure P :=
    D.dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl
  obtain ⟨u, h, -, hψ₀, -⟩ := exists_rotatedTranslateTriangle (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) τ hR hdisj
    (fun k q hq h => h.imp (fun h => hfirst k ⟨h, hq⟩) fun h => hsecond k ⟨h, hq⟩)
    hx hy hv hdense hoff hPK
  filter_upwards [eventually_ncard_rotatedRegion Δ hij hjl hil hT hadm hw hPC hJ hJlim hF hFlim τ
    hR hdisj hfirst hsecond hx hy hv hdense hPK] with n hn
  rwa [FarFloer.Based.Signs.rigidTriangles_eq_of_rigid Δ hij hjl hil hw hPC hψ₀
    (fun φ hφ hpos q hq => hzero φ hφ (fun p hp hpK => hpos p ⟨hpK, hp⟩) q (hPC q hq)) (hF n)]

end FloerTheory.BorderedUniqueness.Lower

end
